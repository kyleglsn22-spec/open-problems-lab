/*
 * cubgen.c -- orderly generator for connected cubic graphs that avoid a set
 * of cycle lengths.  Written for Erdos problem #64: does every graph with
 * minimum degree >= 3 contain a cycle whose length is a power of 2?
 *
 * Method (orderly generation, in the style of Brinkmann's cubic generator):
 *   - Every labelled graph is built in BFS order from vertex 0.  When vertex v
 *     is processed, its missing neighbours are either already-labelled
 *     vertices w > v, or brand-new vertices that get the next labels.
 *   - The "code" of a numbering is the list of rows (sorted neighbour labels)
 *     of vertices 0, 1, 2, ...  A graph is output only for the numbering with
 *     the lexicographically smallest code among all BFS numberings.
 *   - After vertex v is processed, rows 0..v are final.  We run every other
 *     BFS numbering as far as it only touches vertices whose 3 neighbours are
 *     already known; if one gives a strictly smaller prefix, no completion of
 *     this partial graph can be canonical, so the branch is cut.
 *   - In that test, two unnumbered neighbours that hang off as isomorphic
 *     pendant trees are interchangeable (swapping them is an automorphism
 *     fixing everything numbered), so only one of their orders is followed.
 *   - Forbidden cycle lengths are tested whenever an edge closes a cycle
 *     (an edge between two labelled vertices).  Since adding edges never
 *     removes a cycle, a partial graph containing a forbidden cycle is cut.
 *
 * Usage:
 *   cubgen n [-f LIST] [-s LEVEL] [-m MOD] [-r RES[:RES2]] [-o] [-q]
 *     -f LIST  comma-separated forbidden cycle lengths (default 4,8,16,32,
 *              keeping the powers of 2 that are <= n).  "-f none" forbids none.
 *     -s LEVEL vertex index at which the search tree is split into shards
 *              (default 8).
 *     -m MOD -r RES   only explore split nodes whose index % MOD == RES.
 *              -r A:B runs RES = A..B-1 one after another and prints a
 *              DONE line after each (for resumable chunks).
 *     -S LEVEL:MOD:RES  extra split at a deeper level (repeatable); used to cut
 *              one heavy shard into MOD pieces.
 *     -o       write accepted graphs to stdout in graph6.
 *     -q       quiet (no progress lines).
 *     -n       near-miss report: also print, for each residue, one NEAR line with
 *              the partial graph that came closest to a full cubic graph, i.e.
 *              the most edges among all search nodes visited (every one of them
 *              is free of the forbidden cycles).  Off by default; it does not
 *              change the search, the counts or the node totals.
 *   A final cycle check covering every power of 2 up to n is applied to each
 *   accepted graph (cheap, since accepted graphs are rare); graphs passing it
 *   are reported as HIT lines on stderr.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXN 64
static int N;
static int adj[MAXN][3], deg[MAXN];
static int nv;                 /* number of labelled vertices */
static int forb[MAXN + 1];     /* forb[L] = 1 if cycle length L is forbidden during construction */
static int forbmax;
static int splitlevel = 8;
static long long mod = 1, resid = 0, splitcount = 0;
static long long nodes = 0, accepted = 0, hits = 0;
/* extra sub-split levels: -S LEVEL:MOD:RES (repeatable, LEVEL > top split level) */
#define MAXSUB 4
static int nsub = 0, sublevel[MAXSUB];
static long long submod[MAXSUB], subres[MAXSUB], subcount[MAXSUB];
static int outg = 0, quiet = 0, nearmiss = 0;
/* near-miss tracking (-n): edge count of the current partial graph and the best seen */
static int ecount = 0, bestE = -1, bestNv = 0, bestDepth = 0;
static long long bestCount = 0;
static int bestAdj[MAXN][3], bestDeg[MAXN];
static int rows[MAXN][3];      /* our code: sorted rows of processed vertices */

/* ---------- forbidden-cycle test ---------- */
/* is there a path of exactly len edges from a to b (simple path)? */
static int onpath[MAXN];
static int pathlen(int a, int b, int len)
{
    if (len == 0) return a == b;
    if (a == b) return 0;
    onpath[a] = 1;
    for (int i = 0; i < deg[a]; i++) {
        int x = adj[a][i];
        if (onpath[x]) continue;
        if (len == 1) { if (x == b) { onpath[a] = 0; return 1; } continue; }
        if (x == b) continue;
        if (pathlen(x, b, len - 1)) { onpath[a] = 0; return 1; }
    }
    onpath[a] = 0;
    return 0;
}
/* would edge a-b (not yet added) close a forbidden cycle? */
static int closes_forbidden(int a, int b)
{
    for (int L = 3; L <= forbmax; L++)
        if (forb[L] && pathlen(a, b, L - 1)) return 1;
    return 0;
}

/* ---------- canonicity test ---------- */
static int alab[MAXN], aq[MAXN];
static int curv;   /* rows 0..curv are final */
/* ---- exact symmetry pruning for the canonicity test ----
 * If two still-unnumbered neighbours y1, y2 of the vertex being numbered hang
 * off it as isomorphic pendant trees (removing the edge to x cuts off a tree
 * containing no numbered vertex), then swapping the two trees is an
 * automorphism of the partial graph that fixes every numbered vertex.  Both
 * orders of y1, y2 then give exactly the same code, so only one is followed.
 * Without this, tree-like partial graphs make the test exponential. */
static int tmark[MAXN], tstamp = 0;
#define TBUF (2 * MAXN + 4)
/* writes the canonical string of the tree hanging from u (parent par) into out;
 * returns its length, or -1 if it is not a pendant tree avoiding x */
static int tcode(int u, int par, int x, char *out)
{
    if (tmark[u] == tstamp || alab[u] >= 0) return -1;
    tmark[u] = tstamp;
    char c[2][TBUF];
    int lc[2], nc = 0;
    for (int i = 0; i < deg[u]; i++) {
        int w = adj[u][i];
        if (w == par) continue;
        if (w == x) return -1;
        lc[nc] = tcode(w, u, x, c[nc]);
        if (lc[nc] < 0) return -1;
        nc++;
    }
    int len = 0;
    out[len++] = '(';
    if (nc == 2 && strcmp(c[0], c[1]) > 0) {
        memcpy(out + len, c[1], lc[1]); len += lc[1];
        memcpy(out + len, c[0], lc[0]); len += lc[0];
    } else
        for (int i = 0; i < nc; i++) { memcpy(out + len, c[i], lc[i]); len += lc[i]; }
    out[len++] = ')';
    out[len] = 0;
    return len;
}
static int pendant_code(int y, int x, char *out)
{
    tstamp++;
    return tcode(y, x, x, out);
}

/* returns -1 if some numbering gives a strictly smaller code (reject),
 * else 0. k = next alt position to process, nxt = next free alt label */
static int altbfs(int k, int nxt)
{
    if (k > curv) return 0;          /* compared all final rows: equal so far */
    int x = aq[k];
    if (deg[x] < 3) return 0;        /* undecided */
    int row[3], nl = 0, nu = 0, un[3];
    for (int i = 0; i < 3; i++) {
        int y = adj[x][i];
        if (alab[y] >= 0) row[nl++] = alab[y]; else un[nu++] = y;
    }
    for (int i = 0; i < nu; i++) row[nl + i] = nxt + i;
    /* sort row (3 elements) */
    if (row[0] > row[1]) { int t = row[0]; row[0] = row[1]; row[1] = t; }
    if (row[1] > row[2]) { int t = row[1]; row[1] = row[2]; row[2] = t; }
    if (row[0] > row[1]) { int t = row[0]; row[0] = row[1]; row[1] = t; }
    for (int i = 0; i < 3; i++) {
        if (row[i] < rows[k][i]) return -1;
        if (row[i] > rows[k][i]) return 0;
    }
    /* equal row: branch over orders of the new children */
    if (nu == 0) return altbfs(k + 1, nxt);
    static const int perm3[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
    static const int perm2[2][3] = {{0,1,0},{1,0,0}};
    int np = nu == 3 ? 6 : nu == 2 ? 2 : 1;
    /* twin classes among the children: tw[i] = smallest j with an isomorphic pendant tree */
    int tw[3] = {0, 1, 2};
    if (nu >= 2) {
        char code[3][TBUF];
        int ok[3];
        for (int i = 0; i < nu; i++) ok[i] = pendant_code(un[i], x, code[i]) >= 0;
        for (int i = 1; i < nu; i++)
            for (int j = 0; j < i; j++)
                if (tw[i] == i && ok[i] && ok[j] && !strcmp(code[i], code[j])) tw[i] = tw[j];
    }
    for (int p = 0; p < np; p++) {
        /* skip orders that put twins out of their original relative order */
        int skip = 0;
        if (nu >= 2) {
            int pos[3];
            for (int i = 0; i < nu; i++) pos[nu == 3 ? perm3[p][i] : perm2[p][i]] = i;
            for (int a = 0; a < nu; a++)
                for (int b = a + 1; b < nu; b++)
                    if (tw[a] == tw[b] && pos[a] > pos[b]) skip = 1;
        }
        if (skip) continue;
        for (int i = 0; i < nu; i++) {
            int j = nu == 3 ? perm3[p][i] : nu == 2 ? perm2[p][i] : 0;
            alab[un[j]] = nxt + i;
            aq[nxt + i] = un[j];
        }
        int r = altbfs(k + 1, nxt + nu);
        for (int i = 0; i < nu; i++) alab[un[i]] = -1;
        if (r < 0) return -1;
    }
    return 0;
}
static int is_canonical_prefix(int v)
{
    curv = v;
    for (int r = 0; r < nv; r++) {
        if (deg[r] < 3) continue;
        for (int i = 0; i < nv; i++) alab[i] = -1;
        alab[r] = 0; aq[0] = r;
        if (altbfs(0, 1) < 0) return 0;
    }
    return 1;
}

/* ---------- final full check of all power-of-2 cycles ---------- */
static int has_cycle_len(int L)
{
    /* a cycle of length L through edge (a,b) exists iff path of L-1 edges a..b avoiding edge ab.
       pathlen on full graph: remove edge temporarily */
    for (int a = 0; a < N; a++) {
        int nb[3] = {adj[a][0], adj[a][1], adj[a][2]};
        for (int i = 0; i < 3; i++) {
            int b = nb[i];
            if (b < a) continue;
            /* temporarily remove edge a-b by moving it to slot 2 and setting degree 2 */
            for (int j = 0; j < 3; j++) if (adj[a][j] == b) { adj[a][j] = adj[a][2]; adj[a][2] = b; break; }
            for (int j = 0; j < 3; j++) if (adj[b][j] == a) { adj[b][j] = adj[b][2]; adj[b][2] = a; break; }
            deg[a] = 2; deg[b] = 2;
            int found = pathlen(a, b, L - 1);
            deg[a] = 3; deg[b] = 3;
            if (found) return 1;
        }
    }
    return 0;
}

static void write_g6(FILE *f)
{
    char buf[MAXN * MAXN / 6 + 10];
    int p = 0;
    buf[p++] = (char)(63 + N);
    int bits = 0, cur = 0;
    for (int j = 1; j < N; j++)
        for (int i = 0; i < j; i++) {
            int e = 0;
            for (int t = 0; t < 3; t++) if (adj[i][t] == j) e = 1;
            cur = (cur << 1) | e; bits++;
            if (bits == 6) { buf[p++] = (char)(63 + cur); bits = 0; cur = 0; }
        }
    if (bits) { cur <<= (6 - bits); buf[p++] = (char)(63 + cur); }
    buf[p] = 0;
    fprintf(f, "%s\n", buf);
}

/* graph6 of the best near-miss partial graph, padded with isolated vertices to N */
static void write_near(FILE *f)
{
    char buf[MAXN * MAXN / 6 + 10];
    int p = 0, bits = 0, cur = 0;
    buf[p++] = (char)(63 + N);
    for (int j = 1; j < N; j++)
        for (int i = 0; i < j; i++) {
            int e = 0;
            if (i < bestNv && j < bestNv)
                for (int t = 0; t < bestDeg[i]; t++) if (bestAdj[i][t] == j) e = 1;
            cur = (cur << 1) | e; bits++;
            if (bits == 6) { buf[p++] = (char)(63 + cur); bits = 0; cur = 0; }
        }
    if (bits) { cur <<= (6 - bits); buf[p++] = (char)(63 + cur); }
    buf[p] = 0;
    fprintf(f, "%s\n", buf);
}

static void found_graph(void)
{
    accepted++;
    if (outg) write_g6(stdout);
    /* has_cycle_len reorders adjacency lists; the search backtracks by
       popping the last entry, so work on a saved copy and restore it */
    int save[MAXN][3];
    memcpy(save, adj, sizeof save);
    int found = 0;
    for (int L = 4; L <= N && !found; L *= 2)
        if (has_cycle_len(L)) found = 1;
    memcpy(adj, save, sizeof save);
    if (found) return;
    hits++;
    fprintf(stderr, "HIT ");
    write_g6(stderr);
    fflush(stderr);
}

static void addedge(int a, int b) { adj[a][deg[a]++] = b; adj[b][deg[b]++] = a; ecount++; }
static void deledge(int a, int b) { deg[a]--; deg[b]--; ecount--; }

static void process(int v);

/* choose the remaining neighbours of v: existing candidates from cand[ci..] */
static void choose(int v, int ci, int ncand, int *cand, int need)
{
    if (need == 0 || ci == ncand) {
        /* remaining 'need' slots become new vertices */
        if (nv + need > N) return;
        int old = nv;
        for (int i = 0; i < need; i++) { addedge(v, nv); nv++; }
        /* our row v */
        int r[3] = {adj[v][0], adj[v][1], adj[v][2]};
        if (r[0] > r[1]) { int t = r[0]; r[0] = r[1]; r[1] = t; }
        if (r[1] > r[2]) { int t = r[1]; r[1] = r[2]; r[2] = t; }
        if (r[0] > r[1]) { int t = r[0]; r[0] = r[1]; r[1] = t; }
        rows[v][0] = r[0]; rows[v][1] = r[1]; rows[v][2] = r[2];
        if (is_canonical_prefix(v)) process(v + 1);
        for (int i = 0; i < need; i++) { nv--; deledge(v, nv); }
        (void)old;
        return;
    }
    /* option: do not use cand[ci] */
    choose(v, ci + 1, ncand, cand, need);
    /* option: use cand[ci] */
    int w = cand[ci];
    if (deg[w] < 3 && !closes_forbidden(v, w)) {
        addedge(v, w);
        choose(v, ci + 1, ncand, cand, need - 1);
        deledge(v, w);
    }
}

static void process(int v)
{
    nodes++;
    if (v == splitlevel) {
        long long c = splitcount++;
        if (c % mod != resid) return;
    }
    for (int i = 0; i < nsub; i++)
        if (v == sublevel[i]) {
            long long c = subcount[i]++;
            if (c % submod[i] != subres[i]) return;
        }
    if (nearmiss) {
        if (ecount > bestE) {
            bestE = ecount; bestNv = nv; bestDepth = v; bestCount = 0;
            memcpy(bestAdj, adj, sizeof bestAdj); memcpy(bestDeg, deg, sizeof bestDeg);
        }
        if (ecount == bestE) bestCount++;
    }
    if (v == N) { found_graph(); return; }
    if (v >= nv) return;               /* closed component smaller than N */
    /* parity / capacity prune: free valences among labelled vertices must be fillable */
    int need = 3 - deg[v];
    if (need == 0) {
        int r[3] = {adj[v][0], adj[v][1], adj[v][2]};
        if (r[0] > r[1]) { int t = r[0]; r[0] = r[1]; r[1] = t; }
        if (r[1] > r[2]) { int t = r[1]; r[1] = r[2]; r[2] = t; }
        if (r[0] > r[1]) { int t = r[0]; r[0] = r[1]; r[1] = t; }
        rows[v][0] = r[0]; rows[v][1] = r[1]; rows[v][2] = r[2];
        if (is_canonical_prefix(v)) process(v + 1);
        return;
    }
    int cand[MAXN], nc = 0;
    for (int w = v + 1; w < nv; w++) {
        if (deg[w] >= 3) continue;
        int dup = 0;
        for (int i = 0; i < deg[v]; i++) if (adj[v][i] == w) dup = 1;
        if (!dup) cand[nc++] = w;
    }
    choose(v, 0, nc, cand, need);
}

int main(int argc, char **argv)
{
    if (argc < 2) { fprintf(stderr, "usage: cubgen n [-f LIST] [-s L] [-m MOD] [-r RES[:RES2]] [-S L:MOD:RES] [-o] [-q] [-n]\n"); return 1; }
    N = atoi(argv[1]);
    if (N < 4 || N > MAXN || N % 2) { fprintf(stderr, "n must be even, 4..%d\n", MAXN); return 1; }
    for (int L = 4; L <= N; L *= 2) forb[L] = 1;
    long long r0 = 0, r1 = 1;
    for (int i = 2; i < argc; i++) {
        if (!strcmp(argv[i], "-f") && i + 1 < argc) {
            memset(forb, 0, sizeof forb);
            char *s = argv[++i];
            if (strcmp(s, "none")) {
                char *tok = strtok(s, ",");
                while (tok) { int L = atoi(tok); if (L >= 3 && L <= MAXN) forb[L] = 1; tok = strtok(NULL, ","); }
            }
        } else if (!strcmp(argv[i], "-s") && i + 1 < argc) splitlevel = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-m") && i + 1 < argc) mod = atoll(argv[++i]);
        else if (!strcmp(argv[i], "-r") && i + 1 < argc) {
            char *s = argv[++i], *c = strchr(s, ':');
            r0 = atoll(s); r1 = c ? atoll(c + 1) : r0 + 1;
        } else if (!strcmp(argv[i], "-S") && i + 1 < argc && nsub < MAXSUB) {
            if (sscanf(argv[++i], "%d:%lld:%lld", &sublevel[nsub], &submod[nsub], &subres[nsub]) != 3) {
                fprintf(stderr, "bad -S\n"); return 1;
            }
            nsub++;
        } else if (!strcmp(argv[i], "-o")) outg = 1;
        else if (!strcmp(argv[i], "-q")) quiet = 1;
        else if (!strcmp(argv[i], "-n")) nearmiss = 1;
        else { fprintf(stderr, "bad arg %s\n", argv[i]); return 1; }
    }
    forbmax = 0;
    for (int L = 3; L <= MAXN; L++) if (forb[L]) forbmax = L;
    long long tacc = 0, tnodes = 0;
    for (resid = r0; resid < r1; resid++) {
        clock_t t0 = clock();
        memset(deg, 0, sizeof deg);
        nv = 1; splitcount = 0; nodes = 0; accepted = 0;
        ecount = 0; bestE = -1; bestCount = 0;
        for (int i = 0; i < nsub; i++) subcount[i] = 0;
        process(0);
        tacc += accepted; tnodes += nodes;
        if (nearmiss && bestE >= 0) {
            fprintf(stderr, "NEAR n=%d res=%lld edges=%d missing_edge_ends=%d labelled=%d processed=%d count=%lld g6=",
                    N, resid, bestE, 3 * N - 2 * bestE, bestNv, bestDepth, bestCount);
            write_near(stderr);
        }
        if (mod > 1)
            fprintf(stderr, "DONE n=%d mod=%lld res=%lld accepted=%lld hits=%lld nodes=%lld secs=%.1f\n",
                    N, mod, resid, accepted, hits, nodes, (double)(clock() - t0) / CLOCKS_PER_SEC);
        fflush(stderr);
        fflush(stdout);
    }
    fprintf(stderr, "TOTAL n=%d accepted=%lld hits=%lld nodes=%lld split_nodes=%lld\n", N, tacc, hits, tnodes, splitcount);
    return 0;
}
