/*
 * mixgen.c -- orderly generator for connected graphs with minimum degree 3
 * and maximum degree D >= 4 (so: NOT cubic), avoiding a set of cycle
 * lengths, optionally restricted to graphs with the proven structure of a
 * minimal counterexample to Erdos problem #64 (Erdos-Gyarfas).
 *
 * It is the mixed-degree sibling of ../cubgen.c and uses the same method:
 *   - Graphs are built in BFS order from vertex 0.  Every vertex gets its
 *     target degree tdeg[] when it is created.  When vertex v is processed,
 *     its missing neighbours are already-labelled vertices w > v with free
 *     slots, or brand-new vertices that get the next labels.
 *   - The code of a numbering is the list of rows of vertices 0,1,2,...;
 *     a row is the sorted list of neighbour labels followed by END (a value
 *     larger than every label).  A graph is output only for the BFS numbering
 *     with the lexicographically smallest code.  Because END is larger than
 *     every label, a longer row beats a shorter row with the same prefix, so
 *     in the canonical numbering vertex 0 has the maximum degree D.  The
 *     search therefore starts from a vertex of degree D and never creates a
 *     vertex of degree > D; cubic graphs (D = 3) are left to cubgen.
 *   - After vertex v is processed, rows 0..v are final.  Every other BFS
 *     numbering is followed as far as it only touches vertices whose
 *     neighbourhoods are complete (deg == tdeg); if one gives a strictly
 *     smaller prefix, the branch is cut.  Isomorphic pendant trees hanging
 *     off the same vertex are interchangeable (as in cubgen; the tree code
 *     here includes target degrees).
 *   - Forbidden cycle lengths are tested whenever an edge closes a cycle.
 *
 * Structure mode (-x, default ON; -X turns it off).  For a minimal
 * counterexample G (minimum order, then minimum size) with H = vertices of
 * degree >= 4 and L = vertices of degree 3 (see STRUCTURE.md for proofs):
 *   (S1) no edge joins two vertices of H;
 *   (S2) every vertex of L has a neighbour in L;
 *   (S3) |E| <= 2|V| - 2;
 *   (S4) 3|H| <= |V| - 3   (i.e. |L| >= 2|V|/3 + 1).
 * These are applied as pruning rules on partial graphs; each is monotone
 * along the search (S1: per edge; S2: once a vertex is complete; S3, S4:
 * target degrees are fixed at creation, and every vertex not yet created
 * will have degree >= 3).
 *
 * Usage:
 *   mixgen n [-f LIST] [-D d1[:d2]] [-X] [-s LEVEL] [-m MOD] [-r RES[:RES2]]
 *            [-S LEVEL:MOD:RES] [-o] [-q]
 *     -f LIST  forbidden cycle lengths (default 4,8,16,32,... <= n); "none".
 *     -D       range of maximum degree D to run (default 4..n-1).
 *     -X       structure mode off (plain generator; used for validation).
 *   Splitting options as in cubgen.  Each accepted graph is checked for every
 *   power of 2 up to n; graphs passing are reported as HIT lines on stderr.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define MAXN 64
#define END 1000
static int N, D;
static int adj[MAXN][MAXN], deg[MAXN], tdeg[MAXN];
static int nv;
static int forb[MAXN + 1], forbmax;
static int structure = 1;
static int hmax = 1000;
static int splitlevel = 8;
static long long mod = 1, resid = 0, splitcount = 0;
static long long nodes = 0, accepted = 0, hits = 0;
#define MAXSUB 4
static int nsub = 0, sublevel[MAXSUB];
static long long submod[MAXSUB], subres[MAXSUB], subcount[MAXSUB];
static int outg = 0, quiet = 0;
static int rows[MAXN][MAXN + 1];
static int nH = 0, sumt = 0;   /* number of created vertices with tdeg >= 4; sum of tdeg */

/* ---------- forbidden-cycle test ---------- */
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
static int closes_forbidden(int a, int b)
{
    for (int L = 3; L <= forbmax; L++)
        if (forb[L] && pathlen(a, b, L - 1)) return 1;
    return 0;
}

static void sortrow(int *r, int n)
{
    for (int i = 1; i < n; i++) {
        int x = r[i], j = i - 1;
        while (j >= 0 && r[j] > x) { r[j + 1] = r[j]; j--; }
        r[j + 1] = x;
    }
}

/* ---------- canonicity test ---------- */
static int alab[MAXN], aq[MAXN];
static int curv;
static int tmark[MAXN], tstamp = 0;
#define TBUF (4 * MAXN + 8)
/* canonical string of the pendant tree hanging from u (parent par), avoiding x
 * and every numbered vertex; -1 if not a pendant tree.  Includes tdeg. */
static int tcode(int u, int par, int x, char *out)
{
    if (tmark[u] == tstamp || alab[u] >= 0) return -1;
    tmark[u] = tstamp;
    int nc = 0;
    static char cbuf[MAXN][MAXN][TBUF];   /* depth-indexed scratch */
    static int depth = 0;
    if (depth >= MAXN) return -1;
    char (*c)[TBUF] = cbuf[depth];
    int lc[MAXN];
    depth++;
    for (int i = 0; i < deg[u]; i++) {
        int w = adj[u][i];
        if (w == par) continue;
        if (w == x) { depth--; return -1; }
        lc[nc] = tcode(w, u, x, c[nc]);
        if (lc[nc] < 0) { depth--; return -1; }
        nc++;
    }
    /* sort child codes */
    int ord[MAXN];
    for (int i = 0; i < nc; i++) ord[i] = i;
    for (int i = 1; i < nc; i++) {
        int t = ord[i], j = i - 1;
        while (j >= 0 && strcmp(c[ord[j]], c[t]) > 0) { ord[j + 1] = ord[j]; j--; }
        ord[j + 1] = t;
    }
    int len = 0;
    out[len++] = '(';
    out[len++] = (char)('A' + tdeg[u]);
    for (int i = 0; i < nc; i++) {
        if (len + lc[ord[i]] + 2 >= TBUF) { depth--; return -1; }
        memcpy(out + len, c[ord[i]], lc[ord[i]]); len += lc[ord[i]];
    }
    out[len++] = ')';
    out[len] = 0;
    depth--;
    return len;
}

static int altbfs(int k, int nxt);

/* try all orders of the unnumbered children un[0..nu-1] (respecting twin
 * classes), labelling them nxt, nxt+1, ... then continue the BFS */
static int used_[MAXN][MAXN];
static int perm_children(int k, int nxt, int *un, int *tw, int nu, int pos, int lvl)
{
    if (pos == nu) return altbfs(k + 1, nxt + nu);
    int *used = used_[lvl];
    for (int i = 0; i < nu; i++) {
        if (used[i]) continue;
        /* twins must appear in their original relative order */
        int bad = 0;
        for (int j = 0; j < i; j++) if (tw[j] == tw[i] && !used[j]) { bad = 1; break; }
        if (bad) continue;
        used[i] = 1;
        alab[un[i]] = nxt + pos;
        aq[nxt + pos] = un[i];
        int r = perm_children(k, nxt, un, tw, nu, pos + 1, lvl);
        alab[un[i]] = -1;
        used[i] = 0;
        if (r < 0) return -1;
    }
    return 0;
}

static int altbfs(int k, int nxt)
{
    if (k > curv) return 0;
    int x = aq[k];
    if (deg[x] < tdeg[x]) return 0;          /* undecided */
    int row[MAXN + 1], nl = 0, nu = 0, un[MAXN];
    for (int i = 0; i < deg[x]; i++) {
        int y = adj[x][i];
        if (alab[y] >= 0) row[nl++] = alab[y]; else un[nu++] = y;
    }
    for (int i = 0; i < nu; i++) row[nl + i] = nxt + i;
    int d = deg[x];
    sortrow(row, d);
    row[d] = END;
    for (int i = 0; i <= d; i++) {
        if (row[i] < rows[k][i]) return -1;
        if (row[i] > rows[k][i]) return 0;
        if (row[i] == END) break;
    }
    if (nu == 0) return altbfs(k + 1, nxt);
    int tw[MAXN];
    for (int i = 0; i < nu; i++) tw[i] = i;
    if (nu >= 2) {
        static char code[MAXN][MAXN][TBUF];
        char (*cd)[TBUF] = code[k];
        int ok[MAXN];
        for (int i = 0; i < nu; i++) { tstamp++; ok[i] = tcode(un[i], x, x, cd[i]) >= 0; }
        for (int i = 1; i < nu; i++)
            for (int j = 0; j < i; j++)
                if (tw[i] == i && ok[i] && ok[j] && !strcmp(cd[i], cd[j])) tw[i] = tw[j];
    }
    memset(used_[k], 0, sizeof used_[k]);
    return perm_children(k, nxt, un, tw, nu, 0, k);
}

static int is_canonical_prefix(int v)
{
    curv = v;
    for (int r = 0; r < nv; r++) {
        if (deg[r] < tdeg[r] || tdeg[r] != D) continue;   /* a root must have max degree */
        for (int i = 0; i < nv; i++) alab[i] = -1;
        alab[r] = 0; aq[0] = r;
        if (altbfs(0, 1) < 0) return 0;
    }
    return 1;
}

/* ---------- final full check of all power-of-2 cycles ---------- */
static int has_cycle_len(int L)
{
    for (int a = 0; a < N; a++)
        for (int i = 0; i < deg[a]; i++) {
            int b = adj[a][i];
            if (b < a) continue;
            /* remove edge a-b temporarily: swap to the end and shrink degrees */
            int ia = i, ib = -1;
            for (int j = 0; j < deg[b]; j++) if (adj[b][j] == a) ib = j;
            int la = deg[a] - 1, lb = deg[b] - 1;
            int t;
            t = adj[a][ia]; adj[a][ia] = adj[a][la]; adj[a][la] = t;
            t = adj[b][ib]; adj[b][ib] = adj[b][lb]; adj[b][lb] = t;
            deg[a]--; deg[b]--;
            int found = pathlen(a, b, L - 1);
            deg[a]++; deg[b]++;
            t = adj[a][ia]; adj[a][ia] = adj[a][la]; adj[a][la] = t;
            t = adj[b][ib]; adj[b][ib] = adj[b][lb]; adj[b][lb] = t;
            if (found) return 1;
        }
    return 0;
}

static int has_edge(int i, int j)
{
    for (int t = 0; t < deg[i]; t++) if (adj[i][t] == j) return 1;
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
            cur = (cur << 1) | has_edge(i, j); bits++;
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
    int found = 0;
    for (int L = 4; L <= N && !found; L *= 2)
        if (has_cycle_len(L)) found = 1;
    if (found) return;
    hits++;
    fprintf(stderr, "HIT ");
    write_g6(stderr);
    fflush(stderr);
}

static void addedge(int a, int b) { adj[a][deg[a]++] = b; adj[b][deg[b]++] = a; }
static void deledge(int a, int b) { deg[a]--; deg[b]--; }

static void process(int v);

/* S2 for a complete vertex x of degree 3: some neighbour has tdeg 3 */
static int s2_ok(int x)
{
    if (!structure || tdeg[x] != 3 || deg[x] < 3) return 1;
    for (int i = 0; i < 3; i++) if (tdeg[adj[x][i]] == 3) return 1;
    return 0;
}
/* (S5) no proper subgraph of minimum degree >= 3.  For each complete vertex
 * x, delete it and peel: any vertex whose (final) degree drops below 3 must be
 * deleted too.  If the cascade only ever has to delete complete vertices (all
 * of whose edges are known), the deleted set S is fixed for good and G - S
 * keeps minimum degree >= 3 in every completion, so G is not minimal unless
 * S is everything.  Returns 0 (prune) if such an S != V is found. */
static int usecore = 1;
static int core_ok(void)
{
    if (!structure || !usecore) return 1;
    static int eff[MAXN], gone[MAXN], st[MAXN];
    for (int x = 0; x < nv; x++) {
        if (deg[x] < tdeg[x]) continue;
        for (int i = 0; i < nv; i++) { eff[i] = tdeg[i]; gone[i] = 0; }
        int sp = 0, ndel = 0, abort_ = 0;
        gone[x] = 1; st[sp++] = x; ndel++;
        while (sp && !abort_) {
            int u = st[--sp];
            for (int i = 0; i < deg[u]; i++) {
                int w = adj[u][i];
                if (gone[w]) continue;
                if (--eff[w] < 3) {
                    if (deg[w] < tdeg[w]) { abort_ = 1; break; }
                    gone[w] = 1; st[sp++] = w; ndel++;
                }
            }
        }
        if (!abort_ && ndel < N) return 0;
    }
    return 1;
}

/* S3/S4 capacity check with nv vertices created */
static int cap_ok(void)
{
    if (!structure) return 1;
    if (3 * nH > N - 3) return 0;
    if (nH > hmax) return 0;
    if (sumt + 3 * (N - nv) > 4 * N - 4) return 0;
    return 1;
}

static void finish_row(int v)
{
    int d = deg[v];
    for (int i = 0; i < d; i++) rows[v][i] = adj[v][i];
    sortrow(rows[v], d);
    rows[v][d] = END;
}

/* assign target degrees to the new children nv0..nv0+cnt-1, then test & recurse */
static void newkids(int v, int nv0, int cnt, int i)
{
    if (i == cnt) {
        if (!cap_ok()) return;
        if (!s2_ok(v)) return;
        if (!core_ok()) return;
        finish_row(v);
        if (is_canonical_prefix(v)) process(v + 1);
        return;
    }
    int c = nv0 + i;
    int hi = (structure && tdeg[v] >= 4) ? 3 : D;
    for (int t = 3; t <= hi; t++) {
        tdeg[c] = t; sumt += t; if (t >= 4) nH++;
        newkids(v, nv0, cnt, i + 1);
        sumt -= t; if (t >= 4) nH--;
    }
    tdeg[c] = 0;
}

static void choose(int v, int ci, int ncand, int *cand, int need)
{
    if (need == 0 || ci == ncand) {
        if (nv + need > N) return;
        int nv0 = nv;
        for (int i = 0; i < need; i++) { addedge(v, nv); nv++; }
        newkids(v, nv0, need, 0);
        for (int i = 0; i < need; i++) { nv--; deledge(v, nv); }
        return;
    }
    choose(v, ci + 1, ncand, cand, need);
    int w = cand[ci];
    if (deg[w] < tdeg[w] && !closes_forbidden(v, w)) {
        addedge(v, w);
        if (s2_ok(w)) choose(v, ci + 1, ncand, cand, need - 1);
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
    if (v == N) { found_graph(); return; }
    if (v >= nv) return;
    int need = tdeg[v] - deg[v];
    if (need == 0) {
        if (!s2_ok(v)) return;
        if (!core_ok()) return;
        finish_row(v);
        if (is_canonical_prefix(v)) process(v + 1);
        return;
    }
    int cand[MAXN], nc = 0;
    for (int w = v + 1; w < nv; w++) {
        if (deg[w] >= tdeg[w]) continue;
        if (structure && tdeg[v] >= 4 && tdeg[w] >= 4) continue;   /* S1 */
        if (has_edge(v, w)) continue;
        cand[nc++] = w;
    }
    choose(v, 0, nc, cand, need);
}

int main(int argc, char **argv)
{
    if (argc < 2) { fprintf(stderr, "usage: mixgen n [-f LIST] [-D d1[:d2]] [-X] [-s L] [-m MOD] [-r RES[:RES2]] [-S L:MOD:RES] [-o] [-q]\n"); return 1; }
    N = atoi(argv[1]);
    if (N < 5 || N > MAXN) { fprintf(stderr, "n must be 5..%d\n", MAXN); return 1; }
    for (int L = 4; L <= N; L *= 2) forb[L] = 1;
    long long r0 = 0, r1 = 1;
    int d1 = 4, d2 = N - 1;
    for (int i = 2; i < argc; i++) {
        if (!strcmp(argv[i], "-f") && i + 1 < argc) {
            memset(forb, 0, sizeof forb);
            char *s = argv[++i];
            if (strcmp(s, "none")) {
                char *tok = strtok(s, ",");
                while (tok) { int L = atoi(tok); if (L >= 3 && L <= MAXN) forb[L] = 1; tok = strtok(NULL, ","); }
            }
        } else if (!strcmp(argv[i], "-D") && i + 1 < argc) {
            char *s = argv[++i], *c = strchr(s, ':');
            d1 = atoi(s); d2 = c ? atoi(c + 1) : d1;
        } else if (!strcmp(argv[i], "-X")) structure = 0;
        else if (!strcmp(argv[i], "-P")) usecore = 0;
        else if (!strcmp(argv[i], "-H") && i + 1 < argc) hmax = atoi(argv[++i]);
        else if (!strcmp(argv[i], "-s") && i + 1 < argc) splitlevel = atoi(argv[++i]);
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
        else { fprintf(stderr, "bad arg %s\n", argv[i]); return 1; }
    }
    if (d1 < 4) d1 = 4;
    if (d2 > N - 1) d2 = N - 1;
    forbmax = 0;
    for (int L = 3; L <= MAXN; L++) if (forb[L]) forbmax = L;
    long long tacc = 0, tnodes = 0;
    for (resid = r0; resid < r1; resid++) {
        clock_t t0 = clock();
        long long racc = 0, rnodes = 0;
        splitcount = 0;
        for (int i = 0; i < nsub; i++) subcount[i] = 0;
        for (D = d1; D <= d2; D++) {
            memset(deg, 0, sizeof deg);
            memset(tdeg, 0, sizeof tdeg);
            nv = 1; tdeg[0] = D; sumt = D; nH = 1;
            nodes = 0; accepted = 0;
            if (cap_ok()) process(0);
            racc += accepted; rnodes += nodes;
            if (!quiet) fprintf(stderr, "D=%d accepted=%lld nodes=%lld\n", D, accepted, nodes);
        }
        tacc += racc; tnodes += rnodes;
        if (mod > 1)
            fprintf(stderr, "DONE n=%d mod=%lld res=%lld accepted=%lld hits=%lld nodes=%lld secs=%.1f\n",
                    N, mod, resid, racc, hits, rnodes, (double)(clock() - t0) / CLOCKS_PER_SEC);
        fflush(stderr); fflush(stdout);
    }
    fprintf(stderr, "TOTAL n=%d accepted=%lld hits=%lld nodes=%lld split_nodes=%lld\n", N, tacc, hits, tnodes, splitcount);
    return 0;
}
