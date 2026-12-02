/* Heuristic lower bounds for Conjecture Gamma (Erdos #64): large 2-degenerate graphs with no cycle of
   length 4, 8, 16, 32 (64 too if h >= 64) and many edges.  EVIDENCE ONLY (a search, not a proof of optimality).

   State: graph G on h vertices, 2-degenerate by construction.  Move: delete a random vertex v, then
   re-insert it as a LAST vertex joined to at most two others (G - v is 2-degenerate, so G stays so).
   A pair (a,b) is allowed iff G - v has no simple a-b path of length 2, 6, 14, 30, 62 (those close to a cycle
   of length 4, 8, 16, 32, 64).  Path search is exact but capped; hitting the cap REJECTS (safe).
   Accept if edge count does not drop.  Output best graph as an edge list; verify with verify_gamma.py.
   Usage: gamma_anneal h seconds seed */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#define MAXH 80
static int h, adj[MAXH][MAXH], deg[MAXH], nb[MAXH][MAXH];
static int removed;           /* vertex currently excluded */
static long budget;
static int target[6] = {2, 6, 14, 30, 62, -1};
static int maxlen;
static char onpath[MAXH];
static int goal, bad;
static void dfs(int u, int len) {
    if (bad || budget <= 0) return;
    for (int i = 0; i < deg[u]; i++) {
        int w = nb[u][i];
        if (w == removed || onpath[w]) continue;
        budget--;
        if (w == goal) {
            int L = len + 1;
            for (int t = 0; target[t] > 0; t++) if (L == target[t]) { bad = 1; return; }
            continue;
        }
        if (len + 1 >= maxlen) continue;
        onpath[w] = 1; dfs(w, len + 1); onpath[w] = 0;
        if (bad || budget <= 0) return;
    }
}
static int pair_ok(int a, int b) {   /* 1 iff safe */
    memset(onpath, 0, sizeof onpath);
    onpath[a] = 1; goal = b; bad = 0; budget = 200000;
    dfs(a, 0);
    return !bad && budget > 0;
}
static void addedge(int a, int b) { adj[a][b] = adj[b][a] = 1; nb[a][deg[a]++] = b; nb[b][deg[b]++] = a; }
static void rebuild(void) {
    for (int i = 0; i < h; i++) { deg[i] = 0; for (int j = 0; j < h; j++) if (adj[i][j]) nb[i][deg[i]++] = j; }
}
static int edges(void) { int s = 0; for (int i = 0; i < h; i++) s += deg[i]; return s / 2; }
static void rm(int v) {
    for (int j = 0; j < h; j++) adj[v][j] = adj[j][v] = 0;
    rebuild();
}
int main(int argc, char **argv) {
    h = atoi(argv[1]); double secs = atof(argv[2]); srand(atoi(argv[3]));
    maxlen = h < 63 ? 31 : 63;
    for (int t = 0; target[t] > 0; t++) if (target[t] + 2 > h) target[t] = -1;
    int best = -1; static int bestadj[MAXH][MAXH];
    time_t t0 = time(0);
    while (difftime(time(0), t0) < secs) {
        /* restart: start empty, insert vertices one by one */
        memset(adj, 0, sizeof adj); rebuild();
        for (long it = 0; it < 200000 && difftime(time(0), t0) < secs; it++) {
            int v = rand() % h;
            int olddeg = deg[v];
            static int save[MAXH]; memcpy(save, adj[v], sizeof save);
            rm(v); removed = v;
            int bestpair_a = -1, bestpair_b = -1, found2 = 0;
            /* try random pairs, prefer degree 2 */
            for (int tries = 0; tries < 40 && !found2; tries++) {
                int a = rand() % h, b = rand() % h;
                if (a == v || b == v || a == b) continue;
                if (pair_ok(a, b)) { bestpair_a = a; bestpair_b = b; found2 = 1; }
            }
            if (found2) { addedge(v, bestpair_a); addedge(v, bestpair_b); }
            else {
                int a; int tries = 0;
                do { a = rand() % h; } while (a == v && ++tries < 10);
                if (a != v) addedge(v, a);
            }
            removed = -1;
            if (deg[v] < (olddeg < 2 ? olddeg : 2) && rand() % 8) { /* worse: revert mostly */
                rm(v); for (int j = 0; j < h; j++) if (save[j]) { adj[v][j] = adj[j][v] = 1; } rebuild();
            }
            int e = edges();
            if (e > best) {
                best = e; memcpy(bestadj, adj, sizeof adj);
                fprintf(stderr, "h=%d e=%d (2h-e=%d) t=%.0fs\n", h, e, 2*h-e, difftime(time(0), t0));
            }
        }
    }
    printf("h=%d e=%d\n", h, best);
    for (int i = 0; i < h; i++) for (int j = i + 1; j < h; j++) if (bestadj[i][j]) printf("%d %d\n", i, j);
    return 0;
}
