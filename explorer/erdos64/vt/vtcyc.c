/* vtcyc.c: power-of-2 cycle test for VERTEX-TRANSITIVE cubic graphs.
 * In a vertex-transitive graph every vertex lies on a cycle of length L iff vertex 0 does,
 * so it suffices to look for L-cycles through vertex 0.
 * Input (stdin): with -s6, sparse6 lines (cubic); otherwise one graph per line: "name n v0a v0b v0c v1a ..." (0-based neighbours, degree 3).
 * Output: "name n girth L1:r L2:r ..." for L = 4,8,16,... <= n, r in {Y (cycle found), N (exhaustive, none), ? (budget hit)}.
 * Search stops at the first Y (graph is not a counterexample). Budget per length via -b (DFS nodes).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 20000
static int n, adj[MAXN][3], dist0[MAXN], onpath[MAXN];
static long long nodes, budget = 2000000000LL;
static int L, found, aborted;
static void dfs(int v, int len) { /* path 0 -> ... -> v of length len (edges) */
  if (found || aborted) return;
  if (++nodes > budget) { aborted = 1; return; }
  for (int i = 0; i < 3; i++) {
    int w = adj[v][i];
    if (w == 0) { if (len + 1 == L && len >= 2) { found = 1; return; } continue; }
    if (onpath[w]) continue;
    int rem = L - (len + 1);            /* edges still needed from w back to 0 */
    if (dist0[w] > rem) continue;
    if (rem == 0) continue;
    onpath[w] = 1; dfs(w, len + 1); onpath[w] = 0;
    if (found || aborted) return;
  }
}

/* sparse6 decoder (format: https://users.cecs.anu.edu.au/~bdm/data/formats.txt) */
static int s6deg[MAXN];
static int read_s6(const char *s) {
  if (*s != ':') return -1; s++;
  long N; if ((unsigned char)s[0] - 63 < 63) { N = s[0] - 63; s++; }
  else if (s[1] - 63 < 63) { N = ((long)(s[1]-63) << 12) | ((long)(s[2]-63) << 6) | (s[3]-63); s += 4; }
  else { N = 0; for (int i = 2; i < 8; i++) N = (N << 6) | (s[i]-63); s += 8; }
  n = (int)N; if (n > MAXN) return -2;
  int k = 0; while ((1L << k) < N) k++; if (N == 1) k = 0; /* bits per vertex number; spec: k = ceil(log2 n), with n=1 -> 0 */
  for (int v = 0; v < n; v++) s6deg[v] = 0;
  long v = 0; int bitsleft = 0; long cur = 0;
  #define NEXTBIT() ( bitsleft == 0 ? ((*s && *s != '\n' && *s != '\r') ? (cur = *s++ - 63, bitsleft = 6, (int)((cur >> --bitsleft) & 1)) : -1) : (int)((cur >> --bitsleft) & 1) )
  for (;;) {
    int b = NEXTBIT(); if (b < 0) break;
    long x = 0; int okb = 1;
    for (int i = 0; i < k; i++) { int bb = NEXTBIT(); if (bb < 0) { okb = 0; break; } x = (x << 1) | bb; }
    if (!okb) break;
    if (b) v++;
    if (v >= N) break;
    if (x > v) v = x;
    else { /* edge x-v */
      if (s6deg[x] >= 3 || s6deg[v] >= 3) return -3;
      adj[x][s6deg[x]++] = (int)v; if (x != v) adj[v][s6deg[v]++] = (int)x; else return -4;
    }
  }
  for (int i = 0; i < n; i++) if (s6deg[i] != 3) return -5;
  return 0;
}
int main(int argc, char **argv) {
  for (int i = 1; i < argc; i++) if (!strcmp(argv[i], "-b") && i + 1 < argc) budget = atoll(argv[++i]);
  static char name[256]; int s6mode = 0; long long lineno = 0;
  for (int i = 1; i < argc; i++) if (!strcmp(argv[i], "-s6")) s6mode = 1;
  static char line[1 << 20];
  for (;;) {
    if (s6mode) {
      if (!fgets(line, sizeof line, stdin)) break;
      lineno++; if (line[0] != ':') continue;
      int rc = read_s6(line); snprintf(name, sizeof name, "s6#%lld", lineno);
      if (rc) { printf("%s BADPARSE %d\n", name, rc); continue; }
    } else {
      if (scanf("%255s %d", name, &n) != 2) break;
      for (int v = 0; v < n; v++) for (int j = 0; j < 3; j++) if (scanf("%d", &adj[v][j]) != 1) return 1;
    }
    /* BFS from 0 */
    static int q[MAXN]; for (int v = 0; v < n; v++) dist0[v] = -1;
    int h = 0, t = 0; q[t++] = 0; dist0[0] = 0; int girth = 1 << 30;
    static int par[MAXN]; par[0] = -1;
    while (h < t) { int v = q[h++]; for (int j = 0; j < 3; j++) { int w = adj[v][j];
        if (dist0[w] < 0) { dist0[w] = dist0[v] + 1; par[w] = v; q[t++] = w; }
        else if (w != par[v]) { int g = dist0[v] + dist0[w] + 1; if (g < girth) girth = g; } } }
    if (t != n) { printf("%s %d DISCONNECTED\n", name, n); continue; }
    printf("%s %d g%d", name, n, girth);
    for (L = 4; L <= n; L *= 2) {
      memset(onpath, 0, sizeof(int) * n); onpath[0] = 1; found = aborted = 0; nodes = 0;
      dfs(0, 0);
      printf(" %d:%c", L, found ? 'Y' : aborted ? '?' : 'N');
      if (found) break;
    }
    printf("\n"); fflush(stdout);
  }
  return 0;
}
