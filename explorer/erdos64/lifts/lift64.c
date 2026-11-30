/* lift64.c: random search over cyclic voltage lifts (Z_m-covers) of small cubic base multigraphs, looking for
 * cubic graphs with no cycle of length 4, 8, 16, 32, ... (Erdos #64).
 * Base: k vertices, random pairing of 3k half-edges (loops and parallel edges allowed); each edge gets a voltage
 * in Z_m. Lift: vertices (i,x), edge (i,x)-(j,x+a) for base edge i->j with voltage a. Z_m acts on the lift, so every
 * cycle passes through some vertex (i,0); we search cycles through those k vertices only.
 * Usage: lift64 k mmin mmax trials seed [budget]
 * Output: one line per lift that has no 4-, 8- or 16-cycle: "SURV n=.. k=.. m=.. g=.. 32:? 64:? ... base=.. volt=.."
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MAXN 40000
static int n, adj[MAXN][3], dist0[MAXN], onpath[MAXN];
static long long nodes, budget = 50000000LL;
static int L, found, aborted, root;
static unsigned long long rs;
static inline unsigned long long rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static void dfs(int v, int len) {
  if (++nodes > budget) { aborted = 1; return; }
  for (int i = 0; i < 3; i++) {
    int w = adj[v][i];
    if (w == root) { if (len + 1 == L && len >= 2) { found = 1; return; } continue; }
    if (onpath[w]) continue;
    int rem = L - (len + 1);
    if (rem == 0 || dist0[w] > rem) continue;
    onpath[w] = 1; dfs(w, len + 1); onpath[w] = 0;
    if (found || aborted) return;
  }
}
static int q[MAXN];
static int bfs(int r) { for (int v = 0; v < n; v++) dist0[v] = -1; int h = 0, t = 0; q[t++] = r; dist0[r] = 0;
  while (h < t) { int v = q[h++]; for (int j = 0; j < 3; j++) { int w = adj[v][j]; if (dist0[w] < 0) { dist0[w] = dist0[v] + 1; q[t++] = w; } } } return t; }
/* result for length L over reps: 'Y' found, 'N' none, '?' budget */
static char test(int k, int m, int len) {
  char res = 'N'; L = len;
  for (int i = 0; i < k; i++) {
    root = i * m; bfs(root);
    memset(onpath, 0, sizeof(int) * n); onpath[root] = 1; found = aborted = 0; nodes = 0;
    dfs(root, 0);
    if (found) return 'Y';
    if (aborted) res = '?';
  }
  return res;
}
int main(int argc, char **argv) {
  if (argc < 6) { fprintf(stderr, "usage: lift64 k mmin mmax trials seed [budget]\n"); return 1; }
  int k = atoi(argv[1]), mmin = atoi(argv[2]), mmax = atoi(argv[3]); long long trials = atoll(argv[4]);
  rs = 0x2545F4914F6CDD1DULL ^ ((unsigned long long)atoll(argv[5]) * 0x9E3779B97F4A7C15ULL); if (!rs) rs = 1;
  if (argc > 6) budget = atoll(argv[6]);
  for (int i = 0; i < 20; i++) rnd();
  int hs[64], ea[32], eb[32], vol[32], ne = 3 * k / 2;
  long long surv = 0, simple = 0;
  for (long long t = 0; t < trials; t++) {
    int m = mmin + rnd() % (mmax - mmin + 1); n = k * m; if (n > MAXN) continue;
    for (int i = 0; i < 3 * k; i++) hs[i] = i / 3;
    for (int i = 3 * k - 1; i > 0; i--) { int j = rnd() % (i + 1); int x = hs[i]; hs[i] = hs[j]; hs[j] = x; }
    for (int e = 0; e < ne; e++) { ea[e] = hs[2 * e]; eb[e] = hs[2 * e + 1]; vol[e] = rnd() % m; }
    /* build lift; a loop i->i with voltage a gives (i,x)-(i,x+a) and needs a != 0, 2a != 0 */
    int deg[MAXN]; memset(deg, 0, sizeof(int) * n); int ok = 1;
    for (int e = 0; e < ne && ok; e++) for (int x = 0; x < m && ok; x++) {
      int u = ea[e] * m + x, w = eb[e] * m + (x + vol[e]) % m;
      if (u == w) { ok = 0; break; }
      for (int j = 0; j < deg[u]; j++) if (adj[u][j] == w) ok = 0;
      if (!ok || deg[u] >= 3 || deg[w] >= 3) { ok = 0; break; }
      adj[u][deg[u]++] = w; adj[w][deg[w]++] = u;
    }
    if (!ok) continue;
    for (int v = 0; v < n; v++) if (deg[v] != 3) { ok = 0; break; }
    if (!ok) continue;
    if (bfs(0) != n) continue;
    simple++;
    char r4 = test(k, m, 4); if (r4 == 'Y') continue;
    char r8 = test(k, m, 8); if (r8 == 'Y') continue;
    char r16 = test(k, m, 16); if (r16 == 'Y') continue;
    surv++;
    /* girth */
    printf("SURV n=%d k=%d m=%d 4:%c 8:%c 16:%c", n, k, m, r4, r8, r16);
    for (int len = 32; len <= n; len *= 2) { char r = test(k, m, len); printf(" %d:%c", len, r); if (r == 'Y') break; }
    printf(" base=");
    for (int e = 0; e < ne; e++) printf("%d-%d:%d%s", ea[e], eb[e], vol[e], e + 1 < ne ? "," : "");
    printf("\n"); fflush(stdout);
  }
  fprintf(stderr, "trials=%lld simple=%lld surv=%lld\n", trials, simple, surv);
  return 0;
}
