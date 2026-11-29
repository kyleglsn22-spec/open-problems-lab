/* anneal64.c: simulated annealing for cubic graphs on n vertices with no cycle of length in a forbidden set
 * (default 4,8,16). Moves are double-edge swaps (degree preserving); the cost is the number of forbidden cycles,
 * updated incrementally by counting cycles through the swapped edges only.
 * Usage: anneal64 n seed [maxsteps] [-f 4,8,16] [-T t0] ; prints "FOUND" + adjacency when cost reaches 0.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#define MAXN 1024
static int n, adj[MAXN][3], onpath[MAXN], distu[MAXN];
static int forb[16], nf = 0, maxL = 0;
static int bu = -1, bv = -1; /* banned edge */
static unsigned long long rs;
static inline unsigned long long rnd(void) { rs ^= rs << 13; rs ^= rs >> 7; rs ^= rs << 17; return rs; }
static inline int has(int a, int b) { return adj[a][0] == b || adj[a][1] == b || adj[a][2] == b; }
static inline void repl(int a, int old, int nw) { for (int i = 0; i < 3; i++) if (adj[a][i] == old) { adj[a][i] = nw; return; } abort(); }
static long long cnt[64];
static int target;
static void dfs(int v, int len) { /* path from start ... v, len edges; looking for target */
  for (int i = 0; i < 3; i++) {
    int w = adj[v][i];
    if ((v == bu && w == bv) || (v == bv && w == bu)) continue;
    if (w == target) { if (len + 1 >= 3) cnt[len + 2]++; continue; } /* cycle length = len+1 path edges + closing edge */
    if (onpath[w]) continue;
    if (len + 1 + distu[w] + 1 > maxL) continue;
    onpath[w] = 1; dfs(w, len + 1); onpath[w] = 0;
  }
}
/* weighted number of forbidden cycles through edge (u,v), ignoring banned edge */
static long long through(int u, int v) {
  /* BFS distances to u avoiding edge (u,v) is not needed for correctness; plain distances are a valid lower bound */
  static int q[MAXN]; for (int i = 0; i < n; i++) distu[i] = 1 << 20;
  int h = 0, t = 0; q[t++] = u; distu[u] = 0;
  while (h < t) { int x = q[h++]; if (distu[x] * 2 > maxL) break; for (int j = 0; j < 3; j++) { int y = adj[x][j]; if (distu[y] > distu[x] + 1) { distu[y] = distu[x] + 1; q[t++] = y; } } }
  memset(cnt, 0, sizeof cnt); memset(onpath, 0, sizeof(int) * n);
  onpath[u] = onpath[v] = 1; target = u;
  int sbu = bu, sbv = bv;
  /* we walk from v, never re-using edge (v,u): skip w==target at len 0 handled by len+1>=3 */
  dfs(v, 0);
  bu = sbu; bv = sbv;
  long long s = 0; for (int k = 0; k < nf; k++) s += cnt[forb[k]];
  return s;
}
static long long total(void) { /* sum over edges / L, weighted by count */
  long long s = 0; long long per[64] = {0};
  for (int u = 0; u < n; u++) for (int j = 0; j < 3; j++) { int v = adj[u][j]; if (u < v) { through(u, v); for (int k = 0; k < nf; k++) per[forb[k]] += cnt[forb[k]]; } }
  for (int k = 0; k < nf; k++) s += per[forb[k]] / forb[k];
  return s;
}
static void randcubic(void) { /* pairing model with retries until simple */
  static int pts[3 * MAXN];
  for (;;) {
    for (int i = 0; i < 3 * n; i++) pts[i] = i / 3;
    for (int i = 3 * n - 1; i > 0; i--) { int j = rnd() % (i + 1); int t = pts[i]; pts[i] = pts[j]; pts[j] = t; }
    int deg[MAXN] = {0}, ok = 1;
    for (int i = 0; i < 3 * n && ok; i += 2) { int a = pts[i], b = pts[i + 1]; if (a == b) ok = 0; else { for (int k = 0; k < deg[a]; k++) if (adj[a][k] == b) ok = 0; if (ok) { adj[a][deg[a]++] = b; adj[b][deg[b]++] = a; } } }
    if (ok) return;
  }
}
static int readg6(const char *fn) {
  FILE *f = fopen(fn, "r"); if (!f) return 0; char line[8192]; if (!fgets(line, sizeof line, f)) return 0; fclose(f);
  const char *p = line + 1; n = line[0] - 63;
  if (line[0] == '~') { n = ((line[1] - 63) << 12) | ((line[2] - 63) << 6) | (line[3] - 63); p = line + 4; }
  int dg[MAXN] = {0}, bit = 5;
  for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) { int b = ((*p - 63) >> bit) & 1; if (--bit < 0) { bit = 5; p++; }
    if (b) { adj[i][dg[i]++] = j; adj[j][dg[j]++] = i; } }
  return 1;
}
/* delete adjacent u,v and join their other neighbours in pairs; relabel last two vertices into the holes */
static int doshrink(int u, int v, int way) {
  int a[2], c[2], k = 0, l = 0;
  for (int j = 0; j < 3; j++) { if (adj[u][j] != v) a[k++] = adj[u][j]; if (adj[v][j] != u) c[l++] = adj[v][j]; }
  if (k != 2 || l != 2) return 0;
  int x1 = a[0], y1 = way ? c[1] : c[0], x2 = a[1], y2 = way ? c[0] : c[1];
  if (x1 == y1 || x2 == y2 || has(x1, y1) || has(x2, y2)) return 0;
  if ((x1 == x2 && y1 == y2)) return 0;
  repl(x1, u, y1); repl(y1, v, x1); repl(x2, u, y2); repl(y2, v, x2);
  /* move vertices n-1, n-2 into u, v slots */
  int hole[2] = {u, v}; if (hole[0] < hole[1]) { int t = hole[0]; hole[0] = hole[1]; hole[1] = t; }
  for (int h = 0; h < 2; h++) { int last = n - 1, H = hole[h]; if (H != last) { for (int j = 0; j < 3; j++) { adj[H][j] = adj[last][j]; repl(adj[H][j], last, H); } } n--; }
  return 1;
}
int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage\n"); return 1; }
  n = atoi(argv[1]); (void)0; rs = 0x9E3779B97F4A7C15ULL ^ (unsigned long long)atoll(argv[2]) * 1000003ULL; if (!rs) rs = 1;
  long long maxsteps = argc > 3 && argv[3][0] != '-' ? atoll(argv[3]) : 100000000LL;
  double T0 = 0.6; const char *fs = "4,8,16";
  for (int i = 3; i < argc; i++) { if (!strcmp(argv[i], "-f")) fs = argv[++i]; else if (!strcmp(argv[i], "-T")) T0 = atof(argv[++i]); }
  for (const char *p = fs; *p;) { forb[nf] = atoi(p); if (forb[nf] > maxL) maxL = forb[nf]; nf++; while (*p && *p != ',') p++; if (*p) p++; }
  for (int i = 0; i < 20; i++) rnd();
  const char *init = 0; int shrinks = 0;
  for (int i = 3; i < argc; i++) { if (!strcmp(argv[i], "-i")) init = argv[++i]; else if (!strcmp(argv[i], "-s")) shrinks = atoi(argv[++i]); }
  if (init) { if (!readg6(init)) { fprintf(stderr, "bad -i\n"); return 1; }
    for (int s = 0; s < shrinks; s++) { /* best shrink among all (edge, way), random tie-break */
      static int sv[MAXN][3]; long long bc = 1LL << 60; int bu_ = -1, bv_ = -1, bw = 0; int n0 = n;
      for (int u = 0; u < n0; u++) for (int j = 0; j < 3; j++) { int v = adj[u][j]; if (u > v) continue;
        for (int way = 0; way < 2; way++) { memcpy(sv, adj, sizeof(int) * 3 * n0); int savedn = n;
          if (doshrink(u, v, way)) { long long c = total() * 1000 + (long long)(rnd() % 1000); if (c < bc) { bc = c; bu_ = u; bv_ = v; bw = way; } }
          memcpy(adj, sv, sizeof(int) * 3 * n0); n = savedn; } }
      if (bu_ < 0 || !doshrink(bu_, bv_, bw)) { fprintf(stderr, "no shrink\n"); return 1; }
      fprintf(stderr, "shrink -> n=%d cost %lld\n", n, bc / 1000); }
  } else randcubic();
  long long cost = total(), best = cost;
  fprintf(stderr, "n=%d init cost %lld\n", n, cost);
  double T = T0;
  for (long long step = 0; step < maxsteps && cost > 0; step++) {
    /* pick two random edges a-b, c-d */
    int a = rnd() % n, b = adj[a][rnd() % 3], c = rnd() % n, d = adj[c][rnd() % 3];
    if (a == c || a == d || b == c || b == d) continue;
    if (rnd() & 1) { int t = c; c = d; d = t; }
    /* new edges a-c, b-d */
    if (has(a, c) || has(b, d)) continue;
    bu = -1; bv = -1; long long del = through(a, b);
    bu = a; bv = b; del += through(c, d); bu = -1;
    repl(a, b, c); repl(b, a, d); repl(c, d, a); repl(d, c, b);
    long long add = through(a, c); bu = a; bv = c; add += through(b, d); bu = -1;
    long long dlt = add - del;
    if (dlt <= 0 || exp(-(double)dlt / T) * 4294967296.0 > (double)(rnd() & 0xffffffffULL)) {
      cost += dlt; if (cost < best) { best = cost; }
    } else { repl(a, c, b); repl(b, d, a); repl(c, a, d); repl(d, b, c); }
    if ((step & 0xffff) == 0) { fprintf(stderr, "step %lld cost %lld best %lld T %.3f\n", step, cost, best, T); T = T0 * (0.3 + 0.7 * (1.0 - (double)(step % 5000000) / 5000000)); }
  }
  if (cost == 0) {
    long long chk = total();
    printf("FOUND n=%d forbidden=%s recount=%lld\n", n, fs, chk);
    for (int v = 0; v < n; v++) printf("%d %d %d\n", adj[v][0], adj[v][1], adj[v][2]);
  } else printf("NOTFOUND n=%d best=%lld\n", n, best);
  return 0;
}
