/* gadlib.c: build the 3-terminal gadget library from cubic graphs (graph6 on stdin, <= 62 vertices).
 * A gadget is G - X for a cubic graph G and vertex X; its terminals are the 3 neighbours of X.
* For each (G, X) print: t internal P01 P02 P12 graph6 X  (hex 64-bit masks; bit L = a cycle / path of length L exists)
 *   internal = cycle lengths of G - X;  Pij = lengths of paths between terminals i and j inside G - X
 *   (terminals ordered as X's neighbours in increasing label order). Lengths must be < 64.
 */
#include <stdio.h>
#include <string.h>
#include <stdint.h>
#define MAXN 62
static int n, adj[MAXN][3], dg[MAXN];
static uint64_t internal[MAXN], P[MAXN][3];
static int path[MAXN + 1], onp[MAXN], start;
static void record(int len) { /* cycle path[0..len-1], path[0] = start = smallest vertex */
  if (len < 3) return;
  static int in[MAXN]; memset(in, 0, sizeof in);
  for (int i = 0; i < len; i++) in[path[i]] = 1;
  for (int X = 0; X < n; X++) {
    if (!in[X]) { internal[X] |= 1ULL << len; continue; }
    int pos = 0; while (path[pos] != X) pos++;
    int a = path[(pos + len - 1) % len], b = path[(pos + 1) % len];
    int ia = -1, ib = -1; for (int j = 0; j < 3; j++) { if (adj[X][j] == a) ia = j; if (adj[X][j] == b) ib = j; }
    int pr = (ia + ib == 1) ? 0 : (ia + ib == 2) ? 1 : 2; /* {0,1}->0 {0,2}->1 {1,2}->2 */
    P[X][pr] |= 1ULL << (len - 2);
  }
}
static void dfs(int v, int len) {
  for (int j = 0; j < 3; j++) { int w = adj[v][j];
    if (w == start && len >= 3 && path[1] < path[len - 1]) record(len); /* each cycle once (orientation fixed) */
    if (w <= start || onp[w]) continue;
    onp[w] = 1; path[len] = w; dfs(w, len + 1); onp[w] = 0; }
}
int main(void) {
  char line[4096];
  while (fgets(line, sizeof line, stdin)) {
    n = line[0] - 63; memset(dg, 0, sizeof dg);
    int k = 0, bit = 5; const char *p = line + 1;
    for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) {
      int b = ((*p - 63) >> bit) & 1; if (--bit < 0) { bit = 5; p++; }
      if (b) { adj[i][dg[i]++] = j; adj[j][dg[j]++] = i; } k++; }
    for (int v = 0; v < n; v++) { /* sort neighbours */
      for (int a = 0; a < 3; a++) for (int b = a + 1; b < 3; b++) if (adj[v][b] < adj[v][a]) { int t = adj[v][a]; adj[v][a] = adj[v][b]; adj[v][b] = t; } }
    memset(internal, 0, sizeof internal); memset(P, 0, sizeof P);
    for (start = 0; start < n; start++) { memset(onp, 0, sizeof onp); onp[start] = 1; path[0] = start; dfs(start, 1); }
    line[strcspn(line, "\r\n")] = 0;
    for (int X = 0; X < n; X++) printf("%d %llx %llx %llx %llx %s %d\n", n - 1, (unsigned long long)internal[X],
      (unsigned long long)P[X][0], (unsigned long long)P[X][1], (unsigned long long)P[X][2], line, X);
  }
  return 0;
}
