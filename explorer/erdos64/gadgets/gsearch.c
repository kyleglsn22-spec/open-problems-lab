/* gsearch.c: gadget-substitution search (Exoo / Garcia style) for cubic graphs avoiding cycle lengths.
 * Replace every vertex of a cubic base graph B by a 3-terminal gadget from a library. In the result,
 * cycle lengths are exactly: internal cycle lengths of the gadgets, plus, for every cycle C of B,
 *   |C| + sum over v in C of (a path length inside gadget(v) between the two terminals that C uses).
 * (A cycle meets a gadget at most once, since a visit uses 2 of its 3 terminals.)
 * usage: gsearch LIB FORB NMAX [-a] [-r FIRST:LAST] [-p MOD:RES]  < bases.g6
 *   -r: only bases on input lines FIRST..LAST-1 (0-based);  -p: split each base search on the gadget choices of
 *   its first two vertices (choice index % MOD == RES). After each base: "DONE base <line> sols <k> nodes <n>".
 *   LIB: lines "t internal P01 P02 P12 g6 X" (hex masks); FORB: e.g. 4,8,16; NMAX: max total vertices.
 *   Prints every expansion with total size <= NMAX (or only the first per base without -a) as
 *   "SOL size base=<g6> assign=g:perm,..." . Lengths are tracked up to 127.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef unsigned __int128 u128;
#define MAXB 40
#define MAXG 256
#define MAXC 200000
static int ng, gt[MAXG]; static unsigned long long gint[MAXG], gP[MAXG][3];
static u128 forb; static int nmax, allsol = 0;
static int nb, adj[MAXB][3];
/* cycles: for each, length, list of (v, pair) ; pair 0={0,1} 1={0,2} 2={1,2} adjacency indices */
static int ncyc, cyclen[MAXC], cycstart[MAXC], cycmaxv[MAXC]; static int *cycv, *cycp; static long cycfill = 0, cyccap = 0;
static int path[MAXB], onp[MAXB], st;
static int pairid(int v, int a, int b) { int ia = -1, ib = -1; for (int j = 0; j < 3; j++) { if (adj[v][j] == a && ia < 0) ia = j; else if (adj[v][j] == b && ib < 0) ib = j; }
  int s = ia + ib; return s == 1 ? 0 : s == 2 ? 1 : 2; }
static void addcyc(int len) {
  if (ncyc >= MAXC) { fprintf(stderr, "too many cycles\n"); exit(1); }
  if (cycfill + len > cyccap) { cyccap = (cyccap + len) * 2; cycv = realloc(cycv, cyccap * sizeof(int)); cycp = realloc(cycp, cyccap * sizeof(int)); }
  cyclen[ncyc] = len; cycstart[ncyc] = cycfill; int mx = 0;
  for (int i = 0; i < len; i++) { int v = path[i]; cycv[cycfill] = v; cycp[cycfill] = pairid(v, path[(i + len - 1) % len], path[(i + 1) % len]); cycfill++; if (v > mx) mx = v; }
  cycmaxv[ncyc] = mx; ncyc++;
}
static void dfs(int v, int len) {
  for (int j = 0; j < 3; j++) { int w = adj[v][j];
    if (w == st && len >= 3 && path[1] < path[len - 1]) addcyc(len);
    if (w <= st || onp[w]) continue;
    onp[w] = 1; path[len] = w; dfs(w, len + 1); onp[w] = 0; }
}
static const int perms[6][3] = {{0,1,2},{0,2,1},{1,0,2},{1,2,0},{2,0,1},{2,1,0}};
/* option = (gadget, perm): mask for adjacency pair q */
static int nopt; static int optg[MAXG * 6], optperm[MAXG * 6]; static u128 optm[MAXG * 6][3];
static int asg[MAXB], cursize, relabel[MAXB]; static int *bymax[MAXB], nbymax[MAXB];
static long long nsol, nodes; static char baseg6[256]; static int pmod = 1, pres = 0;
static int termpair(int a, int b) { int s = a + b; return s == 1 ? 0 : s == 2 ? 1 : 2; }
static int mincost;
static int checkcyc(int c) {
  u128 r = 1; int len = cyclen[c];
  for (int i = 0; i < len; i++) { u128 m = optm[asg[cycv[cycstart[c] + i]]][cycp[cycstart[c] + i]], nr = 0;
    for (int b = 0; b < 128 && (m >> b); b++) if ((m >> b) & 1) nr |= r << b; r = nr; }
  r <<= len; return (r & forb) == 0;
}
static void search(int v) {
  if (v == nb) { nsol++; printf("SOL %d base=%s assign=", cursize, baseg6);
    { int inv[MAXB]; for (int k = 0; k < nb; k++) inv[relabel[k]] = k; /* original vertex x is search vertex inv[x] */
      /* perms are relative to adjacency order; search adjacency order of vertex k equals original order of relabel[k] */
      for (int x = 0; x < nb; x++) printf("%d:%d%s", optg[asg[inv[x]]], optperm[asg[inv[x]]], x + 1 < nb ? "," : "\n"); }
    fflush(stdout); return; }
  for (int o = 0; o < nopt; o++) {
    if (v == 1 && pmod > 1 && (asg[0] * nopt + o) % pmod != pres) continue;
    if (nb == 1 && pmod > 1 && o % pmod != pres) continue;
    int t = gt[optg[o]]; nodes++; if (cursize + t + (nb - v - 1) * mincost > nmax) continue;
    asg[v] = o; cursize += t; int ok = 1;
    for (int k = 0; k < nbymax[v] && ok; k++) ok = checkcyc(bymax[v][k]);
    if (ok) search(v + 1);
    cursize -= t; if (nsol && !allsol) return;
  }
}
int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage\n"); return 1; }
  FILE *f = fopen(argv[1], "r"); char g6[512]; int X;
  char a[40], b[40], c[40], d[40];
  while (ng < MAXG && fscanf(f, "%d %39s %39s %39s %39s %511s %d", &gt[ng], a, b, c, d, g6, &X) == 7) {
    gint[ng] = strtoull(a, 0, 16); gP[ng][0] = strtoull(b, 0, 16); gP[ng][1] = strtoull(c, 0, 16); gP[ng][2] = strtoull(d, 0, 16); ng++; }
  forb = 0; for (char *p = argv[2]; *p;) { int L = atoi(p); forb |= (u128)1 << L; while (*p && *p != ',') p++; if (*p) p++; }
  nmax = atoi(argv[3]); long long rfirst = 0, rlast = 1LL << 60;
  for (int i = 4; i < argc; i++) { if (!strcmp(argv[i], "-a")) allsol = 1;
    else if (!strcmp(argv[i], "-r") && i + 1 < argc) { sscanf(argv[++i], "%lld:%lld", &rfirst, &rlast); }
    else if (!strcmp(argv[i], "-p") && i + 1 < argc) { sscanf(argv[++i], "%d:%d", &pmod, &pres); } }
  /* options: dedupe identical mask triples per gadget */
  mincost = 1 << 30;
  for (int g = 0; g < ng; g++) { if (gint[g] & (unsigned long long)forb) continue; if (gt[g] < mincost) mincost = gt[g];
    for (int p = 0; p < 6; p++) { u128 m[3];
      /* adjacency pair q=(i,j) -> terminals (perm[i], perm[j]) */
      int pr[3][2] = {{0,1},{0,2},{1,2}};
      for (int q = 0; q < 3; q++) m[q] = (u128)gP[g][termpair(perms[p][pr[q][0]], perms[p][pr[q][1]])];
      int dup = 0; for (int o = 0; o < nopt; o++) if (optg[o] == g && optm[o][0] == m[0] && optm[o][1] == m[1] && optm[o][2] == m[2]) dup = 1;
      if (dup) continue; optg[nopt] = g; optperm[nopt] = p; memcpy(optm[nopt], m, sizeof m); nopt++; } }
  fprintf(stderr, "gadgets %d options %d\n", ng, nopt);
  char line[4096]; long long nbase = 0;
  long long lineno = -1;
  while (fgets(line, sizeof line, stdin)) {
    lineno++; if (lineno < rfirst) continue; if (lineno >= rlast) break;
    line[strcspn(line, "\r\n")] = 0; strncpy(baseg6, line, 255);
    nb = line[0] - 63; int dg[MAXB] = {0}, bit = 5; const char *p = line + 1;
    for (int j = 1; j < nb; j++) for (int i = 0; i < j; i++) { int bb = ((*p - 63) >> bit) & 1; if (--bit < 0) { bit = 5; p++; }
      if (bb) { adj[i][dg[i]++] = j; adj[j][dg[j]++] = i; } }
    { /* reorder vertices by maximum-cardinality search so cycles close as early as possible */
      int order[MAXB], pos[MAXB], cnt[MAXB] = {0}, used[MAXB] = {0}, tmp[MAXB][3];
      for (int k = 0; k < nb; k++) { int best = -1; for (int u = 0; u < nb; u++) if (!used[u] && (best < 0 || cnt[u] > cnt[best])) best = u;
        used[best] = 1; order[k] = best; pos[best] = k; for (int j = 0; j < 3; j++) cnt[adj[best][j]]++; }
      for (int k = 0; k < nb; k++) for (int j = 0; j < 3; j++) tmp[k][j] = pos[adj[order[k]][j]];
      memcpy(adj, tmp, sizeof(int) * 3 * nb);
      /* baseg6 stays the input labelling; record the order so SOL lines can be mapped back */
      for (int k = 0; k < nb; k++) relabel[k] = order[k];
    }
    ncyc = 0; cycfill = 0;
    for (st = 0; st < nb; st++) { memset(onp, 0, sizeof onp); onp[st] = 1; path[0] = st; dfs(st, 1); }
    for (int v = 0; v < nb; v++) { nbymax[v] = 0; free(bymax[v]); bymax[v] = malloc(sizeof(int) * (ncyc + 1)); }
    for (int k = 0; k < ncyc; k++) { int v = cycmaxv[k]; bymax[v][nbymax[v]++] = k; }
    nsol = 0; nodes = 0; cursize = 0; search(0); nbase++;
    printf("DONE base %lld sols %lld nodes %lld\n", lineno, nsol, nodes); fflush(stdout);
  }
  fprintf(stderr, "bases %lld\n", nbase);
  return 0;
}
