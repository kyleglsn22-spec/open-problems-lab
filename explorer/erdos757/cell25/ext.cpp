// ext.cpp -- one extension step of the window-cell recursion (independent implementation, open-problems-lab).
//
// Class C: 3-uniform, linear, F7-free, e(S) <= |S|-2 for every vertex set S with |S| >= 2.
// Input (stdin): one graph G per line, "k a1 b1 c1 ... ak bk ck", on vertices 0..NG-1 (isolated vertices allowed).
// Args: NG TP T d EP [nocanon]
//   G must have tau(G) = TP (checked; a mismatch is counted as bad_tau). We add a new vertex w = NG with d edges
//   {w, a_i, b_i}: the pairs are pairwise disjoint, no pair lies inside an edge of G, and every endpoint has degree <= EP in G.
//   Output: every resulting X with tau(X) = T that is connected on all NG+1 vertices and lies in C, as one line
//   "HIT <canonical form>", where the canonical form is "n m e1 e2 ..." (edges a.b.c on canonical labels, sorted), computed
//   with nauty (densenauty on the point/edge incidence graph, points and edges in two colour classes).
//   A final line "SUMMARY ..." gives counters.
// Method for tau(X) = T:
//   TP = T-1: tau(X) >= T iff every maximum independent set of G contains a pair (a transversal of X of size T-1 avoids w and
//             is a minimum transversal of G, whose complement is a maximum independent set); tau(X) <= TP+1 always.
//   TP = T:   tau(X) = T iff some maximum independent set of G contains no pair.
//   Only the traces of maximum independent sets on the eligible vertices matter, and only the inclusion-minimal traces.
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <cstdint>
#include <vector>
#include <string>
#include <set>
#include <unordered_set>
#include <algorithm>
#define MAXN 64
#include <nauty/nauty.h>
using std::vector; using std::string; using std::sort; using std::to_string; using std::pair; using std::unordered_set;
typedef uint32_t u32;

static int NG, TP, T, D, EP; static bool CANON = true;
static int ne; static int E[64][3]; static u32 EM[64];
static vector<u32> pairsOf[32];   // for vertex v: masks of the other two vertices of each edge containing v
static int deg[32];
static unsigned long long c_inputs=0, c_badtau=0, c_nodes=0, c_cands=0, c_hits=0, c_notconn=0, c_f7=0, c_p3=0, c_maxtraces=0;

// ---------------- independent sets
static int bestSize; static u32 bestMask;
static void maxis_rec(int v, u32 chosen, int size, int n) {
    if (size + (n - v) <= bestSize) return;
    if (v == n) { bestSize = size; bestMask = chosen; return; }
    bool ok = true; for (u32 pm : pairsOf[v]) if ((chosen & pm) == pm) { ok = false; break; }
    if (ok) maxis_rec(v + 1, chosen | (1u << v), size + 1, n);
    maxis_rec(v + 1, chosen, size, n);
}
static int alpha_of(int n) { bestSize = -1; maxis_rec(0, 0, 0, n); return bestSize; }
static unordered_set<u32> traceSet; static u32 ELIG;
static void allmis_rec(int v, u32 chosen, int size, int n, int target) {
    if (size + (n - v) < target) return;
    if (v == n) { traceSet.insert(chosen & ELIG); return; }
    bool ok = true; for (u32 pm : pairsOf[v]) if ((chosen & pm) == pm) { ok = false; break; }
    if (ok) allmis_rec(v + 1, chosen | (1u << v), size + 1, n, target);
    if (size + (n - v - 1) >= target) allmis_rec(v + 1, chosen, size, n, target);
}

// ---------------- checks on X (vertices 0..NG, edges XE)
static int xn, xm; static u32 XM[64];
static bool connected_all() {
    u32 all = (xn == 32) ? 0xffffffffu : ((1u << xn) - 1);
    u32 reach = 1u << (xn - 1), prev = 0;
    while (reach != prev) { prev = reach; for (int i = 0; i < xm; i++) if (XM[i] & reach) reach |= XM[i]; }
    return reach == all;
}
static bool has_f7() {
    // five edges of a linear 3-graph form F7 iff they span 7 vertices with degrees 3,2,2,2,2,2,2 (checked directly here:
    // a centre c with three edges, and two further edges, each meeting all three spokes, disjoint from each other)
    for (int c = 0; c < xn; c++) {
        int L[16], k = 0; for (int i = 0; i < xm; i++) if (XM[i] >> c & 1) L[k++] = i;
        if (k < 3) continue;
        for (int i = 0; i < k; i++) for (int j = i + 1; j < k; j++) for (int l = j + 1; l < k; l++) {
            u32 s1 = XM[L[i]] & ~(1u << c), s2 = XM[L[j]] & ~(1u << c), s3 = XM[L[l]] & ~(1u << c);
            u32 U = s1 | s2 | s3; int cnt = 0;
            for (int e = 0; e < xm; e++) {
                u32 f = XM[e];
                if (f >> c & 1) continue;
                if ((f & ~U) == 0 && __builtin_popcount(f & s1) == 1 && __builtin_popcount(f & s2) == 1 && __builtin_popcount(f & s3) == 1) cnt++;
            }
            // in a linear graph two such transversal edges are automatically disjoint (they would share a vertex x on one
            // spoke and then meet the other two spokes ... at most one common vertex); require two distinct disjoint ones
            if (cnt >= 2) {
                u32 tr[8]; int q = 0;
                for (int e = 0; e < xm && q < 8; e++) { u32 f = XM[e]; if (!(f >> c & 1) && (f & ~U) == 0 && __builtin_popcount(f & s1) == 1 && __builtin_popcount(f & s2) == 1 && __builtin_popcount(f & s3) == 1) tr[q++] = f; }
                for (int a = 0; a < q; a++) for (int b = a + 1; b < q; b++) if ((tr[a] & tr[b]) == 0) return true;
            }
        }
    }
    return false;
}
static int owner[32]; static u32 forb;
static bool augment(int e, u32 &seen) {
    for (u32 r = XM[e] & ~forb & ~seen; r; r &= r - 1) {
        int v = __builtin_ctz(r); seen |= 1u << v;
        if (owner[v] < 0 || augment(owner[v], seen)) { owner[v] = e; return true; }
    }
    return false;
}
static bool sparse_ok() {
    // e(S) <= |S|-2 for all |S| >= 2  <=>  for every pair {x,y}, the edges have a system of distinct representatives avoiding x,y
    for (int x = 0; x < xn; x++) for (int y = x + 1; y < xn; y++) {
        forb = (1u << x) | (1u << y); for (int v = 0; v < 32; v++) owner[v] = -1;
        for (int e = 0; e < xm; e++) { u32 seen = 0; if (!augment(e, seen)) return false; }
    }
    return true;
}
static string canon_form() {
    int N = xn + xm; int m = SETWORDSNEEDED(N);
    static graph g[MAXN * MAXM], cg[MAXN * MAXM];
    int lab[MAXN], ptn[MAXN], orbits[MAXN];
    EMPTYGRAPH(g, m, N);
    for (int i = 0; i < xm; i++) for (u32 r = XM[i]; r; r &= r - 1) { int v = __builtin_ctz(r); ADDONEEDGE(g, v, xn + i, m); }
    for (int i = 0; i < N; i++) { lab[i] = i; ptn[i] = 1; }
    ptn[xn - 1] = 0; ptn[N - 1] = 0;
    DEFAULTOPTIONS_GRAPH(opt); opt.getcanon = TRUE; opt.defaultptn = FALSE;
    statsblk st;
    densenauty(g, lab, ptn, orbits, &opt, &st, m, N, cg);
    int pos[64]; for (int i = 0; i < xn; i++) pos[lab[i]] = i;
    vector<string> es;
    for (int i = 0; i < xm; i++) {
        int t[3], k = 0; for (u32 r = XM[i]; r; r &= r - 1) t[k++] = pos[__builtin_ctz(r)];
        sort(t, t + 3); char buf[32]; snprintf(buf, sizeof buf, "%02d.%02d.%02d", t[0], t[1], t[2]); es.push_back(buf);
    }
    sort(es.begin(), es.end());
    string s = to_string(xn) + " " + to_string(xm);
    for (auto &e : es) s += " " + e;
    return s;
}

// ---------------- the search
static vector<pair<int,int>> P; static vector<u32> PM;   // eligible pairs
static vector<u32> traces;                              // minimal traces
static std::set<vector<int>> seenSets;
static int chosen[8], nch;

static void emit() {
    vector<int> key(chosen, chosen + nch); sort(key.begin(), key.end());
    if (!seenSets.insert(key).second) return;
    c_cands++;
    if (TP == T) {  // need a trace containing no chosen pair
        bool ok = false;
        for (u32 tr : traces) { bool bad = false; for (int i = 0; i < nch; i++) if ((tr & PM[chosen[i]]) == PM[chosen[i]]) { bad = true; break; } if (!bad) { ok = true; break; } }
        if (!ok) return;
    }
    xn = NG + 1; xm = ne + nch;
    for (int i = 0; i < ne; i++) XM[i] = EM[i];
    for (int i = 0; i < nch; i++) XM[ne + i] = PM[chosen[i]] | (1u << NG);
    if (!connected_all()) { c_notconn++; return; }
    if (has_f7()) { c_f7++; return; }
    if (!sparse_ok()) { c_p3++; return; }
    c_hits++;
    if (CANON) printf("HIT %s\n", canon_form().c_str()); else {
        printf("HIT %d", xm); for (int i = 0; i < xm; i++) { printf(" "); int k=0; for (u32 r = XM[i]; r; r &= r - 1) printf(k++ ? ".%d" : "%d", __builtin_ctz(r)); } printf("\n");
    }
}
static void search(u32 used, vector<char> &excl, int lastFree) {
    c_nodes++;
    if (nch == D) {
        if (TP == T - 1) { for (u32 tr : traces) { bool hit = false; for (int i = 0; i < nch; i++) if ((tr & PM[chosen[i]]) == PM[chosen[i]]) { hit = true; break; } if (!hit) return; } }
        emit(); return;
    }
    int target = -1;
    if (TP == T - 1) {
        for (size_t j = 0; j < traces.size(); j++) {
            bool hit = false; for (int i = 0; i < nch; i++) if ((traces[j] & PM[chosen[i]]) == PM[chosen[i]]) { hit = true; break; }
            if (!hit) { target = (int)j; break; }
        }
    }
    vector<int> tried;
    for (size_t p = 0; p < P.size(); p++) {
        if (excl[p] || (PM[p] & used)) continue;
        if (target >= 0 && (traces[target] & PM[p]) != PM[p]) continue;
        if (target < 0 && (int)p <= lastFree) continue;  // free (filler) choices in increasing order
        chosen[nch++] = (int)p;
        search(used | PM[p], excl, target < 0 ? (int)p : lastFree);
        nch--;
        if (target >= 0) { excl[p] = 1; tried.push_back((int)p); }
    }
    for (int p : tried) excl[p] = 0;
}

int main(int argc, char **argv) {
    if (argc == 3 && !strcmp(argv[1], "canon")) {   // ext canon NV : canonical form of each input line (k a b c ...)
        int nv = atoi(argv[2]); char ln[1 << 14];
        while (fgets(ln, sizeof ln, stdin)) {
            char *p = ln; int k = (int)strtol(p, &p, 10); xn = nv; xm = k;
            for (int i = 0; i < k; i++) { XM[i] = 0; for (int j = 0; j < 3; j++) XM[i] |= 1u << (int)strtol(p, &p, 10); }
            printf("%s\n", canon_form().c_str());
        }
        return 0;
    }
    if (argc < 6) { fprintf(stderr, "usage: ext NG TP T d EP [nocanon]\n"); return 2; }
    NG = atoi(argv[1]); TP = atoi(argv[2]); T = atoi(argv[3]); D = atoi(argv[4]); EP = atoi(argv[5]);
    if (argc > 6 && !strcmp(argv[6], "nocanon")) CANON = false;
    if (NG + 1 > 32) { fprintf(stderr, "too many vertices\n"); return 2; }
    char line[1 << 14];
    while (fgets(line, sizeof line, stdin)) {
        char *p = line; int k = (int)strtol(p, &p, 10); if (k < 0) continue;
        ne = k; for (int v = 0; v < 32; v++) { pairsOf[v].clear(); deg[v] = 0; }
        for (int i = 0; i < k; i++) {
            for (int j = 0; j < 3; j++) E[i][j] = (int)strtol(p, &p, 10);
            EM[i] = (1u << E[i][0]) | (1u << E[i][1]) | (1u << E[i][2]);
            for (int j = 0; j < 3; j++) { int v = E[i][j]; deg[v]++; pairsOf[v].push_back(EM[i] & ~(1u << v)); }
        }
        c_inputs++;
        int a = alpha_of(NG);
        if (NG - a != TP) { c_badtau++; continue; }
        ELIG = 0; for (int v = 0; v < NG; v++) if (deg[v] <= EP) ELIG |= 1u << v;
        P.clear(); PM.clear();
        for (int x = 0; x < NG; x++) if (ELIG >> x & 1) for (int y = x + 1; y < NG; y++) if (ELIG >> y & 1) {
            u32 pm = (1u << x) | (1u << y); bool inside = false;
            for (int i = 0; i < ne; i++) if ((EM[i] & pm) == pm) { inside = true; break; }
            if (!inside) { P.push_back({x, y}); PM.push_back(pm); }
        }
        traceSet.clear(); allmis_rec(0, 0, 0, NG, a);
        vector<u32> tr(traceSet.begin(), traceSet.end());
        sort(tr.begin(), tr.end(), [](u32 x, u32 y) { int a = __builtin_popcount(x), b = __builtin_popcount(y); return a != b ? a < b : x < y; });
        traces.clear();
        for (u32 t : tr) { bool dom = false; for (u32 s : traces) if ((s & t) == s) { dom = true; break; } if (!dom) traces.push_back(t); }
        if (traces.size() > c_maxtraces) c_maxtraces = traces.size();
        seenSets.clear(); nch = 0;
        vector<char> excl(P.size(), 0);
        search(0, excl, -1);
    }
    printf("SUMMARY inputs=%llu bad_tau=%llu nodes=%llu candidates=%llu notconn=%llu f7=%llu p3=%llu hits=%llu max_min_traces=%llu\n",
           c_inputs, c_badtau, c_nodes, c_cands, c_notconn, c_f7, c_p3, c_hits, c_maxtraces);
    return 0;
}
