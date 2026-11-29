// Flip distance for plane spanning trees on convex n-gon (points 0..n-1 in cyclic order).
// Input (stdin): n L mode ; then m_I edges of T_I ; then edges of T_F ; mode 0 = unrestricted, 1 = preserve all happy edges
// Output: whether a flip sequence of length <= L exists (DFS with h = |T_F \ T| lower bound, transposition table).
#include <bits/stdc++.h>
using namespace std;
typedef unsigned long long ull;
int n, E; vector<pair<int,int>> ed; vector<vector<int>> eid;
vector<vector<char>> crossT;
struct BS { ull w[8]; BS(){memset(w,0,sizeof w);} void set(int i){w[i>>6]|=1ULL<<(i&63);} void reset(int i){w[i>>6]&=~(1ULL<<(i&63));} bool get(int i)const{return w[i>>6]>>(i&63)&1;}
  bool operator==(const BS&o)const{return memcmp(w,o.w,sizeof w)==0;} };
struct H { size_t operator()(const BS&b)const{ull h=0;for(int i=0;i<8;i++)h=h*1000003ULL^b.w[i]*0x9E3779B97F4A7C15ULL;return h;} };
bool crosses(int a,int b,int c,int d){ // chords ab, cd on convex position, strict crossing
  if(a==c||a==d||b==c||b==d) return false;
  auto in=[&](int x,int lo,int hi){return lo<x&&x<hi;}; // a<b
  bool c1=in(c,a,b), d1=in(d,a,b); return c1!=d1; }
int freeE=-1; BS TF; vector<int> TFe; BS happy; int mode; long long nodes=0;
unordered_map<BS,int,H> tt; // best remaining budget already failed
int miss(const BS&T){int c=0;for(int e:TFe) if(!T.get(e)) c++; return c;}
// components after removing edge r: compute via BFS on tree edges list
bool dfs(BS&T, vector<int>&te, int budget, vector<pair<int,int>>&path){
  nodes++;
  int h=miss(T); if(h==0) return true; if(h>budget) return false;
  auto it=tt.find(T); if(it!=tt.end() && it->second>=budget) return false;
  // adjacency
  vector<vector<int>> adj(n);
  for(int e:te){adj[ed[e].first].push_back(ed[e].second);adj[ed[e].second].push_back(ed[e].first);}
  int slack=budget-h;
  for(int idx=0;idx<(int)te.size();idx++){
    int r=te[idx];
    if(mode==1 && happy.get(r)) continue;
    if((mode==2||mode==3) && happy.get(r) && r!=freeE) continue;
    // component of ed[r].first without edge r
    vector<char> side(n,0); vector<int> st={ed[r].first}; side[ed[r].first]=1;
    while(!st.empty()){int x=st.back();st.pop_back();for(int y:adj[x]){ if((x==ed[r].first&&y==ed[r].second)||(x==ed[r].second&&y==ed[r].first)) continue; if(!side[y]){side[y]=1;st.push_back(y);} }}
    bool rIsTarget=TF.get(r);
    for(int f=0;f<E;f++){
      if(f==r||T.get(f)) continue;
      int a=ed[f].first,b=ed[f].second; if(side[a]==side[b]) continue;
      bool fT=TF.get(f);
      if(mode==2 && !fT && a!=n-1 && b!=n-1) continue;
      if(mode==3 && !fT && !crossT[f][freeE]) continue;
      // cost accounting: new h = h - fT + rIsTarget ; need new h <= budget-1
      int nh=h-(fT?1:0)+(rIsTarget?1:0); if(nh>budget-1) continue;
      bool ok=true; for(int e:te){ if(e==r) continue; if(crossT[e][f]){ok=false;break;} }
      if(!ok) continue;
      T.reset(r); T.set(f); te[idx]=f;
      path.push_back({r,f});
      if(dfs(T,te,budget-1,path)) return true;
      path.pop_back();
      T.reset(f); T.set(r); te[idx]=r;
    }
  }
  tt[T]=max(tt.count(T)?tt[T]:-1,budget);
  return false;
}
int main(){
  int L; cin>>n>>L>>mode; E=n*(n-1)/2; eid.assign(n,vector<int>(n,-1));
  for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){eid[i][j]=eid[j][i]=ed.size();ed.push_back({i,j});}
  crossT.assign(E,vector<char>(E,0));
  for(int e=0;e<E;e++)for(int f=0;f<E;f++) crossT[e][f]=crosses(ed[e].first,ed[e].second,ed[f].first,ed[f].second);
  BS TI; vector<int> te;
  for(int k=0;k<n-1;k++){int a,b;cin>>a>>b;TI.set(eid[a][b]);te.push_back(eid[a][b]);}
  for(int k=0;k<n-1;k++){int a,b;cin>>a>>b;TF.set(eid[a][b]);TFe.push_back(eid[a][b]);}
  for(int e:te) if(TF.get(e)) happy.set(e);
  if(mode>=2){int a,b;cin>>a>>b;freeE=eid[a][b];}
  // sanity: plane
  for(int e:te)for(int f:te) if(crossT[e][f]){cerr<<"T_I not plane\n";return 1;}
  for(int e:TFe)for(int f:TFe) if(crossT[e][f]){cerr<<"T_F not plane\n";return 1;}
  int h0=miss(TI);
  for(int B=h0;B<=L;B++){
    tt.clear(); vector<pair<int,int>> path; BS T=TI; vector<int> t2=te;
    bool r=dfs(T,t2,B,path);
    printf("budget %d: %s (nodes %lld)\n",B,r?"FOUND":"none",nodes); fflush(stdout);
    if(r){ for(auto&p:path) printf("  %d-%d -> %d-%d\n",ed[p.first].first,ed[p.first].second,ed[p.second].first,ed[p.second].second); return 0;}
  }
}
