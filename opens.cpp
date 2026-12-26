// Exact lower set of twists reachable in <= L turns for hard positions, accumulated over many random-order, node-limited searches.
// "all" is a proof (every span comes from a real word). A shortfall is NOT a proof of failure.
#include "solver.h"
struct R:Solver{mt19937_64 g{1};
  void go2(const Q&h,u64 hi,int d,int r,const Sp&s,int nx){ if(ok||nodes>lim)return;nodes++;if(s.n==8){ok=true;n=6561;return;}if(d==0)addsp(s);if(r==0||ok)return;
    auto k=s.key();if(!seen.insert({hi,k[0],k[1],(u32)(r*256+(nx<0?0:mv[nx].f))}).second)return;int t=m3(hi);struct C{int e,m;Q g;u64 gi;Sp s;u64 o;};C cs[14];int nc=0;
    for(int m:QM){if(nx>=0&&(mv[m].f==mv[nx].f||(mv[m].f=='D'&&mv[nx].f=='U')))continue;Q w=app(h,m);u64 gi_=qidx(w);int u=m3(gi_);int e=u==t?d:u==(t+1)%3?d+1:d-1;if(e>r-1)continue;C&x=cs[nc++];x={e,m,w,gi_,s,g()};if(mv[m].f=='F'||mv[m].f=='R')x.s.ins(slicev(h,m));}
    if(d<=r-1)for(int m:F4)if(nx<0||mv[nx].f!=mv[m].f){Sp s2=s;if(s2.ins(slicev(h,m)))cs[nc++]={d,m,h,hi,s2,g()};}
    sort(cs,cs+nc,[](const C&a,const C&b){return a.o<b.o;});for(int i=0;i<nc&&!ok;i++)go2(cs[i].g,cs[i].gi,cs[i].e,r-1,cs[i].s,cs[i].m);}
};
int main(int c,char**v){int L=atoi(v[1]);double secs=atof(v[2]);init();quotient();disttab();vector<u64> I;u64 a;while(cin>>a)I.push_back(a);
  #pragma omp parallel for schedule(dynamic,1)
  for(size_t i=0;i<I.size();i++){R s;s.g.seed(i+1);Q q=unq(I[i]);int d=qdist(q);s.ks.clear();memset(s.in,0,6561);s.n=0;s.ok=false;double t=omp_get_wtime();int runs=0;
    while(!s.ok&&omp_get_wtime()-t<secs){s.seen.clear();s.nodes=0;s.lim=20000;s.go2(q,I[i],d,L,Sp(),-1);runs++;}
    #pragma omp critical
    {printf("idx %lu depth %d L %d: %s, missing %d, runs %d\n",I[i],d,L,s.ok?"all":"SHORT",6561-s.n,runs);fflush(stdout);}}}
