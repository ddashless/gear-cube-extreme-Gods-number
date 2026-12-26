// For random (position, twist) pairs from the hard tail and from everywhere: print a quotient word of <= 18 turns whose span contains the twist.
#include "rsolve.h"
struct WR:R{V3 tgt;vector<int> w,best;
  bool go3(const Q&h,u64 hi,int d,int r,const Sp&s,int nx){if(nodes++>lim)return false;if(d==0){V3 x=s.red(tgt);if(!(x.a|x.b)){best=w;return true;}}if(r==0)return false;
    int t=m3(hi);int o[14];int nc=0;for(int m:QM)o[nc++]=m;o[nc++]=F4[0];o[nc++]=F4[1];shuffle(o,o+nc,g);
    for(int i=0;i<nc;i++){int m=o[i];if(nx>=0&&(mv[m].f==mv[nx].f||(mv[m].f=='D'&&mv[nx].f=='U')))continue;Q y=app(h,m);u64 gi_=qidx(y);int u=m3(gi_);int e=u==t?d:u==(t+1)%3?d+1:d-1;if(e>r-1)continue;
      Sp s2=s;if(mv[m].f=='F'||mv[m].f=='R')s2.ins(slicev(h,m));w.push_back(m);if(go3(y,gi_,e,r-1,s2,m))return true;w.pop_back();}return false;}};
int main(){init();quotient();disttab();vector<u64> I;u64 a;while(cin>>a)I.push_back(a);
  #pragma omp parallel for schedule(dynamic,1)
  for(size_t i=0;i<I.size();i++){WR s;s.g.seed(99+i);Q q=unq(I[i]);int d=qdist(q);s.full(q,17);vector<int> ms;for(int y=0;y<6561;y++)if(!s.in[y])ms.push_back(y);if(ms.empty())abort();for(int k=0;k<2;k++){int t[8];V3 v{0,0};int y=ms[s.g()%ms.size()];for(int j=0;j<8;j++){t[j]=y%3;y/=3;if(t[j]==1)v.a|=1<<j;if(t[j]==2)v.b|=1<<j;}s.tgt=v;bool ok=false;
      for(int r=0;r<200000&&!ok;r++){s.w.clear();s.nodes=0;s.lim=3000;ok=s.go3(q,I[i],d,18,Sp(),-1);}
      #pragma omp critical
      {printf("%d",q.z);for(int x:q.c)printf(" %d",x);for(int x:q.g)printf(" %d",x);for(int x:t)printf(" %d",x);printf(" |");if(!ok)printf(" NONE");else for(int m:s.best)printf(" %c%d",mv[m].f,mv[m].k);puts("");fflush(stdout);}}}}
