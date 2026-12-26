#pragma once
#include "dist.h"
struct SY{int det;P8 ci,gi_;int z[24];P8 c2[24],g2[24];};static vector<SY> sym;static u8 zinv[24];
static void initsym(){ifstream f("sym.txt");for(int s=0;s<16;s++){SY y;int v;P8 a,b;f>>y.det;for(auto&x:a){f>>v;x=v;}for(auto&x:b){f>>v;x=v;}y.ci=inv8(a);y.gi_=inv8(b);
    for(int z=0;z<24;z++){f>>y.z[z];for(auto&x:y.c2[z]){f>>v;x=v;}for(auto&x:y.g2[z]){f>>v;x=v;}}sym.push_back(y);}if(!f)abort();
  map<int,vector<int>> path;path[0]={};deque<int>dq{0};while(!dq.empty()){int z=dq.front();dq.pop_front();for(int m:QM){int y=mv[m].z[z];if(!path.count(y)){path[y]=path[z];path[y].push_back(m);dq.push_back(y);}}}
  for(auto&P:path){int z=0;for(int i=(int)P.second.size()-1;i>=0;i--){auto&M=mv[P.second[i]];int m2=-1;for(int m:QM)if(mv[m].f==M.f&&(mv[m].k+M.k)%4==0)m2=m;z=mv[m2].z[z];}zinv[P.first]=z;}}
static Q sapp(int s,const Q&q){auto&y=sym[s];return{y.z[q.z],mul(mul(y.ci,q.c),y.c2[q.z]),mul(mul(y.gi_,q.g),y.g2[q.z])};}
static Q qinv(const Q&q){return{zinv[q.z],inv8(q.c),inv8(q.g)};}
// close a bitmap under the 16 symmetries and inversion
static void symclose(u8*a,u8*b){memset(b,0,NB);
  #pragma omp parallel for schedule(dynamic,64)
  for(int r=0;r<NR;r++)for(int j=0;j<ROW;j++){u8 x=a[(u64)r*ROW+j];while(x){int e=__builtin_ctz(x);x&=x-1;Q q=unq(((u64)r*ROW+j)*8+e);
    for(int i=0;i<2;i++){for(int s=0;s<16;s++){u64 k=qidx(sapp(s,q));u8 bt=1<<(k&7);if(!(b[k>>3]&bt))__atomic_fetch_or(&b[k>>3],bt,__ATOMIC_RELAXED);}q=qinv(q);}}}}
