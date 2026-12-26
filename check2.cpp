// Independent check, written without core.h / dist.h: plain indices, plain breadth-first search, explicit 28 turns, explicit twists.
// Reads tables.txt only (the turn tables written by gen.py from the geometric model).
// check2 list FILE : for each untwisted index line "z cperm gperm" find all twists reachable in <= L turns, no span argument.
#include <bits/stdc++.h>
#include <omp.h>
#include <sys/mman.h>
using namespace std;typedef unsigned char B;typedef unsigned long u64;typedef array<B,8> P;
struct M{char f;int k;P c,g,t;array<B,24> z;};vector<M> mv;
int rnk(const P&a){static const int F[8]={5040,720,120,24,6,2,1,1};int r=0;unsigned used=0;for(int i=0;i<8;i++){r+=F[i]*(a[i]-__builtin_popcount(used&((1u<<a[i])-1)));used|=1u<<a[i];}return r;}
vector<P> ps;int parr[40320];vector<int> half(40320),ev[2];
int cm[28][40320],gm[28][40320];B*tab;u64 N=24ul*40320*20160;
int get(u64 i){return tab[i>>2]>>(2*(i&3))&3;}
bool setv(u64 i,int v){B*p=tab+(i>>2);int s=2*(i&3);B o=__atomic_load_n(p,__ATOMIC_RELAXED);while(1){if((o>>s&3)!=3)return false;B n=(o&~(3<<s))|(v<<s);if(__atomic_compare_exchange_n(p,&o,n,true,__ATOMIC_RELAXED,__ATOMIC_RELAXED))return true;}}
u64 ix(int z,int c,int g){return((u64)z*40320+c)*20160+half[g];}
struct St{int z,c,g;};
int main(int argc,char**av){string file=av[1];int L=atoi(av[2]);ifstream f("tables.txt");string l;while(getline(f,l)){istringstream s(l);M m;s>>m.f>>m.k;int v;for(auto&x:m.c){s>>v;x=v;}for(auto&x:m.g){s>>v;x=v;}for(auto&x:m.t){s>>v;x=v;}for(auto&x:m.z){s>>v;x=v;}mv.push_back(m);}
  P a;iota(a.begin(),a.end(),0);do{int i=ps.size();int o=0;for(int x=0;x<8;x++)for(int y=x+1;y<8;y++)o^=a[y]<a[x];parr[i]=o;half[i]=ev[o].size();ev[o].push_back(i);ps.push_back(a);}while(next_permutation(a.begin(),a.end()));
  for(int m=0;m<28;m++)for(int i=0;i<40320;i++){P c,g;for(int x=0;x<8;x++){c[x]=mv[m].c[ps[i][x]];g[x]=mv[m].g[ps[i][x]];}cm[m][i]=rnk(c);gm[m][i]=rnk(g);}
  vector<int> q;for(int m=0;m<28;m++)if(mv[m].f=='U'||mv[m].f=='D'||mv[m].k<4)q.push_back(m);
  tab=(B*)mmap(0,N/4,3,MAP_PRIVATE|MAP_ANONYMOUS,-1,0);madvise(tab,N/4,MADV_HUGEPAGE);memset(tab,255,N/4);setv(0,0);
  for(int d=0;;d++){u64 n=0;
    // frontier value d%3; past the middle scan unseen states backwards instead
    bool back=d>=13;
    #pragma omp parallel for reduction(+:n) schedule(dynamic,64)
    for(int r=0;r<24*40320;r++){int z=r/40320,c=r%40320;for(int h=0;h<20160;h++){u64 i=(u64)r*20160+h;int v=get(i);
        if(!back&&v==d%3){ // distance d or d-3k: only d has unseen neighbours that matter; older ones have none
          int g=ev[parr[c]][h];for(int m:q)n+=setv(ix(mv[m].z[z],cm[m][c],gm[m][g]),(d+1)%3);}
        else if(back&&v==3){int g=ev[parr[c]][h];for(int m:q)if(get(ix(mv[m].z[z],cm[m][c],gm[m][g]))==d%3){ // neighbour at d or d-3; d-3 is impossible for an unseen state
            n+=setv(i,(d+1)%3);break;}}}}
    printf("%d %lu\n",d+1,n);fflush(stdout);if(!n)break;}
  ifstream in(file);St s;vector<St> S;{int z;while(in>>z){P c,g;int v;for(auto&x:c){in>>v;x=v;}for(auto&x:g){in>>v;x=v;}S.push_back({z,rnk(c),rnk(g)});}}
  int p3[8]={1,3,9,27,81,243,729,2187};map<int,int> H;
  #pragma omp parallel for schedule(dynamic,1)
  for(size_t i=0;i<S.size();i++){ // walk back from (position, twist 0 on every piece); collect accumulated twist per piece at the solved position
    auto near=[&](St a){int d=0;while(ix(a.z,a.c,a.g)!=0){int t=get(ix(a.z,a.c,a.g));for(int m:q){St b{mv[m].z[a.z],cm[m][a.c],gm[m][a.g]};if(get(ix(b.z,b.c,b.g))==(t+2)%3){a=b;break;}}d++;}return d;};
    map<array<int,3>,bitset<6561>> cur;int d0=near(S[i]);cur[{S[i].z,S[i].c,S[i].g}][0]=1;map<array<int,3>,int> D;D[{S[i].z,S[i].c,S[i].g}]=d0;bitset<6561> res;
    for(int r=L;r>=0;r--){map<array<int,3>,bitset<6561>> nx;map<array<int,3>,int> E;auto it=cur.find({0,0,0});if(it!=cur.end())res|=it->second;if(r==0||res.count()==6561)break;
      for(auto&kv:cur){auto k=kv.first;int d=D[k],t=get(ix(k[0],k[1],k[2]));const P&g=ps[k[2]];
        for(int m=0;m<28;m++){array<int,3> b{mv[m].z[k[0]],cm[m][k[1]],gm[m][k[2]]};int u=get(ix(b[0],b[1],b[2]));int e=u==t?d:u==(t+1)%3?d+1:d-1;if(e>r-1)continue;
          bitset<6561>&o=nx[b];E[b]=e;int ad[8];for(int x=0;x<8;x++)ad[x]=mv[m].t[g[x]];
          for(int w=kv.second._Find_first();w<6561;w=kv.second._Find_next(w)){int y=0;for(int x=0;x<8;x++)y+=(w/p3[x]%3+ad[x])%3*p3[x];o[y]=1;}}}
      cur.swap(nx);D.swap(E);}
    #pragma omp critical
    {H[6561-res.count()]++;if(res.count()<6561)printf("position %zu depth %d missing %zu\n",i,d0,6561-res.count());fflush(stdout);}}
  for(auto&x:H)printf("missing %d: %d positions\n",x.first,x.second);}
