// Exact Q distance table, two bitplanes holding distance mod 3 (metric b), plus list of elements at a chosen depth.
#pragma once
#include "core.h"
static u8 *pl[2]; vector<Tr> QT; vector<int> QM; // the 12 quotient turns and their index in mv
static void quotient(){for(int i=0;i<28;i++){auto&m=mv[i];if((m.f=='F'||m.f=='R')&&m.k>3)continue;Tr t;mkgear(t,m.g);P8 ic=inv8(m.c);for(int r=0;r<NC;r++)t.ci[r]=rk(mul(PC[r],ic));for(int z=0;z<24;z++)t.zi[m.z[z]]=z;QT.push_back(t);QM.push_back(i);}}
static void expand(const u8*a,u8*b){ // b = a and all right neighbours
  #pragma omp parallel for schedule(dynamic,256)
  for(int r=0;r<NR;r++){int z=r/NC,cc=r%NC;Acc A;load(A,a+(u64)r*ROW);const u8*s[12];for(int i=0;i<12;i++){s[i]=a+(u64)(QT[i].zi[z]*NC+QT[i].ci[cc])*ROW;prow(s[i]);}
    for(int i=0;i<12;i++)apply(A,QT[i],par[cc],s[i]);store(A,b+(u64)r*ROW);}}
static u64 count(const u8*a){u64 n=0;
  #pragma omp parallel for reduction(+:n)
  for(u64 i=0;i<NB/8;i++)n+=__builtin_popcountll(((const u64*)a)[i]);return n;}
static u64 idq(){P8 id;iota(id.begin(),id.end(),0);GI g=gi[rk(id)];return ((u64)rk(id)*ROW+168*g.j+g.s)*8+g.e;}
static void disttab(){pl[0]=alloc(NB);pl[1]=alloc(NB);u8*a=alloc(NB),*b=alloc(NB);a[idq()>>3]|=1<<(idq()&7);u64 last=1;
  for(int d=1;;d++){expand(a,b);u64 n=0;u64*x=(u64*)a,*y=(u64*)b,*p=(u64*)pl[0],*q=(u64*)pl[1];
    #pragma omp parallel for reduction(+:n)
    for(u64 i=0;i<NB/8;i++){u64 w=y[i]&~x[i];n+=__builtin_popcountll(w);if(d%3==1)p[i]|=w;if(d%3==2)q[i]|=w;}
    if(!n)break;last=n;swap(a,b);}
  fprintf(stderr,"distance table ready, last level %lu\n",last);munmap(a,NB);munmap(b,NB);}
struct Q{int z;P8 c,g;};
static u64 qidx(const Q&q){GI x=gi[rk(q.g)];return((u64)(q.z*NC+rk(q.c))*ROW+168*(x.j%15)+x.s)*8+x.e;}
static Q unq(u64 i){Q q;int e=i&7;i>>=3;int b=i%ROW;i/=ROW;q.z=i/NC;q.c=PC[i%NC];P8 k;for(int x=0;x<8;x++)k[x]=S[b%168][x]^e;q.g=mul(k,Rj[par[i%NC]*15+b/168]);return q;}
static int m3(u64 i){return (pl[0][i>>3]>>(i&7)&1)+2*(pl[1][i>>3]>>(i&7)&1);}
static Q app(const Q&q,int m){return{mv[m].z[q.z],mul(q.c,mv[m].c),mul(q.g,mv[m].g)};}
static int qdist(Q q){int d=0;u64 id=idq();while(qidx(q)!=id){int t=m3(qidx(q));for(int m:QM){Q r=app(q,m);if(m3(qidx(r))==(t+2)%3){q=r;d++;break;}}}return d;}
// Subspaces of GF(3)^8 as reduced echelon rows; a vector is two 8-bit masks (ones, twos)
struct V3{u8 a,b;};static V3 add(V3 x,V3 y){u8 o=(x.a&~y.a&~y.b)|(y.a&~x.a&~x.b)|(x.b&y.b),t=(x.b&~y.a&~y.b)|(y.b&~x.a&~x.b)|(x.a&y.a);return{o,t};}
static V3 neg(V3 x){return{x.b,x.a};}
struct Sp{int n=0;V3 r[8];
  V3 red(V3 v)const{for(int i=0;i<n;i++){int p=__builtin_ctz(r[i].a|r[i].b);/*pivot coefficient is 1*/if(v.a>>p&1)v=add(v,neg(r[i]));else if(v.b>>p&1)v=add(v,r[i]);}return v;}
  bool ins(V3 v){v=red(v);if(!(v.a|v.b))return false;int p=__builtin_ctz(v.a|v.b);if(v.b>>p&1)v=neg(v);
    for(int i=0;i<n;i++){if(r[i].a>>p&1)r[i]=add(r[i],neg(v));else if(r[i].b>>p&1)r[i]=add(r[i],v);}
    int i=n++;while(i&&__builtin_ctz(r[i-1].a|r[i-1].b)>p){r[i]=r[i-1];i--;}r[i]=v;return true;}
  array<u64,2> key()const{array<u64,2>k{0,0};for(int i=0;i<n;i++)k[i/4]|=(u64)(r[i].a|r[i].b<<8)<<(16*(i%4));return k;}
};
// Gears twisted by a side turn. A quotient turn F^j stands for F^j, F^(j+4), F^(j+8), whose twists are 0,1,2 times this vector.
// The mask is read from the single half turn (k=1): F^3 itself has twist 0 mod 3.
static V3 slicev(const Q&q,int m){static const auto one=[]{array<int,2>a{};for(int j=0;j<28;j++)if(mv[j].k==1){if(mv[j].f=='F')a[0]=j;if(mv[j].f=='R')a[1]=j;}return a;}();
  const u8*t=mv[one[mv[m].f=='R']].t;u8 o=0;for(int x=0;x<8;x++)if(t[q.g[x]])o|=1<<x;return{o,0};}
