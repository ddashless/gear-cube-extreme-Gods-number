// Gear Cube Extreme, untwisted quotient Q: rows (centre z, corner perm c), 20160 gear perms of matching parity per row.
// Gear perm = s, then translation e (AGL(3,2) = 168 x 8), then coset representative r_j. Products read left to right.
#pragma once
#include <bits/stdc++.h>
#include <immintrin.h>
#include <sys/mman.h>
#include <omp.h>
using namespace std;
typedef uint8_t u8; typedef uint16_t u16; typedef uint32_t u32; typedef uint64_t u64;
typedef array<u8,8> P8;
const int ROW=2520, NC=40320, NR=24*NC; const u64 NB=(u64)NR*ROW;
struct Move{ char f; int k; P8 c,g; u8 t[8]; u8 z[24]; };
vector<Move> mv;
static P8 mul(const P8&a,const P8&b){P8 r;for(int i=0;i<8;i++)r[i]=b[a[i]];return r;}
static P8 inv8(const P8&a){P8 r;for(int i=0;i<8;i++)r[a[i]]=i;return r;}
static int rk(const P8&a){int r=0;for(int i=0;i<8;i++){int n=0;for(int j=i+1;j<8;j++)n+=a[j]<a[i];r=r*(8-i)+n;}return r;}
static P8 unrk(int r){int d[8];for(int i=7;i>=0;i--){d[i]=r%(8-i);r/=8-i;}P8 a;int u=0;for(int i=0;i<8;i++){int k=d[i];for(int v=0;v<8;v++)if(!(u>>v&1)&&k--==0){a[i]=v;u|=1<<v;break;}}return a;}
static int odd(const P8&a){int n=0;for(int i=0;i<8;i++)for(int j=i+1;j<8;j++)n+=a[j]<a[i];return n&1;}
P8 S[168],Rj[30],PC[NC]; u8 smul[168][256]; u8 par[NC];
struct GI{u8 j,s,e;}; GI gi[NC];           // rank -> index
static void init(){
  ifstream f("tables.txt");string l;while(getline(f,l)){stringstream s(l);Move m;s>>m.f>>m.k;int v;for(auto&x:m.c){s>>v;x=v;}for(auto&x:m.g){s>>v;x=v;}for(auto&x:m.t){s>>v;x=v;}for(auto&x:m.z){s>>v;x=v;}mv.push_back(m);}
  if(mv.size()!=28){puts("tables");exit(1);}
  for(int i=0;i<NC;i++){PC[i]=unrk(i);par[i]=odd(PC[i]);if(rk(PC[i])!=i)abort();}
  int n=0;for(int a=1;a<8;a++)for(int b=1;b<8;b++)for(int c=1;c<8;c++){if(a==b||c==a||c==b||c==(a^b))continue;P8 p;for(int x=0;x<8;x++)p[x]=(x&1?a:0)^(x&2?b:0)^(x&4?c:0);S[n++]=p;}
  if(n!=168)abort();
  map<P8,int> si;for(int i=0;i<168;i++)si[S[i]]=i;
  for(int a=0;a<168;a++)for(int b=0;b<256;b++)smul[a][b]=0;
  for(int a=0;a<168;a++)for(int b=0;b<168;b++)smul[a][b]=si[mul(S[a],S[b])];
  vector<char> seen(NC,0);int cnt[2]={0,0};
  for(int i=0;i<NC;i++)if(!seen[i]){int o=par[i],j=o*15+cnt[o]++;Rj[j]=PC[i];
    for(int s=0;s<168;s++)for(int e=0;e<8;e++){P8 k;for(int x=0;x<8;x++)k[x]=S[s][x]^e;int r=rk(mul(k,PC[i]));if(seen[r])abort();seen[r]=1;gi[r]={(u8)j,(u8)s,(u8)e};}}
  if(cnt[0]!=15||cnt[1]!=15)abort();
}
// A translate "target(q) |= source(q p^-1)"
struct Tr{ u16 ci[NC]; u8 zi[24]; u8 jj[30]; u8 perm[30][192]; u64 mat[30]; };
static void mkgear(Tr&T,const P8&g){ P8 gi_=inv8(g);
  for(int j=0;j<30;j++){GI x=gi[rk(mul(Rj[j],gi_))];T.jj[j]=x.j%15;for(int s=0;s<192;s++)T.perm[j][s]=s<168?smul[s][x.s]:0;
    u64 m=0;for(int i=0;i<8;i++)m|=(u64)(1u<<(S[x.s][i]^x.e))<<(8*(7-i));T.mat[j]=m;}}
struct Acc{ __m512i v[45]; };
static inline void apply(Acc&A,const Tr&T,int parity,const u8*src){ // src: source row
  const __m512i b63=_mm512_set1_epi8((char)128);
  for(int b=0;b<15;b++){int j=parity*15+b;/*target parity*/ const u8*q=src+168*T.jj[j];
    __m512i x=_mm512_loadu_si512(q),y=_mm512_loadu_si512(q+64),w=_mm512_maskz_loadu_epi8((1ull<<40)-1,q+128),M=_mm512_set1_epi64(T.mat[j]);
    for(int k=0;k<3;k++){__m512i ix=_mm512_loadu_si512(T.perm[j]+64*k);__mmask64 hi=_mm512_test_epi8_mask(ix,b63);
      __m512i r=_mm512_permutex2var_epi8(x,ix,y);r=_mm512_mask_permutexvar_epi8(r,hi,ix,w);
      A.v[b*3+k]=_mm512_or_si512(A.v[b*3+k],_mm512_gf2p8affine_epi64_epi8(r,M,0));}}
}
static const __mmask64 MK[3]={~0ull,~0ull,(1ull<<40)-1};
static inline void load(Acc&A,const u8*p){for(int b=0;b<15;b++)for(int k=0;k<3;k++)A.v[b*3+k]=_mm512_maskz_loadu_epi8(MK[k],p+168*b+64*k);}
static inline void store(const Acc&A,u8*p){for(int b=0;b<15;b++)for(int k=0;k<3;k++)_mm512_mask_storeu_epi8(p+168*b+64*k,MK[k],A.v[b*3+k]);}
static inline void zero(Acc&A){for(auto&v:A.v)v=_mm512_setzero_si512();}
static inline int cnt(const Acc&A){__m512i s=_mm512_setzero_si512();for(int i=0;i<45;i++)s=_mm512_add_epi64(s,_mm512_popcnt_epi64(_mm512_maskz_mov_epi8(MK[i%3],A.v[i])));return _mm512_reduce_add_epi64(s);}
static u8* alloc(u64 n){void*p=mmap(0,n,PROT_READ|PROT_WRITE,MAP_PRIVATE|MAP_ANONYMOUS|MAP_NORESERVE,-1,0);if(p==MAP_FAILED){perror("mmap");exit(1);}madvise(p,n,MADV_HUGEPAGE);return(u8*)p;}
static inline void prow(const u8*p){for(int i=0;i<ROW;i+=64)_mm_prefetch((const char*)p+i,_MM_HINT_T0);}
