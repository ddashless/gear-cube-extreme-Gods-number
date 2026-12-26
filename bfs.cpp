#include "core.h"
// Exact breadth-first search of Q. METRIC a: a side turn by k half turns costs min |k|; b: any turn costs 1.
int main(int c,char**v){init();char M=v[1][0];
  vector<Tr> T; vector<int> cost;
  for(auto&m:mv){ if((m.f=='F'||m.f=='R')&&m.k>3)continue; Tr t;mkgear(t,m.g);P8 ic=inv8(m.c);for(int i=0;i<NC;i++)t.ci[i]=rk(mul(PC[i],ic));for(int z=0;z<24;z++)t.zi[m.z[z]]=z;
    T.push_back(t);cost.push_back(M=='a'&&(m.f=='F'||m.f=='R')&&m.k==2?2:1);}
  // metric a needs two previous levels; the turn by 2 is a product of two turns by 1, so dropping it is exact
  vector<Tr> U;for(size_t i=0;i<T.size();i++)if(cost[i]==1)U.push_back(T[i]);
  u8*a=alloc(NB),*b=alloc(NB); {P8 id;iota(id.begin(),id.end(),0);GI g=gi[rk(id)];int z0=0;if(par[rk(id)])abort();a[(u64)(z0*NC+rk(id))*ROW+168*g.j+g.s]|=1<<g.e;}
  u64 tot=1;printf("0 1 1\n");
  for(int d=1;;d++){double t0=omp_get_wtime();u64 n=0;
    #pragma omp parallel for reduction(+:n) schedule(dynamic,256)
    for(int r=0;r<NR;r++){int z=r/NC,cc=r%NC;Acc A;load(A,a+(u64)r*ROW);
      const u8*s[12];for(size_t i=0;i<U.size();i++){s[i]=a+(u64)(U[i].zi[z]*NC+U[i].ci[cc])*ROW;prow(s[i]);}
      for(size_t i=0;i<U.size();i++)apply(A,U[i],par[cc],s[i]);
      store(A,b+(u64)r*ROW);n+=cnt(A);}
    printf("%d %lu %lu  %.1fs\n",d,n-tot,n,omp_get_wtime()-t0);fflush(stdout);
    swap(a,b); if(n==tot)break; tot=n;
    if(c>2&&strchr(v[2],'a'+d)){string f="D"+to_string(d)+v[1]+".bin";FILE*o=fopen(f.c_str(),"wb");if(!o||fwrite(a,1,NB,o)!=NB){perror("write");return 1;}fclose(o);}
  }}
