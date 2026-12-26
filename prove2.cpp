// Complete proof that every position is within 17 turns except those listed in fail17.txt, which are then tested at 18.
// Fact used: if all twists of q are solved within n turns, all twists of every neighbour q*m are solved within n+1.
// Each seed is decided by an exact search (solver.h) and marked with its 32 symmetric and inverse images.
#include "rsolve.h"
#include "sym.h"
static void mark(u8*a,Q q){for(int i=0;i<2;i++){for(int s=0;s<16;s++){u64 k=qidx(sapp(s,q));u8 bt=1<<(k&7);if(!(a[k>>3]&bt))__atomic_fetch_or(&a[k>>3],bt,__ATOMIC_RELAXED);}q=qinv(q);}}
static bool tst(const u8*a,u64 k){return a[k>>3]>>(k&7)&1;}
static void save(const u8*a,const char*n){FILE*f=fopen(n,"wb");if(!f||fwrite(a,1,NB,f)!=NB){perror(n);exit(1);}fclose(f);}
int main(int c,char**v){double A=atof(v[1]),B=atof(v[2]),C=atof(v[3]);int rB=atoi(v[5]);init();quotient();disttab();initsym();double t0=omp_get_wtime();
  u8*cur=alloc(NB),*x=alloc(NB),*y=alloc(NB);const u64 NQ=NB*8;
  auto seeds=[&](int L,double secs,int steps,const u8*cov){u64 tried=0,good=0,lims=0;double t1=omp_get_wtime();
    #pragma omp parallel reduction(+:tried,good,lims)
    {Solver s;mt19937_64 rng(1000*omp_get_thread_num()+(u64)(t1*1e3));while(omp_get_wtime()-t1<secs){u64 i=rng()%NQ;
        if(cov){u64 b=i>>3;int g=0;while(cov[b]==255&&g++<20000000)b=b+1==NB?0:b+1;if(cov[b]==255)break;do i=b*8+rng()%8;while(tst(cov,i));}
        Q u=unq(i);for(int tr=0;tr<6;tr++){Q q=u;for(int k=0;k<steps;k++)q=app(q,QM[rng()%12]);
          if(tst(cur,qidx(q))){if(cov)continue;break;}{int w=m3(qidx(q));if(L==14?w!=2:L==15?w==1:w==2)continue;}tried++;int r=s.full(q,L,4000);if(r==1){good++;mark(cur,q);break;}lims+=r<0;if(!cov)break;}}}
    printf("  L=%d tried %lu full %lu undecided %lu\n",L,tried,good,lims);};
  auto rep=[&](const char*s,const u8*a){u64 k=count(a);printf("%s uncovered %lu  [%.0fs]\n",s,NQ-k,omp_get_wtime()-t0);fflush(stdout);return NQ-k;};
  // S15.bin holds the closed set of positions proven full at 15 so far (seeds of prove.cpp)
  {FILE*f=fopen("S15.bin","rb");if(!f||fread(cur,1,NB,f)!=NB){puts("S15");return 1;}fclose(f);}
  rep("S15 loaded",cur);expand(cur,x);expand(x,y);rep("covered at 17:",y);expand(y,x);
  {u64 left=rep("covered at 18:",x);if(v[4][0]=='e'){ // direct test at 18 of what is left
    vector<u64> rem;for(u64 b=0;b<NB;b++)if(x[b]!=255)for(int e=0;e<8;e++)if(!(x[b]>>e&1))rem.push_back(b*8+e);u64 t=0,bad=0;
    #pragma omp parallel
    {R s;s.g.seed(omp_get_thread_num()+1);
    #pragma omp for schedule(dynamic,64) reduction(+:t,bad)
    for(size_t i=0;i<rem.size();i++){if(i%100000==0){printf("at %zu of %zu\n",i,rem.size());fflush(stdout);}if(tst(x,rem[i])||tst(y,rem[i]))continue;Q q=unq(rem[i]);t++;int d0=qdist(q);bool ok=s.fullr(q,18,20,3000)||s.fullr(q,18,2000,20000);
      if(ok)mark(x,q);else{bad++;mark(y,q);
        #pragma omp critical
        {printf("OPEN18 %lu depth %d\n",rem[i],d0);fflush(stdout);}}}}
    printf("left %lu, exact tests at 18: %lu, failures %lu\n",left,t,bad);rep("AFTER TESTS covered at 18:",x);printf("PHASE18 DONE\n");fflush(stdout);if(v[4][1]=='x')return 0;}}
  for(int r=0;r<rB;r++){memset(x,0,NB);swap(cur,x);seeds(14,B,3,y);swap(cur,x); // seeds go to the empty map
    #pragma omp parallel for schedule(dynamic,256)
    for(int q=0;q<NR;q++){int z=q/NC,cc=q%NC;Acc A;load(A,cur+(u64)q*ROW);for(int i=0;i<12;i++)apply(A,QT[i],par[cc],x+(u64)(QT[i].zi[z]*NC+QT[i].ci[cc])*ROW);store(A,cur+(u64)q*ROW);}
    expand(cur,x);expand(x,y);u64 l=rep("covered at 17:",y);save(cur,"S15.bin");if(l<(u64)C)break;}
  swap(cur,x);expand(x,cur);
  swap(cur,y);save(cur,"S17.bin");
  // direct exact test of everything still uncovered, one representative per orbit
  munmap(x,NB);u64 tested=0;vector<Q> fail;vector<u64> rem;for(u64 b=0;b<NB;b++)if(cur[b]!=255)for(int e=0;e<8;e++)if(!(cur[b]>>e&1))rem.push_back(b*8+e);
  printf("direct tests for %zu positions\n",rem.size());fflush(stdout);double tl=omp_get_wtime();
  #pragma omp parallel
  {Solver s;
  #pragma omp for schedule(dynamic,64) reduction(+:tested)
  for(size_t i=0;i<rem.size();i++){if(tst(cur,rem[i]))continue;Q q=unq(rem[i]);tested++;int r=s.full(q,17);if(r==1){mark(cur,q);continue;}
    int miss=6561-s.n,r8=s.full(q,18);
    #pragma omp critical
    {fail.push_back(q);printf("FAIL17 idx %lu depth %d missing %d twists; within 18: %s\n",rem[i],s.dq,miss,r8==1?"all":"NO");fflush(stdout);}}}
  printf("tested %lu, unique failures %zu, %.0fs\n",tested,fail.size(),omp_get_wtime()-tl);
  memset(y,0,NB);for(auto&q:fail){mark(y,q);mark(cur,q);}printf("failing untwisted positions with images %lu, uncovered at end %lu, total %.0fs\nDONE\n",count(y),NQ-count(cur),omp_get_wtime()-t0);}
