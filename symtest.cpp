#include "solver.h"
#include "sym.h"
int main(){init();quotient();disttab();initsym();mt19937_64 rng(3);int bad=0;vector<Q> qs;for(int i=0;i<2000;i++){Q q=unq(rng()%(NB*8));int d=qdist(q);for(int s=0;s<16;s++)bad+=qdist(sapp(s,q))!=d;bad+=qdist(qinv(q))!=d;}
 printf("distance mismatches %d\n",bad);
 // reachable-twist counts must agree too
 int b2=0;
 #pragma omp parallel for schedule(dynamic,1) reduction(+:b2)
 for(int i=0;i<60;i++){mt19937_64 g(i);Q q=unq(g()%(NB*8));Solver S;S.full(q,14);int n=S.n;for(int s=1;s<16;s+=4){S.full(sapp(s,q),14);b2+=S.n!=n;}S.full(qinv(q),14);b2+=S.n!=n;}
 printf("twist count mismatches %d\n",b2);}
