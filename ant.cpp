// For every untwisted position at quotient depth DEPTH: does a word of length <= L with full twist span exist?
// If not, the exact set of reachable twists is the union of the spans of all words of length <= L.
#include "dist.h"
int main(int c,char**v){int DE=atoi(v[1]),L=atoi(v[2]);init();quotient();disttab();
  vector<u64> A;{ // elements at depth DE: same residue and no neighbour further/nearer test needed only for the last level
    ifstream f("depth"+to_string(DE)+".idx",ios::binary);u64 x;while(f.read((char*)&x,8))A.push_back(x);}
  if(A.empty()){u8*a=alloc(NB),*b=alloc(NB);a[idq()>>3]|=1<<(idq()&7);for(int d=1;d<=DE;d++){expand(a,b);swap(a,b);}u64*x=(u64*)a,*y=(u64*)b;for(u64 i=0;i<NB/8;i++){u64 w=x[i]&~y[i];while(w){A.push_back(i*64+__builtin_ctzll(w));w&=w-1;}}munmap(a,NB);munmap(b,NB);
    ofstream f("depth"+to_string(DE)+".idx",ios::binary);f.write((char*)A.data(),A.size()*8);}
  printf("%zu positions at depth %d\n",A.size(),DE);fflush(stdout);
  u64 full=0,bad=0,nodes=0;map<int,u64> miss;double t0=omp_get_wtime();
  #pragma omp parallel for schedule(dynamic,4) reduction(+:full,bad,nodes)
  for(size_t i=0;i<A.size();i++){ Q q=unq(A[i]);if(qidx(q)!=A[i])abort();bool ok=false;vector<Sp> ends;
    unordered_set<string> seen;
    // descend: h at distance d, r turns left, span so far
    function<void(const Q&,int,int,const Sp&,int)> go=[&](const Q&h,int d,int r,const Sp&s,int nx){ if(ok)return;nodes++;
      if(s.n==8){ok=true;return;} if(d==0&&r==0){ends.push_back(s);return;} if(d==0)ends.push_back(s); if(r==0)return;
      u64 hi=qidx(h);auto k=s.key();string key((char*)&hi,8);key.append((char*)k.data(),16);key.push_back(r);key.push_back(nx<0?0:mv[nx].f);if(!seen.insert(key).second)return;
      int t=m3(hi);
      for(int m:QM){if(nx>=0&&(mv[m].f==mv[nx].f||(mv[m].f=='D'&&mv[nx].f=='U')))continue;Q g=app(h,m);int u=m3(qidx(g));int e=u==t?d:u==(t+1)%3?d+1:d-1;if(e>r-1)continue;
        Sp s2=s;if(mv[m].f=='F'||mv[m].f=='R')s2.ins(slicev(h,m));go(g,e,r-1,s2,m);if(ok)return;}
      if(d<=r-1)for(char f:{'F','R'})if(nx<0||mv[nx].f!=f){int m=-1;for(int j=0;j<28;j++)if(mv[j].f==f&&mv[j].k==1)m=j;int m4=m+3;Sp s2=s;if(s2.ins(slicev(h,m)))go(h,d,r-1,s2,m4);if(ok)return;}
    };
    go(q,DE,L,Sp(),-1);
    if(ok){full++;continue;}
    // exact union
    vector<char> in(6561,0);int n=0;set<array<u64,2>> ks;for(auto&s:ends)if(ks.insert(s.key()).second){int N=1;for(int j=0;j<s.n;j++)N*=3;for(int x=0;x<N;x++){V3 w{0,0};int y=x;for(int j=0;j<s.n;j++,y/=3){if(y%3==1)w=add(w,s.r[j]);if(y%3==2)w=add(w,neg(s.r[j]));}int id=0,p=1;for(int j=0;j<8;j++,p*=3)id+=p*((w.a>>j&1)+2*(w.b>>j&1));n+=!in[id];in[id]=1;}}
    #pragma omp critical
    {bad+=n<6561;miss[6561-n]++;if(n<6561&&bad<20){printf("missing %d twists, idx %lu, spaces %zu\n",6561-n,A[i],ks.size());fflush(stdout);}}
    if(n==6561)full++;
  }
  printf("full %lu not full %lu nodes %lu time %.1f\n",full,bad,nodes,omp_get_wtime()-t0);for(auto&x:miss)printf("missing %d: %lu\n",x.first,x.second);}
