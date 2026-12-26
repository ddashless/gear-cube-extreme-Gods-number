// full(q,L): are all 6561 twists of untwisted position q reachable in <= L turns? Exact unless the node limit is hit (returns -1).
#pragma once
#include "dist.h"
#include <bitset>
struct Solver{
  struct K{u64 h;u64 a,b;u32 x;bool operator==(const K&o)const{return h==o.h&&a==o.a&&b==o.b&&x==o.x;}};
  struct H{size_t operator()(const K&k)const{u64 z=k.h*0x9E3779B97F4A7C15ull^k.a*0xC2B2AE3D27D4EB4Full^k.b*0x165667B19E3779F9ull^k.x*0x27D4EB2F165667C5ull;return z^(z>>29);}};
  unordered_set<K,H> seen;set<array<u64,2>> ks;u8 in[6561];int n;bool ok;u64 nodes,lim;int F4[2];int dq;
  Solver(){for(int j=0;j<28;j++){if(mv[j].f=='F'&&mv[j].k==4)F4[0]=j;if(mv[j].f=='R'&&mv[j].k==4)F4[1]=j;}}
  void addsp(const Sp&s){if(ok||!ks.insert(s.key()).second)return;static thread_local int id[6561];int m=1;id[0]=0;
    auto pl3=[&](int x,const int*dg){int r=0,p=1;for(int j=0;j<8;j++,p*=3){r+=(x%3+dg[j])%3*p;x/=3;}return r;};
    for(int i=0;i<s.n;i++){int g1[8],g2[8];for(int j=0;j<8;j++){g1[j]=(s.r[i].a>>j&1)+2*(s.r[i].b>>j&1);g2[j]=2*g1[j]%3;}for(int k=0;k<m;k++){id[m+k]=pl3(id[k],g1);id[2*m+k]=pl3(id[k],g2);}m*=3;}
    for(int k=0;k<m;k++){n+=!in[id[k]];in[id[k]]=1;} if(n==6561)ok=true;}
  void go(const Q&h,u64 hi,int d,int r,const Sp&s,int nx){ if(ok||nodes>lim)return;nodes++;
    if(s.n==8){ok=true;n=6561;return;} if(d==0)addsp(s); if(r==0||ok)return;
    auto k=s.key();if(!seen.insert({hi,k[0],k[1],(u32)(r*256+(nx<0?0:mv[nx].f))}).second)return;
    int t=m3(hi);struct C{int e,m;Q g;u64 gi;Sp s;};C cs[14];int nc=0;
    for(int m:QM){if(nx>=0&&(mv[m].f==mv[nx].f||(mv[m].f=='D'&&mv[nx].f=='U')))continue;Q g=app(h,m);u64 gi_=qidx(g);int u=m3(gi_);int e=u==t?d:u==(t+1)%3?d+1:d-1;if(e>r-1)continue;
      C&x=cs[nc++];x={e,m,g,gi_,s};if(mv[m].f=='F'||mv[m].f=='R')x.s.ins(slicev(h,m));}
    if(d<=r-1)for(int m:F4)if(nx<0||mv[nx].f!=mv[m].f){Sp s2=s;if(s2.ins(slicev(h,m)))cs[nc++]={d,m,h,hi,s2};}
    // prefer turns that add rank
    int o[14];for(int i=0;i<nc;i++)o[i]=i;stable_sort(o,o+nc,[&](int a,int b){return cs[a].s.n>cs[b].s.n;});
    for(int i=0;i<nc&&!ok;i++){C&x=cs[o[i]];go(x.g,x.gi,x.e,r-1,x.s,x.m);} }
  int full(const Q&q,int L,u64 limit=~0ull){seen.clear();ks.clear();memset(in,0,6561);n=0;ok=false;nodes=0;lim=limit;dq=qdist(q);if(dq<=L)go(q,qidx(q),dq,L,Sp(),-1);return ok?1:nodes>lim?-1:0;}
};
