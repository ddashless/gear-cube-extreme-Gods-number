# Gear Cube Extreme model. Pieces: 8 corners, 8 gear edges x 3 twist points, 6 centres, 4 normal edges x 2 stickers.
# Side turn F = F layer half turn, S slice quarter turn, B layer still.
import itertools
from sympy.combinatorics import Permutation, PermutationGroup
C=[(x,y,z) for x in(1,-1) for y in(1,-1) for z in(1,-1)]
G=[(x,y,z) for y in(1,-1) for x,z in((0,1),(1,0),(0,-1),(-1,0))]
X=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
E=[(1,0,1),(-1,0,1),(1,0,-1),(-1,0,-1)]
pts=[('c',p,0) for p in C]+[('g',p,t) for p in G for t in range(3)]+[('x',p,0) for p in X]+[('e',p,a) for p in E for a in(0,2)]
idx={p:i for i,p in enumerate(pts)}
def rot(v,ax,n): # clockwise quarter turns seen from the +axis end
    v=list(v);a,b=(ax+1)%3,(ax+2)%3
    for _ in range(n%4): v[a],v[b]=v[b],-v[a]
    return tuple(v)
def mv(ax,side,outer,mid,tw):
    out=[]
    for k,p,t in pts:
        n=outer if p[ax]==side else mid if p[ax]==0 else 0
        n*=side
        q=rot(p,ax,n)
        if k=='g' and p[ax]==0: t=(t+tw)%3
        if k=='e' and n%2: raise SystemExit('bad')if 0 else None
        if k=='e': pass
        out.append(idx[(k,q,t)])
    return Permutation(out)
F=mv(2,1,2,1,1);R=mv(0,1,2,1,1)
def ud(side):
    out=[]
    for k,p,t in pts:
        out.append(idx[(k,rot(p,1,side) if p[1]==side else p,t)])
    return Permutation(out)
U,D=ud(1),ud(-1)
if __name__=='__main__':
    g=PermutationGroup([F,R,U,D])
    print(g.order(), 127994801356800, F.order(),R.order(),(U*D).order())
    # sequences up to commuting moves: metric a: side half turn=1. metric b: any power of a side turn=1
    def ser(f,N): # count per length: total T, by last syllable type
        n=[1]; last={k:[0] for k in f}
        for L in range(1,N+1):
            tot=0;nl={}
            for k,a in f.items():
                nl[k]=sum(a[j]*(n[L-j]-last[k][L-j]) for j in range(1,min(L,len(a)-1)+1)); tot+=nl[k]
            for k in f:last[k].append(nl[k])
            n.append(tot)
        return n
    side=[0]+[2]*5+[1]; full=[0,11]; u=[0,6,9]; q=[0,4,6,4,1]  # U^2 as 2 turns
    for name,s,v in(('a side half turn=1, U2=1',side,u),('b any side turn=1',full,u),('c side half=1,U quarter',side,q)):
        n=ser({'F':s,'R':s,'V':v},24);c=0
        for L,x in enumerate(n):
            c+=x
            if L>8 and .001<c/g.order()<1e3: print(name,L,x,'cum ratio %.4f'%(c/g.order()))
