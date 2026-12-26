# Units = (gear twists by position t, centre/edge arrangement z). Symmetry orbits under the 16 symmetries fixing the E layer.
import numpy as np, itertools
from collections import Counter,deque
rows=[l.split() for l in open('tables.txt')]
mv=[(r[0],int(r[1]),np.array(r[2:10],int),np.array(r[10:18],int),np.array(r[18:26],int),np.array(r[26:50],int)) for r in rows]
w3=3**np.arange(8)
T=(np.arange(6561)[:,None]//w3)%3
def tmove(m): # new twist index after appending m
    n=np.zeros_like(T); n[:,m[3]]=(T+m[4])%3; return n@w3
tm=[tmove(m) for m in mv]
def bfs(cost):
    d=np.full(6561,99);d[0]=0;
    while 1:
        e=d.copy()
        for m,t in zip(mv,tm): np.minimum.at(e,t,d+cost(m))
        if (e==d).all():return d
        d=e
db=bfs(lambda m:1); da=bfs(lambda m:min(m[1],12-m[1]) if m[0] in'FR' else 1)
print('b',sorted(Counter(db).items()));print('a',sorted(Counter(da).items()))
# symmetry, using the geometry of model.py
from model import G,X,E,rot
import model
g0=[[1,0,0],[0,1,0],[0,0,1]]
sy=[]
for px in (0,1):
  for sx,s_y,sz in itertools.product((1,-1),repeat=3):
    f=(lambda v,px=px,a=sx,b=s_y,c=sz:((v[2] if px else v[0])*a,v[1]*b,(v[0] if px else v[2])*c))
    det=sx*s_y*sz*(-1 if px else 1); sy.append((f,det))
# centre state z as map home position -> position for centres and E edges (edge as ordered pair of facelets)
def mvgeo(ax): # F: ax=2, R: ax=0
    cen=lambda v:rot(v,ax,1) if v[ax]==0 else v
    def fac(e): # e=(corner-ish position, facelet direction)
        p,d=e; return (rot(p,ax,2),rot(d,ax,2)) if p[ax]==1 else e
    return cen,fac
facelets=[(p,d) for p in E for d in ((p[0],0,0),(0,0,p[2]))]
st0=(tuple(X),tuple(facelets)); 
# same numbering as gen.py: rebuild through centre permutation
from model import F,R,idx,pts
from collections import deque as dq
gx=[[X.index(pts[P.array_form[idx[('x',p,0)]]][1]) for p in X] for P in(F,R)]
Z={tuple(range(6)):0};q=dq(Z);full={0:st0}
while q:
    a=q.popleft();za=Z[a]
    for m,ax in zip(gx,(2,0)):
        b=tuple(m[v] for v in a); cen,fac=mvgeo(ax)
        s=(tuple(cen(v) for v in full[za][0]),tuple(fac(e) for e in full[za][1]))
        if b not in Z:Z[b]=len(Z);full[Z[b]]=s;q.append(b)
        else: assert full[Z[b]]==s or print('E edges not fixed by centres')
rev={v:k for k,v in full.items()}
rots=[s for s in sy if s[1]==1]
mp=np.zeros((16,24,6561),int)
BL=E.index((-1,0,-1))*2
for si,(f,det) in enumerate(sy):
  for z in range(24):
    cen=dict(zip(X,full[z][0]));fa=dict(zip(facelets,full[z][1]))
    # conjugate: home f(x) -> f(pos(x))
    c2={f(k):f(v) for k,v in cen.items()};e2={(f(k[0]),f(k[1])):(f(v[0]),f(v[1])) for k,v in fa.items()}
    ok=[r for r,_ in rots if (lambda v:(r(v[0]),r(v[1])))(e2[facelets[BL]])==facelets[BL]]
    assert len(ok)==1; r=ok[0]
    z2=rev[(tuple(r(c2[x]) for x in X),tuple((r(e2[k][0]),r(e2[k][1])) for k in facelets))]
    pm=[G.index(r(f(p))) for p in G]
    n=np.zeros_like(T);n[:,pm]=(T*det)%3
    mp[si,z]=z2*6561+n@w3
u=mp.reshape(16,-1); rep=u.min(0); reps=np.flatnonzero(rep==np.arange(24*6561))
assert (u.max(0)<24*6561).all() and all(len(np.unique(x))==24*6561 for x in u)
size=np.bincount(rep,minlength=24*6561)[reps]
# distances of units must be invariant
def ubfs():
    d=np.full((24,6561),99);d[0,0]=0
    while 1:
        e=d.copy()
        for m,t in zip(mv,tm):
            for z in range(24): np.minimum.at(e[m[5][z]],t,d[z]+1)
        if (e==d).all():return d.ravel()
        d=e
du=ubfs(); assert all((du[x]==du).all() for x in u)
print('units',len(reps),'sum',size.sum(),'unit depth',sorted(Counter(du).items()),'reps by twist depth',sorted(Counter(db[reps%6561]).items()))
np.savetxt('reps.txt',np.c_[reps//6561,reps%6561,size,db[reps%6561]],fmt='%d')
with open('sym.txt','w') as fo:
  for si,(f,det) in enumerate(sy):
    print(det,*[C_.index(f(p)) for C_ in (model.C,) for p in C_],*[G.index(f(p)) for p in G],file=fo)
    for z in range(24):
      fa=dict(zip(facelets,full[z][1]));e2={(f(k[0]),f(k[1])):(f(v[0]),f(v[1])) for k,v in fa.items()}
      r=[r for r,_ in rots if (lambda v:(r(v[0]),r(v[1])))(e2[facelets[BL]])==facelets[BL]][0]
      print(mp[si,z,0]//6561,*[model.C.index(r(f(p))) for p in model.C],*[G.index(r(f(p))) for p in G],file=fo)
