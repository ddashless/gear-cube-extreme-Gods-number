# Writes tables.txt: every F^k,R^k,U^i,D^i as (corner perm, gear perm, centre index perm, twist inc per gear position)
from model import *
from collections import deque
cp=[idx[('c',p,0)] for p in C]; 
def parts(P):
    A=P.array_form
    c=[A[idx[('c',p,0)]] for p in C]
    gg=[pts[A[idx[('g',p,0)]]] for p in G]
    g=[G.index(x[1]) for x in gg]; t=[x[2] for x in gg]   # t[i]: twist added to gear leaving position i
    x=[X.index(pts[A[idx[('x',p,0)]]][1]) for p in X]
    return c,g,t,x
base={'F':F,'R':R,'U':U,'D':D}
Z={tuple(range(6)):0};q=deque([tuple(range(6))])
gx=[parts(F)[3],parts(R)[3]]
while q:
    a=q.popleft()
    for m in gx:
        b=tuple(m[v] for v in a)
        if b not in Z: Z[b]=len(Z);q.append(b)
assert len(Z)==24
zs=list(Z)
with open('tables.txt','w') as f:
    for n,k in (('F',12),('R',12),('U',4),('D',4)):
        for e in range(1,k):
            c,g,t,x=parts(base[n]**e)
            print(n,e,*c,*g,*t,*[Z[tuple(x[v] for v in z)] for z in zs],file=f)
