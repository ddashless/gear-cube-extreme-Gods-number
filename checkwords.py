# Replays every word on the geometric model (sympy permutations), choosing the actual turn amounts.
from model import *
SHOW=len(__import__('sys').argv)>2
base={'F':F,'R':R,'U':U,'D':D}
pw={(f,k):base[f]**k for f in base for k in range(12)}
rows=[l.split() for l in open('tables.txt')]
zt={(r[0],int(r[1])):list(map(int,r[26:50])) for r in rows}
ok=0;mx=0
for l in open(__import__('sys').argv[1]):
    a,b=l.split('|');a=list(map(int,a.split()));z,c,g,t=a[0],a[1:9],a[9:17],a[17:25];w=[(x[0],int(x[1:])) for x in b.split()]
    # choose k in {j,j+4,j+8} for side turns by dynamic programming on the twist still to be added
    st={tuple((-x)%3 for x in t):[]};pos=list(g)
    for f,j in w:
        if f in'FR':
            o=[pts[pw[f,1].array_form[idx[('g',G[p],0)]]][2] for p in pos]
            n={}
            for need,h in st.items():
                for k in (j,j+4,j+8):
                    k%=12
                    if k==0:
                        n.setdefault(need,h); continue  # full turn = no turn
                    q=tuple((x-k*y)%3 for x,y in zip(need,o)); n.setdefault(q,h+[(f,k)])
            st=n;m=pw[f,j]
        else: st={q:h+[(f,j)] for q,h in st.items()};m=pw[f,j]
        pos=[G.index(pts[m.array_form[idx[('g',G[p],0)]]][1]) for p in pos]
    h=st[(0,)*8];assert len(h)<=18;mx=max(mx,len(h));SHOW and print(*[f+('' if k==1 else str(k)) for f,k in h])
    P=Permutation(range(len(pts)))
    for x in h:P=P*pw[x]
    A=(~P).array_form # the scramble solved by this word
    assert [A[idx[('c',p,0)]] for p in C]==c
    assert all(pts[A[idx[('g',G[i],0)]]]==('g',G[g[i]],t[i]) for i in range(8))
    zz=z
    for f,k in h: zz=zt[f,k][zz] if k%12 else zz
    assert zz==0; ok+=1
print('words replayed and correct:',ok,'longest',mx)
