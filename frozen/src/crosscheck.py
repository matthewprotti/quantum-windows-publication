"""Optional, vectorized enumeration. Rebuild all cyclic codes in parallel
over the 80 trial vectors using a modular inverse routine separate from C++.
Uses NumPy and no gate search files. Small integers fit exactly in int64."""
from itertools import product
from pathlib import Path
import numpy as np
def inverse(X):
    a=np.hstack([X%3,np.eye(4,dtype=np.int64)])
    for i in range(4):
        w=np.flatnonzero(a[i:,i])
        if not w.size:return None
        j=w[0]+i
        a[[i,j]]=a[[j,i]]
        b=a[i]*int(a[i,i])%3
        a=(a-a[:,i:i+1]*b)%3
        a[i]=b
    return a[:,4:]
def encode(v):return sum(int(a)*3**i for i,a in enumerate(v))
def form(a,b,c,d,e,f):
    return np.array([[0,a,b,c],[-a,0,d,e],[-b,-d,0,f],[-c,-e,-f,0]],dtype=np.int64)%3
I=np.eye(4,dtype=np.int64)
V=np.array(list(product(range(3),repeat=4)),dtype=np.int64)[1:]
forms=[]
for t in product(range(3),repeat=6):
    J=form(*t);U=inverse(J)
    if U is not None:forms.append((J,U,encode(t)))
hits=[];n=m=r=0
for a,b,c,d in product([1,2],range(3),range(3),range(3)):
    C=np.array([[0,0,0,a],[1,0,0,b],[0,1,0,c],[0,0,1,d]],dtype=np.int64)
    for J,U,j in forms:
        n+=1
        T=U@C.T@J%3;Q=T@C%3
        H=(I-Q)%3;IH=inverse(H)
        if IH is None:continue
        m+=1
        TI=inverse(T)
        S=V.T;Ks=[]
        for i in range(4):
            Ks.append(S);S=TI@S%3
        K=np.array(Ks).transpose(2,1,0)
        N=(T@K@C-K)%3
        if N[:,:,:3].any():raise ValueError('tail')
        K=K[N[:,:,3].any(1)]
        K=K[~((K.transpose(0,2,1)@J@(inverse(Q)-I)@K-J@H)%3).any((1,2))]
        r+=len(K)
        K=K[~(((T@K+K@IH@T)%3)[:,:,0]).any(1)]
        for k in K:hits.append((encode(C[:,3]),j,encode(k[:,0])))
lines=[' '.join(map(str,h)) for h in sorted(hits)]
lines.append(f'counts {n} {m} {r} {len(hits)}')
if lines!=Path('cyclic.txt').read_text().splitlines():raise ValueError('cyclic enumeration')
print('Second enumeration matched every marked code and all totals.')
