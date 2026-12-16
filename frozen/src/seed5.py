"""Reconstruct the p=5 witness from the discovery seed and index.
Retain the original ordering of the search, skipping tests before trial 3411.
The certificate checks in universal.py do not depend on this program."""
import numpy as np, random, json
from pathlib import Path
from itertools import product
p=5;rng=random.Random(528)
J=np.kron(np.eye(2,dtype=int),np.array([[0,1],[-1,0]]))%p
I=np.eye(4,dtype=int)
V=np.array(list(product(range(p),repeat=4)),dtype=int)
lines=V[(V!=0).any(1)&(V[np.arange(len(V)),(V!=0).argmax(1)]==1)]
def inv(X):
    m=len(X)
    a=np.hstack([X%p,np.eye(m,dtype=int)])
    for i in range(m):
        w=np.flatnonzero(a[i:,i])
        if not w.size: return None
        j=w[0]+i
        a[[i,j]]=a[[j,i]]
        b=a[i]*pow(int(a[i,i]),-1,p)%p
        a=(a-a[:,i:i+1]*b)%p
        a[i]=b
    return a[:,m:]
def frame(F):
    v=V[1]
    w=V[(v@F@V.T)%p==1][0]
    aux=V[((v@F@V.T)%p==0)&((w@F@V.T)%p==0)]
    z=aux[1];t=aux[(z@F@aux.T)%p==1][0]
    return np.array([v,w,z,t]).T
def dagger(M):return -J@M.T@J%p
def noc(M):
    C=M[4:,:4];A=M[:4,:4];B=M[:4,4:];K=inv(A)@B@A%p
    N=(dagger(C)@K@C-K)%p
    Z=lines.T
    for t in range(4): Z=C@Z[:,~((N@Z)%p).any(0)]%p
    return not Z.shape[1]
L=np.einsum('ij,kl->ikjl',lines,lines).reshape(-1,16)%p
counts=[0]*4
for trial in range(3412):
    C=np.array([rng.randrange(p) for _ in range(16)]).reshape(4,4)
    if trial!=3411:continue
    if inv(C) is None:continue
    Q=dagger(C)@C%p;H=(I-Q)%p
    if inv(H) is None:continue
    M=inv(np.kron(C.T,C.T)-np.eye(16,dtype=int))
    if M is None:continue
    counts[0]+=1
    F=(L@M.T).reshape(-1,4,4)%p
    Kset=-J@F%p
    T=(Kset.transpose(0,2,1)@(J@(inv(Q)-I)%p)@Kset)%p
    target=J@H%p
    if counts[0]%300==0:print(trial,counts,flush=True)
    for k in range(1,(p+1)//2):
        hits=np.where(((T*k*k-target)%p==0).all((1,2)))[0]
        for l in hits:
            counts[1]+=1
            K=Kset[l]*k%p
            N=(dagger(C)@K@C-K)%p
            Z=lines.T
            for i in range(4):
                Z=Z[:,~((N@np.linalg.matrix_power(C,i)@Z)%p).any(0)]
                if i==1:
                    if not ((Z.T@(J+K.T@J@K)@Z)%p).any():break
                elif i==2: y=Z
            else:
                if Z.size:continue
                counts[2]+=1
                A=inv(frame(J@H%p))
                B=A@K@inv(A)%p;D=(C-inv(dagger(C)))@K@inv(A)%p
                R=np.block([[A,B],[C,D]])
                if not noc(R[::-1,::-1]):continue
                counts[3]+=1
                W=(dagger(C)@K-K@inv(Q-I)@dagger(C))%p
                six=not (W@y%p).any()
                if six:
                    obj=dict(p=p,m=2,trial=trial,line_pair_index=int(l),multiplier=k,backward=R.tolist())
                    Path('p5.json').write_text(json.dumps(obj,indent=1)+'\n')
                    raise SystemExit
raise ValueError('seed did not reproduce')
