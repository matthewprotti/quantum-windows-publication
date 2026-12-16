"""Optional regeneration using the preserved six-cancellation search primitives.
Run in a temporary directory alongside the unpacked baseline/ folder."""
import sys
sys.path.insert(0,'baseline/src')
from discover import persistent,sp,inv,dagger,lines,J
from six import check_gate,track,ker,propagate
import numpy as np,json
from pathlib import Path
M=np.array(json.load(open('baseline/data/six.json'))['backward'])
A,B,C,D=M[:4,:4],M[:4,4:],M[4:,:4],M[4:,4:]
G=sp()
I=np.eye(4,dtype=int)
for lam in (1,2):
 K=inv(A)@B@G@A%3
 S=(lam*(lam*I-K))%3;T=(lam*C-inv(dagger(C))@K)%3
 def rankdrop(X):
    inds=np.arange(len(X))
    N=X.copy()
    for j in range(4):
        Z=N[:,j:,j]!=0
        ok=Z.any(1); N=N[ok];inds=inds[ok]
        h=np.arange(len(N));i=Z[ok].argmax(1)+j
        N[h,j],N[h,i]=N[h,i].copy(),N[h,j].copy()
        r=N[:,j]*N[:,j,j,None]%3
        N[:,j+1:]=(N[:,j+1:]-N[:,j+1:,j:j+1]*r[:,None,:])%3
    R=np.ones(len(X),dtype=bool);R[inds]=0
    return R
 picks=np.where(rankdrop(S)&rankdrop(T)&rankdrop((S-T)%3)&rankdrop((S+T)%3))[0]

 for i in picks:
    Si,Ti=S[i],T[i]
    if ker(np.vstack((Si,Ti)).tolist(),4):continue
    for degree in (2,3):
        H=np.zeros((4*(degree+2),4*(degree+1)),dtype=int)
        for j in range(degree+1):
            H[4*j:4*j+4,4*j:4*j+4]=Si
            H[4*j+4:4*j+8,4*j:4*j+4]=-Ti%3
        L=ker(H.tolist(),4*(degree+1))
        if not L:continue
        R=np.block([[A,B@G[i]%3],[C,D@G[i]%3]]).tolist()
        check_gate(R)
        if persistent(np.array(R)) or persistent(np.array(R)[::-1,::-1]):continue
        for el in L:
            V=np.array(el).reshape(-1,4)
            w=np.hstack([((lam*I-K[i])@V.T).T%3,(A@V.T).T%3]).reshape(-1,4)
            if not w[-2].any() or not w[-1].any() or not w[1].any():continue
            traj=propagate(R,range(1,len(w)+1),w.flatten().tolist(),2)
            if {k-2:v for k,v in traj[0].items()}!=traj[2]:raise ValueError('bad long')

            data=dict(p=3,m=2,backward=R,step=lam,rotation=G[i].tolist(),start={k:''.join(map(str,v)) for k,v in traj[0].items()})
            Path('long.json').write_text(json.dumps(data,indent=1)+'\n')
            raise SystemExit
raise RuntimeError('no gate')
