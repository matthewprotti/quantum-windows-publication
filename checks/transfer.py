"""Exact convention check using polynomial convolution modulo y^3=1.
Coefficients of 1,y,y^2 are then reduced modulo 1+y+y^2.
U axes are (output1, output2, input1, input2). No matrix from an existing checker is used."""
import numpy as np
import itertools as it
import json
def require(b):
    if not b:raise ValueError("failed transfer check")
def pair(P):return P[...,0]-P[...,2],P[...,1]-P[...,2]
def mul(X,Y):
    a,b=X;c,d=Y
    return a@c-b@d,a@d+b@c-b@d
def contract(L,Lp,n):
    # Keep site output, site input, initial auxiliary and final auxiliary, phase.
    T=np.zeros((1,1,3,3,3),dtype=np.int64)
    T[0,0,:,:,0]=np.eye(3,dtype=np.int64)
    for G in [L]*n+[Lp]*n:
        m=T.shape[0]*3
        S=np.zeros((m,m,3,3,3),dtype=np.int64)
        for e,f in it.product(range(3),repeat=2):
            S[..., (e+f)%3]+=np.einsum('xyab,icjb->xiyjac',T[...,e],G[...,f]).reshape(m,m,3,3)
        T=S
    return pair(T.trace(axis1=2,axis2=3))
def outer():
    T=np.zeros((81,81,3),dtype=np.int64)
    def ix(a,b,c,d):return 27*((c+a)%3)+9*d+3*((d-b)%3)+c
    for a,b,c,d,u,v in it.product(range(3),repeat=6):
        T[ix(a,-b,u,v),ix(a,b,c,d),(a*v-b*u-a*d-b*c)%3]+=3
    return pair(T)
def run():
    U=np.zeros((3,)*5,dtype=np.int64)
    for i,j,k in it.product(range(3),repeat=3):
        U[i,j,(i+k)%3,(i-k)%3,j*k%3]=1
    L=U.transpose(3,2,0,1,4)[...,[0,2,1]]
    literal=U.transpose(3,1,0,2,4) # (b,d,c,a) <- U(c,d,a,b), after output swap
    alt=U.transpose(0,3,2,1,4) # partial transpose on leg two
    candidate=outer()
    res={}
    for name,op in [('equation_5',literal),('partial_transpose',alt)]:
        T=contract(L,op,2)
        T2=mul(T,T);T3=mul(T2,T)
        require(all(np.array_equal(x,729*y) for x,y in zip(T3,T)))
        require([int(x.trace()) for x in T]==[81,0])
        require([int(x.trace()) for x in T2]==[6561,0])
        neq=int(np.count_nonzero((T[0]!=candidate[0])|(T[1]!=candidate[1])))
        require(neq==0 if name=='equation_5' else neq>0)
        res[name]=dict(different_entries_from_paper_decomposition=neq,tr_t=3,tr_t_squared=9,t_cubed_equals_t=True)
    w=np.eye(3,dtype=np.int64).reshape(-1)
    T1=contract(L,literal,1)
    require(np.array_equal(T1[0],3*np.outer(w,w)) and not np.any(T1[1]))
    # Directly disprove the diagonal-projector interpretation using a specific ket.
    v=np.zeros((81,1,3),dtype=np.int64)
    for c,d in it.product(range(3),repeat=2):
        for b in (1,-1):
            v[27*c+9*d+3*((d-b)%3)+c,0,b*c%3]=b
    v=pair(v)
    require(any(np.any(x) for x in v))
    require(all(np.array_equal(x,-27*y) for x,y in zip(mul(candidate,v),v)))
    print(json.dumps(dict(results=res,negative_vector='psi(0,1) - psi(0,-1)',single_site_projector=True),indent=2))
if __name__=='__main__':run()
