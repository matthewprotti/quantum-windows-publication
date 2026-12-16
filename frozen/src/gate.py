"""Explicit four-leg Clifford equivalence and exact logical channel calculation.
Work in F3, Weyl convention D(x,z)=omega^(x*z/2) X^x Z^z.
"""
from itertools import product
from pathlib import Path
import json
from algebra import *
R=json.loads(Path('six.json').read_text())['backward']
rot=json.loads(Path('long.json').read_text())
def eq():
    perfect(R,3)
    I=eye(4)
    T=[[0,0,2,0],[0,0,0,1],[1,0,0,0],[0,2,0,0]]
    check(mul(T,T,p=3)==scale(-1,I,3))
    # Multiplication by i acts with opposite signs on the two types of coordinate.
    X=[[int(i==j and i%2==0) for j in range(4)] for i in range(4)]
    Z=add(I,X,3,-1)
    A=add(I,mul(T,Z,p=3),3,-1)
    B=add(X,mul(T,Z,p=3),3)
    D=add(mul(add(I,T,3),X,p=3),mul(T,Z,p=3),3,-1)
    R0=block(A,B,B,D)
    perfect(R0,3)
    U=[[2,1,1,1],[1,0,2,1],[0,2,0,2],[2,1,2,2]]
    V=[[1,1,2,2],[2,2,0,2],[2,0,1,2],[1,2,1,2]]
    W=[[1,0,1,2],[0,1,0,0],[0,0,1,2],[0,2,2,2]]
    Y=[[2,1,1,0],[2,2,2,2],[2,2,1,1],[0,1,2,1]]
    for a in [U,V,W,Y,rot['rotation']]:check(sym(a,3))
    check(mul(R,diag(W,Y),p=3)==mul(diag(U,V),R0,p=3))
    check(U!=Y and V!=W)
    C=parts(R)[2]
    Q=mul(scale(-1,J(4),3),tr(C),J(4),C,p=3)
    check(mul(Q,Q,p=3)==scale(-1,I,3) and mul(Q,W,p=3)==mul(W,T,p=3))
    check(mul(R,diag(I,rot['rotation']),p=3)==rot['backward'])
    Path('local_maps.json').write_text(json.dumps(dict(core=R0,U=U,V=V,W=W,Y=Y,Q=Q),indent=1)+'\n')
    print('R (W + Y) = (U + V) R0 using direct sums. All four maps symplectic. Q^2=-I.')
    print('Canonical and rotated-gate relations passed. Alternating wire bases do not match.')
def dot(x,y):return sum(a*b for a,b in zip(x,y))%3
def plus(x,y,k=1):return tuple((a+k*b)%3 for a,b in zip(x,y))
def action(u,q):
    x,z=u[::2],u[1::2]
    return plus(q,x),(dot(z,q)+2*dot(x,z))%3
def amplitudes():
    # Construct an actual phase-correct representative of R, with flat amplitudes.
    A,B,C,D=[[r[j::2] for r in R[i::2]] for i,j in product((0,1),repeat=2)]
    H=inv(B,3)
    L=mul(D,H,p=3);K=mul(H,A,p=3)
    check(L==tr(L) and K==tr(K))
    vec=list(product(range(3),repeat=4))
    M={(y,q):(2*dot(y,mv(L,y,3))-dot(q,mv(H,y,3))+2*dot(q,mv(K,q,3)))%3 for y,q in product(vec,repeat=2)}
    count=0
    for cuts in [(0,1,2,3),(0,1,4,5),(0,1,6,7)]:
        G={a:{} for a in vec}
        for (y,q),n in M.items():
            t=y+q;G[tuple(t[j] for j in cuts)][tuple(t[j] for j in range(8) if j not in cuts)]=n
        for a,b in product(vec,repeat=2):
            h=[0,0,0]
            for v in vec:h[(G[a][v]-G[b][v])%3]+=1
            check(h==([81,0,0] if a==b else [27,27,27]))
            count+=1
    print('All',count,'balanced Gram entries of the 81 by 81 amplitude gate passed.')
    wrong=0
    for e in eye(8):
        w=mv(R,e,3)
        for y in vec:
            yp,b=action(w,y)
            for q in vec:
                qp,a=action(e,q)
                wrong+=int((a+M[y,qp]-b-M[yp,q])%3!=0)
                check((a+M[yp,qp]-b-M[y,q])%3==0,'gate phase')
    check(wrong>0)
    print('Swapping the shifted row index failed',wrong,'intertwining entries.')
    print('All',8*81**2,'Weyl intertwining entries passed, with scalar phases.')
def op(u,z):return {action(u,q)[0]:(a+action(u,q)[1])%3 for q,a in z.items()}
def isometry():
    u,v,g,h=[list(map(int,x)) for x in ['0000002012022011','0220000010020011','1121100200001201','1201010010210000']]
    check(pair(u,v,3)==pair(g,h,3)==1)
    a,b=u[::2],v[::2]
    cols=[{tuple((j*l+s*k)%3 for l,k in zip(a,b)):2*s*s%3 for s in range(3)} for j in range(3)]
    check(len(set().union(*cols))==9)
    for r,s in product(range(3),repeat=2):
        out=[(r*l+s*m)%3 for l,m in zip(g,h)]
        inp=[(r*l+s*m)%3 for l,m in zip(u,v)]
        S={1+j:out[4*j:4*j+4] for j in range(4)}
        for i in range(6):S=layer(S,R,3,(i+1)%2)
        check(S=={6+j:inp[4*j:4*j+4] for j in range(4) if any(inp[4*j:4*j+4])})
        for j,row in enumerate(cols):
            check(op(inp,row)=={q:(k+s*j+2*r*s)%3 for q,k in cols[(j+r)%3].items()})
    check(op(v,{tuple((s*t)%3 for t in b):0 for s in range(3)})!= {tuple((s*t)%3 for t in b):0 for s in range(3)})
    print('The 9 basis words are distinct. 9 logical Weyls x 3 columns passed. Unphased code rejected.')
    print('input shifts',a,b)
if __name__=='__main__':eq();amplitudes();isometry()
