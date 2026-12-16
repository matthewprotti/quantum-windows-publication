"""Rebuild all six-cancellation hits from companion coordinates. Find explicit
local Clifford maps within each class. The C++ enumeration is run separately."""
from itertools import product,combinations
from collections import Counter
from pathlib import Path
from algebra import *
from audit import floquet,slopes,edge_gcd,generate,reflect,short
from universal import gap,windows
import json
I=eye(4)
def mm(*X):return mul(*X,p=3)
def iv(X):return inv(X,3)
def sub(X,Y):return add(X,Y,3,-1)
def digits(k,n):return [k//3**i%3 for i in range(n)]
def frame(F):
    B=[]
    V=list(product(range(3),repeat=4))[1:]
    def h(x,y):return sum(x[i]*y[j]*F[i][j] for i in range(4) for j in range(4))%3
    for j in [0,1]:
        u=V[0];v=next(v for v in V if h(u,v)==1);B.extend([u,v])
        V=[w for w in V if h(u,w)==h(v,w)==0]
    Z=tr(B);check(mm(tr(Z),F,Z)==scale(1,J(4),3))
    return Z
def rebuild(i,h,v):
    C=tr(I[1:]+[digits(i,4)])
    F=[[0]*4 for _ in range(4)]
    for (a,b),x in zip(combinations(range(4),2),digits(h,6)):
        F[a][b]=x;F[b][a]=-x%3
    T=mm(iv(F),tr(C),F);Q=mm(T,C)
    k=[digits(v,4)]
    for _ in range(3):k.append(mv(iv(T),k[-1],3))
    K=tr(k);S=frame(F)
    A=mm(S,iv(frame(mm(F,sub(I,Q)))))
    B=mm(A,K,iv(A));D=mm(sub(C,iv(T)),K,iv(A))
    R=mm(diag(iv(S),iv(S)),block(A,B,C,D),diag(S,S))
    perfect(R,3)
    dims,u=gap(R,3)
    y=mv(iv(S),I[0],3)
    check(mv(parts(R)[3],u[-4:],3) in [y,[-a%3 for a in y]])
    return R,u
def invariant(R):
    C=parts(R)[2]
    Q=mm(iv(J(4)),tr(C),J(4),C)
    pol=[(i,j) for i,j in product(range(3),repeat=2) if not any(map(any,add(add(mm(Q,Q),Q,3,i),I,3,j)))]
    check(len(pol)==1)
    return pol[0],Q
def main():
    lines=Path('cyclic.txt').read_text().splitlines()
    check(lines[-1]=='counts 25272 16038 3616 28')
    check(len(set(lines[:-1]))==28)
    groups={};records=[];counts=Counter()
    original=json.loads(Path('six.json').read_text())['backward']
    groups[invariant(original)[0]]=original
    for row in lines[:-1]:
        R,u=rebuild(*map(int,row.split()))
        poly,Q=invariant(R)
        groups.setdefault(poly,R)
        P=floquet(R,3);slopes(P)
        edges=[edge_gcd(P,v,3) for v in (-1,1)]
        triples=[short(X,3) for X in [R,reflect(R)]]
        counts[poly,tuple(triples),all(e==[1] for e in edges)]+=1
        records.append(dict(code=row,backward=R,gap_label=u,poly=poly,Q=Q,edges=edges,triples=triples))
    print('Class, left/right triple dimensions, no soliton, number of marked forms')
    for k,n in sorted(counts.items()):print(k,n)
    # Find actual four-leg equivalences rather than assuming polynomial completeness.
    refs={p:invariant(G)[1] for p,G in groups.items()}
    for r in records:
        if r['poly']==(0,1):
            r['four_site_checks']=windows(r['backward'],3,4)
        R=reflect(r['backward'])
        pol,Q=invariant(R);check(pol==r['poly'])
        r['reflection']=dict(backward=R,poly=pol,Q=Q)
    targets=records+[r['reflection'] for r in records]
    pending=list(range(len(targets)))
    for W in generate():
        current=[]
        for k in pending:
            r=targets[k];G=groups[r['poly']]
            if mm(r['Q'],W)!=mm(W,refs[r["poly"]]):
                current.append(k);continue
            A,B,C,D=parts(r['backward']);a,b,c,d=parts(G)
            U=mm(A,W,iv(a));V=mm(C,W,iv(c));Y=mm(iv(B),U,b)
            check(all(sym(x,3) for x in [U,V,W,Y]))
            check(mm(r['backward'],diag(W,Y))==mm(diag(U,V),G))
            r.update(U=U,V=V,W=W,Y=Y)
        pending=current
        if not pending:break
    check(not pending)
    print('All',len(records),'direct gap tests and four-leg maps passed.')
    print('All reflected maps passed. All 8 soliton-free marked cases passed the t=3 and t=4 channel tests.')
    Path('orbits.json').write_text(json.dumps(dict(representatives={str(k):v for k,v in groups.items()},marked=records),indent=1)+'\n')
if __name__=='__main__':main()
