"""Independent fixed-frame check. No one-layer moving-frame determinant,
search code, equivalence quotient or support recurrence is imported."""
from itertools import product
from collections import Counter
from functools import reduce
import json
from pathlib import Path
from algebra import *
def trim(a):
    while a and a[-1]==0:a.pop()
    return a
def gcd(U,V,p):
    a,b=U[:],V[:]
    while b:
        while len(a)>=len(b):
            k=a[-1]*pow(b[-1],-1,p)%p
            for j in range(1,len(b)+1):a[-j]=(a[-j]-k*b[-j])%p
            trim(a)
        a,b=b,a
    return [(x*pow(a[-1],-1,p))%p for x in a] if a else []
def floquet(R,p):
    # Actual two-layer impulse responses from a fixed cell. Cell u is (2u,2u+1).
    n=len(R);b=n//2
    T=[[[] for i in range(n)] for j in range(n)]
    for j,v in enumerate(eye(n)):
        S=layer(layer({0:v[:b],1:v[b:]},R,p,0),R,p,1)
        for site,vec in S.items():
            for k,a in enumerate(vec):
                if a:T[(site%2)*b+k][j].append((0,site//2,-a))
    for i in range(n):T[i][i].append((1,0,1))
    # det(x I - P(z)) by alternating products of columns. Keys (x power, z power).
    maskstore={0:{(0,0):1}}
    for j in range(n):
        out={}
        for m,U in maskstore.items():
            for i in range(n):
                if m>>i&1 or not T[i][j]:continue
                sign=(-1)**bin(m>>(i+1)).count('1')
                Z=out.setdefault(m|1<<i,{})
                for a,h,v in T[i][j]:
                    for (l,r),val in U.items():
                        k=(l+a,r+h);Z[k]=(Z.get(k,0)+sign*v*val)%p
        maskstore=out
    return {k:a for k,a in maskstore[2**n-1].items() if a}
def edge_gcd(P,velocity,p):
    row={}
    for (i,j),v in P.items():
        r=row.setdefault(j+velocity*i,[0]*(lenx(P)+1))
        r[i]=v
    return reduce(lambda x,y:gcd(x,y,p),[trim(w) for w in row.values()],[])
def lenx(P):return max(i for i,j in P)
def slopes(P):
    # A monomial root needs the lowest z exponent to occur at least twice.
    low=min(j for i,j in P)
    b=lenx(P)//2
    check(low==-b and [i for i,j in P if j==low]==[b])
    check(all(j>=-min(i,2*b-i) for i,j in P))
def short(R,p):
    # Column response in a three-site left-moving window, nonzero paired leg
    # at sites 1,2,3. Discard the escape at site 3. Check all possible initial words
    # by first imposing zero at the escape, then iterating. Stabilization is exact.
    b=len(R)//2
    I=eye(3*b); cols=[];escape=[]
    for v in I:
        L=mv(R,[0]*b+v[:b],p)
        H=mv(R,v[b:],p)
        cols.append(L+H[:b]);escape.append(H[b:])
    expired=[]
    for j in range(3*b):
        expired+=tr(escape)
        d=3*b-len(reduce_rows(expired,p)[0])
        if d==0 or (j and d==old):return d
        old=d
        escape=mul(cols,escape,p=p)
    return d
def trace_rule(R,p):
    A,B,C,D=parts(R);K=mul(inv(A,p),B,A,p=p)
    t=lambda X:(X[0][0]+X[1][1])%p
    c=(C[0][0]*C[1][1]-C[1][0]*C[0][1])%p
    return sum((t(K)-(1+c)*l)%p==0 and (t(mul(K,C,p=p))-c*l*t(C))%p==0 for l in (1,-1))
def reflect(R):
    A,B,C,D=parts(R)
    return block(D,C,B,A)
def product_test(R,p):
    perfect(R,p)
    P=floquet(R,p);slopes(P)
    seen=[]
    for v,G in ((-1,R),(1,reflect(R))):
        d=short(G,p);pred=trace_rule(G,p)
        expected=[[1],[p-1,1],[1,p-2,1]][d]
        check(edge_gcd(P,v,p)==expected and pred==d,'disagreement')
        seen.append(d)
    return tuple(seen)
def generate():
    # Generate symplectic bases by pairings of columns, independently of blocks.
    V=list(product(range(3),repeat=4))
    tab={x:{y:pair(x,y,3) for y in V} for x in V}
    for a in V[1:]:
        for b in V:
            if tab[a][b]!=1:continue
            H=[v for v in V[1:] if not (tab[a][v] or tab[b][v])]
            for c in H:
                for d in H:
                    if tab[c][d]==1:yield tr([a,b,c,d])
def main():
    stats=Counter();n=0
    for R in generate():
        n+=1
        if any((a*d-b*c)%3==0 for ((a,b),(c,d)) in parts(R)):continue
        stats[product_test(R,3)]+=1
    check(n==51840 and sum(stats.values())==13824)
    print('Symplectic maps',n,'perfect maps',sum(stats.values()),'left/right dimensions',sorted(stats.items()),flush=True)
    check(stats[0,0]==8640)
    for k in ['six','long','p5']:
        d=json.loads(Path(k+'.json').read_text());R=d['backward'];p=d['p']
        perfect(R,p);P=floquet(R,p);slopes(P)
        data=[(short(G,p),edge_gcd(P,v,p)) for v,G in ((-1,R),(1,reflect(R)))]
        print(k,'(width-3 dim, period gcd) per edge',data,flush=True)
        check(data==([(0,[1,1,1]),(0,[1])] if k=='long' else [(0,[1]),(0,[1])]))
        if k=='long':
            S={int(i):list(map(int,w)) for i,w in d['start'].items()}
            check(len(S)==5)
            for t in range(12):
                T=layer(S,R,p,(t+1)%2)
                check(T=={i-1:v for i,v in S.items()})
                S=T
            print('Long pattern passed 12 translations. No triple in either direction.')
if __name__=='__main__':main()
