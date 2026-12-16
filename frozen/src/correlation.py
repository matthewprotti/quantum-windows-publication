"""Direct qutrit amplitude tests. No label symplectic algebra.
Pairs of integers represent Eisenstein integers a+b*w, w^2+w+1=0.
Index convention U[ab,cd]=<ab|U|cd>. T_alpha is Borsi-Pozsgay (15).
"""
from itertools import product
from collections import Counter
w=((1,0),(0,1),(-1,-1))
def check(t):
    if not t: raise ValueError('physical check failed')
def mul(x,y):
    a,b=x;c,d=y
    return a*c-b*d,a*d+b*c-b*d
def add(x,y):return x[0]+y[0],x[1]+y[1]
def sumw(s):
    a=b=0
    for i in s:
        c,d=w[i%3];a+=c;b+=d
    return (a,b)
tri=range(3)
def gate():
    # Forward U = V^dagger. Store sqrt(3) U by the exponent of w.
    return {(i,j,(i+k)%3,(i-k)%3):j*k%3 for i,j,k in product(tri,repeat=3)}
def adj(U):return {(c,d,a,b):-t%3 for (a,b,c,d),t in U.items()}
def refl(U):return {(b,a,d,c):t for (a,b,c,d),t in U.items()}
def realign(U,other):
    if other=='partial':return {(d,a,c,b):t for (a,b,c,d),t in U.items()}
    if other:return {(c,a,d,b):t for (a,b,c,d),t in U.items()}
    return {(b,d,a,c):t for (a,b,c,d),t in U.items()}
def balanced(U):
    for inds in [(0,1,2,3),(0,2,1,3),(0,3,1,2)]:
        M=[{} for i in range(9)]
        for ix,t in U.items():
            a,b,c,d=(ix[j] for j in inds); M[3*a+b][3*c+d]=t
        for i,u in enumerate(M):
            for j,v in enumerate(M):
                check(sumw(u[k]-v[k] for k in u.keys()&v.keys())==(3*int(i==j),0))
def transfer(U,n,other=False):
    # Each site contributes P U^dagger or P U^R, in order of action.
    def local(L):
        bank=[[] for _ in tri]
        for (a,b,c,d),t in L.items():
            bank[d].append((b,a,c,t)) # site out, aux out, site in, exponent
        return bank
    gates=[local(adj(U))]*n+[local(realign(U,other))]*n
    vals=Counter()
    def path(level,start,aux,row,col,t):
        if level==2*n:
            if start==aux:vals[row,col,t%3]+=1
            return
        for b,a,c,f in gates[level][aux]:
            path(level+1,start,a,3*row+b,3*col+c,t+f)
    for a in tri:path(0,a,a,0,0,0)
    N=3**(2*n)
    mat=[{} for _ in range(N)]
    for i,j in {(i,j) for i,j,t in vals}:
        v=vals[i,j,0]-vals[i,j,2],vals[i,j,1]-vals[i,j,2]
        if v!=(0,0):mat[i][j]=v
    return mat,3**(n+1)
def mm(X,Y):
    M=[{} for _ in X]
    for i,r in enumerate(X):
        for k,a in r.items():
            for j,b in Y[k].items():M[i][j]=add(M[i].get(j,(0,0)),mul(a,b))
        M[i]={j:v for j,v in M[i].items() if v!=(0,0)}
    return M
def trace(X):
    z=(0,0)
    for i,r in enumerate(X):z=add(z,r.get(i,(0,0)))
    return z
def audit_transfer(U):
    A,d=transfer(U,1)
    check(all(A[i].get(j,(0,0))==((d//3 if i%4==j%4==0 else 0),0) for i,j in product(range(9),repeat=2)))
    T,b=transfer(U,2)
    S=mm(T,T);H=mm(S,T)
    check(H==[{j:(r*b*b,t*b*b) for j,(r,t) in row.items()} for row in T])
    check(trace(T)==(3*b,0) and trace(S)==(9*b*b,0))
    print('T1 = trace projection. T2^3=T2, tr(T2)=3, tr(T2^2)=9. Spectrum 1:6 -1:3 0:72.')
def apply(U,s,parity):
    # Full real-space layer by explicit path summation (unnormalized).
    maps={(i,j):[] for i,j in product(tri,repeat=2)}
    for (a,b,c,d),t in U.items():maps[c,d].append((a,b,t))
    paths=[(list(s),0)]
    for i in range(parity,6,2):
        j=(i+1)%6; nxt=[]
        for k,q in paths:
            for a,b,t in maps[k[i],k[j]]:
                r=k.copy();r[i]=a;r[j]=b
                nxt.append((r,t+q))
        paths=nxt
    return [(tuple(x),u%3) for x,u in paths]
def shift(s,j):
    k=list(s)
    for b in [(j+1)%6,(j+2)%6]:k[b]=(k[b]+1)%3
    return tuple(k),s[j]
def ring(U):
    # Enumerate all amplitudes of the 6-qutrit Floquet operator F, odd first.
    states=list(product(tri,repeat=6))
    odd={s:apply(U,s,1) for s in states}
    even={s:apply(U,s,0) for s in states}
    B={}
    for u in states:
        v={y:(a+b)%3 for k,a in odd[u] for y,b in even[k]}
        check(len(v)==729 and len(odd[u])==27)
        B[u]=v
    # G_j F = F G_(j+2), G_j = Z_j X_(j+1) X_(j+2).
    controls=0
    for j in [0,2,4]:
        op={v:shift(v,j) for v in states}
        for u,r in B.items():
            k,t=shift(u,(j+2)%6)
            bad,q=shift(u,j)
            for v,p in r.items():
                w,h=op[v]
                check((p+h-B[k][w]-t)%3==0)
                controls+=int((p+h-B[bad][w]-q)%3!=0)
    check(controls>0)
    print('6-site ring. All',3*729**2,'intertwining entries passed; wrong displacement failed',controls,'entries.')
if __name__=='__main__':
    U=gate(); balanced(U); audit_transfer(U)
    for G in [U,adj(U),refl(U),refl(adj(U))]:
        T,b=transfer(G,2)
        check(trace(T)==(3*b,0) and trace(mm(T,T))==(9*b*b,0))
    for variant in (True,'partial'):
        T,b=transfer(U,2,variant)
        H=mm(T,T)
        check(trace(T)==(3*b,0) and trace(H)==(9*b*b,0))
        check(mm(H,T)==[{j:(r*b*b,t*b*b) for j,(r,t) in row.items()} for row in T])
    print('Three balanced cuts, reflected and adjoint trace controls and both reshuffle variants passed for this gate.')
    ring(U)
