"""Check arXiv:2201.07768v3 transfer via exponent histograms and traces.
Python 3.9+, standard library only. No dependence on author software or evidence."""
from itertools import product
from collections import defaultdict

trits = range(3)

def V(i,j,r,s):
    # V_{ij}^{rs} exponent, amplitudes scaled by sqrt(3)
    if (r+s-2*i)%3 == 0: return (-j*(r-i))%3

def U(i,j,r,s):
    ph=V(r,s,i,j)
    if ph is not None: return -ph%3

def L(i,j,r,s): return V(i,j,s,r)
def R(i,j,r,s): return U(j,r,i,s)  # P U^R, Borsi-Pozsgay Eq.(5)
def T(i,j,r,s): return U(i,s,r,j)  # U^{T_2}, alternative order

def val(h): return (h[0]-h[2],h[1]-h[2])
def vecs(n):return product(trits, repeat=n)
def test(ops):
    n=len(ops)
    den=3**(1+n//2) # four local legs plus normalized trace
    tab={}
    for i in vecs(n):
        for o in vecs(n):
            h=[0]*3
            for aux in vecs(n):
                u=0
                for k,op in enumerate(ops):
                    v=op(i[k],aux[k-1],o[k],aux[k])
                    if v is None:break
                    u+=v
                else: h[u%3]+=1
            t=val(h)
            if t!=(0,0):tab[i,o]=t
            if n==4 and ops[-1]==R:
                ai=(i[0]-i[3])%3; bi=(i[1]-i[2])%3
                ao=(o[0]-o[3])%3; bo=(o[1]-o[2])%3
                psi=[0]*3
                if ao==ai and (bo+bi)%3==0:
                    psi[(ao*o[1]+bo*o[3]-ai*i[1]-bi*i[3])%3]=den//9
                assert t==val(psi)
    def mm(A,B):
        D=defaultdict(lambda:[0,0,0])
        for (i,j),(a,b) in A.items():
            for (k,l),(c,d) in B.items():
                if j==k:
                    x=D[i,l]; x[0]+=a*c; x[1]+=a*d+b*c; x[2]+=b*d
        return {k:val(v) for k,v in D.items() if val(v)!=(0,0)}
    sq=mm(tab,tab)
    assert mm(sq,tab)=={k:(a*den**2,b*den**2) for k,(a,b) in tab.items()}
    def tr(A):
        return [sum(x[t] for (i,j),x in A.items() if i==j) for t in (0,1)]
    s=tr(tab);q=tr(sq)
    assert not (s[1] or q[1] or s[0]%den or q[0]%(den**2))
    s,q=s[0]//den,q[0]//den**2
    print(''.join(op.__name__ for op in ops), 'nonzero', len(tab), 'tr, tr^2',s,q,'multiplicities at 1,-1,0', (q+s)//2,(q-s)//2,3**n-q)
test([L,R])
test([L,L,R,R])
test([L,L,T,T])
