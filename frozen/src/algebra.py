"""Small exact linear algebra over prime fields. Elements are rows of integers."""
def check(t,why='consistency'):
    if not t:raise ArithmeticError(why)
def eye(n):return [[int(i==j) for j in range(n)] for i in range(n)]
def J(n):return [[(1-2*(i%2))*int(j==(i^1)) for j in range(n)] for i in range(n)]
def tr(A):return [list(r) for r in zip(*A)]
def scale(k,A,p):return [[k*x%p for x in row] for row in A]
def mul(A,*M,p):
    for B in M:
        check(len(A[0])==len(B))
        C=tr(B)
        A=[[sum(i*j for i,j in zip(a,b))%p for b in C] for a in A]
    return A
def add(A,B,p,k=1):return [[(a+k*b)%p for a,b in zip(a1,b1)] for a1,b1 in zip(A,B)]
def mv(A,v,p):return [sum(a*b for a,b in zip(r,v))%p for r in A]
def reduce_rows(A,p):
    a=scale(1,A,p);piv=[]
    if not a:return [],[]
    for j in range(len(a[0])):
        i=len(piv)
        t=next((u for u in range(i,len(a)) if a[u][j]),None)
        if t is None:continue
        a[t],a[i]=a[i],a[t]
        k=pow(a[i][j],-1,p)
        a[i]=[v*k%p for v in a[i]]
        for l,r in enumerate(a):
            if l!=i and r[j]:a[l]=[(u-r[j]*v)%p for u,v in zip(r,a[i])]
        piv.append(j)
    return a[:len(piv)],piv
def kernel(A,p):
    R,pi=reduce_rows(A,p);B=[]
    for j in range(len(A[0])):
        if j not in pi:
            x=eye(len(A[0]))[j]
            for i,k in enumerate(pi):x[k]=-R[i][j]%p
            B.append(x)
    return B
def inv(A,p):
    n=len(A)
    R,pi=reduce_rows([u+v for u,v in zip(A,eye(n))],p)
    check(pi==list(range(n)),'singular block')
    return [r[n:] for r in R]
def block(A,B,C,D):return [u+v for u,v in zip(A+C,B+D)]
def diag(A,B):
    return block(A,[[0]*len(B) for r in A],[[0]*len(A) for r in B],B)
def sym(A,p):return mul(tr(A),J(len(A)),A,p=p)==scale(1,J(len(A)),p)
def parts(R):
    n=len(R)//2
    return tuple([r[j:j+n] for r in R[i:i+n]] for i in (0,n) for j in (0,n))
def pair(v,w,p):return sum((x*y if i%2==0 else -x*y) for i,(x,y) in enumerate(zip(v,[w[j^1] for j in range(len(w))])))%p
def perfect(R,p):
    check(sym(R,p),'symplectic')
    for X in parts(R):inv(X,p)
def layer(S,R,p,parity):
    n=len(R)//2;Z=[0]*n;P={}
    for i in {k-((k-parity)%2) for k in S}:
        u=mv(R,S.get(i,Z)+S.get(i+1,Z),p)
        for j,v in enumerate((u[:n],u[n:])):
            if any(v):P[i+j]=v
    return P
