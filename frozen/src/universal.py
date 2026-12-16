"""Finite certificates for every odd prime. The integer part is independent of
the illustrative finite-prime loop. No field-division at exceptional primes."""
from itertools import permutations
from pathlib import Path
import json
from algebra import *
from audit import floquet,slopes,edge_gcd,reflect,short
M=[[20,0,0,0,0,8,0,12],[0,-80,0,-30,-160,0,-60,0],[0,0,20,0,0,12,0,-22],
 [0,-30,0,-5,-60,0,-10,0],[0,-80,0,-40,-140,0,-40,0],[20,0,10,0,0,10,0,5],
 [0,10,0,-5,10,0,10,0],[-40,0,20,0,0,-20,0,10]]
# 4 times two output strings and input strings. Each bracket has four sites.
OUT=[[0,0,0,32,0,0,-16,0,0,52,0,14,-30,0,-15,0],
     [-32,0,-16,0,0,56,0,16,4,0,0,0,0,0,0,0]]
IN=[[0,0,0,0,0,2,0,0,-16,0,0,0,0,-16,0,32],
    [0,120,0,45,104,0,-7,0,0,16,0,16,0,0,-16,0]]
def matmul(A,B):
    return [[sum(a*b for a,b in zip(row,v)) for v in zip(*B)] for row in A]
def intdet(A):
    s=0
    for v in permutations(range(len(A))):
        z=(-1)**sum(a>b for i,a in enumerate(v) for b in v[i+1:])
        for i,j in enumerate(v):z*=A[i][j]
        s+=z
    return s
def polynomial(T,variable):
    # Leibniz formula for rows either x*I - T/20 or -T/20.
    # Compute 4 times its determinant, in increasing degree.
    s=[0]*9
    for v in permutations(range(8)):
        z=[(-1)**sum(a>b for i,a in enumerate(v) for b in v[i+1:])]
        for i,j in enumerate(v):
            a=-T[i][j];b=20*int(i==j and i in variable)
            if a==b==0:z=[];break
            z=[a*h+b*k for h,k in zip(z+[0],[0]+z)]
        for i,h in enumerate(z):s[i]+=h*4
    check(all(x%20**8==0 for x in s))
    return [x//20**8 for x in s]
def integer_check():
    check(matmul(matmul(tr(M),J(8)),M)==[[400*x for x in v] for v in J(8)])
    check([intdet(Z) for Z in parts(M)]==[-200000,640000,640000,-200000])
    for row,target in zip(OUT,IN):
        S={1+j:row[4*j:4*j+4] for j in range(4)}
        for n in range(6):
            # Keep powers of 20 for the whole homogeneous layer.
            old=S;S={}
            for j in {i-(i+n+1)%2 for i in old}:
                u=old.get(j,[0]*4)+old.get(j+1,[0]*4)
                W=[sum(a*b for a,b in zip(u,r)) for r in M]
                for k in (0,1):
                    if any(W[4*k:4*k+4]):S[j+k]=W[4*k:4*k+4]
        check(S=={j+6:[x*20**6 for x in target[4*j:4*j+4]] for j in range(4) if any(target[4*j:4*j+4])})
    for x,y in [OUT,IN]:check(sum(x[k]*y[k+1]-x[k+1]*y[k] for k in range(0,16,2))==48)
    print('Integer symplectic, four block determinants, six layers and pairing 48 passed.')
    T=M[4:]+M[:4]
    got=[polynomial(T,v) for v in (range(4,8),range(4))]
    # The constant term in z needs only the unscaled row block.
    for d,start in enumerate([4,0]):
        W=[row if start<=i<start+4 else [0]*8 for i,row in enumerate(T)]
        f=polynomial(W,range(8));g=got[d]
        # The leading z^4 term has only the unscaled rows variable.
        want=[([0,0,0,0,16,0,25,0,4],[4,0,25,0,16,0,0,0,0]),
              ([0,0,0,0,16,0,0,0,4],[4,0,0,0,16,0,0,0,0])][d]
        check((f,g)==want,'characteristic edges')
        print('frame',d,'constant and leading z coefficients times 4, low to high',f,g)
def gap(R,p):
    n=4
    dim=[];L=[];V=[]
    for h in eye(12):
        V.append({1:h[:4],2:h[4:8],4:h[8:]})
    for t in range(7):
        V=[layer(s,R,p,(t+1)%2) for s in V]
        for i in sorted({j for S in V for j in S if j<t+2}):
            L.extend(tr([s.get(i,[0]*n) for s in V]))
        T=kernel(L,p);dim.append(len(T))
        if t==5:U=T
    check(dim[-2:]==[1,0] and all(any(U[0][4*i:4*i+4]) for i in range(3)))
    return dim,U[0]
def frame(x,y,p):
    # Complete the normalized pair x,y to an ordered symplectic basis.
    check(pair(x,y,p)==1)
    P=[x,y]
    H=kernel(mul(P,J(4),p=p),p)
    v=H[0];u=next(t for t in H if pair(v,t,p))
    w=pow(pair(v,u,p),-1,p);P+=[v,[w*a%p for a in u]]
    S=tr(P);check(sym(S,p));return S
def mate(x,p):
    for v in eye(4):
        h=pair(x,v,p)
        if h:return [y*pow(h,-1,p)%p for y in v]
    raise ValueError('zero')
def dress(R,p):
    A,B,C,D=parts(R);z,l=eye(4)[:2]
    az=mv(A,z,p);cz=mv(C,z,p)
    y=mv(inv(B,p),mv(A,l,p),p)
    w=mv(R,[-v for v in l]+y,p)
    check(not any(w[:4]))
    S=inv(frame(cz,[-i%p for i in w[4:]],p),p)
    Y=mul(frame(y,mate(y,p),p),inv(frame(az,mate(az,p),p),p),p=p)
    G=mul(diag(eye(4),S),R,diag(eye(4),Y),p=p)
    perfect(G,p)
    v={1:[-i%p for i in l],2:az,3:z}
    check(layer(v,G,p,1)=={i+1:x for i,x in v.items()})
    check(pair(z,v[1],p)==p-1)
    return S,Y
def windows(R,p,w):
    # Direct exterior kernel for every relative displacement and initial parity.
    mx=[];quant=[]
    for start in (0,1):
        cols=[{start+i:v[4*i:4*i+4] for i in range(w)} for v in eye(4*w)]
        for t in range(8):
            cols=[layer(v,R,p,(t+1)%2) for v in cols]
            if t not in [5,7]:continue
            J0=sorted({j for v in cols for j in v})
            bank={j:tr([s.get(j,[0]*4) for s in cols]) for j in J0}
            dd=qq=0
            for low in range(start-w+1-t-1,start+w+t+1):
                H=kernel([row for j in J0 if not low<=j<low+w for row in bank[j]],p)
                dd=max(dd,len(H))
                qq=max(qq,int(any(pair(v,u,p) for v in H for u in H)))
            mx.append(dd);quant.append(qq)
    check(max(quant[::2])==1 and max(mx[1::2])==0,'temporal channel')
    return mx,quant
def pair5(R):
    outs=['3112441204022324','3210322101032324']
    ins=['1243441143322210','4312441122112201']
    for rows in (outs,ins):check(pair(*[list(map(int,x)) for x in rows],5)==4)
    for g,u in zip(outs,ins):
        S={1+j:list(map(int,g[4*j:4*j+4])) for j in range(4)}
        for i in range(6):S=layer(S,R,5,(i+1)%2)
        check(S=={6+j:list(map(int,u[4*j:4*j+4])) for j in range(4)})
    print('p=5 pair at 1..4 -> 6..9 passed. Pairing 4 on both sides.')
def main():
    integer_check()
    records={}
    primes=[p for p in range(3,258,2) if all(p%d for d in range(2,int(p**0.5)+1))]
    for p in primes:
        if p in (3,5):
            R=json.loads(Path('six.json' if p==3 else 'p5.json').read_text())['backward']
            if p==5:pair5(R)
            dim,U=gap(R,p)
            print('p',p,'gap nullities',dim,'start',U)
            records[p]=dict(gap_label=U)
        else:R=scale(pow(20,-1,p),M,p)
        perfect(R,p)
        P=floquet(R,p);slopes(P)
        check(all(edge_gcd(P,v,p)==[1] for v in [-1,1]))
        check(short(R,p)==short(reflect(R),p)==0)
        S,Y=dress(R,p)
        if p<=13:
            print('p',p,'t3,t4 x two initial parities, dims and quantum flags',windows(R,p,4))
            records.setdefault(p,{}).update(post_right=S,pre_right=Y)
    print(len(primes),'odd prime checks through 257 including local redress and both spectrum edges.')
    Path('redress.json').write_text(json.dumps(records,indent=1)+'\n')
if __name__=='__main__':main()
