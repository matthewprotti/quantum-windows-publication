"""Exact control. Direct gate action on coefficient arrays with absolute sites.
No imports from the original verification package. Python 3.10+ and SymPy."""
from make_data import load_matrices
import sympy as s
import json,sys
from collections import Counter
def require(b):
    if not b:raise ValueError("control failed")
def layer(v,R,p,j):
    new={}
    for k in {i-((i-j)%2) for i in v}:
        a=R*s.Matrix.vstack(v.get(k,s.zeros(4,v[next(iter(v))].cols)),v.get(k+1,s.zeros(4,v[next(iter(v))].cols)))
        a=a.applyfunc(lambda x:int(x)%p)
        for t in (0,1):
            row=a[4*t:4*t+4,:]
            if any(row):new[k+t]=row
    return new
def rank(L,p):
    pivots={}
    for row in L:
        r=list(map(int,row))
        for j,x in enumerate(r):
            if not x%p:continue
            if j in pivots:
                r[:]=[(a-x*b)%p for a,b in zip(r,pivots[j])]
            else:
                pivots[j]=[(a*pow(x,-1,p))%p for a in r]
                break
    return len(pivots)
def placements(R,p,t):
    out={}
    for a in (0,1):
        v={a+i:s.eye(16)[4*i:4*i+4,:] for i in range(4)}
        for j in range(1,2*t+1):v=layer(v,R,p,j)
        for start in range(min(v)-3,max(v)+1):
            M=[r for i,B in sorted(v.items()) if not start<=i<start+4 for r in B.tolist()]
            out[a,start]=rank(M,p)
    return out
def rotate(R):return R[[4,5,6,7,0,1,2,3],[4,5,6,7,0,1,2,3]]
def main(g):
    R=g['Six']
    S=(R*s.diag(s.eye(4),g['Rotation'])).applyfunc(lambda x:int(x)%3)
    det=[]
    for T in (S,rotate(S)):
        A,B,C,D=T[:4,:4],T[:4,4:],T[4:,:4],T[4:,4:]
        det.append(int((A*(D-C*A.inv_mod(3)*B)*A+B*A*C).det()%3))
    require(det==[2,2])
    seed={i:s.Matrix(list(map(int,row))) for i,row in enumerate('0022 0020 0001 1010 0222'.split(),2)}
    v=seed
    for j in range(1,25):
        v=layer(v,S,3,j)
        require(v=={i-j:lab for i,lab in seed.items()})
    p4=placements(S,3,4)
    require(len(p4)==44 and set(p4.values())=={16})
    out={'rotated_gate':{'L_determinants':det,'one_step_translation_and_layers_checked':24,
        't4_all_placements':[[a,b,r] for (a,b),r in p4.items()]}}
    for p in (3,5,7,11,13,17,19,23,29,31):
        T={3:R,5:g['Five']}.get(p)
        if T is None:T=(g['Integer']*pow(20,-1,p)).applyfunc(lambda x:int(x)%p)
        x=placements(T,p,3); y=placements(T,p,4)
        require(len(x)==36 and x[1,6]<=14 and len(y)==44 and set(y.values())=={16})
        out[p]={'t3_ranks':dict(Counter(x.values())), 't3_rank_1_6':x[1,6],'t4_ranks':dict(Counter(y.values()))}
    print(json.dumps(out,indent=2))
if __name__=='__main__':main(load_matrices(sys.argv[1]))
