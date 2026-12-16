"""Build the six exact certificates directly from the printed matrices."""
from pathlib import Path
import sympy as s
import json, re, math
def load_matrices(f):
    a=Path(f).read_text()
    def extract(name):
        raw=a.split('\\'+name+'Matrix}')[1].split('\\end')[0].strip().splitlines()[1:]
        return s.Matrix([[int(x) for x in re.findall(r'-?\d+',l)] for l in raw])
    return {k:extract(k) for k in ('Six','Five','Integer','Rotation')}
def cases(gates):
    for name,p,scale in [('Six',3,1),('Five',5,1),('Integer',0,20)]:
        R=gates[name]
        for t in range(2):
            A,B,C,D=R[:4,:4],R[:4,4:],R[4:,:4],R[4:,4:]
            idx=1 if name=='Integer' or name=='Six' and t==0 else 0
            L=A*(D-C*A.inv()*B)*A+B*A*C
            W=s.Matrix.vstack(*[(L*C**j)[idx,:] / scale**(3+j) for j in range(4)])
            def canon(x):return int(x.p)*pow(int(x.q),-1,p)%p if p else str(x)
            # Fraction-free auxiliary matrices, before reduction into the field.
            U=C*A.inv()
            a=math.lcm(*(int(x.q) for x in U))
            U=a*U
            G=a*L
            O=s.Matrix.vstack(*[(G*C**j)[idx,:] for j in range(4)])
            H=O.inv()
            d=math.lcm(*(int(x.q) for x in list(H)+list(A.inv())+list(R.inv())))
            H=d*H
            J=[H[:,j]*s.eye(4)[idx,:] for j in range(4)]
            assert U*A==a*C and G==A*(a*D-U*B)*A+a*B*A*C
            assert sum((J[j]*G*C**j for j in range(4)),s.zeros(4))==d*s.eye(4)
            assert (d%p!=0 if p else set(s.factorint(d))<={2,3,5})
            assert (A.det()%p!=0 if p else set(s.factorint(abs(A.det())))<={2,3,5})
            yield name+('R' if t else 'F'),p,scale,idx,[A,B,C,D,U,G,*J,d*A.inv(), *(d*R.inv()[j:j+4,k:k+4] for j in (0,4) for k in (0,4))],a,d,canon(W.det()),[[canon(x) for x in W.row(k)] for k in range(4)]
            R=R[[4,5,6,7,0,1,2,3],[4,5,6,7,0,1,2,3]]
if __name__=='__main__':
    import sys
    gates=load_matrices(sys.argv[1])
    print(json.dumps({n:dict(p=p,scale=scale,row_one_based=i+1,observations=obs,determinant=det,a=a,d=d) for n,p,scale,i,_,a,d,det,obs in cases(gates)},indent=2))
