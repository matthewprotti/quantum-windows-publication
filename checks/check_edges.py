"""Check the prime family by permutation expansions of the two edge determinants and propagation.
Standard library. Matrices and words transcribed from the displayed formulas, no imports from the project."""
from itertools import permutations
from fractions import Fraction as F
from collections import defaultdict
from math import prod
g3=[[int(x) for x in row] for row in '20010010 11102000 01000121 20001120 11100002 20020010 22010122 11001001'.split()]
g5=[[int(x) for x in row] for row in '34014411 23201220 01004334 30001130 20343104 03124402 31243020 30101120'.split()]
M=[[20,0,0,0,0,8,0,12],[0,-80,0,-30,-160,0,-60,0],[0,0,20,0,0,12,0,-22],[0,-30,0,-5,-60,0,-10,0],[0,-80,0,-40,-140,0,-40,0],[20,0,10,0,0,10,0,5],[0,10,0,-5,10,0,10,0],[-40,0,20,0,0,-20,0,10]]
gQ=[[F(a,20) for a in r] for r in M]
def digits(a,b):
    return [list(map(int,x)) for x in (a,b)]
words={3:(digits('1121100200001201','1201010010210000'),digits('0000002012022011','0220000010020011')),
  5:(digits('3112441204022324','3210322101032324'),digits('1243441143322210','4312441122112201')),
  0:([[0,0,0,32,0,0,-16,0,0,52,0,14,-30,0,-15,0],[-32,0,-16,0,0,56,0,16,4,0,0,0,0,0,0,0]],[[0,0,0,0,0,2,0,0,-16,0,0,0,0,-16,0,32],[0,120,0,45,104,0,-7,0,0,16,0,16,0,0,-16,0]])}
def pair(x,y):
    return red(sum(x[i]*y[i+1]-x[i+1]*y[i] for i in range(0,len(x),2)))
def sign(v):
    return (-1)**sum(x>y for i,x in enumerate(v) for y in v[i+1:])
def det(a):
    return red(sum(sign(v)*prod(r[j] for r,j in zip(a,v)) for v in permutations(range(len(a)))))
def edges(G,first):
    # W = (z bottom half; top half), z W(1/z) swaps the row scaling
    w=G[4:]+G[:4]
    n=8
    def poly(i=0,cols=(),powz=0,powx=0,coef=1):
        if i==n:
            D[powz,powx]+=coef*sign(cols)
            return
        for j in range(n):
            if j in cols:continue
            if j==i:poly(i+1,cols+(j,),powz,powx+1,coef)
            if w[i][j]:poly(i+1,cols+(j,),powz+((i<4)==first),powx,-w[i][j]*coef)
    D=defaultdict(int)
    poly()
    mult=1 if p else 4
    assert all(red(D[0,x])==0 for x in range(4))
    print('minus' if first else 'plus',[[str(red(mult*D[e,k])) for k in degree] for e,degree in [(0,range(8,3,-1)),(4,range(4,-1,-1))]])
def evolve(x):
    state={i+1:x[4*i:4*i+4] for i in range(4)}
    for n in range(6):
        out={}
        for k in range(-9-n%2,14,2):
            src=state.get(k,[0]*4)+state.get(k+1,[0]*4)
            z=[red(sum(a*b for a,b in zip(row,src))) for row in g]
            out[k],out[k+1]=z[:4],z[4:]
        state=out
    assert all(not any(x) for k,x in state.items() if k<6 or k>9)
    return sum((state[k] for k in range(6,10)),[])
for p,g in [(3,g3),(5,g5),(0,gQ)]:
    red=lambda x: x%p if p else x
    cols=list(zip(*g))
    for i,u in enumerate(cols):
        for j,v in enumerate(cols):
            assert pair(u,v)==red(((i^1)==j)*(-1)**i)
    dets=[det([r[j:j+4] for r in g[i:i+4]]) for i in (0,4) for j in (0,4)]
    assert all(dets)
    print('p',p or 'rational x4','dets',dets)
    x,y=words[p]
    print('pair',pair(*x),pair(*y))
    assert pair(*x)==pair(*y)!=0
    assert list(map(evolve,x))==y
    edges(g,True);edges(g,False)
