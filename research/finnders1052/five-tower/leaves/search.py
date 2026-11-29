"""Exact upper bounds for the nonbinary core when no odd component supplies 5."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt,prod
import json,sys
from pathlib import Path

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
candidates=[p for p in range(7,4000) if p!=41 and prime(p)]
bound=int(sys.argv[2]) if len(sys.argv)>2 else 2048
slots=int(sys.argv[1]) if len(sys.argv)>1 else 3
depth = int(sys.argv[3]) if len(sys.argv)>3 else 0
leaves=[]
worst=(F(0),None)

def weight(p):
    return F(p+1,p-1)

@lru_cache(maxsize=150000)
def path_bound(p,U,d):
    if d==0:
        return weight(p)
    # A simple parent r has r+1=2kp, and r≡1 (mod 3). No odd
    # component can supply a 5, or a second copy of the simple p.
    stop=13
    best=weight(2*(stop+1)*p-1)
    for k in range(1,stop+1,3):
        r=2*k*p-1
        if k%5==0 or k%p==0 or r in U:
            continue
        if any(r>v and r%v==0 for v in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)):
            continue
        best=max(best,path_bound(r,U,d-1))
    return min(weight(p),F(p+1,p)*best)

@lru_cache(None)
def known(U):
    geom=prod(F(p,p-1) for p in U)
    chars=prod(F(p,p-(1 if p%3==1 else -1)) for p in U)
    loss=geom-1+(chars-1)/3
    mers=F(2048,2047)*prod(path_bound(p,U,depth) for p in (7,31,127) if p not in U)
    factor=F(26,25)*(1+F(1,2**125))*mers*prod(1+F(1,p*p) for p in U)
    # Every u>1 with prime support in U has a unique exponent vector.
    def visit(i,u):
        nonlocal loss,factor
        if i<len(U):
            while 2*u<=bound+1:
                visit(i+1,u)
                u*=U[i]
            return
        if u==1: return
        h=2*u
        while h<=bound+1:
            q=h-1
            if q%3==1:
                delta=F(2,h)
                loss-=delta
                if q not in U and q!=5 and prime(q):
                    factor*=path_bound(q,U,depth)
            h*=2
    visit(0,1)
    assert loss>=0
    return geom,loss,factor

def upper(U,other):
    geom,loss,factor=known(U)
    # Every additional smooth u uses some unknown prime, all higher than
    # the search frontier. The parity-restricted sum over s costs ≤4/(3u).
    loss+=F(4,3)*geom*(prod(F(p,p-1) for p in other)-1)
    factor*=prod(1+F(1,p*p) for p in other)
    return factor/(1-loss) if loss<1 else None

def visit(i,U,left):
    global worst
    assert i+left<=len(candidates),('increase prime list',i,U,left)
    val=upper(U,candidates[i:i+left])
    if val is not None and val<2:
        leaves.append((i,U,left))
        if val>worst[0]:worst=(val,(i,U,left))
        return
    if left==0:
        print('UNRESOLVED fixed core',U,'value',float(val) if val else None,'cut',bound,flush=True)
        raise SystemExit(2)
    p=candidates[i]
    visit(i+1,tuple(sorted((*U,p))),left-1)
    visit(i+1,U,left)

visit(0,(41,),slots)
out=Path(__file__).resolve().parent/f'cover-{slots}-{bound}-d{depth}.json'
out.write_text(json.dumps({'slots':slots,'cut':bound,'depth':depth,'leaves':leaves,'worst':str(worst[0]),'worst_leaf':worst[1]},separators=(',',':'))+'\n')
print('CLOSED',len(leaves),'certified leaves; maximum',float(worst[0]),'at',worst[1],flush=True)
