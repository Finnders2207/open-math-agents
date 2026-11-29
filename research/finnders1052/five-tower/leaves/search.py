"""Exact upper bounds for the nonbinary core when no odd component supplies 5."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt,prod
import json,sys
from pathlib import Path

def prime(n):
    return n>=2 and all(n%d for d in range(2,isqrt(n)+1))
bound=int(sys.argv[2]) if len(sys.argv)>2 else 2048
slots=int(sys.argv[1]) if len(sys.argv)>1 else 3
depth = int(sys.argv[3]) if len(sys.argv)>3 else 0
binary_min = int(sys.argv[4]) if len(sys.argv)>4 else 125
mode = sys.argv[5] if len(sys.argv)>5 else "present"
assert mode in ("present", "absent", "unrestricted")
use_residues = len(sys.argv)>6 and sys.argv[6] == "residues"
five_present = mode == "present"
base_core = (41,) if five_present else (5,) if mode == "unrestricted" else ()
candidates=[p for p in range(7,4000) if (not five_present or p!=41) and prime(p)]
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
        if (mode != "unrestricted" and k%5==0) or k%p==0 or r in U:
            continue
        if any(r>v and r%v==0 for v in (5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97)):
            continue
        best=max(best,path_bound(r,U,d-1))
    return min(weight(p),F(p+1,p)*best)

@lru_cache(None)
def known(U):
    geom=prod((F(p,p-1) for p in U), start=F(1))
    chars=prod((F(p,p-(1 if p%3==1 else -1)) for p in U), start=F(1))
    loss=geom-1+(chars-1)/3
    mers=F(2048,2047)*prod(path_bound(p,U,depth) for p in (7,31,127) if p not in U)
    factor=(F(26,25) if five_present else 1)*(1+F(1,2**binary_min))*mers*prod(1+F(1,p*p) for p in U)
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
    return geom,chars,loss,factor

@lru_cache(None)
def residue_options(i,left):
    pool=candidates[i:]
    positive=[p for p in pool if p%3==1][:left]
    negative=[p for p in pool if p%3==2][:left]
    assert len(positive)==len(negative)==left
    options=[]
    for count in range(left+1):
        other=positive[:count]+negative[:left-count]
        g=prod((F(p,p-1) for p in other),start=F(1))
        h=prod((F(p,p-(1 if p%3==1 else -1)) for p in other),start=F(1))
        repeated=prod(1+F(1,p*p) for p in other)
        options.append((g-1,h-1,repeated))
    return options

def upper(U,i,left):
    geom,chars,loss,factor=known(U)
    if use_residues:
        largest=F(0)
        for g,h,extra in residue_options(i,left):
            tail=loss+geom*g+chars*h/3
            if tail>=1: return None
            largest=max(largest,factor*extra/(1-tail))
        return largest
    other=candidates[i:i+left]
    loss+=F(4,3)*geom*(prod(F(p,p-1) for p in other)-1)
    factor*=prod(1+F(1,p*p) for p in other)
    return factor/(1-loss) if loss<1 else None

def visit(i,U,left):
    global worst
    assert i+left<=len(candidates),('increase prime list',i,U,left)
    val=upper(U,i,left)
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

visit(0,base_core,slots)
out=Path(__file__).resolve().parent/f'cover-{slots}-{bound}-d{depth}{"" if binary_min == 125 else f"-a{binary_min}"}{"" if five_present else "-no5" if mode=="absent" else "-any"}{"-res" if use_residues else ""}.json'
out.write_text(json.dumps({'slots':slots,'cut':bound,'depth':depth,'binary_min':binary_min,'five_present':five_present,'mode':mode,'residues':use_residues,'leaves':leaves,'worst':str(worst[0]),'worst_leaf':worst[1]},separators=(',',':'))+'\n')
print('CLOSED',len(leaves),'certified leaves; maximum',float(worst[0]),'at',worst[1],flush=True)
