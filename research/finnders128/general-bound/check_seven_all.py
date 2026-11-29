"""Exact interval and support trees for the exponent-seven density gap."""
from pathlib import Path
from math import isqrt
from fractions import Fraction as F
import json
from check_order_seven import verify,N,C,COS,phase
from check_seven_rank_four import SCALE,IX,P,dense,common,walk

def groups(boxes):
    ans={}
    for box in boxes:
        a,b,c,d=box[:4]
        def bound(x,y):
            return isqrt(SCALE**2*x**3*y//(N*N*(N-x)*(N-y)))
        r,s=bound(c,d),bound(d,b)
        k,peak=(2,r) if r>=s else (3,s)
        assert 14*peak>SCALE
        key=(k,50*box[k]//N)
        ans.setdefault(key,[]).append((*box,9*peak//10))
    return ans

def hull(group,k,directions):
    out=[]
    for t in directions:
        assert len(t)==5 and all(type(i)==int for i in t) and t[-1]<=0
        cap=max(SCALE*sum(t[i]*box[i+(4 if t[i]>0 else 0)] for i in range(4))+N*t[4]*box[8] for box in group)
        terms=[]
        for x,y in P:
            v=t[x]*2*C if x<4 else 0
            if x==k:v+=t[4]*(COS[phase(y)]+int(y!=0))
            terms.append((IX[x,y],F(v,2*C*7)))
        out.append(dense(terms,F(cap,N*SCALE)))
    # The scalar enumeration restricted the total degree independently of its boxes.
    for sign,bound in ((-1,222),(1,245)):
        out.append(dense([(IX[p],sign) for p in P],F(sign*49*bound,1000)))
    return out

if __name__=='__main__':
    assert __debug__
    boxes=set();verify(222,245,True,survivors=boxes,cell_width=N//512)
    sets=groups(boxes);base=common(0)
    cert=json.loads(Path(__file__).with_name('seven-all.json').read_text())
    assert sorted(tuple(x['group']) for x in cert)==sorted(sets)
    for part in cert:
        key=tuple(part['group']);rows=base+hull(sets[key],key[0],part['directions'])
        print(key,len(sets[key]),walk(rows,part['tree'],set()),flush=True)
