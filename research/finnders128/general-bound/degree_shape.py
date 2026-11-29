"""Verify maximum-degree and side-average bounds using existing rational inequalities."""
from fractions import Fraction as F
from pathlib import Path
import json
import check_maxcut as ck
from collections import Counter

root=Path(__file__).resolve().parent
def high():
    d=F(7,20); lam=F(27,1000); R=F(3197,10000)
    lower=(R-2*lam*(1-lam)*d)/(1-lam)**2
    for i,(cut,ceiling) in enumerate(((F(2,47),lower),(F(1,25)/(1-lam)**2,R))):
        ck.verify(root/f'degree-2483-100000-7-20-{i}.json',F(2483,100000),cut,ceiling)

def shape(write=False):
    target=F(4969,200000)  # 0.024845
    lam=F(3,100);R=F(3197,10000)
    lower=(R-lam**2/2)/(1-lam**2)
    for i,(cut,ceiling) in enumerate(((F(2,47),lower),(F(1,25)/(1-lam)**2,R))):
        # Strict inequality for the closed-form maximum without a square root.
        # (sqrt(R/2) - sqrt(R/4-I/2))^2 < target.
        A=ceiling/2;B=ceiling/4-cut/2
        assert 0<B<A and (A+B-target)**2<4*A*B
        path=root/f'side-mean-{i}.json'
        if write:
            import maxcut_cover as gen
            gen.I,gen.R,gen.T=cut,ceiling,target
            data=[gen.small(F(1,2),F(3,4),False),gen.small(F(3,4),F(4,5),False),gen.small(F(4,5),F(1),True)]
            path.write_text(json.dumps(data,separators=(',',':'))+'\n')
        ck.I,ck.R,ck.T,ck.counts=cut,ceiling,target,Counter()
        data=json.loads(path.read_bytes())
        assert len(data)==3
        for tree,(l,r,capped) in zip(data,[(F(1,2),F(3,4),False),(F(3,4),F(4,5),False),(F(4,5),F(1),True)]):
            ck.split(tree,l,r,lambda n,a,b:ck.slopes(n,a,b,capped))
        print("Side-average",i,target,dict(ck.counts))
if __name__=='__main__':
    import sys
    if sys.argv[1:] == ['generate']:
        shape(True)
    else:
        high();shape()
