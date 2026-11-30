"""Check all splits of an induced three-color core into sorted color sizes."""
from fractions import Fraction as F
from pathlib import Path
import json
import sys

from check_bipartite_extraction import verify as bipartite
from check_independent_extraction import check_certificate, check_stages


def verify(filename):
    path=Path(filename)
    data=json.loads(path.read_text())
    hi,mass,cap,union,step=(F(data[k]) for k in ('upper','mass','cap','union','step'))
    assert 0<mass<1 and 0<step<=1 and 0<cap<union<1
    tag=str(hi).replace('/','_')+'.json'
    hi1,cap1,tol1=check_certificate(path.with_name('extract-'+tag),True)
    hi2,cap2,tol2=bipartite(path.with_name('bipartite-'+tag))
    assert hi<=min(hi1,hi2) and cap>=cap1 and union>=cap2
    tolerance=min(tol1,tol2)
    cases=iter(data['cases'])
    used=0
    # For coordinates a>=b>=c with a+b+c=mass we have b>=(mass-a)/2.
    a=mass/3
    while a<cap:
        a1=min(a+step,cap)
        b=(mass-a1)/2
        end=min(a1,union-a)
        while b<=end:
            b1=min(b+step,end)
            c=mass-min(a1+b1,union)
            proof=next(cases)
            assert list(map(F,proof['sizes'][:3]))==[a,b,c]
            upper,_,margin=check_stages(proof,3,True)
            assert upper>=hi
            tolerance=min(tolerance,margin)
            used+=1
            if b1==end:
                break
            b=b1
        a=a1
    assert next(cases,None) is None
    return hi,mass,used,tolerance


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    for filename in sys.argv[1:]:
        print(filename,*verify(filename))
