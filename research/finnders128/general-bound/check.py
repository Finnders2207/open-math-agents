"""Independent rational replay. Run with Python 3, with assertions enabled."""
from fractions import Fraction as F
from pathlib import Path
import json
assert __debug__
root=Path(__file__).resolve().parent

def replay(budget, bound, data, prefix_only=False):
    counts=[0,0]
    def mass_interval(node, low, high, left, right):
        if isinstance(node,list):
            assert len(node)==2
            mid=(low+high)/2
            mass_interval(node[0],low,mid,left,right)
            mass_interval(node[1],mid,high,left,right)
            return
        slope=F(node)
        assert isinstance(node,str) and slope<=0 and right<1
        for m in (low,high):
            # Each residual is a quadratic in the degree. Its discriminant
            # must be nonpositive, since the leading coefficient is negative.
            assert 4*(1+4*bound)*(m*(1+2*slope)-4*bound)+(8*bound-slope)**2<=0
            assert m>=4*left**2*bound
            assert (m-4*left**2*bound-slope*(1-right))**2+8*slope*m*(1-right)**2<=0
        counts[1]+=1
    def sizes(node,left,right):
        if isinstance(node,list):
            assert len(node)==2
            mid=(left+right)/2
            sizes(node[0],left,mid);sizes(node[1],mid,right)
            return
        j=budget
        if 4*left>=3:
            x=(2*left-1)/(2*left)
            extra=max(0,3-8*x)
            f=x*(1-2*x)/4+extra**2/32
            j=min(j,budget+f-bound)
        low=4*bound
        high=4*right**2*j
        if node==0:assert high<=low
        else:
            assert low<high and set(node)=={'mu'}
            mass_interval(node['mu'],low,high,left,right)
        counts[0]+=1
    assert len(data)==2
    sizes(data[0],F(1,2),F(3,4));sizes(data[1],F(3,4),F(33,40))
    if prefix_only:return counts
    # Above c=33/40, the exact neighborhood-removal lemma applies.
    a=F(7,40)
    assert 8*bound >= 4*a*(1-a)/(4-5*a)
    z=F(101,250) if budget==F(2,47) else F(2,5)
    H=budget*z+z*z/4-z**3/2
    derivative=budget+z/2-3*z*z/2
    assert H+derivative**2<=bound
    return counts

if __name__=='__main__':
    for I,T in [(F(2,47),F(12513,500000)),(F(1601,40000),F(24010001,1000000000)),(F(1,25),F(3,125))]:
        data=json.loads((root/f'partition-{T.numerator}-{T.denominator}.json').read_bytes())
        print('cut budget',I,'half bound',T,'size intervals, degree-moment certificates',replay(I,T,data))
