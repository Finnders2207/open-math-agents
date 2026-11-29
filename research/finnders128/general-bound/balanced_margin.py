"""Exact numerical slack in the balanced half-biregular theorem."""
from fractions import Fraction as F
def check(T):
    maximum=1-32*T
    collision=16*T
    corr=64*T-1
    product=(maximum-collision)/(2*corr)
    stack=[(F(0),maximum)];leaves=0
    while stack:
        lo,hi=stack.pop()
        tail=hi if lo==0 else min(hi,product/lo)
        capacity=1-maximum-hi
        num=capacity//tail
        bound=maximum**2+hi**2+num*tail**2+(capacity-num*tail)**2
        if bound<=collision:leaves+=1;continue
        if hi-lo<F(1,2**22):raise ValueError(float(lo))
        mid=(lo+hi)/2;stack.extend([(lo,mid),(mid,hi)])
    return leaves
if __name__=='__main__':
    t=F(199,10000)
    print('balanced cut bound',t,'majorization intervals',check(t))
