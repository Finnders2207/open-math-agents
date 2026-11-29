"""Exact proof checker for the sharp half bound with a four-colorable core."""
from collections import Counter
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json

HALF = F(1, 2)
BANDS = [(F(0), F(3,20), F(7,20)),
         (F(3,20), F(19,100), F(8,25)),
         (F(19,100), F(1,5), F(31,100))]


def below_kappa(value, r):
    radicand = 3 + 6*r + 4*r*r
    difference = radicand + 1 - 3*(1+2*r)**2*value
    return difference >= 0 and difference**2 >= 4*radicand


def check_moments(i, low_r, high_r, low_m, high_m, cap):
    z = F(i, 100)
    assert 0 <= z <= HALF
    lower = (1-high_r)*low_m
    upper = (1-low_r)*high_m
    assert 0 < lower <= upper < 1 and 3*lower+2*low_r > 1
    c = (1-upper)*(3*lower+2*low_r-1)/(3*upper*(1+2*high_r)+4*high_r**2)
    d = (1-lower)*(3*upper+2*high_r-1)/(3*lower*(1+2*low_r)+4*low_r**2)
    t = lower+2*low_r*c
    u = upper+2*high_r*d
    assert 0 < c <= d and 0 < t <= u < 1
    assert HALF-high_r*(1-z) >= cap and lower >= HALF-low_r*z
    assert c >= z*max(u,1-t) and d <= (1-z)*min(t,1-u)
    assert d <= min(t*(1-t),u*(1-u)) and z*(1-z) <= c


def trial_row(code, low_r, high_r, low_m, high_m, cap):
    assert isinstance(code,int) and 0 <= code <= 81
    z = F(code//2,40)
    assert HALF-high_r*max(z,1-z) >= cap
    r = high_r if z < HALF else low_r
    p = (HALF-r*z)/(1-r)
    side = 1-high_m if code%2 else low_m
    take = min(1,p/side)
    fill = max(0,(p-side)/(1-side))
    own = max(0,2*take-1)
    if code%2:
        return (0,own,fill,z*fill,z*take,z*z)
    return (own,0,fill,z*take,z*fill,z*z)


def check_tree(node, low_r, high_r, low_m, high_m, cap, counts):
    if node == 'x':
        assert (1-high_r)*low_m >= 2*cap
        counts['empty'] += 1
        return
    if type(node) is int:
        check_moments(node, low_r,high_r,low_m,high_m,cap)
        counts['moment'] += 1
        return
    if node[0] in ('r','m'):
        assert len(node)==3
        if node[0]=='r':
            mid=(low_r+high_r)/2
            check_tree(node[1],low_r,mid,low_m,high_m,cap,counts)
            check_tree(node[2],mid,high_r,low_m,high_m,cap,counts)
        else:
            mid=(low_m+high_m)/2
            check_tree(node[1],low_r,high_r,low_m,mid,cap,counts)
            check_tree(node[2],low_r,high_r,mid,high_m,cap,counts)
        return
    total=0
    weighted=[F(0)]*6
    for code,weight in node:
        assert type(weight) is int and weight>0
        row=trial_row(code,low_r,high_r,low_m,high_m,cap)
        total+=weight
        for i,coefficient in enumerate(row):
            weighted[i]+=weight*coefficient
    assert total>0
    j,h,g,b1,b2,w=(x/total for x in weighted)
    bound=max(g,(j+2*g)/3,(h+2*g)/3,b1,b2,w)
    assert below_kappa(bound,low_r), (low_r,low_m,bound)
    counts['finite mixture']+=1


def sqrt_bounds(value):
    scale=10**7
    n=isqrt((value.numerator*scale**2)//value.denominator)
    return F(n,scale), F(n+1,scale)


def check_construction():
    # Enclose the maximizing M and signs of all proposed edge masses uniformly.
    for i in range(200):
        l,u=F(i,1000),F(i+1,1000)
        root_lo=sqrt_bounds(3+6*l+4*l*l)[0]
        root_hi=sqrt_bounds(3+6*u+4*u*u)[1]
        M=(root_lo-4*u*u)/(3*(1+2*u))
        N=(root_hi-4*l*l)/(3*(1+2*l))
        assert 0<M<=N<1 and 1-u-3*N/2>0
        assert 3*M+2*l-1>0 and 2-3*N-2*u>0
        g_low=2/(3*N+2*u-1)
        assert g_low-4*(N+u-HALF)-2*N>0


if __name__ == '__main__':
    trees=json.loads(Path(__file__).with_name('continuous-four-core.json').read_text())
    assert len(trees)==len(BANDS)
    counts=Counter()
    for tree,(l,u,a) in zip(trees,BANDS):
        assert below_kappa((1-2*a)/(4*(1-a)**2),l)
        check_tree(tree,l,u,HALF,F(7,8),a,counts)
        assert 2*a/(1-u) <= F(7,8)
    check_construction()
    print("Entire 80–100% cover interval verified:",dict(counts))
    print("Extremal mass feasibility verified on all 200 parameter intervals.")
