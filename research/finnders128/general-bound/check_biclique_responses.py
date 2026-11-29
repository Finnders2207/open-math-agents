"""Enumerate the fair input signs for the receiving-component rules."""
from fractions import Fraction as F
from itertools import product

# The fourth sign represents any rank beyond the first three.
def correlations(single, majority):
    stats=[0]*4
    for signs in product((-1,1), repeat=4):
        response = single*signs[0]+majority*(1 if sum(signs[:3])>0 else -1)
        for j,sign in enumerate(signs):
            stats[j] += response * sign
    return [F(s,16) for s in stats]


def check():
    # Coefficients include the probability that this is the responding side.
    rank=(0,1,1,2)
    left=[correlations(0,464),correlations(0,464),correlations(464,0)]
    right=[correlations(0,536),correlations(72,464),correlations(392,144)]
    residual=[[max(0,232-(left[rank[i]][j]+right[rank[j]][i])/2)
               for j in range(4)] for i in range(4)]
    assert residual==[[0,0,0,0],[0,0,0,196],[0,0,0,196],[0,232,232,232]]
    return residual


if __name__=='__main__':
    assert __debug__
    print('Verified residual table',check())
