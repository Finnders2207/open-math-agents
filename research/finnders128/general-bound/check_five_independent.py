"""Fourier coefficients of independent sets on the 5 by 5 toroidal grid."""
from fractions import Fraction as F
from itertools import product


def verify():
    rows = [mask for mask in range(32)
            if all(not (mask>>j & mask>>((j+1)%5) & 1) for j in range(5))]
    count = 0
    bounds = [F(0), F(0)]
    for masks in product(rows, repeat=5):
        if any(masks[i] & masks[(i+1)%5] for i in range(5)):
            continue
        points = [(i,j) for i,mask in enumerate(masks)
                  for j in range(5) if mask>>j & 1]
        deficit = 10-len(points)
        assert deficit >= 0
        for slot,k in enumerate((0,2)):
            h = [0]*5
            for i,j in points:
                h[(i+k*j)%5] += 1
            # Four times the squared Fourier sum is X + Y sqrt(5).
            corr = [sum(h[t]*h[(t+s)%5] for t in range(5)) for s in range(3)]
            X, Y = 4*corr[0]-2*(corr[1]+corr[2]), 2*(corr[1]-corr[2])
            if deficit == 0:
                assert X == Y == 0
                continue
            # (3+sqrt(5))² / 4 = (7+3 sqrt(5))/2.
            # Compare 4 |sum|² with 4 times that squared bound times deficit².
            u, v = 14*deficit**2-X, 6*deficit**2-Y
            assert (u >= 0 and v >= 0 or
                    u >= 0 > v and u*u >= 5*v*v or
                    v >= 0 > u and 5*v*v >= u*u)
            # Also record an outward rational bound for inspection.
            upper = F(X) + Y*(F(223607,100000) if Y>=0 else F(223606,100000))
            bounds[slot] = max(bounds[slot], upper/(4*deficit**2))
        count += 1
    assert count == 25531
    return count, bounds


if __name__ == '__main__':
    assert __debug__ and 223606**2 <= 5*100000**2 <= 223607**2
    n,b = verify()
    print('Independent subsets:', n, 'squared ratio upper bounds:', *(str(x) for x in b))
    d, w = F(23,100), F(7,20)
    assert d*w**3 > F(21,8)**2*(1-d)*(1-w)*(F(2,5)-w)**2
