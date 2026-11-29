"""Exact two-variable bounds on ordered density at most 227/1000."""
from fractions import Fraction as F
from itertools import combinations


def verify(parts):
    # These are lower bounds for (3+sqrt(5))/2 and (3-sqrt(5))/2.
    c, s = F(261803, 100000), F(38196, 100000)
    assert (2*c-3)**2 <= 5 <= (3-2*s)**2
    worst = F(0)
    for i in range(parts):
        l, r = F(i, 2*parts), F(i+1, 2*parts)
        # Each row is A*a+B*b <= C. Check all feasible polygon vertices.
        rows = [(1, 2, F(227, 200)-2*l), (2, c, F(7, 10)-s*l),
                (-1, 0, 0), (0, -1, 0), (0, 1, r)]
        for few in (False, True):
            active = rows.copy()
            if few:
                active += [(1, 0, F(1, 2)-l), (0, 1, F(1, 2)-l)]
                k = (9-(l/(1-l))**2)/8
            else:
                k = 1
            for (x, y, z), (u, v, t) in combinations(active, 2):
                det = x*v-y*u
                if not det:
                    continue
                a, b = F(z*v-y*t, det), F(x*t-z*u, det)
                if all(A*a+B*b <= C for A, B, C in active):
                    worst = max(worst, k*a+F(3, 2)*b+r/2)
    assert worst <= F(1, 2), worst
    return worst


if __name__ == '__main__':
    assert __debug__
    print('Largest upper bound on 4096 closed intervals:', verify(4096))
