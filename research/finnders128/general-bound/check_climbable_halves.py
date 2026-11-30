"""Integer checks for the climbable proof with arbitrary class masses."""
from fractions import Fraction as F
from itertools import product
from random import Random


def check(entries):
    x, y, z = map(sum, zip(*entries))
    total = x+y+z
    if not total:
        return False
    alpha = max(sum(max(a,c) for a,b,c in entries), sum(max(b,c) for a,b,c in entries),
                max(z-c+a+b for a,b,c in entries))
    assert all(x-a+c <= alpha and y-b+c <= alpha and z-c+a+b <= alpha for a,b,c in entries)
    assert all(c <= 3*alpha-total for a,b,c in entries)
    if 5*alpha > 2*total:
        return False
    assert 2*x < total and 2*y < total and z > 0
    e_a = sum(a*c for a,b,c in entries)
    e_b = sum(b*c for a,b,c in entries)
    edge_bound = z*(alpha-z)+sum(c*c for a,b,c in entries)
    assert e_a+e_b <= edge_bound and 2*edge_bound <= alpha**2
    p = F(total-2*x, 2*z)
    assert 2*(x+p*z) == 2*(y+(1-p)*z) == total
    assert p*(1-p)*(e_a+e_b) <= F(alpha**2,8)
    return True


if __name__ == '__main__':
    count = inner = 0
    for w in product(range(3), repeat=9):
        inner += check([w[0:3],w[3:6],w[6:9]])
        count += 1
    rng = Random(159)
    for k in (4,6,10,20):
        for _ in range(1000):
            w = [tuple(rng.randrange(15)+1 for _ in range(3)) for _ in range(k)]
            inner += check(w)
            count += 1
    for k in (5,6,12):
        for _ in range(1000):
            w = [tuple(rng.randint(95,105) for _ in range(3)) for _ in range(k)]
            inner += check(w)
            count += 1
    assert check([(1,1,1),(1,0,0),(0,1,0)])
    print(f'PASS: {count} mass assignments, {inner} in the small-independence case; balanced pentagon included.')
