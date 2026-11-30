"""Exact codegree checks on cyclic pair matrices and stability constants."""
from fractions import Fraction as F
from itertools import product


def test_pair_matrices():
    n = 5
    # Independent cyclic shifts on the three pairs keep all row and column means fixed.
    examples = [(0,), (1, 4), (0, 1), (0, 2, 3)]
    checked = triangle_free = 0
    for ab, ac, bc in product(examples, repeat=3):
        x, y, z = (F(len(s), n) for s in (ab, ac, bc))
        triangles = F(sum((j-i) % n in bc for i in ab for j in ac), n*n)
        triangle_free += triangles == 0
        a, b, c = F(7, 20), F(3, 10), F(7, 20)
        m, mean = b*x+c*y, b*x*x+c*y*y
        # Translation invariance permits fixing the root at zero.
        codegrees = [b*F(sum((i-u) % n in ab for i in ab), n)
                     + c*F(sum((i-u) % n in ac for i in ac), n) for u in range(n)]
        assert sum(codegrees)/n == mean
        variance = sum((value-mean)**2 for value in codegrees)/n
        assert variance >= 4*b*c*(x*y*z-triangles)**2/(z*(1-z))
        if 0 <= F(1, 2)-m <= a:
            fill = (F(1, 2)-m)/a
            slope = min(fill/(m-mean), (1-fill)/mean)
            weights = [fill-slope*(value-mean) for value in codegrees]
            assert min(weights) >= 0 and max(weights) <= 1
            assert m+a*sum(weights)/n == F(1, 2)
            actual = b*c*triangles + a*sum(p*q for p, q in zip(weights, codegrees))/n
            assert actual == b*c*triangles + a*(fill*mean-slope*variance)
            checked += 1
    assert checked > 0 and triangle_free > 0
    print('cyclic matrices', len(examples)**3, 'triangle-free', triangle_free, 'feasible roots', checked)


def test_constants():
    epsilon = F(1, 50000)
    low, high = F(333, 1000), F(334, 1000)
    theta = F(20, 3)*epsilon
    half = F(1, 2)
    assert low <= F(1, 3)-theta <= F(1, 3)+theta <= high
    assert low/high > F(99, 100) and F(1, 2)/F(99, 100) < F(51, 100)
    assert F(49, 100) <= (half-high)/high <= (half-low)/low <= F(51, 100)
    assert 2/(low**2*F(49, 100)) <= 37 and 37*F(51, 100) < 19
    x = F(9, 25)
    assert 1/(high*(half-high)) < F(181, 10)
    assert 2*high-half < F(17, 100) and F(181, 10)*x*F(17, 100) < F(1108, 1000)
    assert F(181, 10)*F(51, 100)+F(1108, 1000)*2*theta/epsilon < 25
    assert (19+2*25)*F(3, 2) <= 104
    edits = 104*epsilon
    assert edits < x**3
    fill = F(3, 2)-2*x
    slope = (1-fill)/(2*x*x)
    cost = (2*fill*x*x-4*slope*(x**3-edits)**2/(x*(1-x))+2*edits)/9+2*theta
    assert cost == F(26164721, 1312200000) < F(1, 50)
    print('three-color density', F(6, 25)+epsilon, 'cost', cost)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    test_pair_matrices()
    test_constants()
