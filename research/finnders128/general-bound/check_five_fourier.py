"""Rational proof of the five-phase inequality and the 23/100 density bound."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import gcd


def phase_inequality(weights=(5, 5, 28, 10)):
    av, az, cubic_vz, cubic_zv = weights
    # Each entry is a lower bound on 400000 cos(2 pi j/5).
    assert 223606**2 <= 5*100000**2 <= 223607**2
    def cosine(j):
        return (400000, 123606, -323607)[min(j % 5, -j % 5)]

    def coefficient(i, j, k):
        return (av*cosine(i-j) + az*cosine(2*(i-j)) +
                cubic_vz*cosine(i+2*j+2*k) + cubic_zv*cosine(i+j-2*k))

    triples = tuple(product(range(4), repeat=3))
    coeff = {(i,j,k): sum(coefficient(a+1, b+1, c+1)
                          for a,b,c in permutations((i,j,k))) for i,j,k in triples}
    def form(x, y, z):
        return sum(x[i]*y[j]*z[k]*coeff[i,j,k] for i,j,k in triples)

    def visit(vertices, depth):
        if all(form(vertices[i], vertices[j], vertices[k]) >= 0
               for i,j,k in combinations_with_replacement(range(4), 3)):
            return 1, depth
        assert depth < 28
        def distance(pair):
            x, y = (vertices[k] for k in pair)
            return F(sum(abs(a*sum(y)-b*sum(x)) for a,b in zip(x,y)), sum(x)*sum(y))
        i,j = max(combinations(range(4), 2), key=distance)
        x,y = vertices[i], vertices[j]
        middle = [a*sum(y)+b*sum(x) for a,b in zip(x,y)]
        normalizer = gcd(*middle)
        middle = tuple(a//normalizer for a in middle)
        left, right = list(vertices), list(vertices)
        left[i] = right[j] = middle
        c, d = visit(left, depth+1)
        e, f = visit(right, depth+1)
        return c+e, max(d,f)
    return visit([tuple(int(i==j) for i in range(4)) for j in range(4)], 0)


def density_bound():
    # Each interval endpoint is stored as a numerator over N.
    N = 2**20
    def visit(box):
        a,A,b,B,w,W = box
        if b>W or 20*(a+2*b+2*w)>23*N or 200000*a+261803*b+38196*w>70000*N:
            return 0
        if 2*A+3*B+W<=N and 2*(w+max(a,b))>=N:
            return 0
        if (9*(N-w)**2-w*w)*A+(12*B+4*W)*(N-w)**2<=4*N*(N-w)**2:
            return 0
        ell = min(0, 100000*a+61803*b-161804*W)
        variance = B*(N-B)+W*(N-W)
        if (5*ell*variance + 500000*a*(b*b+w*w) +
                2800000*b*w*w + 1000000*b*b*w) > 0:
            return 0
        widths = (A-a, B-b, W-w)
        axis = max(range(3), key=widths.__getitem__)
        assert widths[axis]>1, box
        p = 2*axis
        middle = (box[p]+box[p+1])//2
        left, right = list(box), list(box)
        left[p+1] = right[p] = middle
        return 1+visit(left)+visit(right)
    return visit((0,N,0,N//2,0,N//2))


if __name__ == '__main__':
    assert __debug__
    print('Phase simplices and maximum depth:', *phase_inequality())
    print('Density box bisections:', density_bound())
