"""Exact residual profiles and affine phase patterns for exponent five."""
from fractions import Fraction as F
from itertools import product
from check_five_fourier import phase_inequality


def phase_patterns():
    counts = {}
    for tail in product(range(5), repeat=3):
        centers = (0, 0, *tail)
        heavy = {(i, (centers[i]+j) % 5) for i in range(5) for j in (-1,1)}
        allowed = {(i,j) for i,j in product(range(5), repeat=2)
                   if (2*i % 5, 2*j % 5) not in heavy}
        allowed -= {((-i-k) % 5, (-j-l) % 5) for i,j in heavy for k,l in heavy}
        counts[len(allowed)] = counts.get(len(allowed), 0) + 1
        if not any(tail):
            assert allowed == {(i,j) for i in range(5) for j in (1,4)}
        elif len(allowed) >= 4:
            assert len(allowed) == 4
            assert any(((i+k) % 5, (j+l) % 5) in heavy for i,j in allowed for k,l in allowed)
    assert counts == {0:24, 1:30, 2:60, 4:10, 10:1}
    return counts


def profiles(h):
    residual = []
    for A in range(0, 2*h//5+1, 2):
        for B in range(h//2+1):
            # Consider exactly the still-open density interval (23/100,6/25].
            lo = max(B, (23*5*h//100 - A-2*B)//2+1)
            hi = min((6*h//5-A-2*B)//2, 2*h//5 if A else h//2)
            for W in range(lo, hi+1):
                a,b,w = (F(i,h) for i in (A,B,W))
                ell = a+F(61803,100000)*b-F(161804,100000)*w
                if a+2*b+2*w+ell > F(7,10):
                    continue
                cost = a+3*b/2+w/2
                if w+max(a,b) < F(1,2):
                    cost += a/8*(1-(w/(1-w))**2)
                if cost <= F(1,2):
                    continue
                if (ell*(b*(1-b)+w*(1-w))/2 + a*(b*b+w*w)/2
                        + F(14,5)*b*w*w+b*b*w) > 0:
                    continue
                residual.append((A,B,W))
    return residual


def saturated_slice():
    # At w=2/5, show the spectral and half tests suffice outside the
    # structural case a>2/125 and b>3/25. Closed boxes use units 1/N.
    N = 5*2**15
    w = 2*N//5
    def cover(box):
        a,A,b,B = box
        if 125*a > 2*N and 25*b > 3*N:
            return 0
        if 5*(a+2*b+2*w)>6*N or 200000*a+261803*b+38196*w>70000*N:
            return 0
        if 2*A+3*B+w<=N and 2*(w+max(a,b))>=N:
            return 0
        if (9*(N-w)**2-w*w)*A+(12*B+4*w)*(N-w)**2<=4*N*(N-w)**2:
            return 0
        ell = min(0, 100000*a+61803*b-161804*w)
        if (5*ell*(B*(N-B)+w*(N-w))+500000*a*(b*b+w*w)
                +2800000*b*w*w+1000000*b*b*w)>0:
            return 0
        if (ell*(47*B*(N-B)+53*w*(N-w)) +
                100000*(a*(47*b*b+53*w*w)+291*b*w*w+101*b*b*w))>0:
            return 0
        p = 0 if A-a>=B-b else 2
        assert box[p+1]-box[p]>1, box
        left, right = list(box), list(box)
        left[p+1] = right[p] = (box[p]+box[p+1])//2
        return 1+cover(left)+cover(right)
    return cover((0,N,0,w))


if __name__ == '__main__':
    assert __debug__
    print('Normalized phase patterns:', phase_patterns())
    for h in (1,5,25,125):
        residual = profiles(h)
        assert residual == ([(8,20,50)] if h==125 else [])
        print('Fiber size', h, 'residual triples', residual)
    print('Additional phase certificate:', phase_inequality((47,53,291,101)))
    print('Saturated slice bisections:', saturated_slice())
