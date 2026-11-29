"""Integer cover for the two-sided component orientation estimate."""
from fractions import Fraction as F


def frontier(scale, threshold):
    # For each lower bound on the largest mass, find the least possible
    # lower bound on the sum of the three largest masses.
    result = []
    last = scale + 1
    for first in range(scale + 1):
        smallest = scale + 1
        for second in range(min(first, scale-first) + 1):
            remainder = scale-first-second
            needed = threshold.numerator * scale**2 - threshold.denominator * ((first+1)**2+(second+1)**2)
            if remainder:
                denom = threshold.denominator * remainder
                third = max(0, -(-needed // denom) - 1)
            elif needed <= 0:
                third = 0
            else:
                continue
            if third <= min(second, remainder):
                smallest = min(smallest, first+second+third)
        if smallest < last:
            result.append((first,smallest))
            last = smallest
    return result


def bound(scale, a, c, A, C):
    # Fractional costs in units of 1/(1000*scale**2); a,A refer to
    # largest components, c,C to the sums of the three largest.
    return min((scale-c)*(232*scale-36*A), (scale-C)*(232*scale-36*a),
               (scale-c)*(232*scale-18*C), (scale-C)*(232*scale-18*c),
               (scale-A)*(232*(scale-a)-36*(c-a)), (scale-a)*(232*(scale-A)-36*(C-A)))


if __name__ == '__main__':
    import sys
    n=int(sys.argv[1]) if len(sys.argv)>1 else 2500
    pairs=frontier(n,F(8,25))
    high=max((bound(n,a,c,A,C),(a,c),(A,C)) for i,(a,c) in enumerate(pairs) for A,C in pairs[:i+1])
    print(n,len(pairs),high,F(high[0],1000*n*n),flush=True)
    assert high[0] <= 52*n*n
