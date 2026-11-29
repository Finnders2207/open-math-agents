"""Exact interval check in the two scalar parameters of the 1/70 proof."""
from fractions import Fraction as F


def verify(lo, hi, left, right, target, remaining_bound, third_layer, depth=0):
    # The maximum of h(1/2-h) is at 1/4 or at the nearer endpoint.
    closest = min(hi, max(lo, F(1, 4)))
    product = closest * (F(1, 2) - closest)
    if product * right / (1 + right)**2 <= target:
        return 1
    if third_layer and product * right/4 <= target:
        return 1
    denominator = 1 + 2*left**2
    term1 = 4*remaining_bound * hi**2 * right**3 * (2+right) / denominator
    term2 = product * right * (1-left) * (1+2*right) / ((1+left)*denominator)
    if term1 + term2 <= target:
        return 1
    if depth >= 40:
        raise AssertionError((lo, hi, left, right))
    if hi-lo >= right-left:
        mid = (lo+hi)/2
        return verify(lo, mid, left, right, target, remaining_bound, third_layer, depth+1) + verify(mid, hi, left, right, target, remaining_bound, third_layer, depth+1)
    mid = (left+right)/2
    return verify(lo, hi, left, mid, target, remaining_bound, third_layer, depth+1) + verify(lo, hi, mid, right, target, remaining_bound, third_layer, depth+1)

if __name__ == '__main__':
    for target, remaining, third in [(F(1,70),F(1,64),False), (F(1,90),F(1,70),True)]:
        limit = F(1,2) - 8 * target
        assert 4 * remaining * limit**2 <= target
        print(target, 'rational rectangles:', verify(F(0), limit, F(0), F(1), target, remaining, third))
