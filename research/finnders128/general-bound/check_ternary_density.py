"""Check the binary five-cycle obstruction and the boundary arithmetic exactly."""
from fractions import Fraction as F
from itertools import product


def independence_number():
    adjacency = [sum(1 << (v ^ step) for step in (1,2,4,8,15)) for v in range(16)]
    independent = [True]
    maximum = 0
    for mask in range(1, 1 << 16):
        bit = mask & -mask
        other = mask ^ bit
        valid = independent[other] and not bool(adjacency[bit.bit_length()-1] & other)
        independent.append(valid)
        if valid:
            maximum = max(maximum, mask.bit_count())
    return maximum


def verify_small_slices():
    # All subsets of F2^2 x F3 of density greater than a third.
    points = list(product(range(4),range(3)))
    total = 0
    for mask in range(1 << len(points)):
        if mask.bit_count() <= 4:
            continue
        subset = {p for i,p in enumerate(points) if mask & (1<<i)}
        if any((x^y, (-s-t)%3) in subset for x,s in subset for y,t in subset):
            continue
        differences = {(x^y,(s-t)%3) for x,s in subset for y,t in subset}
        assert any(all((x & f).bit_count()%2 for x,s in subset) and
                   differences == {p for p in points if not (p[0]&f).bit_count()%2}
                   for f in (1,2,3))
        total += 1
    return total


if __name__ == '__main__':
    assert __debug__ and independence_number() == 5
    w = F(1,3)
    x = (F(21,50)-w)/2
    assert (x+2*w)/3 == F(71,300) and F(71,3600)<F(1,50)
    for x,w in [(F(8,375),F(1,3)),(F(2,25),F(21,50)-F(4,25))]:
        assert 5*x/8+w/2 == F(9,50)
    print('Clebsch independence number 5,',verify_small_slices(),
          'dense slices checked, rational endpoints verified')
