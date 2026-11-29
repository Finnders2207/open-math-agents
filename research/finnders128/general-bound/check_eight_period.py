"""Direct finite checks for the two-coordinate cuts and the Kneser reduction."""
from itertools import combinations, product


def kernel_check(orders):
    group = list(product(*(range(n) for n in orders)))
    index = {v: i for i,v in enumerate(group)}
    def translation(x, y, sign):
        return index[tuple((a + sign*b) % n for a,b,n in zip(x,y,orders))]
    add = [[translation(a,b,1) for b in group] for a in group]
    sub = [[translation(a,b,-1) for b in group] for a in group]
    n = len(group)
    count = 0
    for size in range(3*n//8+1, n//2+1):
        for sample in combinations(range(n), size):
            for op in (add, sub):
                sums = {op[a][b] for a in sample for b in sample}
                if 4*len(sums) >= 3*n:
                    continue
                fixed = {a for a in range(n) if all(add[a][b] in sums for b in sums)}
                assert len(fixed)*2 == n
                assert len({sub[a][sample[0]] for a in sample} - fixed) == 0
                assert {add[a][b] for a in sample for b in sample} == fixed
                assert {sub[a][b] for a in sample for b in sample} == fixed
                count += 1
    return count


def quotient_check():
    orders = [set(), {0,3,6,1}]
    max_counts = [0,10,4,2,8]
    for k in range(5):
        for b in ((1,) if k in (0,2,3) else (0,1)):
            same = sum((int(i in order) ^ int((i+k)%8 in order)) == b for i in range(8) for order in orders)
            assert same <= max_counts[k]
    assert 25*243 < 400*16


if __name__ == '__main__':
    quotient_check()
    print('Two-trial cut checked; finite sum/difference cases:', sum(kernel_check(ns) for ns in
          [(4,), (8,), (2,2,2), (4,4), (8,2), (2,2,2,2)]))


def four_coordinate_check():
    # Direct costs of the character i+2b on every quotient step.
    from fractions import Fraction as F
    for j,k in product(range(8),range(4)):
        points=list(product(range(8),range(4)))
        lab=lambda i,b: (i+2*b)%8 < 4
        prop=F(sum(lab(i,b)==lab(i+j,b+k) for i,b in points),len(points))
        res=(j+2*k)%8
        assert prop==1-F(min(res,8-res),4)
        if (j,k) in [(0,2),(2,1),(6,3)]: assert not prop
        if j==3 and k in (0,1): assert prop==F(1,4)
        if j==4: assert prop==(0,F(1,2),1,F(1,2))[k]
    assert F(43,25)-3*F(3,8) < F(16,25)
    # U=(84/25+(5/2)(sqrt(2)-1))/(64(2+sqrt(2))).
    # (5/2-64q)sqrt(2) < 128q-(84/25-5/2).
    q=F(20116,10**6)
    left=F(5,2)-64*q; right=128*q-(F(84,25)-F(5,2))
    assert left>0 and right>0 and 2*left**2 < right**2
    for exponent in range(3,14):
        m=2**exponent
        for r in range(3*m//8+1, m//2+1):
            assert r + m - (2*r-1) <= 5*m//8
    print('Index-four character, dyadic stabilizer bounds and strict coefficient verified')


if __name__ == '__main__':
    four_coordinate_check()
