"""Exact finite checks of the four-color slice formula."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations

edges = list(combinations(range(4), 2))


def below_sharp(value, p):
    if value <= (8*p-3)/6:
        return True
    rhs = 2*p+1-3*p*value
    return p <= F(4,7) and rhs >= 0 and rhs**2 >= 12*p*(1-p)


def check():
    count = 0
    for sizes in combinations_with_replacement(range(1, 5), 4):
        total = sum(sizes)
        for p in [F(1,2), F(13,25), F(6,11), F(4,7), F(5,8), F(16,25)]:
            rows = set()
            for perm in permutations(range(4)):
                left = p*total
                fractions = [F(0)]*4
                for i in perm:
                    mass = min(left, sizes[i])
                    fractions[i] = mass/F(sizes[i])
                    left -= mass
                rows.add(tuple(fractions[i]*fractions[j] for i,j in edges))
            for mask in range(1,64):
                weights = [sizes[i]*sizes[j]*((mask>>b)&1) for b,(i,j) in enumerate(edges)]
                cost = min(sum(w*x for w,x in zip(weights,row)) for row in rows)
                assert below_sharp(cost/sum(weights), p)
                count += 1
    p=F(16,25)
    assert 3-11*p+15*p*p-8*p**3 == F(107,15625)
    print("Verified", count, "exact four-color slice instances.")


if __name__ == "__main__":
    check()
