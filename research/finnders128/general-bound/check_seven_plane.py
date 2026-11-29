"""Directly build a fractional half for each inverse-closed sum-free set in F7^2."""
from functools import lru_cache
from itertools import combinations

DIRECTIONS = [(0,1)] + [(1,k) for k in range(7)]


def connection_sets():
    def extend(index, steps):
        if index == len(DIRECTIONS):
            yield steps
            return
        yield from extend(index+1, steps)
        u,v = DIRECTIONS[index]
        for scale in (1,2,3):
            pair = {(s*u % 7,s*v % 7) for s in (scale,-scale)}
            trial = steps | pair
            # Inverse symmetry turns an equation summing into a new point
            # into an equation with a new summand.
            if not any(((a+c)%7,(b+d)%7) in trial for a,b in pair for c,d in trial):
                yield from extend(index+1, trial)
    yield from extend(0, set())


@lru_cache(None)
def half_cost_twice(counts):
    a,b,c,d = counts
    x = (a,b,c,d,d,c,b)
    best = None
    for j,k in combinations(range(1,7),2):
        base = 7*(3*a+2*(x[j]+x[k]+x[k-j]))
        price = min(x[i]+x[(i-j)%7]+x[(i-k)%7] for i in range(1,7) if i not in (j,k))
        candidate = base + 7*price + int(a>0)
        best = candidate if best is None else min(best,candidate)
    return best


if __name__=='__main__':
    assert __debug__
    worst = count = 0
    for steps in connection_sets():
        scores = []
        for u,v in DIRECTIONS:
            x = [0]*7
            for i,j in steps:
                x[(u*i+v*j)%7] += 1
            assert x[0] in (0,2) and x[1:4] == x[6:3:-1]
            scores.append(half_cost_twice(tuple(x[:4])))
        worst = max(worst, min(scores))
        count += 1
    assert (count,worst) == (10171,70)
    print(count,'connection sets; maximum constructed fractional half cost',worst//2)
