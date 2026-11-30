"""Exact finite checks for the codegree classification and the strong regular bounds."""
from fractions import Fraction as Q
from itertools import combinations
from check_pentagon_density import triangle_free_graphs


def check_parameters():
    assert Q(29, 196) / 8 < Q(1, 50)
    bounds = []
    for c in range(1, 13):
        k = 4*c + 9
        n = 1 + Q(k*(k-1+c), c)
        rho = k/n
        fourth = (k*k + c*c*(n-k-1))/n**3
        bounds.append((2*fourth+rho*rho*(1-4*rho))/(8*rho*(1-2*rho)**2))
    assert max(bounds) == Q(11,560) < Q(1,50)


def masses(weights):
    return [sum(w for i,w in enumerate(weights) if mask >> i & 1)
            for mask in range(1 << len(weights))]


def zero_statistic(rows, mass):
    for i, left in enumerate(rows):
        seen = None
        for j, right in enumerate(rows):
            if left == right or left >> j & 1:
                continue
            common = mass[left & right]
            if seen is not None and seen != common:
                return False
            seen = common
    return True


def check_quotient(rows, weights):
    types = sorted(set(rows))
    reps = [rows.index(t) for t in types]
    values = [sum(w for t,w in zip(rows,weights) if t == typ) for typ in types]
    neighbours = [{j for j,v in enumerate(reps) if typ >> v & 1} for typ in types]
    # Complete bipartite components collapse to single edges, isolates to one class.
    if all(len(nb) <= 1 for nb in neighbours):
        return 'bipartite components'
    assert len(set(values)) == 1
    assert len(set(map(len,neighbours))) == 1
    nonedge_counts = {len(neighbours[i] & neighbours[j])
                      for i,j in combinations(range(len(types)),2) if j not in neighbours[i]}
    assert len(nonedge_counts) == 1 and min(nonedge_counts) > 0
    return 'uniform strongly regular'


def example(labels, adjacent):
    return [sum(1 << j for j,y in enumerate(labels) if adjacent(x,y)) for x in labels]


def check_examples():
    pairs = list(combinations(range(5), 2))
    petersen = example(pairs, lambda e,f: not set(e).intersection(f))
    clebsch = example(range(16), lambda x,y: (x ^ y).bit_count() in (1,4))
    for rows in (petersen,clebsch):
        weights = [1]*len(rows)
        assert zero_statistic(rows,masses(weights))
        assert check_quotient(rows,weights) == 'uniform strongly regular'
        weights[0] = 2
        assert not zero_statistic(rows,masses(weights))


if __name__ == '__main__':
    check_parameters()
    check_examples()
    checks = passing = 0
    for weights in ([1]*6, [1,2,1,2,1,2], [1,2,3,4,5,6]):
        mass = masses(weights)
        for rows in triangle_free_graphs(6):
            checks += 1
            if zero_statistic(rows,mass):
                check_quotient(rows,weights)
                passing += 1
    print(f'{checks} weighted labelled cases, {passing} zero cases classified; parameter bounds passed.')
