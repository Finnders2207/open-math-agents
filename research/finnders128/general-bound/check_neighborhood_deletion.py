"""Exact arithmetic checks for the neighborhood trials and iterated density profile."""
from fractions import Fraction as F
from itertools import combinations

from check_nine_flags import canonical
from neighborhood_deletion import TARGET, admissible, density_layers, supported_cost


def test_graph(graph, weights):
    size = len(graph)
    masses = [F(w, sum(weights)) for w in weights]
    edges = [(i, j) for i, j in combinations(range(size), 2) if graph[i] >> j & 1]
    degree = [sum((masses[j] for j in range(size) if row >> j & 1), F(0)) for row in graph]
    density = sum(x*y for x, y in zip(masses, degree))
    energy = density/2
    assert energy == sum(masses[i]*masses[j] for i,j in edges)
    tested = 0
    for p in (F(1,32), F(1,8), F(19,125), F(1,5), F(1,4), F(1,3)):
        if not admissible(p, density):
            continue
        costs = []
        for root, row in enumerate(graph):
            b = degree[root]
            retained = [1 - p/b if row >> j & 1 else F(1) for j in range(size)] if b >= p else [
                F(0) if row >> j & 1 else (1-p)/(1-b) for j in range(size)]
            assert sum(x*y for x,y in zip(masses,retained)) == 1-p
            costs.append(sum(masses[i]*masses[j]*retained[i]*retained[j] for i,j in edges))
        assert min(costs) <= (1-2*p)*energy
        if min(degree) == max(degree) and p <= density:
            assert min(costs) == (1-2*p)*energy
        tested += 1
    return tested


def check():
    # Coefficients of the discriminant identity have degree at most six
    # in each of p and d. A 7-by-7 grid proves polynomial equality.
    for i in range(7):
        p = F(i, 13)
        for j in range(7):
            d = F(j, 14)
            a = 2*(1-p)**2+d*(1-2*p)
            b = -4*d*(1-p)**2+2*d*p*p
            c = 2*(1-p)**2*d*d-d*p*p
            assert b*b-4*a*c == 4*(1-p)**2*d*((2-3*d)*p*p-2*(1-2*p)*d*d)
    reps = [(0,)]
    checks = 0
    for size, count in enumerate((2, 3, 7, 14, 38, 107), start=2):
        children = {}
        for graph in reps:
            for mask in range(1 << (size-1)):
                if any(mask >> u & 1 and row & mask for u,row in enumerate(graph)):
                    continue
                child = tuple(row | ((mask >> u & 1) << (size-1)) for u,row in enumerate(graph)) + (mask,)
                children[canonical(child)[0]] = child
        assert len(children) == count
        reps = children.values()
        for graph in reps:
            for weights in ([1]*size, list(range(1,size+1)), [7]+[1]*(size-1)):
                checks += test_graph(graph,weights)
    previous = F(1,2)
    for start,end,density in density_layers():
        assert start == previous and 2*supported_cost(start) == density*start**2
        p = 1-start/end
        assert admissible(p,density)
        assert supported_cost(end)*(1-2*p) == supported_cost(start)
        previous = end
    assert previous == 1 and 2*supported_cost(1) > F(18516,100000)
    for r in (F(1,2), F(11,20), F(125,212)):
        assert supported_cost(r) == TARGET*r/(1-r)
    print(checks, "exact weighted deletion tests passed; endpoint density", 2*supported_cost(1))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Enable assertions.")
    check()
