"""Check the twenty small Vega hosts at normalized minimum degree one third."""
import gzip
import json
from fractions import Fraction as F
from itertools import product
from math import lcm
from pathlib import Path

from check_vega_minimum_degree import inverse


def graph(i, mu, nu):
    core = 3*i - 1
    keep = [v for v in range(core+8) if not ((mu and v == core+7) or (nu and v == 2*i-1))]

    def adjacent(u, v):
        if u > v:
            return adjacent(v, u)
        if v < core:
            return i <= v-u <= 2*i-1
        if u < core:
            return v < core+6 and (v-core) % 3 == u // i
        a, b = u-core, v-core
        if b < 6:
            return a < 3 <= b and a != b-3
        if a < 6:
            return b == 6 + a // 3
        return a == 6 and b == 7

    return [[int(adjacent(u, v)) for v in keep] for u in keep]


def degree_simplex(a, k):
    inv = inverse(a)
    omega = [k * sum(row) for row in inv]
    n = len(a)
    assert min(omega) > 0 and sum(omega) == 3*k-1
    assert all(sum(x*y for x,y in zip(row, omega)) == k for row in a)
    points = [tuple((omega[v]/k + inv[v][j]/omega[j])/3 for v in range(n)) for j in range(n)]
    for j, p in enumerate(points):
        assert sum(p) == 1
        assert all(sum(x*y for x,y in zip(row,p)) == F(1,3) + (F(1,3)/omega[j] if j == v else 0)
                   for v,row in enumerate(a))
    return points


def feasible_vertices(points):
    # Start with an affinely independent simplex. The original supporting
    # inequalities are indexed by the barycentric coordinate which vanishes.
    n = len(points)
    tight = [set(range(n)) - {v} for v in range(n)]
    order = sorted(range(n), key=lambda j: min(p[j] for p in points))
    for axis in order:
        positive = [j for j,p in enumerate(points) if p[axis] > 0]
        negative = [j for j,p in enumerate(points) if p[axis] < 0]
        boundary = [j for j,p in enumerate(points) if p[axis] == 0]
        if not negative:
            continue
        face_id = n + axis
        retained = [points[j] for j in positive + boundary]
        next_tight = [tight[j] for j in positive] + [tight[j] | {face_id} for j in boundary]
        for j in positive:
            for k in negative:
                shared = tight[j] & tight[k]
                # Their minimal common face is an edge precisely when it has
                # just these two vertices. Test all other vertices directly.
                if any(shared <= constraints for h,constraints in enumerate(tight) if h not in (j,k)):
                    continue
                p, q = points[j], points[k]
                ratio = p[axis] / (p[axis] - q[axis])
                retained.append(tuple(x + ratio*(y-x) for x,y in zip(p,q)))
                next_tight.append(shared | {face_id})
        points, tight = retained, next_tight
        assert points and len(points) == len(set(points))
    assert all(min(p) >= 0 and sum(p) == 1 for p in points)
    return points


def check_leaf(profiles, points, a):
    n = len(a)
    m = len(points)
    denominator = lcm(2, *(x.denominator for p in points for x in p))
    masses = [tuple(int(x*denominator) for x in p) for p in points]
    totals = [[0]*(j+1) for j in range(m)]
    neighbors = [[j for j in range(n) if row[j]] for row in a]
    weight_sum = 0
    for weight, orders in profiles:
        assert type(weight) is int and weight > 0 and len(orders) == m
        weight_sum += weight
        selections = []
        for p, order in zip(masses, orders):
            assert sorted(order) == list(range(n))
            half = [0]*n
            rem = denominator//2
            for j in order:
                half[j] = min(p[j], rem)
                rem -= half[j]
            assert rem == 0 and sum(half)*2 == denominator
            selections.append(half)
        for i, half in enumerate(selections):
            costs = [weight * sum(half[j] for j in row) for row in neighbors]
            for j in range(i+1):
                totals[i][j] += sum(x*y for x,y in zip(costs,selections[j]))
    assert weight_sum > 0
    bound = F(max(map(max,totals)), 2*denominator**2*weight_sum)
    assert bound < F(1,50), bound
    return 1, bound


def verify(tree, points, a):
    if isinstance(tree, list):
        return check_leaf(tree, points, a)
    j, k = tree['edge']
    assert 0 <= j < k < len(points) and len(tree['children']) == 2
    mid = tuple((u+v)/2 for u,v in zip(points[j],points[k]))
    results = []
    for vertex, child in zip((j,k),tree['children']):
        part = points.copy()
        part[vertex] = mid
        results.append(verify(child,part,a))
    return sum(t[0] for t in results), max(t[1] for t in results)


if __name__ == '__main__':
    path = Path(__file__).with_name('vega-finite.json.gz')
    cases = json.loads(gzip.decompress(path.read_bytes()))
    assert sorted(tuple(row[:3]) for row in cases) == list(product(range(2,7), range(2), range(2)))
    leaves = 0
    maximum = F(0)
    for i, mu, nu, tree in cases:
        a = graph(i,mu,nu)
        vertices = feasible_vertices(degree_simplex(a, 9*i-6-mu-nu))
        count, value = verify(tree, vertices, a)
        print(f'Vega({i},{mu},{nu}), {len(vertices)} vertices, {count} cells, bound {value}', flush=True)
        leaves += count
        maximum = max(maximum,value)
    print(f'All twenty hosts, {leaves} cells, maximum {maximum}')
