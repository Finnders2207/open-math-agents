"""Compare the neighbourhood priority calculation with exhaustive priority orders."""
from fractions import Fraction as F
from itertools import permutations
from math import factorial


def check(rows, exhaustive):
    n = len(rows)
    neighbours = [[i for i in range(n) if row >> i & 1] for row in rows]
    degree = list(map(len, neighbours))
    edges = [(u,v) for u, ns in enumerate(neighbours) for v in ns if u < v]
    direct = F(0)
    walk_count = square = fifth = 0
    for u,v in edges:
        for x in neighbours[u]:
            for y in neighbours[v]:
                good = (rows[u] & rows[y]).bit_count() + (rows[x] & rows[v]).bit_count()
                bad = (rows[x] & rows[y]).bit_count()
                union = (rows[u] | rows[x] | rows[y] | rows[v]).bit_count()
                prob = F(good-bad,union)
                direct += 2*prob/(max(degree[u],degree[x])*max(degree[v],degree[y])*n*n)
                walk_count += 2
                square += 2*int(y in neighbours[x])
                fifth += 2*bad
    if exhaustive:
        measured = F(0)
        for perm in permutations(range(n)):
            # g(v) is a linear combination of the independent winner signs.
            coeffs = [[F(0) for _ in range(n)] for _ in range(n)]
            for u,v in edges:
                i = next(i for i in perm if (rows[u] | rows[v]) >> i & 1)
                z = F(1 if rows[u] >> i & 1 else -1,max(degree[u],degree[v]))
                coeffs[u][i] += z
                coeffs[v][i] -= z
            assert all(sum(col) == 0 for col in zip(*coeffs))
            assert all(sum(map(abs,row)) <= 1 for row in coeffs)
            measured -= 2*sum(sum(x*y for x,y in zip(coeffs[u],coeffs[v])) for u,v in edges)
        assert direct == measured/(n*n*factorial(n))
    if max(degree) == min(degree) and edges:
        h = F(degree[0],n)
        k, q = F(square,n**4)/h**3, F(fifth,n**5)/h**4
        assert walk_count == n**4*h**3
        assert direct >= h*max((3*k-1)/(3-k), k/(2-k)-q/3)
        assert direct >= h*h/(3*(1-h)*(2-3*h))
    return direct


def graph(n, edges):
    rows = [0]*n
    for u,v in edges:
        rows[u] |= 1 << v
        rows[v] |= 1 << u
    return rows


if __name__ == '__main__':
    for n in range(2,7):
        check(graph(n, [(i,i+1) for i in range(n-1)]),True)
        check(graph(n, [(0,i) for i in range(1,n)]),True)
    for n in (4,5,6,7,8):
        check(graph(n, [(i,(i+1)%n) for i in range(n)]),n <= 6)
    assert check(graph(4,[(0,1),(2,3)]),True) == F(1,4)
    check(graph(6,[(0,1),(2,3),(2,5),(4,3),(4,5)]), True)
    pairs = [(i,j) for i in range(5) for j in range(i+1,5)]
    pet = graph(10,[(u,v) for u,p in enumerate(pairs) for v,q in enumerate(pairs)
                    if u<v and set(p).isdisjoint(q)])
    check(pet,False)
    r = F(2,5)
    for u,row in enumerate(pet):
        for v in range(u):
            if row >> v & 1:
                rest = [j for j in range(10) if not ((row|pet[v]) >> j & 1)]
                h = graph(4,[(i,j) for i in range(4) for j in range(i) if pet[rest[i]] >> rest[j] & 1])
                j_mass = F(sum((pet[x]&pet[v]).bit_count() for x in range(10) if row >> x & 1),100)
                assert F(3,10)-2*j_mass-r*r*check(h,True) == F(4,25)
    print('PASS: exact priority averages on paths, stars, cycles and balanced bicliques; all 15 Petersen roots give 1/50.')
