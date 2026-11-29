"""Check induced arc errors and all nonabelian order-six residual quotients."""
from fractions import Fraction as F
from itertools import combinations, product

from check_rational_character import divisors, mu, phi


def check_arcs():
    values = []
    for m in range(2, 1024):
        primes = sum(p > 1 and phi(p) == p-1 for p in divisors(m))
        if m >= 64 * 2**primes:
            continue
        loss = F(0)
        for t in divisors(m):
            alpha = sum(F(mu(t//d), d) for d in divisors(t) if d % 2)
            if t == 1 and m % 2:
                alpha -= F(1, m)
            cap = F(1, 2) if t % 2 else 1
            loss += cap * max(0, alpha-mu(t))
        values.append((loss/m, m))
    assert max(values)[0] == F(1, 18)
    assert max(loss for loss, m in values if m != 3) == F(1, 36)
    print("Induced arc orders and largest errors:", len(values), max(values),
          max(pair for pair in values if pair[1] != 3))


def kernel(kind, moduli):
    if kind == "abelian":
        points = list(product(*(range(m) for m in moduli)))
        gens = [tuple(int(i == j) for i in range(len(moduli))) for j in range(len(moduli))]

        def multiply(x, y):
            return tuple((a+b) % m for a, b, m in zip(x, y, moduli))
    else:
        n = moduli[0]
        points = list(product(range(n), range(2)))
        gens = [(1, 0), (0, 1)]

        def multiply(x, y):
            a, b = x
            c, d = y
            carry = n//2 if kind == "quaternion" and b == d == 1 else 0
            return ((a + (-1)**b*c + carry) % n, (b+d) % 2)
    return ([[points.index(multiply(x, y)) for y in points] for x in points],
            [points.index(g) for g in gens])


def actions(table, gens):
    n = len(table)
    for images in product(range(n), repeat=len(gens)):
        image = {0: 0}
        queue = [0]
        for x in queue:
            for g, h in zip(gens, images):
                y = table[x][g]
                if y not in image:
                    image[y] = table[image[x]][h]
                    queue.append(y)
        assert len(queue) == n
        if len(set(image.values())) < n or any(image[image[image[x]]] != x for x in queue):
            continue
        if all(image[table[x][y]] == table[image[x]][image[y]] for x in queue for y in queue):
            yield [image[x] for x in range(n)]


def check_quotient(table, sigma):
    n = len(table)
    elements = range(3*n)
    powers = (list(range(n)), sigma, [sigma[x] for x in sigma])

    def mul(a, b):
        i, x = divmod(a, n)
        j, y = divmod(b, n)
        return ((i+j) % 3)*n + table[x][powers[i][y]]

    if all(mul(x, y) == mul(y, x) for x in elements for y in elements):
        return 0, 0
    inverse = [next(y for y in elements if mul(x, y) == 0) for x in elements]
    orbits = {x: {mul(mul(y, x), inverse[y]) for y in elements} for x in range(n, 2*n)}
    count = 0
    for subset in combinations(orbits, (n+1)//3):
        occupied = set(subset)
        if any(orbits[x] - occupied for x in occupied):
            continue
        squares = {mul(x, y) for x in occupied for y in occupied}
        if len(squares) != 2*len(occupied)-1 or any(inverse[x] in squares for x in occupied):
            continue
        if any(all(mul(z, p) in squares for z in squares) for p in range(1, n)):
            continue
        count += 1
    return 1, count


if __name__ == "__main__":
    assert __debug__
    check_arcs()
    kernels = [("abelian", ms) for ms in ((2,), (5,), (8,), (2, 4), (2, 2, 2),
                                            (11,), (14,), (17,))]
    kernels += [("dihedral", (4,)), ("quaternion", (4,)), ("dihedral", (7,))]
    for kind, moduli in kernels:
        table, gens = kernel(kind, moduli)
        results = [check_quotient(table, action) for action in actions(table, gens)]
        print(kind, moduli, "actions", len(results), "nonabelian", sum(x for x, _ in results),
              "admissible", sum(y for _, y in results))
        assert all(count == 0 for _, count in results)
