"""Verify the exact M22 fractional-half cost using only Python and a C++17 compiler."""
import argparse
from fractions import Fraction
from itertools import combinations
from math import ceil, isqrt
from pathlib import Path
import os
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ORDER = 77
SCALE = 1 << 20
UPPER_VERTICES = [0, 1, 2, 3, 6, 7, 9, 10, 11, 13, 17, 20, 24, 29, 30, 32,
                  34, 35, 36, 40, 41, 46, 48, 51, 52, 53, 54, 56, 58, 62,
                  63, 64, 68, 70, 71, 72, 73, 74]


def points(mask):
    return [i for i in range(22) if mask >> i & 1]


def dot(left, right):
    return sum(x * y for x, y in zip(left, right))


def design():
    # The 12 cyclic shifts generate the length-23 Golay code. Append parity.
    polynomial = sum(1 << i for i in [11, 9, 7, 6, 5, 1, 0])
    words = [0]
    for i in range(12):
        words.extend([x ^ (polynomial << i) for x in words])
    extended = [x | ((x.bit_count() % 2) << 23) for x in words]
    blocks = sorted(x >> 2 for x in extended if x.bit_count() == 8 and x & 3 == 3)
    assert len(blocks) == len(set(blocks)) == ORDER
    assert all(h.bit_count() == 6 for h in blocks)
    triples = {t for h in blocks for t in combinations(points(h), 3)}
    assert len(triples) == 1540   # 77 * binom(6, 3) = binom(22, 3)
    return blocks


def verify_transitivity(blocks):
    # A point pair outside a block induces a matching of the six points inside.
    # An isomorphism preserving those matchings determines every point image.
    root = blocks[0]
    root_points = points(root)
    universe = (1 << 22) - 1
    outside = points(universe ^ root)
    fixed = outside[0]
    block_set = set(blocks)

    def matching(block, u, v):
        return tuple(sorted(h & block for h in blocks if h & block and h >> u & 1 and h >> v & 1))

    def move(mask, permutation):
        return sum(1 << permutation[i] for i in points(mask))

    for target in blocks:
        image_outside = points(universe ^ target)
        image_fixed = image_outside[0]
        image = dict(zip(root_points, points(target)))
        image[fixed] = image_fixed
        table = {matching(target, image_fixed, u): u for u in image_outside[1:]}
        assert len(table) == 15
        for u in outside[1:]:
            key = tuple(sorted(move(pair, image) for pair in matching(root, fixed, u)))
            image[u] = table[key]
        assert len(set(image.values())) == 22
        assert move(root, image) == target and {move(h, image) for h in blocks} == block_set


def graph_and_upper_bound(blocks):
    a = [[int((h & g) == 0) for g in blocks] for h in blocks]
    assert all(sum(row) == 16 for row in a)
    for i in range(ORDER):
        for j in range(i):
            assert dot(a[i], a[j]) == (0 if a[i][j] else 4)
    weights = [2 * int(i in UPPER_VERTICES) + int(i == 14) for i in range(ORDER)]
    assert sum(weights) == ORDER and weights.count(1) == 1
    cost_times_four = sum(a[i][j] * weights[i] * weights[j] for i in range(ORDER) for j in range(i))
    assert cost_times_four == 420
    assert sum(a[i][j] for i in UPPER_VERTICES for j in UPPER_VERTICES if i < j) == 100
    assert sum(a[14][i] for i in UPPER_VERTICES) == 10
    return [[v + 6 * int(i == j) for j, v in enumerate(row)] for i, row in enumerate(a)]


def factor_gram(basis):
    size = len(basis)
    mu = [[Fraction(0)] * size for _ in basis]
    lengths = []
    for i, row in enumerate(basis):
        for j in range(i + 1):
            val = Fraction(dot(row, basis[j])) - sum(mu[i][k] * mu[j][k] * lengths[k] for k in range(j))
            if i == j:
                assert val > 0
                lengths.append(val)
                mu[i][i] = 1
            else:
                mu[i][j] = val / lengths[j]
    return mu, lengths


def coordinates(row, basis, mu, lengths, residual=0):
    # Orthogonal coordinates first, then coefficients in the actual lattice basis.
    projection = []
    for i, vector in enumerate(basis):
        val = dot(row, vector) - sum(projection[k] * mu[i][k] * lengths[k] for k in range(i))
        projection.append(val / lengths[i])
    assert sum(x * x * d for x, d in zip(projection, lengths)) == dot(row, row) - residual
    coeff = projection.copy()
    for i in reversed(range(len(coeff))):
        for j in range(i):
            coeff[j] -= coeff[i] * mu[i][j]
    return projection, coeff


def search_input(kernel):
    basis = [list(map(int, line.split())) for line in (HERE / "lattice_basis.txt").read_text().splitlines()]
    assert len(basis) == 55 and all(len(row) == ORDER for row in basis)
    mu, lengths = factor_gram(basis)
    for j in range(2, ORDER):
        generator = [2 * (row[j] - row[1]) for row in kernel]
        _, coeff = coordinates(generator, basis, mu, lengths)
        assert all(x.denominator == 1 for x in coeff)
    size = len(basis)
    inverse = [[Fraction(i == j) for j in range(size)] for i in range(size)]
    for i in range(size):
        for j in range(i):
            for k in range(j + 1):
                inverse[i][k] -= mu[i][j] * inverse[j][k]
    dual_norms = [sum(inverse[j][i] ** 2 / lengths[j] for j in range(i, size)) for i in range(size)]
    inputs = {}
    for distinguished, residual in [(0, 0), (-1, Fraction(44, 7))]:
        signs = [distinguished] + [1] * 38 + [-1] * 38
        target = [dot(row, signs) for row in kernel]
        projection, coeff = coordinates(target, basis, mu, lengths, residual)
        bounds = [ceil(abs(c)) + isqrt(ceil(512 * d)) + 1 for c, d in zip(coeff, dual_norms)]
        assert max(bounds) <= 22
        data = [[size]]
        for i in range(size):
            data.append([int(lengths[i] * 1024), round(projection[i] * SCALE), bounds[i],
                         *(round(mu[j][i] * SCALE) for j in range(size))])
        inputs[distinguished] = "\n".join(" ".join(map(str, row)) for row in data + basis + [target]) + "\n"
    return inputs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--include-equality", action="store_true", help="also enumerate radius squared 512")
    args = parser.parse_args()
    blocks = design()
    verify_transitivity(blocks)
    data = search_input(graph_and_upper_bound(blocks))
    print("Verified the design, transitivity, upper witness and all 75 lattice generators.", flush=True)
    with tempfile.TemporaryDirectory() as temp:
        executable = Path(temp) / "m22_ball"
        subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17",
                        str(HERE / "m22_ball.cpp"), "-o", str(executable)], check=True)
        for threshold in ([436, 480, 512] if args.include_equality else [436, 480]):
            subprocess.run([str(executable), str(threshold)], input=data[-1 if threshold == 436 else 0], text=True, check=True)
    print("PASS: 38-vertex minimum = 100, fractional-half minimum = 105, normalized cost = 15/847.")


if __name__ == "__main__":
    main()
