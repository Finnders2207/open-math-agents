"""Enumerate saturated rank-four projective sign patterns with exact arithmetic."""
from collections import Counter
from itertools import combinations, permutations, product

signs = tuple((1,) + tail for tail in product((-1, 1), repeat=3))
perms = tuple(permutations(range(4)))

def determinant(matrix):
    total = 0
    for p in perms:
        inversions = sum(a > b for i,a in enumerate(p) for b in p[i+1:])
        entry = 1
        for i,j in enumerate(p):
            entry *= matrix[i][j]
        total += (-1 if inversions % 2 else 1) * entry
    return total

def canonical_row_set(rows):
    variants = []
    for mult in signs:
        for p in perms:
            normalized = []
            for row in rows:
                v = tuple(row[p[i]]*mult[i] for i in range(4))
                normalized.append(tuple(a*v[0] for a in v))
            variants.append(tuple(sorted(normalized)))
    return min(variants)

counts = Counter()
exceptional = {}
for size in range(4, 9):
    for rows in combinations(signs, size):
        basis = next((b for b in combinations(rows, 4) if determinant(b)), None)
        if basis is None:
            continue
        den = determinant(basis)
        available = []
        for values in signs:
            nums = [determinant([row[:i]+(v,)+row[i+1:] for row,v in zip(basis,values)])
                    for i in range(4)]
            dots = [sum(a*b for a,b in zip(row,nums)) for row in rows]
            if all(abs(v) == abs(den) for v in dots):
                available.append(tuple(v//den for v in dots))
        count = len(available)
        counts[size,count] += 1
        if size > 4 and count > 4:
            key = size, canonical_row_set(rows)
            exceptional.setdefault(key, available)

assert counts == {(4,8):58, (5,4):8, (5,6):48, (6,4):12, (6,5):16, (7,4):8, (8,4):1}
print("Row types, maximal column types, number of basis row sets:", sorted(counts.items()))
assert Counter(size for size, rows in exceptional) == {5: 1, 6: 1}
five = tuple((1, *t) for t in ((-1,-1,-1),(-1,-1,1),(-1,1,-1),(-1,1,1),(1,-1,-1)))
assert (5, five) in exceptional
for (size,rows), cols in exceptional.items():
    print("Exceptional row set:",size,rows)
