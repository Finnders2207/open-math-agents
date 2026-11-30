"""Exact checks for the exceptional twelve-root configuration at minimum degree n/3."""
import gzip
import json
from fractions import Fraction
from itertools import combinations
from pathlib import Path

from check_one_third_occurrences import (
    clip_degrees, independent_patterns, mandatory_patterns, prune, slice_incidence,
)
from check_vega_finite import verify


def split_graph(patterns, mandatory, center, left, right, special_pairs):
    labels = sorted(mandatory | {left, right}) + [center]
    graph = [[int(not (patterns[i] & patterns[j])) for j in labels] for i in labels]

    def erase(i, j):
        graph[i][j] = graph[j][i] = 0

    for i, j in special_pairs:
        erase(labels.index(i), labels.index(j))
    erase(labels.index(center), labels.index(right))
    erase(len(labels) - 1, labels.index(left))
    return labels, graph


def isomorphic(a, b):
    # Try vertex images in order of the number of already fixed neighbours.
    if sorted(map(sum, a)) != sorted(map(sum, b)):
        return False
    image = {}
    used = set()

    def extend():
        if len(image) == len(a):
            return True
        i = max((j for j in range(len(a)) if j not in image),
                key=lambda j: sum(a[j][k] for k in image))
        for v in range(len(b)):
            if v in used or any(a[i][j] != b[v][k] for j, k in image.items()):
                continue
            image[i] = v
            used.add(v)
            if extend():
                return True
            used.remove(v)
            del image[i]
        return False

    return extend()


def check():
    folder = Path(__file__).parent
    roots = json.loads((folder / 'one-third-occurrences.json').read_text())[1]
    patterns = prune(independent_patterns(roots))
    mandatory = {i for i, mask in enumerate(patterns) if mask in mandatory_patterns(roots)}
    assert mandatory == {0, 5, 6, 9, 14, 15, 20, 21, 22}
    central = {5, 6, 14, 15}
    corners = {0, 9, 21, 22}
    optional = set(range(25)) - mandatory
    special_pairs = [(5, 15), (6, 14)]
    triangles = [t for t in combinations(range(25), 3)
                 if all(not (patterns[i] & patterns[j]) for i, j in combinations(t, 2))]
    assert {t for t in triangles if 20 in t} == {(5, 15, 20), (6, 14, 20)}
    assert {i for i, m in enumerate(patterns) if not m & patterns[20]} == central
    # Multiplicity among these four roots gives 4z + 2C + L = 4/3.
    indices = patterns[20]
    for i, mask in enumerate(patterns):
        expected = 4 if i == 20 else 2 if i in corners else 0 if i in central else 1
        assert (mask & indices).bit_count() == expected
    used = []
    reference = None
    for triangle in triangles:
        if 20 in triangle:
            continue
        center, = corners.intersection(triangle)
        left, right = sorted(optional.intersection(triangle))
        used += [left, right]
        twins_here = [j for j, row in enumerate(roots) if row == patterns[center]]
        assert sorted((patterns[left] >> j & 1, patterns[right] >> j & 1)
                      for j in twins_here) == [(0,1),(1,0)]
        assert all(patterns[20] & patterns[i] for i in triangle)
        support = sorted(mandatory | {left, right})
        assert any(all((sum(1 << j for j in six) & patterns[i]).bit_count() == 2
                       for i in support) for six in combinations(range(12), 6))
        labels, graph = split_graph(patterns, mandatory, center, left, right, special_pairs)
        if reference is None:
            assert (center, left, right) == (0,16,19)
            reference = graph
            points = clip_degrees(slice_incidence([patterns[i] for i in labels]), graph)
            # Confirm that the two-cell proof covers all minimum-degree
            # populations of the graph itself, independently of its labelling.
            assert all(sum(row) == 4 for row in graph)
            cols = [sum(graph[j][i] << j for j in range(12)) for i in range(12)]
            assert len(points) == 4 and set(points) == set(slice_incidence(cols))
            tree = json.loads(gzip.decompress((folder / 'one-third-split-host.json.gz').read_bytes()))
            assert verify(tree, points, graph) == (2, Fraction(1,54))
        else:
            assert isomorphic(graph, reference)
    assert sorted(used) == sorted(optional)
    print('Eight possible pairs, six original roots in every case; split host bound 1/54.')


if __name__ == '__main__':
    check()
