"""Enumerate and verify all short four-chromatic boundary word cases."""
import gzip
import json
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path

from check_one_third_occurrences import clip_degrees, slice_incidence
from check_vega_finite import verify


def word_hosts(length, transitions):
    def supports(colour):
        central = range(colour, length, 3)
        side = range(1, 3*(transitions[colour]+1), 3)
        cells = list(product(central, side))
        for mask in range(1, 1 << len(cells)):
            present = [v for j, v in enumerate(cells) if mask >> j & 1]
            if {c for c, _ in present} == set(central) and {s for _, s in present} == set(side):
                yield present

    def edge(a, b):
        i, c, s = a
        j, d, t = b
        if c is not None and d is not None:
            return abs(c-d) % 3 == 1
        if i == j:
            return abs(s-t) % 3 == 1
        return c is None and d is None and s % 3 != t % 3

    side_layers = [(i, None, s) for i in range(3) for s in range(3*(transitions[i]+1))
                   if s % 3 != 1]
    for choice in product(*(supports(i) for i in range(3))):
        classes = [(i, c, s) for i, pairs in enumerate(choice) for c, s in pairs] + side_layers
        yield [[int(edge(a, b)) for a in classes] for b in classes]


def check():
    path = Path(__file__).with_name('one-third-short-words.json.gz')
    certificates = json.loads(gzip.decompress(path.read_bytes()))
    counts = Counter()
    highest = Fraction(0)
    for length in range(4, 9):
        choices = [tuple(int(i == j) for j in range(3)) for i in range(3)]
        if length == 4:
            choices.append((0, 1, 1))
        for transitions in choices:
            for index, graph in enumerate(word_hosts(length, transitions)):
                key = f'{length}-{"".join(map(str, transitions))}-{index}'
                data = certificates.pop(key)
                p = data['p']
                assert len(p) == len(graph) and all(type(x) is int and x >= 0 for x in p)
                assert sum(p) > 0
                column_masses = [sum(x*y for x, y in zip(row, p)) for row in graph]
                assert max(column_masses)*3 <= sum(p)
                if min(column_masses)*3 < sum(p):
                    assert 'tree' not in data
                    counts['impossible'] += 1
                    continue
                tight = [i for i, x in enumerate(p) if x]
                columns = [sum(row[i] << j for j, i in enumerate(tight)) for row in graph]
                points = clip_degrees(slice_incidence(columns, len(tight)), graph)
                assert points and all(any(w[i] for w in points) for i in range(len(graph)))
                leaves, cost = verify(data['tree'], points, graph)
                counts['sparse'] += 1
                counts['leaves'] += leaves
                highest = max(highest, cost)
    assert not certificates and counts['impossible'] == 122 and counts['sparse'] == 20
    print(f'{dict(counts)}; maximum normalized edge cost {highest}')


if __name__ == '__main__':
    check()
