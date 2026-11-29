"""Replay the recoloring proof by exact subdivision of both density ranges."""
from collections import Counter
from fractions import Fraction as F
import json
from pathlib import Path
import sys

import check_maxcut as previous
from recolor_exact import excludes


def verify(target, index, budget, density, stem='recut', rule=excludes, cutoff=None):
    root = Path(__file__).resolve().parent
    path = root / f'{stem}-{target.numerator}-{target.denominator}-{index}.json'
    small, middle, capped, big = json.loads(path.read_text())
    previous.T, previous.I, previous.R = target, budget, density
    counts = previous.counts = Counter()
    for tree, lo, hi, cap in ((small, F(1,2), F(3,4), False),
                               (middle, F(3,4), F(4,5), False),
                               (capped, F(4,5), F(1), True)):
        previous.split(tree, lo, hi, lambda node,l,r: previous.slopes(node,l,r,cap,cutoff))

    def size(node, left, right):
        lo = target / (2 * right - 1)
        hi = previous.upper_j(left)
        if node == 0:
            assert lo >= hi
            counts['empty'] += 1
            return
        assert lo < hi and right < 1 and set(node) == {'j'}

        def mass(label, j_lo, j_hi):
            if label == 'm':
                previous.rect(left, right, j_lo, j_hi)
            else:
                assert label == 'r' and rule(left, right, j_lo, j_hi, target, budget, density)
            counts[label] += 1

        previous.split(node['j'], lo, hi, mass)

    previous.split(big, F(4,5), F(1), size)
    print(target, index, dict(counts), flush=True)


if __name__ == '__main__':
    assert __debug__
    target = F(sys.argv[1]) if len(sys.argv) > 1 else F(4971,200000)
    assert target >= F(2483,100000)
    lam, ceiling = F(29,1000), F(3197,10000)
    verify(target, 0, F(2,47), (ceiling-lam**2/2)/(1-lam**2))
    verify(target, 1, F(1,25)/(1-lam)**2, ceiling)
