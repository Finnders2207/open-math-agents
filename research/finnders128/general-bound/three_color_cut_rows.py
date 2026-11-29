"""One-sided sparse-half inequalities for cuts with a three-colorable shore."""
from fractions import Fraction as F
from functools import lru_cache
from recursive_partition_rows import TARGET, gain_grid


def covered(k, root_type, profile, orientation, mask):
    if not (orientation in (-1, 1) and 0 < mask < 1 << k and mask.bit_count() <= 3):
        return False
    for p in range(1 << k):
        if p & mask:
            continue
        if any(p >> j & 1 and root_type >> (j*(j-1)//2) & p & ((1 << j)-1)
               for j in range(1, k)):
            continue
        if profile.get(p, 0) != (0 if orientation == 1 else 128):
            return False
    return True


@lru_cache(None)
def colored_line(upper, anchor, tilt):
    """Lower line in h² and signed imbalance toward the three-colorable side."""
    assert F(4, 25) <= upper <= F(1, 5) and anchor > 0 and tilt >= 0
    slope = F(8, 25) - (upper - F(4, 25)) / anchor
    curvature = F(8, 25) - slope
    both = []
    for lo, hi, gain in gain_grid():
        base = F(2, 25) - 2 * (upper - F(4, 25)) * hi + curvature * lo**2
        color_gain = 16 * TARGET * (1 + 2*lo) * lo**2 / (1 - 2*lo)
        both.extend((base + gain + tilt * lo,
                     base + max(color_gain, gain) - tilt * hi))
    return min(both), slope
