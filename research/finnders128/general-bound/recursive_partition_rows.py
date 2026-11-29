"""Exact equal-part bounds and sparse-half cut inequalities for ordered density."""
from fractions import Fraction as F
from functools import lru_cache
from math import ceil

TARGET = F(1, 50)


def partition_saving(parts, mean):
    """Lower bound on twice the saving over the uniform partition, in class units."""
    total = F(0)
    for j in range(parts, 3, -1):
        if mean <= 0:
            return total
        w = mean**2 / (j * (2 - mean))
        total += (1 - F(1, j)) * w * mean**2 / (1 - w)**2
        mean = (j * mean - 2) / (j - 1)
    return total + max(0, mean - F(1, 2))


@lru_cache(None)
def partition_bound(parts):
    if parts <= 3:
        return F(1, 2)
    grid = 256
    bound = max(F(i + 1, grid) - partition_saving(parts, F(i, grid)) for i in range(grid))
    # Retain simple rational upper bounds, including all possible peeled remainders.
    return max(F(ceil(bound * 1000), 1000), partition_bound(parts - 1))


@lru_cache(None)
def cut_partition_bound(parts):
    from partition_potential import universal_bound
    assert universal_bound() < F(73, 100)
    return min(partition_bound(parts), F(73, 100))


def local_gain(r2variance, parts):
    """Lower bound for r² v (d - C/k)/(k-1), using the half on this side."""
    baseline = 8 * TARGET
    if r2variance <= 0 or baseline <= cut_partition_bound(parts) / parts:
        return F(0)
    return r2variance * (baseline - cut_partition_bound(parts) / parts) / (parts - 1 - 4 * r2variance)


@lru_cache(None)
def gain_grid():
    grid = 2048
    half = F(1, 2)
    cells = []
    for i in range(grid):
        lo, hi = F(i, 2 * grid), F(i + 1, 2 * grid)
        rlo, rhi = half + lo, half + hi
        gain = F(0)
        for k in range(4, 25):
            zlo, zhi = k * lo / rlo, k * hi / rhi
            nearest = round((zlo + zhi) / 2)
            delta = min(half, max(abs(zlo - nearest), abs(zhi - nearest)))
            r2variance = lo / 2 - rhi**2 * delta * (1 - delta) / k
            gain = max(gain, 2 * (1 + 2 * lo)**2 * local_gain(r2variance, k))
        cells.append((lo, hi, gain))
    return cells


@lru_cache(None)
def cut_line(hi, anchor):
    slope = F(8, 25) - (hi - F(4, 25)) / anchor if anchor else F(0)
    curvature = F(8, 25) - slope
    assert curvature >= 0 and hi >= F(4, 25)
    value = min(F(2, 25) - 2 * (hi - F(4, 25)) * u + curvature * l**2 + gain
                for l, u, gain in gain_grid())
    return value, slope


def independence_margin(hi, cap):
    r = 1 - cap
    c = 1 / (2 * r)
    gain = selection_saving(r, c, True)
    return 4 * TARGET * r**2 - (1 - 2 * cap) * hi / 2 + 4 * r**2 * gain


def selection_saving(mass, marginal, supported_half):
    """Guaranteed saving for either profile in a complementary trial."""
    best = F(0)
    for k in range(4, 25):
        rem = (k * marginal) % 1
        variance = marginal * (1 - marginal) - rem * (1 - rem) / k
        z = mass**2 * variance
        if supported_half:
            twice_saving = local_gain(z, k)
        else:
            twice_saving = z * (8 * TARGET - cut_partition_bound(k) / k) / (k - 1)
        best = max(best, twice_saving / 2)
    return best


def two_set_margin(hi, cap):
    """Contradiction margin for an independent set of the prescribed mass."""
    assert 0 < cap < F(1, 2)
    remaining = 1 - cap
    c = 1 / (2 * remaining)
    energy = hi / 2
    gain = selection_saving(remaining, c, True)
    crossing = (TARGET + gain) / (c * (1 - c)) - (1 - c) * energy / c
    neighbor_mass = min(F(crossing * 10000 // cap, 10000), F(1, 2) - cap)
    if neighbor_mass <= 0:
        return F(-1)
    residual = remaining - neighbor_mass
    p = (F(1, 2) - cap) / residual
    lower = 4 * residual**2 * (TARGET + selection_saving(residual, 1 / (2 * residual), True))
    lower -= (2 * residual - 1) * energy
    upper = energy - (TARGET + selection_saving(residual, p, False)) / (p * (1 - p))
    return lower - upper
