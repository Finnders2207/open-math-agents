"""Exact sparse-half cut lines from deleting part of a triangle-free neighborhood."""
from fractions import Fraction as F
from functools import lru_cache

from recursive_partition_rows import TARGET, gain_grid


def admissible(p, density):
    return (2 - 3*density)*p*p <= 2*(1 - 2*p)*density*density


@lru_cache(None)
def density_layers():
    """Build certified internal-density bounds starting at a half."""
    mass = F(1, 2)
    density = 8*TARGET
    layers = []
    while mass < 1:
        low, high = 0, 500
        while high - low > 1:
            mid = (low + high)//2
            if admissible(F(mid, 1000), density):
                low = mid
            else:
                high = mid
        p = min(F(low, 1000), 1 - mass)
        assert 0 < p < F(1, 2) and admissible(p, density)
        end = mass/(1 - p)
        layers.append((mass, end, density))
        density *= (1 - p)**2/(1 - 2*p)
        mass = end
    return layers


@lru_cache(None)
def supported_cost(mass):
    """Lower bound on internal edges of this mass if every half costs above T."""
    assert F(1, 2) <= mass <= 1
    for start, end, density in density_layers():
        if mass <= end:
            return density*start**2*mass/(2*(2*start - mass))
    raise AssertionError(mass)


@lru_cache(None)
def deletion_cells(repeated=False):
    d = 8*TARGET
    p = F(19,125)
    assert (2-3*d)*p*p <= 2*(1-2*p)*d*d
    cells = []
    for lo,hi,gain in gain_grid():
        r = F(1,2)+lo
        ratio = min(2*lo,p/(1-p))
        supported = 16*r*r*TARGET*ratio**2/(1-ratio**2)
        if repeated:
            supported = 4*(supported_cost(r) - 4*r*r*TARGET)
        larger = max(gain,supported)
        smaller = gain + lo/r*(larger-gain)
        cells.append((lo,hi,larger,smaller))
    return cells


@lru_cache(None)
def deletion_line(upper,anchor,repeated=False):
    assert upper >= 8*TARGET and (anchor is None or anchor > 0)
    slope = F(8,25) - (upper-8*TARGET)/anchor if anchor else F(0)
    curvature = F(8,25)-slope
    cells = [(lo,hi,F(2,25)-2*(upper-8*TARGET)*hi+curvature*lo**2,large,small)
             for lo,hi,large,small in deletion_cells(repeated)]
    # Increasing tilt lowers the positive-imbalance intercept and raises the
    # negative-imbalance intercept. A bounded rational search selects a line.
    def intercepts(index):
        tilt = F(index,10**6)
        return (min(base+large-tilt*hi for lo,hi,base,large,small in cells),
                min(base+small+tilt*lo for lo,hi,base,large,small in cells))
    low,high = 0,10000
    while high-low > 1:
        mid = (low+high)//2
        positive,negative = intercepts(mid)
        if positive >= negative:
            low = mid
        else:
            high = mid
    intercept,index = max((min(intercepts(i)),i) for i in (low,high))
    return intercept,slope,F(index,10**6)
