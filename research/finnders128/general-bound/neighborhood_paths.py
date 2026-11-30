"""Upper bound on the mass of three-edge walks between any fixed two roots."""
from fractions import Fraction as F
from functools import lru_cache

from neighborhood_deletion import supported_cost
from recursive_partition_rows import TARGET


@lru_cache(None)
def path_upper(upper, cap, union_cap):
    assert 0 < cap < F(1,2) and 0 < union_cap < F(1,2)
    r = 1-union_cap
    z = (F(1,2)-cap)/(1-cap)
    variance = z*(1-z)
    density = 2*supported_cost(r)/r**2
    gain = F(0)
    for k in range(3,33):
        bound = F(1,2) if k == 3 else F(35,48)
        gain = max(gain, r**2*(1-1/(4*k*variance))*(density-bound/k)/(2*(k-1))
                   if density >= bound/k and 4*k*variance >= 1 else F(0))
    return F(upper)/2-4*TARGET-gain


@lru_cache(None)
def complement_line(cap, slope):
    """Intercept for 2j(r) >= 8T r² + slope*r + intercept on [1-cap,1]."""
    assert 0 < cap < F(1,2) and 0 <= slope <= 1
    # The residual above 8T r² is nondecreasing by the layer density formula.
    grid = 512
    return min(2*supported_cost(1-cap+cap*i/grid)-8*TARGET*(1-cap+cap*i/grid)**2
               -slope*(1-cap+cap*(i+1)/grid) for i in range(grid))


@lru_cache(None)
def overlap_parameters(cap, union_cap, anchor):
    """Coefficients for a polynomial upper bound on paths with overlapping neighborhoods."""
    assert 0 < anchor <= 1
    gain = (-4*TARGET-path_upper(0,cap,union_cap))/(1-union_cap)**2
    curvature = 4*TARGET/anchor**3
    return gain, curvature, curvature*(1-anchor)**3


def overlap_value(p, q, edge, i, j, orientation, parameters):
    gain, curvature, error = parameters
    pi,pj = (p>>i)&1,(p>>j)&1
    qi,qj = (q>>i)&1,(q>>j)&1
    first = pi-pj+orientation*pi*pj
    second = qi-qj+orientation*qi*qj
    return (F(edge*(1-pi*qj-qi*pj),2)-4*TARGET+error-curvature*first*second
            -gain*(1-max(pi,pj))*(1-max(qi,qj)))
