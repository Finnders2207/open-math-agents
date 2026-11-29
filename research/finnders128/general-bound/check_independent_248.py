"""Replay the exact sparse-half certificate for independence ratio at least 17/50."""
from fractions import Fraction as F
from functools import partial
from check_recut import verify
from split_trace import excludes


def verify_range(name, independent_floor, degree_ceiling):
    target, density, twin_mass = F(31, 1250), F(3197, 10000), F(27, 1000)
    old_mass = 1 - twin_mass
    transition = (density - 2 * twin_mass * old_mass * independent_floor) / old_mass**2
    rule = partial(excludes, degree_limit=degree_ceiling)
    print(name, flush=True)
    verify(target, 0, F(2, 47), transition, 'split-' + name, rule)
    verify(target, 1, F(1, 25) / old_mass**2, density, 'split-' + name, rule)


if __name__ == '__main__':
    assert __debug__
    verify_range('high', F(7, 20), None)
    verify_range('middle', F(17, 50), F(7, 20))
