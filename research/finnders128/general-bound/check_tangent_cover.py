"""Replay both exact density certificates with the independence-number degree cap."""
from fractions import Fraction as F
from check_recut import verify
from tangent_trace import excludes


if __name__ == '__main__':
    assert __debug__
    target = F(397, 16000)
    lam, ceiling = F(29, 1000), F(3197, 10000)
    verify(target, 0, F(2, 47), (ceiling - lam**2/2)/(1-lam**2), 'tangent', excludes)
    verify(target, 1, F(1, 25)/(1-lam)**2, ceiling, 'tangent', excludes)
