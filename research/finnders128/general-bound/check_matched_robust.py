"""Exact scalar arithmetic for sparse halves in almost fully matched cuts."""
from fractions import Fraction as F

assert __debug__
k = 72
width = F(3, 100)
defect = F(201, 10_000_000)
target = F(999, 50_000)
min_root = F(39969, 100000)
assert 0 < min_root**2 < 8 * target - 4 * defect

loss = 2 * k * defect + (1 - F(1, k))**(k - 1) / k
cross = (1 - min_root + loss / min_root + width / 4) / 8
# The second profile is bounded by a concave quadratic in x.
constant = defect * k / 2
linear = cross - defect * k
curvature = cross - defect * (k + 1 + 2 / width) / 2
assert curvature > 0 and 4 * curvature * (target - constant) > linear**2

unmatched = F(1, 100_000)
kept = (1 - unmatched)**2
core_defect = (unmatched + (1 - kept) / 2) / kept
assert core_defect <= defect
assert target + unmatched / 4 < F(1, 50)
print('perfect-matching defect', defect, 'half cost', target)
print('allowed unmatched fraction and original density deficit', unmatched)
independence_excess = crossing_deficit = F(1, 600_000)
assert crossing_deficit <= unmatched
assert 4 * independence_excess + 2 * crossing_deficit <= unmatched
