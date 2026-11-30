"""Prove the cut threshold by covering the three mass parameters with rational boxes."""
from fractions import Fraction as F

M = F(2, 5)
TARGET = F(27, 500)
B = F(1, 50) - F(1, 50000)
CLASS_CAP = F(401, 1000)
ZERO = F(0)


def excludes(box):
    (xl, xh), (ul, uh), (vl, vh) = box
    yl, yh = 1-xh, 1-xl
    cl, ch = yl/2+vl, yh/2+vh
    if ul > vh or xl/2+ul > CLASS_CAP or cl > CLASS_CAP:
        return True
    # A heavy class of mass at least one half already suffices.
    if 2*vl >= xh or 2*ul >= yh:
        return True
    # Each factor in these positive products is bounded from below.
    ec = B * max((2 + 4*vl/yh) / (1-(2*ul/yh)**2),
                 2/(1-2*vl/xh))
    if ec > TARGET:
        return True
    squares = ul**2 + vl**2
    deficit_d = max(ZERO, yl/2-vh) * max(ZERO, M-ch)
    deficit_x = max(ZERO, M*xl-xh**2/2+2*ul**2-TARGET)
    deficit_rho = max(ZERO, M-(xh**2+yh**2)/2-2*TARGET+2*squares)
    # Sum the two core inequalities, using h = v-u and v+u.
    lower = (B*(2+8*vl+8*squares) - 2*M*vh
             + 4*vl*deficit_d + 2*max(ZERO, vl-uh)*deficit_x
             + 4*squares*deficit_rho)
    ed = max(ZERO, lower)/(1+4*vh)
    return ec + ed > TARGET


def certify():
    assert CLASS_CAP * (F(1,2)-CLASS_CAP)/2 < B
    queue = [(((1-2*CLASS_CAP, 2*CLASS_CAP), (ZERO, CLASS_CAP), (ZERO, CLASS_CAP)), 0)]
    leaves = 0
    depth = 0
    while queue:
        box, level = queue.pop()
        if excludes(box):
            leaves += 1
            depth = max(depth, level)
            continue
        assert level < 75, box
        axis = max(range(3), key=lambda i: box[i][1]-box[i][0])
        lo, hi = box[axis]
        middle = (lo+hi)/2
        for interval in ((lo,middle), (middle,hi)):
            queue.append((box[:axis] + (interval,) + box[axis+1:], level+1))
    return leaves, depth


if __name__ == '__main__':
    assert __debug__
    leaves, depth = certify()
    print(f'PASS: {leaves} rational boxes, maximum depth {depth}, cut {TARGET}, error {F(1,50)-B}.')
