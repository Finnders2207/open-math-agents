"""Replay the two rational density covers for the universal 1239/50000 estimate."""
from fractions import Fraction as F
from functools import partial
import sys

from check_recut import verify
from split_trace import excludes


def check(index, target):
    s, ceiling = F(29,1000), F(3197,10000)
    cases = [(F(2,47),(ceiling-s*s/2)/(1-s*s)),(F(1,25)/(1-s)**2,ceiling)]
    verify(target,index,*cases[index],'signed-fill',partial(excludes,use_nonneighbors=True))


if __name__ == '__main__':
    assert __debug__
    for index in ([int(sys.argv[1])] if len(sys.argv)>1 else [0,1]):
        check(index, F(sys.argv[2]) if len(sys.argv)>2 else F(1239,50000))
