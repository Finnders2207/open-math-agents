"""Replay the general sparse-half certificates with the degree-excess inequality."""
from fractions import Fraction as F
from functools import partial
from sys import argv

from check_recut import verify
from degree_excess import cutoff
from split_trace import excludes


if __name__ == '__main__':
    assert __debug__
    target = F(argv[1]) if len(argv)>1 else F(619,25000)
    s, ceiling = F(29,1000), F(3197,10000)
    cases = [(F(2,47),(ceiling-s*s/2)/(1-s*s)),(F(1,25)/(1-s)**2,ceiling)]
    rule = partial(excludes,use_nonneighbors=True,use_degree_excess=True)
    for index in ([int(argv[2])] if len(argv)>2 else [0,1]):
        verify(target,index,*cases[index],'degree-excess',rule,cutoff)
