"""Replay the sparse-half cover with highest-degree neighborhood omissions."""
from fractions import Fraction as F
from functools import partial
from sys import argv

from check_recut import verify
from degree_excess import maxcut_cutoff
from split_trace import excludes


if __name__ == '__main__':
    assert __debug__
    target = F(argv[1]) if len(argv)>1 else F(99,4000)
    s, ceiling = F(29,1000), F(3197,10000)
    assert F(9,16)-8*target <= F(2,5)
    cases = [(F(2,47),(ceiling-s*s/2)/(1-s*s)),(F(1,25)/(1-s)**2,ceiling)]
    rule = partial(excludes,use_nonneighbors=True,use_degree_excess=True,use_sorted_neighbors=True)
    for index in ([int(argv[2])] if len(argv)>2 else [0,1]):
        verify(target,index,*cases[index],'sorted-neighbors',rule,partial(maxcut_cutoff,degree_limit=F(9,16)-8*target))
