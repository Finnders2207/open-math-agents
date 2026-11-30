"""Check which twin-free maximal hosts can contain a regular graph of degree at least four."""
from pathlib import Path
from itertools import combinations
import gzip
import json
import sys
from check_regular_p6 import CLEBSCH,induced

def isomorphic(source,target):
    def search(image):
        i=len(image)
        if i==len(source):return True
        return any(search(image+(v,)) for v in range(len(target)) if v not in image
                   and source[i].bit_count()==target[v].bit_count()
                   and all((source[i]>>j)&1==(target[v]>>w)&1 for j,w in enumerate(image)))
    return search(())

def main(catalogue):
    with gzip.open(catalogue,'rt') as f:
        hosts=json.load(f)['catalog']
    assert len(hosts)==147
    primitive=[g for g in hosts if len(set(g))==12]
    assert len(primitive)==8
    eligible=[i for i,g in enumerate(primitive) if min(row.bit_count() for row in g)>=4]
    assert eligible==[5,6,7]
    assert all(min(row.bit_count() for row in g)<5 for g in primitive)
    assert all(all(row.bit_count()==4 for row in primitive[i]) for i in (5,6))
    chvatal=(594,165,330,660,297,3090,3077,2314,1172,3081,864,736)
    assert isomorphic(primitive[5],chvatal)
    assert isomorphic(primitive[6],induced(CLEBSCH,0x3ffc))
    g=primitive[7]
    high=[i for i,row in enumerate(g) if row.bit_count()==5]
    assert len(high)==2 and sum(row.bit_count()==4 for row in g)==10
    assert not ((g[high[0]]>>high[1])&1)
    print('PASS: the only twin-free maximal hosts containing a spanning four-regular graph are Chvátal and the joined six-cycles')

if __name__=='__main__':
    assert __debug__
    main(Path(sys.argv[1]))
