"""Verify the isomorphism from the catalogue host to the NetworkX Chvátal labelling."""
from itertools import combinations

def main():
    host=(3840,3232,3168,2704,1352,774,660,330,177,105,23,15)
    chvatal=(594,165,330,660,297,3090,3077,2314,1172,3081,864,736)
    iso=(0,10,11,2,3,5,7,8,4,1,9,6)
    assert sorted(iso)==list(range(12))
    assert all((host[i]>>j)&1==(chvatal[iso[i]]>>iso[j])&1 for i,j in combinations(range(12),2))
    cycle=(0,1,5,8,10)
    assert all(sum((host[i]>>j)&1 for j in cycle)==2 for i in cycle)
    print('PASS: all Chvátal adjacencies and sharp pentagon')

if __name__=='__main__':
    assert __debug__
    main()
