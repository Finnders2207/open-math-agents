"""Exact seven-position verification for capped degree and independence certificates."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations
from math import lcm
import json
import sys

from adaptive_partition_rows import cut_line
from check_adaptive_flags import triangle_free_labeled


def verify(filename):
    with open(filename) as src:
        data = json.load(src)
    n, lo, hi, cap = data['n'], F(data['lo']), F(data['hi']), F(data['cap'])
    assert n == 7 and 0 <= lo <= hi <= cap <= F(1, 2) and hi >= F(4, 25)
    tables = defaultdict(lambda: defaultdict(F))
    total = 0
    excess_weight = F(0)
    for spec, weight in data['terms']:
        kind, k, typ, *args = spec
        assert type(weight) is int and weight > 0
        total += weight
        assert 0 <= k <= n-2 and 0 <= typ < 1 << (k*(k-1)//2)
        if kind == 'pair':
            assert k+4 <= n
            table = tables[k,typ,'pair',0]
            for a, x in args[0]:
                for b, y in args[0]:
                    table[a,b] += F(weight*x*y, 22500)
            continue
        table = tables[k,typ,'base',0]
        if kind == 'cap_psd':
            vector, root = args
            assert k+3 <= n and 0 <= root < k and len(vector) == 1 << k
            third = tables[k,typ,'root',root]
            excess_weight += weight * F(max(map(abs,vector))**2,22500)
        if kind in ('a_cut', 'a_imb'):
            anchor = F(args[1]) if kind == 'a_imb' else None
            assert anchor is None or anchor > 0
            intercept, slope = cut_line(hi, anchor)
        for p in range(1 << k):
            for q in range(1 << k):
                for e in (0, 1):
                    key = p,q,e
                    if kind == 'lo':
                        v = e-lo
                    elif kind == 'hi':
                        v = hi-e
                    elif kind == 'psd':
                        v = F(args[0][p]*args[0][q],22500)
                    elif kind == 'cap_psd':
                        product = F(vector[p]*vector[q],22500)
                        v = cap*product
                        third[key] -= weight*product
                    elif kind in ('a_cut','a_imb'):
                        same = (p in args[0]) == (q in args[0])
                        v = e*same-intercept-slope*F(1 if same else -1,4)
                    else:
                        raise ValueError(kind)
                    table[key] += weight*v
    denominator = lcm(*(x.denominator for tab in tables.values() for x in tab.values()))
    groups = defaultdict(list)
    for (k,typ,rule,extra), tab in tables.items():
        groups[k,typ].append((rule,extra,{key:int(x*denominator) for key,x in tab.items()}))
    sizes = sorted({k for k,typ in groups})

    def coefficient(g):
        def edge(i,j):
            return g >> (j*(j-1)//2+i) & 1
        value = 0
        for k in sizes:
            typ = g & ((1 << (k*(k-1)//2))-1)
            def pattern(i):
                return (g >> (i*(i-1)//2)) & ((1 << k)-1)
            def flag(i,j):
                x,y = sorted((pattern(i),pattern(j)))
                return 2*((y << k)+x)+edge(i,j)
            key = pattern(k),pattern(k+1),edge(k,k+1)
            for rule,extra,tab in groups.get((k,typ), ()):
                if rule == 'base':
                    value += tab[key]
                elif rule == 'root':
                    value += edge(extra,k+2)*tab[key]
                else:
                    value += tab.get((flag(k,k+1),flag(k+2,k+3)),0)
        return value

    labels = set(triangle_free_labeled(n))
    count = len(labels)
    pairs = [(i,j) for j in range(n) for i in range(j)]
    maps = [[1 << (max(p[i],p[j])*(max(p[i],p[j])-1)//2+min(p[i],p[j]))
             for i,j in pairs] for p in permutations(range(n))]
    results = []
    while labels:
        rep = min(labels)
        ones = [i for i in range(len(pairs)) if rep >> i & 1]
        orbit = {sum(mapping[i] for i in ones) for mapping in maps}
        assert orbit <= labels
        avg = F(sum(map(coefficient, orbit)),len(orbit)*denominator*total)
        assert avg < 0, (rep, avg)
        results.append(avg)
        labels.difference_update(orbit)
    tolerance = F(data['excess_tolerance'])
    assert tolerance >= 0
    assert max(results) + tolerance*excess_weight/total < 0
    print(filename, lo, hi, cap, 'mean degree excess tolerance:', tolerance,
          'types:',len(results),'labelings:',count,'largest coefficient:',max(results))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    for filename in sys.argv[1:]:
        verify(filename)
