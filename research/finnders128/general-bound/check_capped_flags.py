"""Exact seven-position verification for capped degree and independence certificates."""
from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations
from math import lcm
import json
import sys

from adaptive_partition_rows import cut_line as adaptive_cut_line
from check_adaptive_flags import triangle_free_labeled


def labeled_orbits(n):
    if n == 7:
        candidates = set(triangle_free_labeled(7))
    else:
        assert n == 8
        candidates = set()
        for orbit in labeled_orbits(7):
            base = min(orbit)
            for mask in range(128):
                if all(not (mask >> j & 1 and (base >> (j*(j-1)//2)) & ((1 << j)-1) & mask)
                       for j in range(1, 7)):
                    candidates.add(base + (mask << 21))
    pairs = [(i,j) for j in range(n) for i in range(j)]
    maps = [[1 << (max(p[i],p[j])*(max(p[i],p[j])-1)//2+min(p[i],p[j]))
             for i,j in pairs] for p in permutations(range(n))]
    while candidates:
        rep = min(candidates)
        ones = [i for i in range(len(pairs)) if rep >> i & 1]
        orbit = {sum(mapping[i] for i in ones) for mapping in maps}
        if n == 7:
            assert orbit <= candidates
        candidates.difference_update(orbit)
        yield orbit


def orbit_coefficients(data, filename):
    """Return the normalized rational coefficients before testing their signs."""
    n, lo, hi, cap = data['n'], F(data['lo']), F(data['hi']), F(data['cap'])
    cut_line = adaptive_cut_line
    if data.get('cut_method') == 'recursive':
        from recursive_partition_rows import cut_line, independence_margin, two_set_margin
        if 'extraction' in data:
            from check_independent_extraction import check_certificate
            from pathlib import Path
            proof_upper, proof_cap, _ = check_certificate(
                Path(filename).with_name(data['extraction']))
            assert hi <= proof_upper and cap >= proof_cap
        else:
            assert max(independence_margin(hi, cap), two_set_margin(hi, cap)) >= 0
    else:
        assert 'cut_method' not in data
    assert n in (7, 8) and 0 <= lo <= hi <= cap <= F(1, 2) and hi >= F(4, 25)
    union_cap = None
    if 'bipartite_extraction' in data:
        from pathlib import Path
        from check_bipartite_extraction import verify as verify_bipartite
        proof_hi, union_cap, _ = verify_bipartite(Path(filename).with_name(data['bipartite_extraction']))
        assert data.get('cut_method') == 'recursive' and F(data['excess_tolerance']) == 0 and hi <= proof_hi
    union_bounds = {2: union_cap}
    if 'three_color_extraction' in data:
        from pathlib import Path
        from check_three_color_extraction import verify as verify_three_color
        proof_hi, three_cap, _, _ = verify_three_color(Path(filename).with_name(data['three_color_extraction']))
        assert data.get('cut_method') == 'recursive' and F(data['excess_tolerance']) == 0 and hi <= proof_hi
        union_bounds[3] = three_cap
    tables = defaultdict(lambda: defaultdict(F))
    total = 0
    excess_weight = F(0)
    for spec, weight in data['terms']:
        kind, k, typ, *args = spec
        assert type(weight) is int and weight > 0
        total += weight
        assert 0 <= k < n and 0 <= typ < 1 << (k*(k-1)//2)
        if kind in ('overlap_bound','overlap_square'):
            from neighborhood_paths import overlap_parameters, overlap_value
            i,j,sign,anchor,*vectors = args
            assert union_cap is not None and 0 <= i < j < k and sign in (-1,1)
            assert k+2 <= n
            parameters = overlap_parameters(cap,union_cap,F(anchor))
            if kind == 'overlap_bound':
                assert not vectors
                table = tables[k,typ,'base',0]
                for p in range(1<<k):
                    for q in range(1<<k):
                        for e in (0,1):
                            table[p,q,e] += weight*overlap_value(p,q,e,i,j,sign,parameters)
            else:
                vector, = vectors
                assert k+4 <= n and len(vector) == 1<<k
                def observations():
                    for q in range(1<<k):
                        for p in range(q+1):
                            for e in range(1 if p&q else 2):
                                yield (2*((q<<k)+p)+e,p,q,e)
                square = [(z,F(weight*vector[p]*vector[q],22500))
                          for z,p,q,e in observations() if vector[p]*vector[q]]
                table = tables[k,typ,'pair',0]
                for z,p,q,e in observations():
                    value = overlap_value(p,q,e,i,j,sign,parameters)
                    for other,coef in square:
                        table[z,other] += value*coef
            continue
        if kind == 'complement_line':
            from neighborhood_paths import complement_line
            mask, patterns, raw_slope = args
            assert data.get('cut_method') == 'recursive' and F(data['excess_tolerance']) == 0
            assert 0 < mask < 1 << k and mask.bit_count() in (1,2) and k+2 <= n
            limit = cap if mask.bit_count() == 1 else union_cap
            assert limit is not None and all(0 <= p < 1<<k and p&mask for p in patterns)
            slope = F(raw_slope)
            base = complement_line(limit, slope)
            allowed = set(patterns)
            tab = tables[k,typ,'base',0]
            for p in range(1<<k):
                for q in range(1<<k):
                    x,y = int(p not in allowed), int(q not in allowed)
                    for e in (0,1):
                        tab[p,q,e] += weight*((e-F(4,25))*x*y-slope*(x+y)/2-base)
            continue
        if kind in ('path_bound', 'path_square'):
            from neighborhood_paths import path_upper
            assert union_cap is not None
            bound = path_upper(hi, cap, union_cap)
            i, j, *vectors = args
            assert 0 <= i < j < k
            if kind == 'path_bound':
                assert not vectors and k+2 <= n
                tab = tables[k,typ,'base',0]
                for p in range(1<<k):
                    for q in range(1<<k):
                        for e in (0,1):
                            tab[p,q,e] += weight*(bound-e*((p >> i)&1)*((q >> j)&1))
            else:
                vector, = vectors
                assert k+4 <= n and len(vector) == 1<<k
                tab = tables[k,typ,'base',0]
                path = tables[k,typ,'path',(i,j)]
                for p in range(1<<k):
                    for q in range(1<<k):
                        product = F(weight*vector[p]*vector[q],22500)
                        for e in (0,1):
                            tab[p,q,e] += bound*product
                            path[p,q,e] -= product
            continue
        if kind == 'local':
            mask, limit = args
            bound = F(limit)
            assert data.get('cut_method') == 'recursive' and F(data['excess_tolerance']) == 0
            assert 0 < mask < 1 << k
            if mask.bit_count() == 1:
                assert bound >= cap
            elif mask.bit_count() == 3:
                assert 3 in union_bounds and bound >= union_bounds[3]
            else:
                assert mask.bit_count() == 2 and 0 < bound <= F(1,2) and hi <= F(1,5)
                r = 1-bound
                assert F(2,25)*(1+r*r) >= r*hi or (union_cap is not None and bound >= union_cap)
            one = tables[k,typ,'one',0]
            for pattern in range(1 << k):
                one[pattern] += weight*(bound-bool(pattern & mask))
            continue
        assert k+2 <= n
        if kind in ('pair', 'cap_pair', 'union_pair'):
            assert k+4 <= n
            table = tables[k,typ,'pair',0]
            capped = kind != 'pair'
            bound = union_bounds.get(args[1].bit_count()) if kind == 'union_pair' else cap
            if capped:
                root = args[1]
                assert k+5 <= n
                if kind == 'union_pair':
                    assert bound is not None and 0 < root < 1<<k and root.bit_count() in (2,3)
                    fifth = tables[k,typ,'union_pair',root]
                else:
                    assert 0 <= root < k
                    fifth = tables[k,typ,'root_pair',root]
                excess_weight += weight * F(max(abs(x) for a,x in args[0])**2,22500)
            for a, x in args[0]:
                for b, y in args[0]:
                    product = F(weight*x*y, 22500)
                    table[a,b] += bound*product if capped else product
                    if capped:
                        fifth[a,b] -= product
            continue
        table = tables[k,typ,'base',0]
        if kind in ('cap_psd','union_psd'):
            vector, root = args
            assert k+3 <= n and len(vector) == 1 << k
            bound = union_bounds.get(root.bit_count()) if kind == 'union_psd' else cap
            if kind == 'union_psd':
                assert bound is not None and 0 < root < 1<<k and root.bit_count() in (2,3)
                third = tables[k,typ,'union',root]
            else:
                assert 0 <= root < k
                third = tables[k,typ,'root',root]
            excess_weight += weight * F(max(map(abs,vector))**2,22500)
        if kind in ('a_cut', 'a_imb', 'shore', 'shore_imb', 'profile', 'profile_imb'):
            anchor = F(args[1]) if kind.endswith('_imb') else None
            assert anchor is None or anchor > 0
            intercept, slope = cut_line(hi, anchor)
        if kind in ('trim','trim_imb','layer','layer_imb'):
            from neighborhood_deletion import deletion_line
            assert data.get('cut_method') == 'recursive'
            anchor = F(args[1]) if kind.endswith('_imb') else None
            intercept,slope,trim_tilt = deletion_line(hi,anchor,kind.startswith('layer'))
        if kind == 'three_color':
            from three_color_cut_rows import covered, colored_line
            values, anchor, orientation, mask, tilt = args
            assert data.get('cut_method') == 'recursive'
            assert covered(k, typ, dict(values), orientation, mask)
            intercept, slope = colored_line(hi, F(anchor), F(tilt))
        if kind == 'mass_profile':
            anchor = F(args[1])
            assert anchor > 0 and hi >= F(4,25)
            center = F(1,2) + anchor
            curvature = (hi - F(4,25))/(2*anchor)
        if kind in ('mass_profile','profile', 'profile_imb', 'three_color','trim','trim_imb','layer','layer_imb'):
            fractions = {index: F(value, 128) for index, value in args[0]}
            assert all(0 <= index < 1 << k and 0 <= value <= 1 for index, value in fractions.items())
        if kind in ('include', 'avoid'):
            allowed, mask = args
            assert hi <= F(1, 5) and 0 < mask < 1 << k and mask.bit_count() <= 2
            assert all(0 <= index < 1 << k and index & mask for index in allowed)
            if kind == 'include':
                assert k+3 <= n
                extra_table = tables[k,typ,'fresh',tuple(sorted(allowed))]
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
                    elif kind in ('cap_psd','union_psd'):
                        product = F(vector[p]*vector[q],22500)
                        v = bound*product
                        third[key] -= weight*product
                    elif kind == 'mass_profile':
                        x,y = fractions.get(p,0),fractions.get(q,0)
                        v = (e-F(4,25))*x*y + curvature*(x-center)*(y-center)
                    elif kind in ('a_cut','a_imb'):
                        same = (p in args[0]) == (q in args[0])
                        v = e*same-intercept-slope*F(1 if same else -1,4)
                    elif kind in ('shore', 'shore_imb', 'profile', 'profile_imb', 'three_color','trim','trim_imb','layer','layer_imb'):
                        assert data.get('cut_method') == 'recursive'
                        if kind in ('profile', 'profile_imb', 'three_color','trim','trim_imb','layer','layer_imb'):
                            x, y = fractions.get(p, 0), fractions.get(q, 0)
                        else:
                            x, y = int(p in args[0]), int(q in args[0])
                        v = (e*x*y - hi*F(x+y-1, 2) - intercept/2
                             - slope*F((2*x-1)*(2*y-1), 8))
                        if kind in ('trim','trim_imb','layer','layer_imb'):
                            v -= trim_tilt*(x+y-1)/4
                        if kind == 'three_color':
                            v -= orientation * F(tilt) * (x+y-1) / 4
                    elif kind in ('include', 'avoid'):
                        x, y = int(p in allowed), int(q in allowed)
                        v = (e-F(4,25))*(1-x)*(1-y)
                        if kind == 'include':
                            v = (hi*(1-2*x)*(1-2*y) + e*(x+y+x*y)
                                 - F(4,25)*(1-x)*(1-y))
                            extra_table[key] -= 2*weight*e*(x+y)
                    else:
                        raise ValueError(kind)
                    table[key] += weight*v
    denominator = lcm(*(x.denominator for tab in tables.values() for x in tab.values()))
    short = defaultdict(list)
    long = defaultdict(list)
    fresh_positions = {'one':1, 'pair':4, 'root_pair':5, 'base':2, 'root':3, 'fresh':3, 'union':3, 'union_pair':5, 'path':4}
    for (k,typ,rule,extra), tab in tables.items():
        groups = short if k + fresh_positions[rule] <= 7 else long
        groups[k,typ].append((rule,extra,{key:int(x*denominator) for key,x in tab.items()}))
    short_sizes = sorted({k for k,typ in short})
    long_sizes = sorted({k for k,typ in long})

    def contribution(g, groups, sizes):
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
                if rule == 'one':
                    value += tab[pattern(k)]
                elif rule == 'base':
                    value += tab[key]
                elif rule == 'path':
                    i,j = extra
                    if edge(i,k+2) and edge(k+2,k+3) and edge(j,k+3):
                        value += tab[key]
                elif rule == 'root':
                    value += edge(extra,k+2)*tab[key]
                elif rule == 'union':
                    if pattern(k+2) & extra:
                        value += tab[key]
                elif rule == 'union_pair':
                    if pattern(k+4) & extra:
                        value += tab.get((flag(k,k+1),flag(k+2,k+3)),0)
                elif rule == 'fresh':
                    if pattern(k+2) in extra:
                        value += tab[key]
                elif rule == 'pair' or edge(extra,k+4):
                    value += tab.get((flag(k,k+1),flag(k+2,k+3)),0)
        return value

    @lru_cache(None)
    def short_value(mask):
        return contribution(mask, short, short_sizes)

    def coefficient(g):
        if n == 7:
            return contribution(g, short, short_sizes)
        return short_value(g & ((1 << 21)-1)) + contribution(g, long, long_sizes)

    results = {}
    count = 0
    for orbit in labeled_orbits(n):
        count += len(orbit)
        avg = F(sum(map(coefficient, orbit)), len(orbit)*denominator*total)
        results[min(orbit)] = avg
    assert (len(results), count) == ((107, 133501) if n == 7 else (410, 4682270))
    return results, excess_weight/total, count


def verify(filename):
    with open(filename) as src:
        data = json.load(src)
    results, excess_weight, count = orbit_coefficients(data, filename)
    tolerance = F(data['excess_tolerance'])
    assert tolerance >= 0
    assert max(results.values()) + tolerance*excess_weight < 0
    print(filename, data["lo"], data["hi"], data["cap"], 'mean degree excess tolerance:', tolerance,
          'types:',len(results),'labelings:',count,'largest coefficient:',max(results.values()))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with assertions enabled.')
    for filename in sys.argv[1:]:
        verify(filename)
