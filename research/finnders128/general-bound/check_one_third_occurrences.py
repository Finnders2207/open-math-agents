"""Exact finite checks for the twelve-root sparse-half boundary reduction."""
import gzip
import json
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

from check_vega_finite import verify


def independent_patterns(a):
    return [sum(1 << v for v in subset) for subset in combinations(range(12), 4)
            if all(not (a[u] >> v & 1) for u, v in combinations(subset, 2))]


def prune(patterns):
    # A missing incidence with a root needs a common neighbour in the
    # maximal graph, whose pattern contains that root and is disjoint.
    while True:
        retained = []
        for p in patterns:
            covered = p
            for q in patterns:
                if not (p & q):
                    covered |= q
            if covered == 4095:
                retained.append(p)
        if retained == patterns:
            return patterns
        patterns = retained


def mandatory_patterns(a):
    must = set(a)
    while True:
        more = {4095 ^ (p | row) for p in must for j, row in enumerate(a)
                if not (p >> j & 1) and not (p & row)}
        if more <= must:
            return must
        must |= more


def slice_incidence(patterns, equations=12):
    m = len(patterns)
    pts = [tuple(F(i == j) for i in range(m)) for j in range(m)]
    for root in range(equations):
        cols = [j for j, p in enumerate(patterns) if p >> root & 1]
        values = [sum(v[j] for j in cols) - F(1,3) for v in pts]
        pos = [j for j, x in enumerate(values) if x > 0]
        neg = [j for j, x in enumerate(values) if x < 0]
        out = [v for v,x in zip(pts, values) if x == 0]
        support = [sum(1 << j for j,x in enumerate(v) if x) for v in pts]
        for j in pos:
            for k in neg:
                union = support[j] | support[k]
                if any(s & ~union == 0 for l,s in enumerate(support) if l not in (j,k)):
                    continue
                ratio = values[j] / (values[j]-values[k])
                out.append(tuple(x + ratio*(y-x) for x,y in zip(pts[j],pts[k])))
        pts = out
    return pts


def clip_degrees(pts, graph):
    active = [{j for j,x in enumerate(p) if not x} for p in pts]
    for axis, row in enumerate(graph):
        gap = [sum(x for x,b in zip(p,row) if b) - F(1,3) for p in pts]
        pos = [i for i,g in enumerate(gap) if g > 0]
        neg = [i for i,g in enumerate(gap) if g < 0]
        if not neg:
            continue
        zero = [i for i,g in enumerate(gap) if g == 0]
        new = [pts[i] for i in pos+zero]
        label = len(row)+axis
        tight = [active[i] for i in pos] + [active[i] | {label} for i in zero]
        for j in pos:
            for k in neg:
                common = active[j] & active[k]
                if any(common <= bounds for l,bounds in enumerate(active) if l not in (j,k)):
                    continue
                ratio = gap[j] / (gap[j]-gap[k])
                new.append(tuple(x + ratio*(y-x) for x,y in zip(pts[j],pts[k])))
                tight.append(common | {label})
        pts, active = new, tight
    return pts


def has_six(rows):
    return any(all(sum(col) == 2 for col in zip(*selection))
               for selection in combinations(dict.fromkeys(map(tuple,rows)),6))


def root_rows(patterns):
    return [tuple(p >> j & 1 for p in patterns) for j in range(12)]


def refine_four(base, graph, patterns):
    while True:
        pts = clip_degrees(base,graph)
        if not pts or not all(any(p[j] for p in pts) for j in range(len(graph))):
            return 'impossible'
        tight = [j for j,row in enumerate(graph)
                 if all(sum(x for x,b in zip(p,row) if b) == F(1,3) for p in pts)]
        erased = {(j,k) for h in tight for j,k in combinations(range(len(graph)),2)
                  if graph[h][j] and graph[h][k] and graph[j][k]}
        if not erased:
            break
        for j,k in erased:
            graph[j][k] = graph[k][j] = 0
    # Every vertex in a tight class has the entire permitted neighbourhood.
    rows = root_rows(patterns) + [tuple(graph[j]) for j in tight]
    assert has_six(rows)
    return 'six'


def check_supports(number, a, patterns, cert):
    all_pts = slice_incidence(patterns)
    required = mandatory_patterns(a)
    assert required <= set(patterns)
    roots = [j for j,p in enumerate(patterns) if p in a]
    extras = [j for j,p in enumerate(patterns) if p not in a]
    done = set()
    counts = {}
    leaf_count = 0
    bound = F(0)
    for mask in range(1 << len(extras)):
        ids = sorted(roots + [j for k,j in enumerate(extras) if mask >> k & 1])
        subset = [patterns[j] for j in ids]
        if not required <= set(subset):
            continue
        if number == 4 and has_six(root_rows(subset)):
            counts['six'] = counts.get('six',0) + 1
            continue
        zeros = set(range(len(patterns))) - set(ids)
        base = [tuple(p[j] for j in ids) for p in all_pts if all(not p[j] for j in zeros)]
        graph = [[int(not (p & q)) for q in subset] for p in subset]
        if number == 4:
            outcome = refine_four(base,graph,subset)
        else:
            pts = clip_degrees(base,graph)
            if pts and all(any(p[j] for p in pts) for j in range(len(graph))):
                assert not any(graph[j][k] and graph[k][l] and graph[j][l]
                               for j,k,l in combinations(range(len(graph)),3))
                leaves,value = verify(cert[str(mask)],pts,graph)
                leaf_count += leaves
                bound = max(bound,value)
                done.add(str(mask))
                outcome = 'sparse'
            else:
                outcome = 'impossible'
        counts[outcome] = counts.get(outcome,0) + 1
    if number == 11:
        assert done == set(cert)
        print(f'Host 11 has {leaf_count} certificate leaves, maximum {bound}')
    return counts


if __name__ == '__main__':
    folder = Path(__file__).parent
    hosts = json.loads((folder/'one-third-occurrences.json').read_text())
    cert = json.loads(gzip.decompress((folder/'one-third-host11.json.gz').read_bytes()))
    assert len(hosts) == 12
    for num,a in enumerate(hosts,1):
        assert len(a) == 12 and all(0 <= m < 4096 and m.bit_count()==4 for m in a)
        for j,row in enumerate(a):
            assert not (row >> j & 1)
            for k,other in enumerate(a):
                assert (row >> k & 1) == (other >> j & 1)
                if row >> k & 1:
                    assert not (row & other)
        patterns = prune(independent_patterns(a))
        if not set(a) <= set(patterns):
            outcome = 'impossible'
        elif has_six(root_rows(patterns)):
            outcome = 'six'
        elif num in (4,11):
            outcome = check_supports(num,a,patterns,cert)
        else:
            assert num == 2 and len(patterns) == 25
            outcome = 'exceptional template'
        expected = {
            1: 'six', 2: 'exceptional template', 3: 'impossible',
            4: {'six': 8, 'impossible': 8}, 5: 'impossible', 6: 'six',
            7: 'impossible', 8: 'impossible', 9: 'six', 10: 'impossible',
            11: {'sparse': 23, 'impossible': 233}, 12: 'six',
        }
        assert outcome == expected[num]
        print(f'Host {num}: {outcome}',flush=True)
