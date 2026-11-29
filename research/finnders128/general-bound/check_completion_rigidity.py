"""Test the saving against exact minimum costs on unequal vertex blow-ups."""
from fractions import Fraction as Q
import sys
from check_independence_endpoint import decode_graph6


def audit_graph(adjacency, weights):
    total = sum(weights)
    size, cost = [0] * 1024, [0] * 1024
    for mask in range(1, 1024):
        bit = mask & -mask
        vertex = bit.bit_length() - 1
        rest = mask ^ bit
        size[mask] = size[rest] + weights[vertex]
    for mask in range(1, 1024):
        bit = mask & -mask
        vertex = bit.bit_length() - 1
        rest = mask ^ bit
        cost[mask] = cost[rest] + size[adjacency[vertex] & rest] * weights[vertex]
    alpha = max(s for s, e in zip(size, cost) if not e)
    if 2 * alpha >= total:
        return 0, 0, 0
    checked = positive = crossing = 0
    for core in range(1024):
        if size[core] != alpha or cost[core]:
            continue
        outside = [v for v in range(10) if not core >> v & 1]
        degrees = [Q(size[adjacency[v] & core], alpha) for v in outside]
        masses = [Q(weights[v], total) for v in outside]
        deficit = sum(m * max(0, Q(1, 2)-d) for d, m in zip(degrees, masses))
        optimum = None
        for selected in range(1024):
            if core & selected != core or 2 * size[selected] > total:
                continue
            missing = total - 2 * size[selected]
            for v in outside:
                if selected >> v & 1 or 2 * weights[v] < missing:
                    continue
                twice_edges = 2*cost[selected] + missing*size[adjacency[v] & selected]
                optimum = twice_edges if optimum is None else min(optimum, twice_edges)
        assert optimum is not None
        baseline = Q(alpha * (total - 2 * alpha), 4 * total * total)
        saving = baseline - Q(optimum, 2 * total * total)
        assert saving >= 0
        seen_positive = False
        for s in [Q(j, 32) for j in range(1, 17)]:
            upper = sum(m*(d-Q(1, 2)) for m, d in zip(masses, degrees)
                        if Q(1, 2) < d <= Q(1, 2)+s)
            guaranteed = baseline * max(0, s * deficit / (1+3*s) - upper)
            assert guaranteed <= saving
            seen_positive |= guaranteed > 0
            crossing += upper > 0 and guaranteed > 0
        checked += 1
        positive += seen_positive
    return checked, positive, crossing


if __name__ == '__main__':
    assert __debug__
    totals = [0, 0, 0]
    sampled = 0
    for index, line in enumerate(sys.stdin):
        if index % 19:
            continue
        graph = decode_graph6(line.strip())
        for shift in range(3):
            weights = [1 + ((3*v*v + (shift+1)*v + index) % 7) for v in range(10)]
            totals = [a+b for a, b in zip(totals, audit_graph(graph, weights))]
            sampled += 1
    print('weighted graphs, maximum cores below half, cores with strict saving, '
          'positive tests with upper excess:', sampled, *totals)
