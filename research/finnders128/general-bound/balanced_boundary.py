"""Balance the mass of root-neighborhood profiles on a finite triangle-free graph."""
from fractions import Fraction as F


def balance_rows(matrix, total):
    sums = list(map(sum, matrix))
    high = [i for i, mass in enumerate(sums) if mass > total]
    low = [i for i, mass in enumerate(sums) if mass < total]
    while high and low:
        u, v = high[-1], low[-1]
        amount = min(sums[u] - total, total - sums[v])
        remaining = amount
        for j, (x, y) in enumerate(zip(matrix[u], matrix[v])):
            change = min(remaining, max(0, x - y))
            matrix[u][j] -= change
            matrix[v][j] += change
            remaining -= change
            if remaining == 0:
                break
        assert remaining == 0
        sums[u] -= amount
        sums[v] += amount
        if sums[u] == total:
            high.pop()
        if sums[v] == total:
            low.pop()
    assert not high and not low


def verify(adj, a):
    n = len(adj)
    p = F(sum(map(sum, adj)), n*n)
    assert 0 < a <= p
    assert all(not adj[i][j] or not any(x*y for x,y in zip(adj[i],adj[j]))
               for i in range(n) for j in range(n))
    delta = sum(abs(F(sum(row), n) - p) for row in adj) / n
    profiles = [[a * edge / p for edge in row] for row in adj]
    balance_rows(profiles, n*a)
    columns = list(map(list,zip(*profiles)))
    balance_rows(columns, n*a)
    profiles = list(zip(*columns))
    assert all(sum(row) == n*a for row in [*profiles,*columns])
    outside = sum(x for row, original in zip(profiles, adj)
                  for x, edge in zip(row, original) if not edge) / n**2
    assert outside <= a*delta/p
    t = min(F(1,2), delta/p)
    edges = [(i,j) for i in range(n) for j in range(i) if adj[i][j]]
    cost = sum(row[i]*row[j] for row in profiles for i,j in edges) / n**3
    assert cost <= a*a*t*(1-t)
    return cost


if __name__ == '__main__':
    from itertools import combinations
    n = 5
    edges = list(combinations(range(n),2))
    checked = 0
    for mask in range(1,1 << len(edges)):
        adj = [[0]*n for _ in range(n)]
        for k,(i,j) in enumerate(edges):
            adj[i][j] = adj[j][i] = (mask >> k) & 1
        if any(adj[i][j]*adj[j][k]*adj[i][k] for i,j,k in combinations(range(n),3)):
            continue
        p = F(sum(map(sum,adj)), n*n)
        for ratio in (F(1,3), F(3,4), F(1)):
            verify(adj,ratio*p)
            checked += 1
    print(checked, 'exact graph and mass checks')
