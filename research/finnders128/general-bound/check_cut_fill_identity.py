"""Exact checks of the expected costs and variance square in the cut-fill lemma."""
from fractions import Fraction as F
from check_path_edge_packing import graphs, edge_counts


def audit(adj, counts, core):
    n = len(adj)
    xs = [i for i in range(n) if core >> i & 1]
    ys = [i for i in range(n) if not core >> i & 1]
    nx, ny = len(xs),len(ys)
    a = 1-F(n,2*ny)
    far = [sum(1 << j for j in ys if not adj[i] >> j & 1) for i in xs]
    sizes = [mask.bit_count() for mask in far]
    if min(sizes) == 0 or min(sizes) < a*ny:
        return False
    r = a*ny / min(sizes)
    def mean(values):
        return sum(values)/ny
    d = [F((adj[j]&~core).bit_count(),ny) for j in ys]
    psi = [F((adj[j]&core).bit_count(),ny) for j in ys]
    M,b = F(nx,ny),F(ny,n)
    p,mu = mean(d),mean(psi)
    u = mu/M
    V = mean([(t-p)**2 for t in d])
    W = mean([(h-mu)**2 for h in psi])
    Z = mean([(t-p)*(h-mu) for t,h in zip(d,psi)])
    true_internal = sum(F(counts[f],nx*ny**2) for f in far)
    assert true_internal == p*(1-2*u)/2-Z/M
    assert W+r*Z+r*r*V/4 == mean([(h-mu+r*(t-p)/2)**2 for t,h in zip(d,psi)])
    expected = 0
    for mask,k in zip(far,sizes):
        v = a*ny/k
        cross = counts[core|mask]-counts[core]-counts[mask]
        expected += F(k,sum(sizes))*F(1,n*n)*(counts[core]+v*cross+v*v*counts[mask])
    bound = F(counts[core],n*n)+a*b*b*mu+b*b*a*(r*p*(1-2*u)/2+r*r*V/(4*M))/(1-u)
    assert expected <= bound
    return True


if __name__ == '__main__':
    assert __debug__
    for n in (4,5):
        checked=0
        for adj in graphs(n):
            costs=edge_counts(adj)
            for core in range(1,1 << n):
                if 2*core.bit_count() < n:
                    checked += audit(adj,costs,core)
        print(n,checked)
