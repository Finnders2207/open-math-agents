"""Check the completion identity and actual minimum extension costs, in integers."""
from itertools import combinations
from check_path_edge_packing import graphs, edge_counts, subsets


def check(n):
    vertices=(1<<n)-1
    core_count=maximum_count=graph_count=0
    for adj in graphs(n):
        costs=edge_counts(adj)
        alpha=max(i.bit_count() for i,cost in enumerate(costs) if cost==0)
        graph_count+=1
        for core in range(1,vertices+1):
            b=core.bit_count()
            if b>n//2:
                continue
            outside=[i for i in range(n) if not core>>i&1]
            h=[(row&core).bit_count() for row in adj]
            eligible=sum(1<<i for i in outside if 2*h[i]<=b)
            if any((adj[i]&eligible).bit_count()+h[i]>b for i in outside if eligible>>i&1):
                continue
            core_count+=1
            if costs[core]==0 and b==alpha:
                assert eligible.bit_count()>=n-2*alpha
                maximum_count+=1
            lhs=0
            for v in range(n):
                if core>>v&1:
                    far=eligible&~adj[v]
                    lhs+=2*costs[far]-sum(b-2*h[i] for i in outside if far>>i&1)
            rhs=sum((b-2*h[i])*((adj[i]&eligible).bit_count()-b+h[i])
                    for i in outside if eligible>>i&1)
            assert lhs==rhs<=0
            choices=list(subsets(eligible))
            for y in range(eligible.bit_count()//2+1):
                assert min(2*(costs[core|w]-costs[core]) for w in choices if w.bit_count()==y)<=b*y
    print(n,graph_count,core_count,maximum_count,flush=True)


def check_example(name, vertices, adjacent, expected):
    adj = [sum(1 << j for j, v in enumerate(vertices) if adjacent(u, v))
           for u in vertices]
    assert all(not (row & adj[j]) for row in adj for j in range(len(adj)) if row >> j & 1)
    costs = edge_counts(adj)
    n = len(adj)
    alpha = max(mask.bit_count() for mask, cost in enumerate(costs) if cost == 0)
    cores = [mask for mask, cost in enumerate(costs) if cost == 0 and mask.bit_count() == alpha]
    halves = [mask for mask in range(1 << n) if mask.bit_count() == n // 2]
    optima = {min(costs[h] for h in halves if h & core == core) for core in cores}
    assert (alpha, len(cores), optima) == expected
    assert 2 * max(optima) <= alpha * (n // 2 - alpha)
    print(name, n, alpha, len(cores), optima)


if __name__=='__main__':
    assert __debug__
    for order in range(2,7):
        check(order)
    check_example("Doubled pentagon", range(10), lambda u,v: (u//2-v//2)%5 in (1,4), (4,5,{2}))
    check_example("Petersen", list(map(set,combinations(range(5),2))), lambda u,v: not u&v, (4,5,{2}))
    check_example("Clebsch", range(16), lambda u,v: (u^v).bit_count() in (1,4), (5,16,{6}))
