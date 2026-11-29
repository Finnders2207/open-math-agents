"""Count the mixed four-walk terms two ways on every cut of the five-vertex graphs."""
from itertools import combinations
from check_path_edge_packing import graphs

count = 0
for adj in graphs(5):
    for chosen in range(1,31):
        y = [i for i in range(5) if chosen >> i & 1]
        x = [i for i in range(5) if not chosen >> i & 1]
        h = [[adj[i] >> k & 1 for k in y] for i in y]
        a = [[adj[v] >> i & 1 for i in y] for v in x]
        n,m = len(y),len(x)
        f = [[sum((2*row[i]-1)*(2*row[k]-1) for row in a) for k in range(n)] for i in range(n)]
        c = [[sum(h[i][j]*h[k][j] for j in range(n)) for k in range(n)] for i in range(n)]
        inner = lambda v,w: sum(v[i][k]*w[i][k] for i in range(n) for k in range(n))
        direct, square = inner(f,h), inner(f,c)
        volume, fourth = inner(h,h),inner(c,c)
        assert inner(h,c)==0 and square*m*n >= direct**2
        if volume:
            assert inner(f,f)*volume*fourth >= direct**2*fourth+square**2*volume
        root_sum = sum(sum((adj[v]&adj[k]).bit_count() for v in range(5) if adj[i]>>v&1)
                       for i in y for k in y if adj[i]>>k&1)
        # The previous sum counts common neighbors of v and k, i.e. a four-walk.
        mixed = sum(sum(h[k][i]*row[i] for i in range(n))**2 for row in a for k in range(n))
        alternate = sum(h[i][k]*a[v][i]*a[w][k] for v in range(m) for w in range(m)
                        if adj[x[v]]>>x[w]&1 for i in range(n) for k in range(n))
        assert root_sum == fourth+2*mixed+alternate
        count += 1
print('exact cut and walk identities',count)
