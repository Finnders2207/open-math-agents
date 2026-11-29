"""Prove sparse-half density ranges and the order-343 result by integer subdivision."""
from itertools import combinations
from functools import lru_cache

N = 7 * 2**18
C = 10**6
# Intervals for 2 cos(2 pi j/7), j=1,2,3.
COS = (2*C, 1246979, -445042, -1801938)


def phase(j):
    return min(j % 7, -j % 7)


def polynomial(x):
    return x**3 + C*x*x - 2*C*C*x - C**3


def costs(lo, hi):
    """Each bound below uses only upper prices and guaranteed available masses."""
    w = max(lo)
    for others in GROUPS:
        full = (0,) + others
        baseline = len(full)*hi[0] + 2*sum(hi[phase(i-j)] for i,j in combinations(full,2))
        if 50*baseline > 98*N:
            continue
        prices = sorted((sum(hi[phase(i-j)] for j in full),i) for i in range(7) if i not in full)
        if len(full) == 3:
            gap = 98*N - 50*(baseline+prices[0][0])
            if gap >= 0 and (2*w >= N or 4*gap*(N-w)**2 >= 50*hi[0]*N*(N-2*w)):
                return True
        for t in range(7):
            spare = (7-2*len(full))*N//2
            cost = 0
            for price,i in prices:
                take = min(spare,lo[phase(i-t)])
                spare -= take
                cost += price*take
            if spare == 0 and 50*(baseline*N+2*cost) <= 98*N*N:
                return True
    return False


# Rotations preserve the cost. Test one representative per orbit of sets.
GROUPS = []
for size in (2,3):
    reps = {min(tuple(sorted((i-j)%7 for i in group)) for j in group)
            for group in combinations(range(7),size)}
    GROUPS.extend(g[1:] for g in sorted(reps))


def verify(low_density, high_density, exponent_seven=False, lattice=0, survivors=None, cell_width=0):
    @lru_cache(None)
    def summable(a,b,c):
        excess = a+b+c-N
        if excess <= 0:
            return True
        m = 7
        while m*excess <= N:
            if sum(max(1,(m*z+N-1)//N) for z in (a,b,c)) <= m+1:
                return True
            m *= 7
        return False

    total = 0
    for mask in range(1,16):
        active = [bool(mask & (1<<i)) for i in range(4)]
        triples = {tuple(sorted((i,phase(j),phase(i+j)))) for i in range(4) for j in range(7)
                   if active[i] and active[phase(j)] and active[phase(i+j)]}
        def visit(lo,hi):
            nonlocal total
            total += 1
            if lattice:
                for i in range(4):
                    least = (lo[i]*lattice+N-1)//N
                    most = hi[i]*lattice//N
                    if i == 0:
                        least += least%2
                        most -= most%2
                    if active[i]:
                        least = max(least,2 if i == 0 else 1)
                    if least > most:
                        return
                    lo[i],hi[i] = least*N//lattice,(most*N+lattice-1)//lattice
            def degree(v):
                return v[0]+2*sum(v[1:])
            if 1000*degree(hi)<7*N*low_density or 1000*degree(lo)>7*N*high_density:
                return
            if 100*(2*C*lo[0]+sum((2*C+COS[i])*lo[i] for i in (1,2,3)))>98*N*C:
                return
            for k in (2,3):
                diff = [COS[i]-(COS[phase(k*i)]+1) for i in (1,2,3)]
                if sum(t*(lo[i] if t>=0 else hi[i]) for i,t in enumerate(diff,1))>0:
                    return
            if exponent_seven and degree(lo)>3*N:
                return
            for i,j,k in triples:
                if lo[j]+lo[k]>N or lo[i]+max(lo[j],lo[k])>N:
                    return
                if exponent_seven and not summable(lo[i],lo[j],lo[k]):
                    return
            if costs(lo,hi):
                return
            axis = max(range(4),key=lambda i:hi[i]-lo[i])
            if cell_width and hi[axis]-lo[axis] <= cell_width:
                assert survivors is not None and not lattice
                survivors.add(tuple(lo+hi))
                return
            if survivors is not None and hi[axis]-lo[axis] <= 1:
                assert lattice > 0
                point = tuple((v*lattice+N-1)//N for v in lo)
                assert all(v == u*lattice//N for v,u in zip(point,hi))
                survivors.add(point)
                return
            assert hi[axis]-lo[axis]>1, (mask,lo,hi)
            mid = (lo[axis]+hi[axis])//2
            left,right = hi.copy(),lo.copy()
            left[axis]=right[axis]=mid
            visit(lo.copy(),left)
            visit(right,hi.copy())

        cap = 3*N//7 if active[0] and exponent_seven else N
        visit([0]*4,[cap if v else 0 for v in active])
    print('density per mille',low_density,high_density,'exponent seven',exponent_seven,
          'kernel lattice',lattice,'closed boxes and splits',total,flush=True)


if __name__=='__main__':
    assert __debug__
    for z in COS[1:]:
        assert polynomial(z)*polynomial(z+1)<0
    verify(0,217)
    verify(0,222,True)
    verify(245,1000,True)
    verify(0,1000,True,49)
