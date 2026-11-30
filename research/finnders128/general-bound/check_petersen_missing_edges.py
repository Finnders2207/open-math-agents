"""Integer and rational checks for the Petersen missing-edge and exterior-vertex bounds."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations

PAIRS=list(combinations(range(5),2))
LABELS=PAIRS+[(i,) for i in range(5)]
TRIALS=list(permutations(range(5),2))


def allowed(a,b):
    if len(a)==len(b):
        return len(a)==2 and set(a).isdisjoint(b)
    return bool(set(a)&set(b))


def fraction(label,i,j,partial):
    if len(label)==1:
        return int(i in label)
    return 0 if i in label else partial if j in label else 1


def mean(values):
    values=list(values)
    return F(sum(values),len(values))


def variance(values):
    mu=mean(values)
    return mean((v-mu)**2 for v in values)


def check_identity(w,root):
    # Homogeneous form, valid before normalizing the total to one.
    n=sum(w.values())+root
    y=sum(w[t] for t in LABELS[10:])
    a={(i,j):sum(w[t] for t in PAIRS if i not in t and j not in t) for i,j in TRIALS}
    b={(i,j):F(w[i,]+w[j,],2) for i,j in TRIALS}
    costs=[a[i,j]*(n/2-root-a[i,j]-w[i,])/3+root*w[i,] for i,j in TRIALS]
    result=(n*n/50-n*y/100-y*y/100 - 9*n*root/100 + 7*root*root/100 + 13*root*y/50 + variance([w[t] for t in LABELS[10:]])/32
            -variance([a[i,j]+b[i,j]/2 for i,j in TRIALS])/3)
    assert mean(costs)==result


def main():
    # Equality of two homogeneous quadratics is determined on basis vectors and their pair sums.
    for a,b in combinations_with_replacement(LABELS+[()],2):
        check_identity({v:F((v==a)+(v==b)) for v in LABELS},F((a==())+(b==())))
    for s in range(1<<10):
        family=[v for i,v in enumerate(PAIRS) if s>>i&1]
        if any(allowed(a,b) for a,b in combinations(family,2)):
            continue
        assert any(all(allowed(v,label) for v in family) for label in LABELS)

    p=F(7,75)
    tau=F(1,200)
    heavy=F(1,75)
    eta=F(1,30000)
    assert heavy==2*eta/tau and p==F(1,10)-eta/tau
    lo=(F(1,2)-3*p)/(3*(p+1-10*p))
    hi=(F(1,2)-3*p)/(3*p)
    assert (lo,hi)==(F(11,24),F(11,14))
    inter=(1+hi)**2/10
    same=3*(1+hi**2)/10
    for a,b in combinations_with_replacement(PAIRS,2):
        lower=mean(fraction(a,i,j,lo)*fraction(b,i,j,lo) for i,j in TRIALS)
        upper=mean(fraction(a,i,j,hi)*fraction(b,i,j,hi) for i,j in TRIALS)
        if allowed(a,b):
            assert lower==lo/5
        else:
            assert upper==(same if a==b else inter)
            assert sum(allowed(a,c) and allowed(b,c) for c in PAIRS)==(3 if a==b else 1)
    assert inter>=same/3
    assert lo/5-heavy*inter/p-tau*(2*inter+same/3)/(p-tau)==F(1873,2181480)
    assert F(1,100)-(6*tau+heavy)/5==F(1,750)
    e=F(5,12)
    k=(2+e/2)/3
    low=(2-e/2)/3
    m=1+k/(1+e/2)**2
    assert 2*low-(1+k)*e*(1+k/(1+e/2))==F(571,18792)
    assert (1+k)*m-(1+k*k)-(low-F(1,3))>0
    print('PASS: exact mean-cost identity, 1,024 neighbourhood families, all charge types and both thresholds.')


if __name__=='__main__':
    assert __debug__
    main()
