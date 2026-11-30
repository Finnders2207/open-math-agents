"""Integer interval certificate for sparse halves in an approximate three-coloring."""
from fractions import Fraction as F
import sys

SCALE = 10**9
HALF = SCALE//2
TARGET = SCALE//50


def ceil_div(a, b):
    return -((-a)//b)


def floor_product(*factors):
    value = SCALE
    for factor in factors:
        assert factor >= 0
        value = value*factor//SCALE
    return value


def ceil_product(*factors):
    value = SCALE
    for factor in factors:
        assert factor >= 0
        value = ceil_div(value*factor,SCALE)
    return value


def cell(box, density, defect, surplus, cap):
    a,b,x,y,z = box
    a = max(a[0], b[0], SCALE-2*b[1]),a[1]
    b = max(b[0],(SCALE-a[1])//2),min(b[1],a[1])
    c = max(0,SCALE-a[1]-b[1]),min(b[1],SCALE-a[0]-b[0])
    if any(u>v for u,v in (a,b,c)):
        return None
    B = TARGET-defect
    # h(t)=t(1/2-t) decreases throughout the mass box.
    sizes = (a,b,c)
    edges = ((0,1),(0,2),(1,2))
    densities = []
    for (i,j),(lower,upper) in zip(edges,(x,y,z)):
        p,q = sizes[i],sizes[j]
        h_upper = ceil_product(p[0],HALF-p[0])
        h_lower = floor_product(p[1],HALF-p[1])
        k = 3-i-j
        slack_upper = ceil_div(surplus*sizes[k][1],q[0])
        densities.append((max(lower,B*SCALE//h_upper),min(upper,ceil_div((TARGET+slack_upper)*SCALE,h_lower))))
    # Each pair has a second, independent lower bound from its full smaller class.
    # The larger class dominates it since h is decreasing.
    edge_mass = [floor_product(sizes[i][0],sizes[j][0],f[0]) for (i,j),f in zip(edges,densities)]
    for index,(i,j) in enumerate(edges):
        remaining = density//2 - sum(edge_mass) + edge_mass[index]
        lower,upper = densities[index]
        upper = min(upper,ceil_div(remaining*SCALE**2,sizes[i][0]*sizes[j][0]))
        if lower>upper:
            return None
        densities[index] = lower,upper
    x,y,z = densities
    nominal = 0
    rows,cols = {},{}
    for i,j,k,f,g,h in ((0,1,2,x,y,z),(1,0,2,x,z,y),(2,0,1,y,z,x)):
        u,v,w = sizes[i],sizes[j],sizes[k]
        def mix(l,r):
            # v*l+w*r using v+w=1-u as well as the separate boxes.
            low = max(floor_product(v[0],l[0])+floor_product(w[0],r[0]),floor_product(SCALE-u[1],min(l[0],r[0])))
            high = min(ceil_product(v[1],l[1])+ceil_product(w[1],r[1]),ceil_product(SCALE-u[0],max(l[1],r[1])))
            return low,high
        m = mix(f,g)
        mu = mix((floor_product(f[0],f[0]),ceil_product(f[1],f[1])),(floor_product(g[0],g[0]),ceil_product(g[1],g[1])))
        s = (HALF-m[1])*SCALE//u[1], ceil_div((HALF-m[0])*SCALE,u[0])
        assert 0<s[0]<=s[1]<SCALE and 0<mu[0]<=mu[1]<cap
        # One common slope on this whole cell is feasible for every actual graph in it.
        slope = min(s[0]*SCALE//(cap-mu[0]),(SCALE-s[1])*SCALE//mu[1])
        assert slope>=0 and ceil_product(u[1],slope,max(f[1],g[1]))<=SCALE
        V = floor_product(4*v[0],w[0],f[0],f[0],g[0],g[0])*h[0]//(SCALE-h[0])
        nominal += ceil_product(HALF-m[0],mu[1])-floor_product(u[0],slope,V)
        coef = ceil_div(ceil_product(4*u[1],slope,v[1],w[1],f[1],g[1])*SCALE,SCALE-h[1])
        repair = density-8*TARGET
        assert repair >= 0
        var_coef = max(0,s[1]-floor_product(slope,mu[0])+ceil_product(4*TARGET,slope))
        for l,part,incident,other in ((j,v,f,g),(k,w,g,f)):
            rows[i,l] = ceil_div(ceil_product(coef,h[1])+ceil_product(repair,part[1],SCALE-floor_product(u[0],slope,incident[0])),2)
            cols[l,i] = ceil_product(coef,other[1])+ceil_div(ceil_product(u[1],part[1],var_coef+ceil_product(repair,slope)),2)
    coefficients = []
    proportions = dict(zip(edges,densities))
    for (i,j),row in rows.items():
        u,v,w = sizes[i],sizes[j],sizes[3-i-j]
        qlo=(HALF-v[1])*SCALE//u[1]
        qhi=ceil_div((HALF-v[0])*SCALE,u[0])
        denominator = floor_product(u[0],u[0],v[0],min(qlo,SCALE-qhi))
        coefficient = ceil_div(ceil_product(2*w[1],row+cols[i,j])*SCALE,denominator)
        f=proportions[min(i,j),max(i,j)]
        # D_ji=h_j*f-T+w_i+w_j. Its share a_i/a_k of the slack
        # budget is confined to this interval.
        left=max(0,floor_product(v[1],HALF-v[1],f[0])-TARGET)
        right=max(0,ceil_product(v[0],HALF-v[0],f[1])-TARGET+defect)
        least=left*u[0]//w[1]
        most=ceil_div(right*u[1],w[0])
        coefficients.append((coefficient,least,most))
    # Pay mandatory shares, then place the remaining slack on largest
    # coefficients first up to their individual capacities.
    budget=surplus-sum(least for _,least,_ in coefficients)
    if budget<0:
        return None
    error=0
    for coefficient,least,most in sorted(coefficients,reverse=True):
        assert least<=most
        extra=min(budget,most-least)
        error+=ceil_product(coefficient,least+extra)
        budget-=extra
    if nominal+error+defect<=3*TARGET:
        return None
    return (a,b,x,y,z)


def certify(density,defect):
    inputs = (density*SCALE,defect*SCALE)
    assert all(q.denominator == 1 for q in inputs)
    d,w = map(int,inputs)
    B = TARGET-w
    class_cap = 2*SCALE//5+ceil_div(20*w,3)
    cap = 2*SCALE//5  # Every neighborhood is independent in the original graph.
    assert 0<B<=TARGET and class_cap<HALF and ceil_product(class_cap,HALF-class_cap)<=2*B
    surplus = ceil_div(d,2)-6*TARGET+5*w
    assert 0<=surplus and d%2 == 0
    upper = class_cap
    for _ in range(4):
        # Range at most surplus/(2 B C), C=(1-2*upper)/upper².
        rad = ceil_div(surplus*upper**2,3*B*(SCALE-2*upper))
        upper = min(upper,ceil_div(SCALE,3)+rad)
    lower = max(SCALE-2*class_cap,SCALE//3-rad)
    assert SCALE//4<lower<=upper<HALF
    # A full-j trial on i can charge only edges within those two classes.
    # Weight the six slacks by a_i/a_k as in the proof.
    surcharge = min(ceil_div(4*upper*SCALE,lower),ceil_div(2*(SCALE-lower)*SCALE,lower))-SCALE
    surplus = d//2-6*TARGET+ceil_product(surcharge,w)
    assert surplus >= 0
    initial = ((SCALE//3,upper),(lower,upper),*((0,SCALE),)*3)
    stack=[(initial,0)]
    leaves=depth=0
    while stack:
        box,level=stack.pop()
        tight=cell(box,d,w,surplus,cap)
        if tight is None:
            leaves+=1
            depth=max(depth,level)
            continue
        axis=max(range(5),key=lambda index:(tight[index][1]-tight[index][0])*(2 if index<2 else 1))
        l,r=tight[axis]; mid=(l+r)//2
        assert l<mid<r, (tight,level)
        for interval in ((l,mid),(mid,r)):
            child=list(tight);child[axis]=interval
            stack.append((tuple(child),level+1))
    print('density',density,'internal edges',defect,'leaves',leaves,'depth',depth,flush=True)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Enable assertions.')
    certify(F(sys.argv[1]),F(sys.argv[2]))
