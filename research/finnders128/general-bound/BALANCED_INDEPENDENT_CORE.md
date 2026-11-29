# Sharp sparse halves from equally sized independent classes

Let k≥2 and 0≤m≤1. Suppose a simple graph on n vertices contains k disjoint independent classes, each of size at least mn/k. Put a=m/k and D=1−2a+ka². There is a set of floor(n/2) vertices spanning at most K e(G) edges, where

    K = max{ (1−2a)/(4D), 1/4 − m/(4H) },
    H = 2k−(k+1)m    for even k,
    H = k(2−m)       for odd k.

The coefficient is asymptotically sharp among general simple graphs for every k and every real m. For the triangle-free Erdős problem the n²/50 target follows whenever the ordered density 2e(G)/n² is at most 1/(25K), with no density restriction when K=0. Three independent sets each covering a quarter of the graph suffice through density 1/5. Four sets each covering a fifth give the same threshold. A balanced proper four-coloring gives the target through density 6/25. These conclusions require the indicated lower bound on each class individually.

Normalize the vertex mass to one and trim the classes to equal mass a, leaving remainder mass r=1−m. Trimming on twins and rounding a fractional half down to an ordinary half preserve the bound as in the [disjoint-class argument](SMALL_INDEPENDENT_CLASSES.md). When m=0 the uniform half and complete graphs give the asymptotic coefficient 1/4. When m=1, choose k/2 classes in total, with at most one partial class, under a uniform permutation. Balanced complete k-partite graphs show sharpness. We now assume 0<m<1.

## Three edge coefficients

Given a selection of s class units from the core, fill floor(s) classes completely, take the fractional part of s from one more, and permute all labels uniformly. If a fraction z of the remainder is selected, the half constraint is as+rz=1/2. The expected endpoint products for a core-core, core-remainder, and remainder-remainder edge are

    A(s) = [l(l−1)+2l(s−l)]/[k(k−1)],   sz/k,   z²,

where l=floor(s). In a model with constant edge densities of the three respective types, A(s) also gives the least possible core-core coefficient for that s. The sum of the core pair products is minimized by maximizing the sum of squared class selections. Thus at most one partial class is needed. The function A is convex, with slopes 2l/[k(k−1)] between successive integers.

## Whole classes at lower coverage

The first expression in the maximum dominates when m≤k/(k+2) for even k and when r²≥1/(k+1) for odd k. This follows by cross multiplication. Write L=4D/(1−2a) and P=2(1−a)/(1−2a). We shall choose an integer N of whole classes and z=(1/2−aN)/r. To make all three coefficients equal to 1/L it suffices to arrange

    E N = kP/L,       E N(N−1) = k(k−1)/L.

Indeed the class indicators Xᵢ then satisfy L E Xᵢ=P and L E XᵢXⱼ=1 for distinct i,j. The mass equation implies L E Xᵢz=1, L E z=2, and L E z²=1 by multiplying successively by Xᵢ, by one, and by z.

For U=N−k/2 the required mean and second moment simplify to

    t = mr/(2D),      V = kr²/(4D).

Feasibility of the selections restricts U to the integer or half-integer lattice of its parity with |U|≤min(k/2,kr/(2m)). Write d for the largest admissible nonnegative lattice point. We have 0≤t≤1/4 by D=(k−1+r²)/k and mr≤1/4. For even k, the law on 0 and 1 with mean t has second moment t. The coverage assumption gives kr≥2m, so these points are admissible and V≥t. For odd k, the law on −1/2 and 1/2 has second moment 1/4, and V≥1/4 is exactly the coverage assumption. Those points are admissible since kr/(2m)≥(√(k+1)+1)/2 in this regime.

It remains to see that V≤d². If m≤1/2 then d=k/2 and V=k²r²/[4(k−1+r²)]≤k²/4. Otherwise write b=kr/(2m)<k/2. For even k, b≥1. For odd k, b≥3/2 by the preceding bound. Rounding b down within the parity lattice gives d≥b/2. Also √V/b=m/√(k−1+r²)≤1/2 for k≥5. The only remaining case with m>1/2 is k=4, for which m≤2/3 gives the same bound. The law on −d and d with mean t has second moment d². Interpolating it with the specified inner law gives precisely the required moments.

For a matching lower example, take constant edge probabilities 2λ(P−1) between distinct core classes, λP from the core to the remainder, and 2λ within the remainder, with λ>0 sufficiently small. For a half containing mass xᵢ from class i its model edge cost is

    λ [1/4 + (P−1) Σ xᵢ(a−xᵢ)] ≥ λ/4.

The total edge mass is λ[1+ka²/(1−2a)]. Their ratio gives the first expression in K.

## Partial classes at higher coverage

Let g=r/m and v=2z−1, so s=k/2−kgv/2. The two coefficients involving the remainder are (1−gv)(1+v)/4 and (1+v)²/4. They have equal expectations (1−q)/4 for any law with E v=−q and E v²=q.

For even k take q=1/(k−1+2kg). Give v=−1 probability q and v=0 the remaining probability. The coverage assumption kg/2≤1 ensures s stays on the single segment [k/2,k/2+1] of A, whose slope is 1/(k−1). Since A(k/2)=(k−2)/[4(k−1)], its average also equals (1−q)/4.

For odd k take q=1/[k(1+2g)] and d=min(1,1/(kg)). On |v|≤d the selected class count stays between (k−1)/2 and (k+1)/2. The slope is 1/k and A(k/2)=(k−1)/(4k), so any law with the required moments again gives mean (1−q)/4. Such a law exists because d²≥q, equivalent when d<1 to kg²≤1+2g, or r²≤1/(k+1). Interpolate the constant −q and the law on −d,d with that same mean. This proves the upper bound in the remaining regimes.

For sharpness, let c=1/(k−1) for even k and c=1/k for odd k. Convexity gives A(s)≥A(k/2)+c(s−k/2) everywhere. Assign relative edge masses X,Y,W to the three edge types, spread uniformly within each type, where

    X=1/(1+2kcg),       Y=(1−X)/(1+g),       W=gY.

They sum to one. Using the supporting line, every half has edge cost at least X A(k/2)+(1−X)/4. Indeed W=gY cancels the quadratic term in v and Y(1+g)=2Xkcg cancels the linear term. The lower bound equals the second expression in K.

Both model constructions give sequences of ordinary simple graphs. Scale all positive block densities by a common constant to put them in [0,1]. Approximate block sizes by integers and sample the permitted edges independently. Hoeffding's inequality and a union bound over at most 2ⁿ subsets make all subset edge costs and the total edge count differ from the model by o(n²) simultaneously with probability tending to one. For m<1 the k core sizes can be rounded up with O(1) adjustment in the remainder. At m=1 take n divisible by k.

The [arithmetic checker](check_balanced_independent_core.py) constructs the laws using exact fractions for 2,448 parameter choices. It checks each expected edge coefficient separately, the achievable moments, and the high-coverage supporting example. The arguments above cover all real m.
