# Sparse halves for all cuts of opposite-neighbor fraction one half

**Theorem.** Let X,Y partition a finite triangle-free graph into two nonempty parts. Suppose every vertex is adjacent to exactly half of the opposite part. Then there is a set of n/2 vertices spanning at most n²/50 edges. Equality for the cheapest such set holds precisely for uniform blow-ups of the Petersen graph. There is no restriction on the two part sizes, crossing rank, or internal degrees.

All masses and costs below are normalized by n and n² unless indicated otherwise. Within a part take uniform probability measure. A half may be fractional during the proof. Transferring selected mass between two fractional vertices while keeping the total fixed makes the edge cost a concave quadratic. Rounding to an endpoint repeatedly gives an ordinary half with no increase, since n is even. Let β denote the minimum normalized cost, T=1/50, x=|X|/n≤1/2, b=1−x and k=xb. We study β≥T, so that equality is included.

## Three large column types

Write S for the crossing sign matrix (+1 on edges, −1 on nonedges). Its rows and columns have mean zero. Two adjacent vertices in either part have opposite crossing signatures, by triangle-freeness and the half-degree assumption. Group the Y columns up to sign with relative masses v₁≥v₂≥⋯, and let Q=Σv_i². The ordered internal edge density p in Y satisfies p≤Q/2, since edges in each type can only join its opposite signs.

We record the two half estimates from [the unbalanced-cut argument](UNBALANCED.md). First, in Y alone omit a common fraction of the independent neighborhood of a uniform X root to retain exactly n/2 vertices fractionally. The expected retained cost is k p/2. Second, a Y sign class of an X row together with an X sign class of a Y column makes an independent selection inside each part. Optimizing the signs and roots bounds β by k(1−v₁)/8 and also by k(1−Q)/8. For detail, put ρ(y,z)=E_s S(s,y)S(s,z), K(a,y)=E_z ρ(y,z)S(a,z). The cheaper relative signs for roots a,y cost k(1−|K(a,y)|)/8 by expansion. Averaging S(a,y)K(a,y) over a gives E_z ρ(y,z)², which is at least the mass of y's type. Its average over y is at least Q. Consequently

    Q ≥ L=4T/k,       v₁ ≤ M=1−8T/k,       β ≤ k/12.

The last bound follows from β≤k min{Q/4,(1−Q)/8}. If x<2/5, k<6/25 gives a strict result. At x=2/5 we have L=M=1/3. Since Q≤v₁, equality forces exactly three types of mass 1/3; [the rank-three equality theorem](RANK.md) then applies. Its sharp examples are the uniform Petersen blow-ups.

Now x>2/5. Then L≥8/25 and M≤9/25. Put t=1−v₁−v₂−v₃. We have **t<1/25 and v₂+v₃>3/5**. If either assertion failed, the first three partial sums of the sorted masses would be at most 0.36, 0.72 and 0.96. The vector (0.36,0.36,0.24,0.04) would majorize them, giving Q≤0.3184<8/25. Here decimals denote exact rationals. Zero entries may pad short lists. At least three types exist by the cap M.

## Four projected sign pairs

On X retain the signs in representatives of the three largest Y types. Group the resulting eight triples into four opposite pairs. The four even-parity vectors r are representatives. The differences of the two masses within each pair have a common value, since the coordinate means vanish and the nullspace of the three-by-four matrix of even triples is spanned by the all-ones vector. Reverse all representatives when necessary. Write the heavy signature r with mass b_r+h and its light opposite with mass b_r, where h≥0 and B=Σb_r=1/2−2h. These masses are relative to X. No internal X edge joins signatures unless they are opposite.

For h=0 choose an anchor row in a projected pair of mass at least 1/4, and take its neighborhood in Y. For each projected pair in X take the orientation with negative sign correlation to the anchor. The choice is consistent throughout the projected pair: among the three leading types the sign of agreement is decided by their majority, whose weight is at least v₂+v₃>3/5. Thus the absolute correlation exceeds 1/5 in every pair. In the anchor pair it is at least 1−2t>0.92. The selected X orientations have exactly half the X mass and are independent. For rows s and a the fraction of Y adjacent to both is (1+E_z S(s,z)S(a,z))/4. Hence the cost of this half is at most k(1−g)/8 for g>(1/4)0.92+(3/4)0.2=0.38. This is strictly below T.

Assume h>0. All four heavy classes are occupied. Their union is independent with global mass α=x(1/2+2h). If α>2/5, either take an independent half (α≥1/2) or keep this set and complete it with a common fraction of the neighborhood of a uniform X root in Y. Each Y vertex belongs to that neighborhood with probability 1/2. The expected cost is α(1/2−α)/2<T. We may therefore assume h≤H=1/(5x)−1/4.

## Averaging four rooted halves

For each heavy class r sample an anchor row uniformly from it. Take its neighborhood as the independent Y half. In X select the light class of r and all three other heavy classes; remove relative mass h uniformly from the heavy class j whose representative agrees with r on the *largest* of the three coordinates (type 1). Each other heavy representative agrees on just one coordinate, and all three coordinates occur. The selection in X is independent and has relative mass B+2h=1/2. For any selected X vertex s the crossing cost with the Y half, per unit of its X mass and after dividing by k, is **half its probability of sign agreement** with the anchor at a uniform Y vertex, by the row-mean identity above.

First average the total X mass of agreements on the three large types over the four anchors r. The light class of r has zero such agreements. For each fixed heavy j, its b_j portion is selected for all r≠j and sees each agreeing coordinate once. The additional h portion is selected on just the two coordinates other than type 1. Thus the contribution to the normalized cost from the three types is

    k [ B(1−t)/8 + h(1−t−v₁)/2 ].

For an individual remaining column, write u_r for the mean sign in heavy class r. The sum of the b_j portions (including the selected light class of r) is B, so their agreement mass is at most B. The retained h portions form a four-cycle on the four heavy signatures: removing from the complete graph the matching of pairs that agree on coordinate 1 leaves precisely that cycle. The mean agreement mass from these portions is

    h [1 + (1/8) Σ_{r,j adjacent in the cycle, ordered} u_r u_j ].

Indeed, uniform sampling of the anchor and uniform selection in the other class give agreement probability (1+u_r u_j)/2. The ordered sum is 2(u₁+u₃)(u₂+u₄) in cyclic order, at most (Σu_r)²/2. The column has mean zero on X, so |hΣu_r|≤2B=1−4h by bounding the contributions of the remaining heavy and light portions. Total agreement mass is therefore at most B+h+(1−4h)²/(16h)=1/(16h), and also at most 1/2. Summing over the remaining columns yields

    β ≤ k [ (1−t)/16 + h((1−t)/4−v₁/2) + (t/2) min{1/2,1/(16h)} ].       (1)

## Exact scalar bound

The coefficient of h in (1) is positive since t<0.04 and v₁≤0.36. On [0,1/8] the bracket increases; on [1/8,H] it is convex (the only nonlinear term is a nonnegative multiple of 1/h). Here H≥3/20. It suffices to check h=1/8 and h=H. At 1/8, substitute v₁≥(1−t)/3. The result is bounded strictly by T using k≤1/4, t<1/25; at t=1/25 the expression is exactly T.

For h=H we have three elementary constraints:

    L ≤ 2M²+(1−t−2M)²+t²,
    v₁ ≥ (L−t²)/(1−t),        v₁ ≥ (1−t)/3.

For the first bound, among the first three coordinates of sum 1−t each is capped by M. The squared sum is maximized by filling two coordinates to M and the third to 1−t−2M. This third value lies in [0,M] for feasible masses; the tail contributes at most t². For the second, the three leading squares total at most v₁(1−t).

On 2/5<x≤81/200 put d=M−1/3. The first constraint expands to

    (2/3−4d−2t)t ≤ d/2+6d².

Since d≤(5/9)(x−2/5) by differentiating M, substituting d≤M(81/200)−1/3 and t≤1/25 in the two factors gives t≤(3/5)(x−2/5). At h=H the bound using v₁≥(1−t)/3 is at most f(x)+kt(1/(32H)−1/16−H/12), where f(x)=(1−x)(x/24+1/60). We have f(2/5)=T, f'(x)≤−1/120, and H>6/25 on this interval. The last positive correction is strictly less than (x−2/5)/120. The rational comparisons are recorded in the checker.

On [81/200,1/2] the checker [check_all_half.py](check_all_half.py) covers the closed (x,t) rectangle, with 0≤t≤1/25, by rational bisection. On a box [a,b]×[l,r], M(b) is the largest cap and L(b) the smallest density. The first constraint excludes a box if its right side is bounded above by 2M(b)²+(1−l−2M(b))²+r²<L(b); increasing M up to M(b) only increases the bound on feasible points because 3M≥1−t. On the other boxes the verifier inserts v₁≥max{(1−r)/3,(L(b)−r²)/(1−l)} in (1), uses k≤k(b), H(b)≤H≤H(a), and checks the strict cost bound throughout the box. The exact cover has 63 mass exclusions and 279 cost bounds. Hence β<T whenever 2/5<x≤1/2, completing the proof and the equality classification.

## A second scalar proof by two polynomial identities

The entire bisection and the separate small interval can instead be replaced by the following calculation. Put d=M−1/3 and use the globally valid tail bound U=(d/2+6d²)/(2/3−4d−2/25) from the expanded first constraint and t≤1/25. The denominator is positive throughout. We have v₁≥L+(L−1/25)t by (L−t²)/(1−t)=L+t(L−t)/(1−t). In (1) with h=H these two lower estimates for v₁ give affine upper bounds F(t), G(t), using respectively (1−t)/3 and L+(L−1/25)t. Their intersection is at

    c=(1/3−L)/(1/3+L−1/25) ≥ 0.

F is increasing since H≤1/4 makes its slope k(1/(32H)−1/16−H/12) positive. For t≤c use F(c). For c≤t≤U use max{G(c),G(U)} by linearity. Thus only F(c)=G(c) and G(U) need checking. Substitute x=(2/5+z/2)/(1+z), which maps 0<z<∞ onto 2/5<x<1/2. The two gaps T−F(c), T−G(U) have the following numerator and denominator coefficient lists, in descending order:

    T−F(c):
    [725,2450,3392,2384,704,0]
    [1380000,7360000,15613600,16472000,8643200,1804800]

    T−G(U):
    [8975,50700,169812,391280,548288,424320,161792,22528,0]
    [45000000,366000000,1305000000,2664800000,3408288000,2795110400,1434624000,421068800,54067200]

Both are strictly positive for z>0 and have positive limits at infinity by their leading coefficients. This establishes the strict estimate also at x=1/2. The identities follow by clearing denominators, and [half_univariate.py](half_univariate.py) independently expands and checks the coefficients. The standard-library checker [half_identity.py](half_identity.py) also verifies both displayed ratios by polynomial multiplication over the rationals.
