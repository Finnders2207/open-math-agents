# Quantitative neighborhood estimates near half crossing density

Write x=|X|/n≤1/2, b=1−x, and p=2e(Y)/|Y|² in a nonempty bipartition of a triangle-free graph. There are two estimates. The first allows individual variation. The second uses any common crossing proportion u≤1/2 and gives the full n²/50 conclusion on an explicit interval that includes 49% crossing density.

## A bound with nonuniform crossing degrees

Suppose each vertex sees between 1/2−ε and 1/2+ε of the opposite part, where 0≤ε≤1/8. Then

    β ≤ xb/12 + 5ε/4.

In particular any x,ε with xb/12+5ε/4≤1/50 suffices for the conjecture. For example x=0.39 and ε≤0.00014 suffice.

For the first profile in UNBALANCED.md omit fraction 2a of the Y-neighbors of a uniform X-root, a=1−1/(2b). Starting from all of Y, the retained mass differs from one half by at most 2abε. Drop excess mass, or increase the profile to a half. Filling any deficit h up to a final total mass 1/2 increases normalized edge cost by at most h/2, by adding mass monotonically and bounding its incident selected mass by 1/2. Omissions lie in an independent set and each endpoint has expected omission at least 2a(1/2−ε). The expected cost after correction is at most xb p/2+ε(4aj+ab), where j=e(Y)/n². Since j≤b²/4 by Mantel, the error is at most ε.

For the sign profiles from BALANCED.md take uniform roots on each side. Choose the relative sign opposite to the sign of K and average the two simultaneous flips. A crossing edge has indicator (1+S)/2. The baseline crossing term is at most xb(1+2ε)/8. The expansion has an extra product of the mean root row and mean root column, of absolute value at most 4ε². Thus the crossing term is at most xb(1+2ε+4ε²−E|K|)/8. For an internal edge, root-neighbor selections never include both ends. A nonneighbor selection includes both with probability at most 2ε over the root because the endpoints have disjoint crossing neighborhoods. Each sign is used with marginal probability one half even after the relative sign is chosen. The expected internal cost is therefore at most ε(q+j), where q=e(X)/n². The total selected mass differs from a half by at most ε. Correcting it costs at most ε/2.

For adjacent vertices in Y the inner product ρ of their sign columns is at most −1+4ε. Columns at the ends of a two-edge walk have correlation at least 1−8ε: each is within normalized Hamming distance 2ε of the negative of the middle column. Ordered pairs with a common Y-neighbor have density at least p, including the diagonal at nonisolated vertices. Indeed, from i the reachable set in two steps is at least as large as the largest degree of a neighbor. For d_i>0 that maximum bounds Σ_{j adjacent i}d_j/d_i. Summing gives at least 2e(Y) by d_i/d_j+d_j/d_i≥2 for every edge. The reachable pairs are disjoint from the ordered edges by triangle-freeness. Hence

    E|K| ≥ E[ρ²] ≥ p[(1−4ε)²+(1−8ε)²] ≥ p(2−24ε).

The first inequality follows from E[SK]=E[ρ²] and |S|=1. Combining the estimates gives the second profile bound xb(1−2p)/8 plus error at most ε[xb(2+24p+4ε)/8+q+j+1/2]≤5ε/4. Here p≤1/2 and q+j≤(x²+b²)/4≤1/4 by Mantel. Splitting at p=1/6 proves the result.

## A common crossing density u

Suppose instead that every vertex sees exactly a fraction u of the opposite part. If u>1/2 the internal sides have no edges and an independent half lies in Y. For 0≤u≤1/2 put λ=1/[2(1−u)], I=q+j and

    E₀ = p [u⁴ + max(0,3u−1−u²)²].

Then a half costs at most

    xb u/4 + I(1/4−λ²u²) − 2xb λ² E₀.

To see this, center the crossing adjacency at u, writing H=A−u. For roots v∈X and w∈Y use profiles 1/2±λH(t,w) in X and 1/2±λH(v,z) in Y. All profiles are feasible, and each selects exactly one half of its side. As before, choose relative signs and average the simultaneous flips. Each same-part edge has disjoint crossing neighborhoods, so the mean product of its centered endpoint values over the opposite root is −u². The expected internal cost is I(1/4−λ²u²). The crossing cost is xb[u/4−λ² E|K|], with K(v,w)=E_{t,z} H(t,w)H(t,z)H(v,z). Its mean is zero. If F(y,z)=E_t[H(t,y)H(t,z)], then E[KA]=E[KH]=E[F²]. Since A is an indicator, E[KA]≤E[max(K,0)]=E|K|/2.

On an ordered Y edge F=−u². If two Y vertices share a Y neighbor, both their X-neighborhoods of mass u are contained in the complement of the middle vertex's X-neighborhood. They overlap in mass at least 3u−1. Thus F≥3u−1−u² on a relation of density at least p disjoint from the edges, as shown above. This proves E[F²]≥E₀ and the estimate.

As a concrete consequence, the full conjectured bound holds if **0.39≤x≤0.40, 0.49≤u≤0.50, p≥0.205, and I≤2/47**. The checker near_half_check.py bisects the u range into ten rational intervals of length 0.001. Using upper endpoints for positive terms and lower endpoints for the gain gives an upper bound below 0.019919 on every interval. This statement assumes the same cut has the four indicated properties.

## Deviations around a common density below one half

The preceding construction also works when the crossing degrees vary around their mean u. In each part normalize its vertex measure to one, write r_t and s_z for the crossing proportions from t∈X and z∈Y, and assume |r_t−u|, |s_z−u|≤η, with 0≤η≤u≤1/2. Form the doubly centered matrix

    H(t,z)=A(t,z)−r_t−s_z+u.

All row and column means vanish exactly, and |H|≤1−u+2η. Use λ=1/[2(1−u+2η)] in the two profiles. They still select exactly one half of each part. With

    D=u²−(2u+1)η,    E=3u−1−u²−(4+2u)η−η²,

the same argument yields

    β ≤ xb u/4 + I(1/4−λ²D)
        − 2xb λ² p [max(D,0)²+max(E,0)²].

Indeed F(y,z)=C_yz−s_y s_z−g_y−g_z+Var(r), where C_yz is their common crossing-neighbor mass and g_y=E_t[(r_t−u)A(t,y)]. The mean-zero property gives |g_y|≤η min(s_y,1−s_y)≤η/2. On an internal edge, C_yz=0; from s_y s_z≥u²−2uη+η², and Var(r)≤η², one obtains F≤−D. On a two-step path, C_yz≥3(u−η)−1, giving F≥E. The analogous upper bound for internal X edges follows on transposing. The cubic kernel K still has zero row and column means, so replacing H by A in E[KH] adds zero, and E|K|≥2E[F²] continues to hold.

For example the sharp conjectured half exists whenever **0.393≤x≤0.396, 0.491≤u≤0.492, η≤0.0008, p≥0.207 and I≤2/47**. This allows nonconstant crossing degree sequences on both sides and unrestricted internal degree sequences.
