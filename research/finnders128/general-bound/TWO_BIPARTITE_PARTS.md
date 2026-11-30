# A sparse half from a cut into two bipartite graphs

Partition a graph into X and Y so that each induces a bipartite graph. Assume every vertex sees at most a proportion d of the opposite part. Then some half spans at most d|X||Y|/4 edges. In particular d≤8/25 implies the Erdős bound n²/50. If crossing degrees are constant on each part, the bound is one quarter of the actual crossing edge count. No triangle-free hypothesis or balance between the parts is needed. The result also holds with fractional vertex masses and with nonnegative edge weights if the crossing degree assumption uses the same weights.

## Choosing between two halves

Normalize the total vertex mass to one. Write x,y for the part masses. Fix bipartitions of X and Y. Let their two classes have masses x/2±u and y/2±v respectively, with u,v≥0. If either part is empty the graph is bipartite and has an independent half. Exchange X,Y if necessary so u≤v. Use the heavier independent class C in Y, of mass c=y/2+v. In one trial take the larger X class in full and add mass g₊=y/2−u uniformly from C. In the other take the smaller X class and add g₋=y/2+u from C. Both gaps are nonnegative and at most c, since u≤v≤y/2. Choose the two trials with respective probabilities g₋/y and g₊/y.

The selections are independent within both parts. If e(X,C) denotes their total available crossing edge mass, the expected cost is exactly

    [y/4−u²/y] · e(X,C)/c.

Indeed the two trials use the same coefficient g₋g₊/(yc) on the crossing edges to their respective X classes. The formula includes a zero gap. Now e(X,C)/c≤dx, so β≤dxy/4≤d/16. The calculation only needs the mean degree into X from C. With constant crossing degrees on both sides, the mean is the mean over all of Y, giving one quarter of the crossing edge mass. Rounding a fractional half by two-coordinate transfers gives floor(n/2) ordinary vertices at no greater cost.

## A sharp bound in terms of crossing edges alone

Even with arbitrary crossing degrees a half costs at most half of the actual crossing edge count. In the preceding formula c≥y/2, so [y/4−u²/y]e(X,C)/c≤e(X,Y)/2. In particular any such partition with at most n²/25 edges crossing satisfies the Erdős bound. The exact probability formula also bounds each crossing edge's inclusion product by 1/2 and never selects an internal edge before fractional rounding.

The coefficient 1/2 is sharp already for simple triangle-free graphs. Choose odd m≥7. Make X a complete bipartite graph on classes A,B of size m each, and Y a complete bipartite graph on classes C,D of sizes m+1,m−1. Add a matching of m+1 edges, each incident with a different vertex of C. Send exactly (m+1)/2 to distinct vertices of A and the rest to distinct vertices of B. This is triangle-free because the crossing edges form a matching. The minimum on 2m vertices is exactly (m−1)/2 edges.

Indeed, a half meeting both classes of X pays at least m−2 internal edges if Y uses just one class, since at least m−1 vertices must lie in X. The symmetric case of meeting both classes of Y with X in one class pays at least m−1. If both layers are split, one contains at least m selected vertices and pays at least m−1. Otherwise a half must use A or B together with C, and omits just one vertex from their union. It can remove at most one selected matching edge and it can achieve this by omitting a matched endpoint. The ratio to the m+1 crossing edges tends to 1/2.

## An absolute cut threshold for triangle-free graphs

Let a triangle-free graph have a partition into X and Y, and split each part into two classes. If at most 27n²/500 edges cross from X to Y, and at most n²/50000 edges in total have both endpoints in the same one of the four classes, then some floor(n/2) vertices span at most n²/50 edges. The sizes and crossing degrees of the classes are arbitrary. The normalization counts each edge once. We give a short analytic bound first, followed by the stronger rational bound with errors.

Write β for the minimum normalized fractional half cost. Suppose the original graph violates the conclusion. By rounding, its β exceeds 1/50. Its independence ratio is less than 2/5, and its maximum normalized degree is at most M=2/5 since every neighbourhood is independent. Delete the edges internal to the four classes, of total normalized mass at most η. Call the resulting graph H. Each fractional half loses at most η, so β(H)>b=1/50−η. The degree bound persists in H. [Razborov, Theorem 3.6 and Corollary 3.7](https://arxiv.org/pdf/2104.09406)

Use the masses x,y,u,v,c above in H and write d=y/2−v for the mass of the other Y class D. Let E_C and E_D be the normalized edge counts from X to C and D, and E=E_C+E_D. A single independent class of mass at least 1/2 settles the bound in H and contradicts β(H)>b. We may thus assume all four are smaller. The earlier half trial gives E_C>b(2+4v/y)/(1−4u²/y²). A second trial takes all of C. Choose one X class with probability equal to its share of x, then take a uniform fraction of this class of mass 1/2−c=x/2−v. This fits in either class since u≤v. Every X vertex is selected with expected fraction (1/2−c)/x. Consequently

    E_C > b max{(2+4v/y)/(1−4u²/y²), 2/(1−2v/x)}.           (1)

Consider a core S of mass 1/2−h and normalized internal edge count j. Put weight one on S, and weight 2h/(1+2h) on its complement. This is a half. Let L(S) denote the sum of normalized degrees over S, with vertex mass included, and ρ the mean normalized degree of H. Expanding its edge count gives [j+2h L(S)+2h²ρ]/(1+2h)². In particular

    j > b(1+2h)² − Mh + 2h [M|S|−L(S)] + 2h²(M−ρ).         (2)

Here |S| denotes normalized mass. Both bracketed deficits are nonnegative.

For a quick bound set η=0. Use the two cores consisting of D and either full X class. They have respective deficits in mass h=v−u and v+u and their internal edge counts sum to E_D. Dropping the degree deficits from (2) yields E_D>(1−16v+4v²+4u²)/25. Also (1) gives E_C>(1+2v)/[25(1−2v)]. Indeed, at fixed v the first term after dropping u increases in x and the second decreases. They coincide at x=1/2+v. Their common value gives the stated bound, including v=0. It follows that

    25E > (1+2v)/(1−2v) + max(0, 1−16v+4v²).

The right side decreases up to v₀=2−√15/2 and then increases. On the first interval its derivative is 4/(1−2v)²−16+8v<0 since v₀<1/12. Its minimum there is √15/3. Thus E≤√15/75 suffices even before using the degree deficits.

For the stronger threshold take T=27/500, η=1/50000 and assume E≤T. Write s=u²+v² and [z]₊=max(0,z). We have the following three lower bounds:

    M d−L(D) ≥ d[M−c]₊−E_D,
    M x−L(X) ≥ [Mx−x²/2+2u²−T]₊ = K,
    M−ρ ≥ [M−(x²+y²)/2−2T+2s]₊ = R.

For the first, neighbours of D inside Y lie in C, and the degree deficit is also nonnegative. For the next two, the internal edges of X and Y are at most x²/4−u² and y²/4−v². The normalized degree sum of X counts each internal edge twice and each crossing once.

Apply (2) again to the two cores. D occurs in both, with total coefficient 4v. The two X class deficits are nonnegative and each has coefficient at least 2(v−u). Moving the term −4vE_D to the left gives

    (1+4v) E_D > b(2+8v+8s)−2Mv + 4v d[M−c]₊ + 2(v−u)K + 4sR.   (3)

An exact interval calculation rules out (1), (3), E_D≥0 and E≤T simultaneously. For completeness, all four independent classes in H have mass less than a=401/1000. Otherwise Razborov's Theorem 3.6 gives β(H)≤a(1/2−a)/2<b, since that bound decreases from a to 1/2. Hence x∈[1−2a,2a] and 0≤u≤v≤a. The checker bisects this rational box along a longest side. It discards infeasible boxes and bounds each increasing positive factor from below by its lower endpoint and each denominator from above. A box closes once the lower bounds on E_C plus E_D exceed T. All 6,108 terminal boxes close, with at most 33 bisections on any branch. This proves the claim, including the endpoints. [Exact interval checker](check_bipartite_threshold.py)

## Paired columns in two crowns

Take two layers, each with m opposite pairs of labels. Within a layer, the positive label from pair i may be joined to the negative label from pair j exactly when i≠j. Between layers allow every edge in the four-vertex rectangle between the two pairs of column i and no other edges. The within-layer graphs are bipartite. Let X,Y now denote the two layer masses and xᵢ,yᵢ the column totals there. Each vertex in a layer sees at most the entire corresponding pair in the opposite layer. Consequently the sparse-half bound holds whenever

    xᵢ≤8X/25 and yᵢ≤8Y/25 for every i.

This applies in particular for m=4 on the Clebsch graph and imposes no restriction on how any column splits its mass between its two labels. If xᵢ=X/m and yᵢ=Y/m for all i, the same construction gives β≤XY/(4m). For m≥4 the universal constant 1/(16m) is sharp. To see this, use uniform weights on the full 4m-vertex graph. Choosing one sign from each layer uses 2m vertices and costs m edges.

For the reverse inequality take any 2m-set. Let nᵢ,tᵢ be the selected counts in corresponding opposite pairs of the two layers, and let D count pairs in either layer with both labels selected. The crossing edges number Σnᵢtᵢ=m+Σ(nᵢ−1)(tᵢ−1)≥m−D. Each negative summand uses a distinct double pair. In a layer with p positive and q negative labels selected and r double pairs, the internal cost is pq−r. Since r≤min(p,q), this is at least r if max(p,q)≥2 or if r=0. Thus the internal costs sum to at least D, except possibly when one layer selects just the two vertices of one opposite pair. In that event the other layer misses only two vertices; it retains at least (m−2)(m−1)≥m edges for m≥4. This proves sharpness, also for the fractional half by rounding. With just one or two columns the whole host is bipartite.

With m=3 the layers are six-cycles. Their sharp constant is 1/54 even when all opposite pairs split their masses arbitrarily. The equality cases have a different description. [Three-column proof](THREE_COLOUR_CLEBSCH.md)
