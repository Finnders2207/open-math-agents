# Five-cycles with disjoint vertices in a sparse-half counterexample

Let G be a triangle-free graph of order n that violates the n²/50 sparse-half bound.

* Every maximum-degree vertex v belongs to a collection of more than n/124 distinct five-cycles that are pairwise disjoint outside v. Any set avoiding v and meeting all five-cycles through v has more than n/31 vertices.
* The whole graph contains more than (1−5√2/8)n/10 vertex-disjoint five-cycles, in particular more than n/90. Every set meeting all five-cycles has more than (1−5√2/8)n/2 vertices.
* The graph contains more than n⁵/3,000,000 distinct five-cycles.

These strengthen the [rooted and global counting bounds](PENTAGON_COUNTS.md). All three statements follow from the two-half construction and elementary inequalities. The packing and global count arguments below are independent of the independent-set theorem.

## Extending within the remaining vertices

Write β for the cheapest fractional half under normalized weights w. Delete vertices of total mass m<1/2, leaving a subgraph H. In H with weights renormalized to one, let β′ be its cheapest half and δ its maximum weighted degree. In original units an optimal half z of H has mass (1−m)/2. Put t=m/(1−m). Taking (1−t)z+t w_H, with w_H in original units and zero on deleted vertices, gives a half of G. Its quadratic edge cost yields

    β ≤ (1−2m)² β′ + m(1−m) δ/2.                              (1)

Indeed the cross term before multiplication by t(1−t) is at most δ(1−m)²/2, and Q(w_H) is at most the same quantity. For unweighted graphs the standard two-coordinate rounding gives the required floor-sized half. A failure for that half therefore implies β>1/50.

## A transversal avoiding a prescribed root

Fix a maximum-degree vertex v of normalized degree d and suppose a set S avoiding v meets every five-cycle through it, with |S|≤n/31. Work in a uniform blow-up and enlarge the removed set to mass exactly m=1/31, retaining a copy of v. Every cycle through that copy projects to a simple five-cycle in G, as G is triangle-free. The half optimum is unchanged by a uniform blow-up. Since the case d≥1/2 has an independent half, assume d<1/2.

In the remainder, the normalized maximum degree is at most d/(1−m), and the retained root has normalized degree a≥(d−m)/(1−m). The first two distance layers from this root give independent sets A and B as in [the local proof](NO_PENTAGON.md). That argument gives β′ ≤ δ(1/2−a)/4 whenever a<1/2. It uses the maximum degree only for the degree sum on the remainder of the two layers. If either independent set has mass at least one half, β′=0 and (1) already gives β≤md/2<1/50. Otherwise (1) yields

    β ≤ c d[(1+m)/2−d] + md/2,
    c = (1−2m)²/[4(1−m)²].

Completing the square in d bounds this by [c(1+m)/2+m/2]²/(4c), which is strictly less than 1/50 at m=1/31. Hence the hypothesized transversal cannot exist. The union away from v of any inclusion-maximal family of cycles disjoint outside v meets every rooted five-cycle. It has four vertices per cycle, proving the rooted packing statement.

## A transversal for all five-cycles

Delete a fraction m meeting all five-cycles. Now a maximum-degree vertex of the remainder itself lies on no five-cycle. For δ<1/2 the local proof gives β′≤δ(1/2−δ)/4. Equation (1) simplifies to

    β ≤ δ/8 − (1−2m)² δ²/4 ≤ 1/[64(1−2m)²].

The linear coefficient is 1/8 because (1−2m)²+4m(1−m)=1. This proves the target when m≤(1−5√2/8)/2. For δ≥1/2 the remainder has an independent half and (1) gives β≤m(1−m)δ/2≤m/4, since the corresponding original neighborhood has mass at most 1/2 in a counterexample. This too is below 1/50 in the indicated range. Taking the union of a maximal family of disjoint five-cycles proves the global packing claim. In fact the argument only needs one maximum-degree vertex of the remainder to lie on no five-cycle.

## Counting by current maximum degree

As in [the counting proof](PENTAGON_COUNTS.md), delete a vertex of maximum degree in the current remainder at each step. Put T=1/50. Equation (1) implies that at removed mass m the remaining graph satisfies

    β′ > T − (δ/2−4T)m(1−m)/(1−2m)².

Use only m≤1/20. The actual δ cannot reach 1/2 here, since that would give β′=0 and (1) would give β≤m/4. Divide [0,1/20] into fifty equal strips and [0,1/2] into 120 degree intervals. For a strip ending at M and degree interval [l,r], put

    t = T − max(0,r/2−4T) M(1−M)/(1−2M)².

The mass factor is increasing on this range, so β′>t. If r/8≤t, the constant half profile excludes the degree interval. Otherwise let k be the maximum of δ(1/2−δ) on [l,r], attained at the point nearest 1/4. If 4t≤k the lower bound used for this strip is zero. Otherwise choose s=8(4t−k)/[3(1−l)]. The proof of the rooted estimate bounds β′ by K u(1−u)+u²P/s², now with K=k+s(1−l)/4=(8t+k)/3. This uses the current value δ rather than a universal maximum of the quadratic in δ. It implies P>s²K(1−K/(4t)), including the separate case where B has mass at least 1/2.

Take the least certified rooted bound over possible degree intervals, and multiply by (1−M)⁴ and the strip width. Every counted cycle is charged to its first removed vertex. Uniform blow-up ensures integer strip sizes. The sum exceeds 369354/10¹², which is greater than 1/3,000,000. Run the [standard-library rational checker](check_pentagon_peeling.py) to reproduce the bounds.
