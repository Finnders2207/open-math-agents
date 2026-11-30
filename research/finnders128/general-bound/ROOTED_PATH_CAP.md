# A local three-edge walk constraint above density 0.1932

Let T=1/50. Take a triangle-free weighted graph with unit mass, ordered density ρ≤u and every half of edge mass greater than T. Suppose every independent set has mass at most a<1/2 and every induced bipartite set has mass at most U<1/2. For any two vertices x,y, let J(x,y) be the mass of three-edge walks from x to y. For unit-weight vertices this is the number of such walks divided by n². Walks may repeat vertices.

The disjoint sets A=N(x)∖N(y) and B=N(y)∖N(x) are independent. No vertex in the overlap has an edge to either neighborhood, so J(x,y) counts exactly the edges from A to B. Put R outside A and B, let r be its mass, and put z=(1/2−|A|)/r, writing absolute value for vertex mass. Then r≥1−U. Both z and 1−z are at least q=(1/2−a)/(1−a). To see this for z, minimize over |A|≤a and |B|≥0.

Form a half by taking A, avoiding B and selecting a fraction z on R. Its complement is also a half. Mix these two choices with probabilities 1−z and z. Under uniform selection the mean cost is z(1−z)(ρ/2−J). Equitably partitioning R into k parts and randomizing full and partial parts as in [the fixed-marginal proof](RECURSIVE_PARTITIONS.md) improves both trials by at least

    r² [z(1−z)−{kz}(1−{kz})/k] (d_R−C/k)/(2(k−1)),

where C=1/2 for k=3 and C=35/48 for k≥4. Here d_R is the ordered density in R's own units. The [iterated deletion bound](NEIGHBORHOOD_DELETION.md) gives d_R≥d₀=2j(1−U)/(1−U)², since its density profile is nondecreasing. Using {kz}(1−{kz})≤1/4, z(1−z)≥q(1−q) and T/[z(1−z)]≥4T yields the strict inequality

    J(x,y) < u/2 − 4T − (1−U)²[1−1/(4kq(1−q))](d₀−C/k)/(2(k−1)).

Use any k≥3 with both gain factors nonnegative, or take gain zero. In particular, at u=0.194, a=0.244 and U=0.447, every pair must have J(x,y)<0.015648. At u=0.2, a=0.27 and U=0.485 give J(x,y)<0.018858. The earlier independent-class and bipartite certificates establish these starting hypotheses under failure. The formulas here retain the contained subgraph's iterated density and apply to every pair, including nonedges. [Independent extraction](INDEPENDENT_EXTRACTION.md) · [Bipartite extraction](BIPARTITE_EXTRACTION.md)

Condition on k ordered sampled root vertices with specified adjacency pattern. The difference between the bound and J(x,y) is nonnegative for any two specified roots. It remains nonnegative when multiplied by the square of the conditional expectation of any function of one fresh vertex. To evaluate the resulting expectation, use two independent fresh vertices for the square and two more for the three-edge walk. Sampling with replacement gives the product exactly. These are the path_bound and path_square rules in the exact verifier.

## The second moment of degrees

For any side of mass r outside a subset of one neighborhood, r≥1−a. For a subset of the union of two neighborhoods use r≥1−U. In each range the layer formula gives a lower bound 2j(r)≥8Tr²+sr+b. For a specified nonnegative rational slope s, the implementation obtains b by subdividing the mass range into 512 equal intervals, taking the left endpoint for 2j(r)−8Tr² and the right endpoint for sr. The first quantity is nondecreasing by the layer formula. The inequality also applies to fractional subsets supported on these neighborhoods, by splitting twins.

As a consequence write d(x) for the degree of a random vertex x and V for its variance. The complement of N(x) contains edge mass ρ/2−L(x), and the mean of L(x) is the mean of d(x)². Apply the preceding quadratic lower bound to r=1−d(x) and average. Rearrangement gives

    (2+8T)V ≤ ρ−2ρ²−8T(1−ρ)²−s(1−ρ)−b.

For ρ≤1/5 the right side increases with ρ. With s=1/20 the expression at u=0.194, a=0.244 gives V<0.002452. At u=1/5 and a=0.27 it gives V<0.003895. These are joint restrictions on the degrees in a possible counterexample.

## Keeping the common neighborhood

Write c=|N(x)∩N(y)|, Δ=d(x)−d(y), and r=1−|N(x)∪N(y)|. Allocate the whole intersection to either A or B, leaving the two exclusive neighborhoods in their respective independent classes. Their cross-edge mass is still J, their size difference is w=Δ±c, and the complementary fill has z(1−z)=(1−w²/r²)/4. Retaining this factor in the target term and the actual r² in the partition gain yields

    J + 4T/(1−w²/r²) + Kr² ≤ ρ/2,

where K is the maximum nonnegative gain coefficient used in the earlier path bound, so K=(−4T−path_upper(0,a,U))/(1−U)². In particular the denominator is positive because each independent side has size strictly below one half. For any 0<t≤1 put A₀=4T/t³ and H=A₀(1−t)³. Since |w|≤1−r, one has (A₀−4T/r²)w²≤H. When the coefficient is positive, differentiate (A₀−4T/r²)(1−r)² to see that its maximum is attained at r=t. Otherwise the inequality follows from H≥0. Expanding 1/(1−v)≥1+v gives

    J + A₀(Δ±c)² + Kr² ≤ ρ/2 − 4T + H.

A fresh vertex contributes the signed indicator 1_N(x)−1_N(y)±1_(N(x)∩N(y)) to w. Two independent fresh vertices give its square, and the analogous product of outside indicators gives r². On the same pair the edge indicator has mean ρ, and multiplying it by the two cross-neighborhood indicators in either orientation gives mean J. Conditioning on roots, these estimates also permit multiplication by a square on two further fresh vertices. The verifier implements both signs and both kinds of row.
