# A polynomial potential for balanced partitions of triangle-free graphs

For every k≥2, any unit-mass weighted triangle-free graph has a fractional partition into k classes of mass 1/k with total internal edge cost at most **35/(96k²)**. For comparison, the [single-neighborhood recurrence](RECURSIVE_PARTITIONS.md) gives a uniform constant of about 0.84738 in place of 35/48. The proof here retains the correlation between the cost saved in extracting one class and the edge density left for the other classes.

Work in units of one target class and peel independent classes of mass one as in the recurrence. In the remainder of mass m every degree is at most one. Let q be the mean degree and v its variance with respect to the uniform probability measure on its mass. Select a random root by this measure, let s be its degree, and write L for the integral of the degrees over its neighborhood, using vertex mass of total m. Then E[s]=q, E[s²]=q²+v and E[L]=q²+v.

## Two bounds on adjacent degrees

Put K=E[sL]. It is q times the expected product of endpoint degrees of a random oriented edge, sampled proportionally to edge mass. Integrating (1−s_x)(1−s_y)≥0 over the oriented edges gives K≥2(q²+v)−q.

A second bound is K≥q³+q²v. For q>0 the expected log degree at an edge endpoint is E[s log(s)]/q, with 0 log(0)=0. The function s log(s) has second derivative at least one on (0,1], so its tangent at q plus (s−q)²/2 lies below it. Hence E[s log(s)]≥q log(q)+v/2. Taking the logarithm of the mean endpoint product and applying Jensen's inequality gives K≥q³ exp(v/q)≥q³+q²v. The empty graph needs no estimate.

## The cost of one extraction

Take the whole neighborhood of the root and fill the first part uniformly outside that neighborhood. Denote by G twice the saving over the uniform partition when the remaining m−1 parts are filled uniformly, and by q' the mean degree of the residual graph in class units. The exact identities from the [part calculation](RECURSIVE_PARTITIONS.md) are

    (m−s)² G = (m−1)(2sL−qs²),
    (m−s)² q' = (m−1)(mq−2L).

For any number d≥0, the expectation of (m−s)²[G−d(q−q')]/(m−1) equals

    2K−q(q²+v) − d [ q + q(1−q)²/(m−1) + (2+q/(m−1))v ].

Thus some root has G≥d(q−q') whenever this last quantity is nonnegative. This reasoning allows the improvement in the residual graph to influence which root is selected.

For m≥4 and q≥1/2, put w=v/q, so 0≤w≤1−q. Using the two bounds for K and m−1≥3, it suffices that d lie below

    max( q²+(2q²−q)w, q²−2(1−q)²+(4−q)w )
    ------------------------------------------------ .
          1 + (1−q)²/3 + (2+q/3)w

For fixed q the minimum occurs at an endpoint or where the two affine numerators cross, because a ratio of affine functions with positive denominator is monotone or constant on each piece. The crossing point is w=(1−q)²/(2−q²).

## A convex potential for the residual graph

Define D(q)=0 for q≤1/2. For q≥1/2 let D(q) be the integral from 1/2 to q of the polynomial

    d(s) = s² − [5s³/3+(1−s)/6](1−s)².

The derivative of d is at least 2s−5s²(1−s)²>0 on [1/2,1], and 0<d(1/2)≤d(s)≤d(1)=1. Thus D is convex. To verify that d is below the required ratio, substitute each of the three values w=0, w=(1−q)²/(2−q²), w=1−q. Use the first numerator for the first two cases and the second for the last. Subtract d times the denominator and multiply by 2−q² in the middle case. The three resulting polynomials have degree at most nine. In the Bernstein basis of degree nine on [1/2,1] all their coefficients are nonnegative. The [checker](partition_potential.py) gives the integer coefficient lists and verifies these identities at ten rational points, which suffices for polynomial equality. Integrating d gives D(1)=13/48.

We claim that twice the total cost of the residual m-part partition is at most q−D(q). At m≤3 the better of the uniform partition and the Mantel or Balogh–Clemen–Lidický bound suffices, since D(q)≤max(0,q−1/2). For q≤1/2 use the uniform partition. Otherwise choose a root with G≥d(q)(q−q'). Convexity gives D(q')≥D(q)+d(q)(q'−q). Applying the induction hypothesis to the remaining parts saves at least D(q') beyond their uniform cost, bringing the total saving to at least D(q). The function q−D(q) increases on [0,1], and its value at one is 35/48. All independent classes initially peeled cost zero. Scaling back to total mass one proves the theorem. The sparse-half certificates round 35/48 up to 73/100. [Base cases, Theorems 1.1 and 1.6](https://arxiv.org/pdf/2203.15764)

## A self-contained three-quarters bound

With the same proof, twice the class-unit cost is at most 3/4 using only Mantel's inequality as the base case. In a one-class remainder the mean degree is at most 1/2, so D(q)=0 there. For every m≥2 replace the two occurrences of 1/3 in the denominator estimate by 1, using m−1≥1. Use the derivative d(s)=s³+(3/4)(s−1/2)(1−s) above 1/2. It increases from 1/8 to one, and its integral from 1/2 to one is 1/4. The same three polynomial checks now use nonnegative Bernstein coefficients of degree seven, supplied in the checker. This gives total cost at most 3/(8k²) without the published two- or three-part extremal theorems.

## Exact balanced partitions of ordinary finite graphs

For every finite triangle-free graph on n vertices there is an **ordinary partition** into k classes of sizes floor(n/k) or ceil(n/k) whose total internal edge count is at most 35n²/(96k²). The elementary version gives 3n²/(8k²). The same rounding converts the quarter-independence result in the [recursive proof](RECURSIVE_PARTITIONS.md) into an ordinary balanced partition with at most n²/(4k²) internal edges. For fractionally four-colorable triangle-free graphs this last bound is sharp whenever 2k divides n, as witnessed by the complete bipartite graph with smaller shore n/(2k).

Here is the rounding argument. Regard each vertex's k part fractions as a row of a matrix. Each row sums to one and each column initially sums to n/k. In the bipartite graph of strictly fractional entries, take an even cycle if there is one. Otherwise a component with an edge is a tree. Every leaf is a column, since a row of integer sum cannot have just one fractional entry. Choose a path between two leaves. Give the edges of the chosen cycle or path alternating increments and decrements of a common variable. Every row sum and every internal column sum stays fixed. Path endpoint columns can vary within [floor(n/k),ceil(n/k)]; a leaf has just one fractional entry, so its column sum is strictly between those bounds. Move in either direction up to the first entry reaching zero or one. Endpoint columns stay within the allowed bounds because their other entries are integral.

Along this line the objective ∑_{uv in E}∑_j x_{uj}x_{vj} is concave. In a given column at most two entries vary, and if two vary their increments have opposite signs. Thus each quadratic coefficient is nonpositive. At least one endpoint has cost no larger than the current cost. Move there and repeat. Each move eliminates at least one fractional entry, and the final integral assignment has the required sizes and cost. This argument removes the finite-order error even when k does not divide n.
