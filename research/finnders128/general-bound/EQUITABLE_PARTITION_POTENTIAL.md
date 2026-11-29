# A uniform 73/100 bound for the equal-part construction

For every k≥2, any unit-mass weighted triangle-free graph has a fractional partition into k classes of mass 1/k with total internal edge cost at most **73/(200k²)**. For comparison, the [single-neighborhood recurrence](RECURSIVE_PARTITIONS.md) gives a uniform constant of about 0.84738 in place of 0.73. The proof here retains the correlation between the cost saved in extracting one class and the edge density left for the other classes.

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

Define D(q)=0 for q≤1/2. For q≥1/2 construct its derivative as a nondecreasing step function with values between zero and one. The [exact checker](partition_potential.py) divides [1/2,1] into 1024 equal intervals [l,u]. At each endpoint or crossing in w it computes a lower bound on the displayed ratio throughout the interval, bounding w at the crossing between (1−u)²/(2−l²) and (1−l)²/(2−u²). In the first numerator the coefficient 2q²−q is nonnegative and increasing. In the second, 4−q≥4−u and the constant term is at least l²−2(1−l)². Each denominator is bounded above. Taking suffix minima makes the slopes nondecreasing, preserving validity. The exact sum of slope times interval width gives D(1)>27/100.

We claim that twice the total cost of the residual m-part partition can be bounded by q−D(q). At m≤3 the better of the uniform partition and the Mantel or Balogh–Clemen–Lidický bound gives this, since D(q)≤max(0,q−1/2). For q≤1/2 use the uniform partition. Otherwise take a subgradient d of D at q furnished by its interval slope. There exists a root with G≥d(q−q'). By convexity D(q')≥D(q)+d(q'−q). The inductive improvement D(q') in the leftover partition therefore gives total saving at least D(q). This proves the claim. Finally q−D(q) increases on [0,1] and its value at one is less than 73/100. The costs of the independent classes initially peeled are zero. Scaling back to total mass one proves the theorem. [Base cases, Theorems 1.1 and 1.6](https://arxiv.org/pdf/2203.15764)

The fractional formulation permits vertices to be split into identical twins. It also yields asymptotic balanced integral partitions for ordinary graphs of large order divisible by k with fixed k: independently round each vertex's part using its fractions. Each expected part size is n/k, its expected absolute size error is at most √n, and the expected cost equals the fractional cost. Correct all part sizes by moving vertices, at a total extra cost at most n times the sum of the absolute size errors. Some outcome has cost at most the fractional bound plus O(k n^(3/2)).
