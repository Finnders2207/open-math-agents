# A sparse half for triangle-free graphs with at least 99n²/500 edges

Every triangle-free graph with e(G)≥99n²/500 contains floor(n/2) vertices spanning at most n²/50 edges. The half bound is sharp on a balanced pentagon blow-up. The density threshold is 1/5−1/500. This gives an explicit interval in the high-density sparse-half theorem of Norin and Yepremyan. [High-density theorem](https://arxiv.org/abs/1311.5818)

Normalize edges by n² and vertex masses by n. If the independence ratio is at least 2/5, apply [Razborov, Corollary 3.7](https://arxiv.org/pdf/2104.09406). Otherwise set g=1/500, D(x)=2/5−deg(x)/n, and take the minimum-deficit pentagon and its core classes from the [single-vertex exchange lemma](PENTAGON_SINGLE_EXCHANGE.md). Write r for its sum of five deficits, z for the exterior mass and w_i for the core class masses. The mean deficit is at most 2g. We have r≤50g=1/10 and r(1/5−r)<2g. The quadratic on the left increases up to 1/10, and its value at 23/1000 exceeds 2g. Thus z≤r<23/1000.

## The missing-edge allowance

Fix an interval a≤r≤q between zero and 23/1000. Put p=1/5−q and P=1/5+q. Every core class has mass between p and P by the two-class independence inequalities. Let M be the missing permitted edge mass inside the core. If an exterior vertex has neighbour mass v_i in core class i, put

    E(v)=Σ_i v_i v_(i+1),      d(v)=(2/5−q−Σ v_i)₊.

Each consecutive pair of its neighbour sets is anticomplete, so E(v)≤M for every exterior vertex. The bound M≤q²+g follows by subtracting the actual core edge mass from its completed template, as in the [template count](DENSE_PENTAGON_BOOTSTRAP.md). To see it directly, the nonnegative deficits h_i=2/5−w_(i−1)−w_(i+1) sum to 2z. The completed core edge mass is at most 1/5−2z/5+z² by summing w_i(2/5−h_i)/2. The actual core has at least 1/5−g−2z/5 edges in normalized units, since the exterior vertices have total degree at most 2z/5.

As an exterior vertex sees at most q mass outside, d(v) is at most its actual degree deficit. The single-vertex exchanges force the integral of d(v) over the exterior to be at most T=2g−a(1/5−a). For any fixed 0≤θ≤1 define

    L(v) = E(v) [(1−θ)/q + θ d(v)/T].

The integral of L over the exterior is at most M. Indeed the constant part uses exterior mass at most q, and the variable part uses the deficit integral at most T. This weights a vertex's missing-edge allowance by its degree deficit.

## Six choices per exterior vertex

Use the ten half selections of the vertex-deletion proof. Each exterior vertex is either assigned one of the five labels or included in all trials without a label. For the nonconsecutive pair taken in full, denote its mass by U. Let Z be the unlabelled mass, and fill the residual 1/2−Z−U in a third label adjacent to just one full label. The [original lower bound](DENSE_PENTAGON_REPAIR.md) on the partial inclusion fraction is l=(1/10−q)/P. For an improved upper bound, observe that the two excluded core classes are nonconsecutive. They have mass at most 2/5. Hence the capacity of the partial label is at least 3/5−q−U. Since U≥2p, the partial fraction is at most

    h=(1/2−2p)/(3/5−q−2p)=(1/10+2q)/P.

The ratio (1/2−U)/(3/5−q−U) decreases with U on the feasible interval. In particular all ten trials are feasible. Put ε=1/100000, A=l/5−ε, I=(1+h)/5, S=(2+h²)/5, K=(2+h)/5 and B=A−qI/p. A missing permitted edge saves at least A+ε in expectation. An edge joining distinct incompatible labels costs at most I, and an equal-label edge at most S. Each labelled vertex has expected occupancy at most K.

For each allowed vector v, at least one of the following inequalities holds, the first being available for five labels j:

    S v_j + I(v_(j−2)+v_(j+2))
       ≤ B[(p−v_(j−1))₊+(p−v_(j+1))₊] + A L(v),
    K(Σ v_i+q) ≤ 7/50−3q/25−ε + A L(v).

The [exact checker](check_pentagon_exchange_density.py) proves these inequalities for all seven intervals. Their boundaries are 0, 17/1000, 18/1000, …, 23/1000. Take θ=0 on the first interval, θ=49/100 on [19/1000,20/1000], and θ=1/4 on each remaining interval. Split coordinates at p. Boxes whose minimum E exceeds q²+g, or whose minimum coordinate sum exceeds 2/5, contain no admissible vector. On each other box use its upper corner to lower-bound d(v) throughout. With that fixed coefficient the slack for each of the six choices is affine in each coordinate separately. A common choice at every corner therefore works throughout by successive interpolation. Subdividing any remaining boxes finishes in exact integer arithmetic.

For completeness, the full labelled-template mean is 1/50−7Z/50+3Z²/25−Var(U)/2. Let J be the missing edge mass from labelled exterior vertices to the core classes permitted by their labels. Integrating the six inequalities charges at most BJ+AM+(7/50−3q/25−ε)Z for incompatible labelled-exterior-to-core edges and all edges touching the unlabelled set. For the latter, K≥1/2 pays edges internal to that set because the degree sum counts them twice. If two labelled exterior vertices form an incompatible edge, their neighbourhoods in a common permitted core class are disjoint, so their combined missing mass there is at least p. There is one common class for distinct incompatible labels and two for equal labels. Charging symmetrically over those classes and summing over the opposite endpoint costs at most (qI/p)J because S/2≤I. The missing edges save at least A(M+J), and Z≤q makes the template saving cover the unlabelled term. Hence some trial costs at most 1/50. Pairwise rounding gives the ordinary floor-sized half.


## Equality

The reserved ε leaves a saving of at least ε(M+J+Z). At fractional equality all three vanish. Every incompatible labelled edge has positive inclusion probability, and their combined cost bound then vanishes. Thus the graph maps to the five-cycle, giving an independent set of mass at least 2/5 by averaging its five nonconsecutive class pairs. This contradicts the case of independence ratio below 2/5. At ratios at least 2/5 the [endpoint classification](INDEPENDENCE_NEAR_TWO_FIFTHS.md) gives only the balanced pentagon and Petersen blow-ups at equality. A balanced Petersen blow-up has edge density 3/20. Therefore only a balanced pentagon blow-up attains fractional equality at the displayed density threshold.

## Vertex and edge deletion bounds

The improved upper bound h for the partial fraction uses only the core masses and the independence bound. It therefore also improves the separate [vertex-deletion theorem](PENTAGON_VERTEX_DELETION.md) to a deletion set of size at most n/57. Taking q=1/57, the strict version of that theorem's six inequalities closes after 5,446 exact boxes, using the original charge E/q and the improved h. In the separate [edge-deletion theorem](PENTAGON_EDGE_DELETION.md), put b=1/5450. Its original parameters satisfy 4Sb/(pA)<1/57. Consequently deleting up to n²/5450 arbitrary edges to reach a pentagon-homomorphic graph also suffices. The [strictness argument](PENTAGON_DELETION_EQUALITY.md) applies to both enlarged tolerances, since 1/57 is less than the mass of one balanced Petersen class. [Exact deletion checks](check_pentagon_deletion.py)
