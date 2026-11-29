# The sharp four-color bound above half the vertices

For 1/2≤p≤16/25 let B(p)=(8p−3)/6. Define

    K(p)=max{ B(p), [2p+1−2√(3p(1−p))]/(3p) }   if p≤4/7,
    K(p)=B(p)                                      if p≥4/7.

Every four-colorable graph on n vertices has a set of floor(pn) vertices spanning at most K(p)e(G) edges. For each p in this interval there are sequences of finite simple graphs showing that K(p) is best possible. At p=1/2 this recovers the [sharp four-color half theorem](SHARP_FOUR_COLOR_HALVES.md). At p=5/8 the exact coefficient is 1/3.

Use vertex mass one and write E for total edge mass. A fractional selection with vertex weights in [0,1] is allowed. A mass-preserving transfer between two vertices makes its edge cost concave, so one can round successive pairs and drop a final fraction to give the floor-sized set.

## Four classes of arbitrary sizes

First treat a color of mass a≥1−p. If a≥p the claim is immediate. Otherwise let h be the internal edge mass outside the color. Take all the color and fraction u=(p−a)/(1−a) of its complement, or all the complement and fraction v=(p+a−1)/a of the color. These cost uE−u(1−u)h and vE+(1−v)h. Their convex combination canceling h gives the upper bound

    E u(1−uv)/[1−v+u(1−u)] = E p(p−a)/[1−(2−p)a].

The coefficient decreases in a, so is at most p(2p−1)/(3p−p²−1)≤B(p). The latter inequality is equivalent to 3−11p+15p²−8p³≥0. Its derivative is negative and its value at 16/25 is 107/15625.

Now every class has mass at most 1−p. Divide the four colors into two pairs so that their internal edge masses j,h satisfy j+h≤E/3. This is possible since each edge is internal in one of the three splits. Let m≥1/2 be the larger pair mass, and let j belong to that pair. Put b=(p+m−1)/m.

Take all the smaller pair and mass p+m−1 from just one color in the larger pair. Each color in the larger pair has at least the required mass because its partner has mass at most 1−p. Choose the color with probability proportional to its mass and sample the needed fraction uniformly. Each vertex of the larger pair has marginal b; the added set is independent. The expected cost is h+b(E−j−h).

If m<p, the opposite choice takes the larger pair and adds mass p−m from one color in the smaller pair, with marginal d=(p−m)/(1−m). Averaging costs gives at most E[1/6+(b+d)/3], since b+d=2−(1−p)/[m(1−m)]≤4p−2≤1. This is B(p)E.

If m≥p, trim m−p from one color of the larger pair, choosing that color proportionally to its mass. This is possible since each color has mass at most p, and the cost is Aj in expectation with A=(2p−m)/m. Mix that trial with the earlier one, giving the first weight 1/(1+A). The cost is at most

    E (2p−m)(3m+2p−2)/(6pm)
      = E [4p+2−3m−4p(1−p)/m]/(6p).

The unconstrained maximum occurs at m*=2√(p(1−p)/3), and gives the radical in K. For p≥4/7 we have m*≤p, so the expression is maximized on m≥p at m=p. Its coefficient there is (5−2/p)/6≤B(p), completing the upper bound.

## Extremal examples

Four equal independent classes, with all interclass edges present, give B(p). Indeed an optimal profile takes two full classes and a fraction 4p−2 of a third. Within constant-density class pairs we may always restrict to at most one partially selected class by the same concave-transfer argument.

For p≤4/7 put a=m*/2 and make three large classes of mass a and a fourth of mass b₀=1−3a. We have 1−p≤2a and p≤2a, so a+b₀≤p≤2a. Also a<p and b₀>0. Up to permutation the extreme profiles either take one large class and fraction R=p/a−1 of another, or take the small class, one large class and fraction T=(p−a−b₀)/a of another large class. At p=2a these descriptions include the boundary profiles. Put edge mass X between any two large classes and Y=X(R−T)/(1+T) between a large and the small class. Since R−T=b₀/a>0, scaling X>0 sufficiently small makes all edge densities feasible. The two costs RX and Y+T(X+Y) agree. Dividing by the total 3(X+Y) gives R(1+T)/[3(1+R)], exactly (2p−m*)(3m*+2p−2)/(6pm*).

To realize a constant-density model by finite simple graphs, round the four sizes and sample edges between classes independently at their prescribed densities. The probability that any subset's cost deviates from expectation by more than n^(7/4) is at most 2^(n+1) exp(−2n^(3/2)). The rounded sizes and the floor of pn cause only O(n) more discrepancy. Thus finite examples approach each claimed ratio.

## Induced covers

If four independent sets cover mass s≥25/32 of a graph, assign overlaps to individual colors. Trim the union to mass s if needed, splitting twins and averaging selections back when masses are not integral. Applying the theorem inside that union at p=1/(2s) gives a half of the **whole** graph costing at most K(1/(2s)) times the edge mass inside the union. The rest of the graph can have arbitrarily high chromatic number. [Algebra and finite checks](check_four_color_proportions.py)
