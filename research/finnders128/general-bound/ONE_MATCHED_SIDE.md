# A sparse half from one matched side of a cut

Let X,Y partition a finite triangle-free graph into nonempty sides of arbitrary sizes. Suppose every vertex of Y is adjacent to at least half of X and the induced graph on Y has a fractional perfect matching. Then some floor(n/2) vertices span at most n²/50 edges. The same conclusion holds under the weaker hypothesis that every independent subset of Y has at most |Y|/2 vertices. Equality requires a uniform Petersen blow-up and occurs for such a blow-up with the cut described below.

To prove this, each X vertex has an independent neighborhood in Y, of relative mass at most 1/2. A fractional perfect matching guarantees this inequality because an independent set meets each matching edge at most once. Count crossing edges first at the Y ends and then at the X ends. The two sums are respectively at least and at most |X||Y|/2, so all individual inequalities are equalities. The [two-sided half-degree theorem](HALF_BIREGULAR.md) applies, including its equality classification. In the Petersen graph on two-subsets of a five-set, take X to be the four pairs containing a fixed symbol. Its six remaining vertices in Y form three disjoint edges. Every Y vertex has two neighbors in X and the Petersen graph attains the bound.

In particular, the result above the two-fifths cut-size threshold applies to regular triangle-free graphs whenever every Y vertex sees exactly half of X and |Y|≥2n/5. The internal degrees in Y are constant, because both the total degree and the degree into X are constant there. A positive internal degree r supplies a fractional perfect matching by weighting each internal edge 1/r. If r=0, Y is independent. Its size then gives an independent half or a maximum independent set of mass α in [2/5,1/2], which has a half of cost at most α(1/2−α)n²/2≤n²/50 by [independent-set completion](INDEPENDENT_COMPLETION.md). This argument only needs constancy of the total degrees on Y.

## Mean shortfalls and incomplete matchings

For each y in Y let t_y be its fraction of neighbors in X and put ε=E_Y(1/2−t_y)₊. Suppose a fractional matching covers all but a δ fraction of Y, counting coverage by incident matching weight. More generally it suffices that independent subsets of Y have proportion at most (1+δ)/2. The matching implies this bound by charging an independent set at most half of all incident weight plus the full uncovered weight.

Write s_x for the crossing proportion of x into Y and u for the common mean of s and t. We have s_x≤(1+δ)/2, while u≥1/2−ε. Consequently

    E_X |s_x−1/2| ≤ ε+δ,       E_Y |t_y−1/2| ≤ 2ε+δ/2.

For the first inequality expand the absolute value as 1/2−s_x+2(s_x−1/2)₊. For the second expand it as t_y−1/2+2(1/2−t_y)₊ and use u≤(1+δ)/2. By the [approximate half-degree theorem](APPROX_HALF_BIREGULAR.md) the sharp sparse-half conclusion follows for all sufficiently small absolute ε and δ. Both the cut sizes and the crossing-degree variation among individual vertices are unrestricted by any further assumptions.
