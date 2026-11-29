# A four-colorable graph has a half spanning at most 2e/11 edges

Every four-colorable graph on n vertices with e edges has a set of floor(n/2) vertices spanning at most 2e/11 edges. This gives the conjectured n²/50 for triangle-free four-colorable graphs through ordered density 2e/n²=11/50=0.22. Color classes may be unequal or empty.

Write ρ=2e/n² and take T=ρ/11. An edgeless graph or an independent color class of mass at least 1/2 gives the conclusion immediately. Suppose instead every fractional half costs more than T in units of n². Split the four colors into two pairs. Denote the larger union by L and the smaller by S, with masses m and 1−m where m≥1/2. Write j_L,j_S for their internal edge masses. Each union is bipartite.

If the two colors in L have masses x≥y, take the entire larger color and fraction (1/2−x)/y of the other. This is a half of cost j_L(1/2−x)/y. Hence j_L>T y/(1/2−x)≥T m/(1−m); the second inequality is equivalent to (x−y)(2m−1)≥0. If m=1, one color of L would have mass at least one half, a case already settled.

The two complementary trials taking a uniform fraction 1/(2m) of L, or its complement, give

    j_S > 4T m² − (ρ/2)(2m−1).

Indeed, for a fixed j_S their costs are respectively increasing and decreasing affine functions of j_L. At their intersection the common value is j_S/(4m²)+ρ(2m−1)/(8m²). Both trial costs exceed T by assumption.

Consequently (j_L+j_S)/T exceeds

    F(m) = m/(1−m)+4m²−11(m−1/2).

Convexity gives a tangent lower bound for m/(1−m) at 3/5. Writing u=m−3/5 and expanding the other two terms gives

    F(m) ≥ 46/25 + u/20 + 4u² ≥ 46/25−1/6400 > 11/6.

There are three ways to split four colors into two pairs. Each edge joins distinct colors, which occur together in exactly one split. Summing the estimates gives e/n² > 3T·11/6=ρ/2, a contradiction. Rounding the resulting fractional half by transferring mass between fractional coordinates and discarding any final fraction gives a floor-sized vertex set.

## A limit on using color proportions alone

For proportions a,a,a,1−3a with 1/4<a<1/3, give each large-large pair edge weight X and each large-small pair edge weight Y. Among half profiles constant on each color, a minimum occurs with at most one fractionally selected color by concavity under mass transfers. The cheapest costs are the minimum of rX and Y+(1−r)(X+Y), where r=(1/2−a)/a. In the latter case the small and one large color are full; taking a full large color and a fraction of a second gives the first case. Other possible orderings give the same two costs. Taking X/Y=(2−r)/(2r−1) makes them equal. Relative to total edge weight 3(X+Y), the minimum equals r(2−r)/(3(1+r)). At r=√3−1 this is (4−2√3)/3, about 0.17863, compared with the proved upper bound 2/11, about 0.18182. This is an obstruction for class-constant profiles with abstract edge weights; the graph theorem also allows nonconstant selections.
