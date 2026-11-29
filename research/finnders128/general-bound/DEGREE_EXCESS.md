# A half spanning at most 619n²/25000 edges

Every finite triangle-free graph on n vertices has a set of floor(n/2) vertices spanning at most 619n²/25000 edges. This improves our previous coefficient from 0.02478 to 0.02476. The conjectured coefficient is 0.02. The new step couples degree deficits and degree excesses when a neighborhood is too small to omit the required number of vertices.

## Two bounds for a deficient root

Work first in a vertex-weighted triangle-free graph Y of mass one. All integrals use its vertex probability measure. Write A for its adjacency kernel, d for its degree function, p for its mean degree, and μ=p/2 for its unordered edge mass. Let t=A d. The neighborhood of each vertex is independent, so t is the edge mass incident to that neighborhood. Symmetry gives ∫t=∫d². Put e=(p−d)₊, f=(d−p)₊, U=∫e=∫f, and V₋=∫e², V₊=∫f². Their sum V is the degree variance.

We wish to omit mass a and retain c=1−a, where 0<a<p and a≤1/2. Suppose both neighborhood-removal profiles in the [original lemma](RESULT.md) always cost more than μ−a(p+δ), with δ≥0. For d≥a the omission uses an a/d fraction of the neighborhood, hence t−(p+δ)d<0. For d<a it retains a c/(1−d) fraction of the complementary vertices, giving

    t−(p+δ)d < p(a−d)[a+(1−2a)d]/(2c²) + δ(a−d)(1−ad)/c².

Let h=p−a. The right side is bounded by K e², where

    K = p a² / [2h(2ac+(1−2a)h)] + δ/(4c²h).

Indeed, with z=a−d and v=z/(h+z), the first term divided by e² becomes p[Bv−(B+1−2a)v²]/(2c²), with B=2ac/h. Its maximum over real v gives the first term of K. The δ term uses z/(h+z)²≤1/(4h).

There is a second bound for the same excess. For every root,

    t−(p+δ)d ≤ ∫_N f ≤ U.

In particular U²≤V₊. Mixing the bounds on deficient roots with weights 1−k e and k e, where k=K/(1+Kh)<1, gives

    V−pδ < K(1−kh)V₋ + kU² ≤ kV.

Here e≥h on deficient roots and the other roots contribute a negative excess. Thus V≤pδ/(1−k). For δ=0 a strict contradiction proves that some omission has cost at most (1−2a)μ.

## A sharper use of the positive second moment

For every set N of measure d,

    U ∫_N f ≤ (d+√d)V₊/2.

For 0<d≤1 apply 4rs≤(r+s)² to r=〈f,1〉 and s=〈f,1_N/√d〉. Cauchy–Schwarz bounds the square by V₊ times 2+2√d. The case d=0 is immediate.

On deficient roots mix the original quadratic bound with the new local bound using weight min(1,3e) on the latter. After integration its contribution is at most 3(a+√a)V₊/2 since ∫e=U. When U=0 the degrees are constant and the nondeficient profile already suffices. The remaining contribution is bounded by V₋ times the supremum over d<a of the first quadratic bound divided by e², multiplied by (1−3e)₊. If both coefficients are bounded by k<1, the same variance conclusion follows. Strictness is assured by the positive mass of nondeficient roots, since p>a.

## Checking the coefficient

The [coefficient routine](degree_excess.py) evaluates rational upper bounds for these two methods. For the sharper method divide 0≤v≤1 into sixteen equal intervals. Maximize the displayed concave quadratic by clamping its vertex to each interval and add δ/(4c²h). Multiply by (1−3h/(1−v_left))₊, since e=h/(1−v). Bound √a above by (a/(9/20)+9/20)/2. For example at a=1/5 and p=17/80 the resulting k is at most 233/240. Thus in any triangle-free graph with mean weighted degree at least 17/80 one can omit a fifth of its mass and leave at most three fifths of its original edge mass.

For a parameter box the code uses the upper bound on a, lower bound on p and upper bound on δ. At fixed deficient degree d the zero-δ quadratic divided by (p−d)² increases with a and decreases with p. The multiplier (1−3(p−d))₊ decreases with p. The additional δ bound and the positive-moment bound have the same required monotonicities. When a box's test works it therefore applies to all the actual parameters. The bisection for the linear cutoff begins with the original sufficient cutoff and only lowers the upper endpoint after verifying a new sufficient value.

## From omissions to a half

Use Y as the larger side of a maximum cut and use the two density ranges, cut budgets, and other profile estimates of the [previous proof](NONNEIGHBOR_CUT.md). Write j for Y's edge mass normalized by n² and b=|Y|/n, so c=1/(2b). In each size interval the slope tests now only have to cover densities below the improved linear cutoff. Above that cutoff β≤(2c−1)j. In the region j>T/(2c−1), failure of the desired half bound T gives the two profile inequalities above with δ=4c²((2c−1)j−T)/a>0. The improved variance upper bound may replace the preceding one throughout the projection and second-cut argument. The other inputs include the maximum-cut estimates of [Balogh, Clemen and Lidický](https://arxiv.org/abs/2103.14179).

Run `python3 check_degree_excess.py 619/25000`. The lower-density certificate has 82 size-neighborhood checks, 95 slope checks, 20 empty ranges, 104 earlier-rule rectangles and 464 refined rectangles. The higher-density counts are 30, 24, 7, 47 and 157. All acceptance checks use exact rational arithmetic, including the outward square-root rounding inherited from the previous certificate. Finally, shifting selected mass between two fractional vertices at fixed total gives a concave edge cost. Rounding to an endpoint and dropping any last fractional vertex gives the asserted floor-sized set.
