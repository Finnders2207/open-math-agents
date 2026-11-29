# Triangle-freeness excludes the extremal four-color configuration

Write κ=(4−2√3)/3 and ρ=2e/n². For every η>0 there is δ>0 such that a triangle-free four-colorable graph with ρ≥1/2−1/(2√3)+η has a half spanning at most (κ−δ)e edges. In particular there exists ε>0 such that the n²/50 target holds for every triangle-free graph of density at most 3(2+√3)/50+ε admitting a four-part partition with at most εn² internal edges. The width ε here is existential.

We show that exact equality in the [sharp four-color bound](SHARP_FOUR_COLOR_HALVES.md) is impossible for a triangle-free four-colored graphon of density ρ>1/2−1/(2√3). A graphon is a symmetric measurable kernel W with values in [0,1]. Vertex mass is Lebesgue measure, E=ρ/2 and β is the infimum of the unordered edge cost over profiles of mass one half with values in [0,1]. The four-color bound and both of its half trials apply unchanged by integration.

## Equality data

Assume β=κE>0. In each split of the colors into two pairs, write m for the mass of the larger pair L. Its edge mass j and that of the other pair h obey j+h≥2mβ/(1−m)−(2m−1)E. At β=κE the right side is at least E/3, with equality only at m=1/√3. Since the three split costs sum to E, all three split inequalities are equalities. Each of the two trials that trim one color of L attains β. They remove the same positive mass from their chosen color, and j>0, so the two colors in L have equal mass a=1/(2√3). The three larger pairs are distinct. Their endpoints all have mass a and cannot occupy all four classes since 4a>1. There are therefore three classes of mass a and one of mass b=1−3a.

Write r=√3−1 and t=1−r. Equality gives the same edge mass X between any two large classes and the same edge mass Y between the small class and any large one. Every half taking one large class and fraction r of another costs β=rX. Its complementary trial, which takes the small class, one large class and fraction t of another large class, costs Y+t(X+Y)=β. Thus k=Y/X=(√3−1)/2.

Let D=X/a. On any large class, degrees into each other large class are constant D almost everywhere. Indeed a uniform partial selection of fraction r minimizes a linear cost on the partial class, which forces its degree into the full class to be constant. Applying the same argument to a partial large class in the second trial shows its degrees into the full large and small classes have constant sum. Thus its degree into the small class is kD. The total degree of every large-class vertex is (2+k)D=ρ, using E=3(X+Y).

## Degrees on the small class

For a small-class vertex, write x_i for its degree into large class i divided by D. Each x_i has mean μ=(3+√3)/6 on the small class. For all ordered distinct i,j, almost everywhere,

    x_i+r x_j ≥ 1,                 x_i+t x_j ≤ 1+k.          (1)

For the first trial the small class is omitted. Moving mass from the partial class j to a lower-cost omitted subset would decrease the objective to first order. The marginal cost on j is D and the cost on a small vertex is D(x_i+r x_j). For the second trial the small class is full, j is partial, and the inequality reverses. Its partial-class marginal cost is (1+k)D. These mass transfers can be taken arbitrarily small, with quadratic remainder bounded by the square of the transferred mass times a fixed constant.

We use the pointwise consequence

    (x₁²+x₂²+x₃²)/3 ≤ (3/2)(x₁+x₂+x₃)/3 − μ/2.             (2)

To verify it, reorder the coordinates as x≤y≤z. All of (1) reduce to x+r y≥1 and z+t y≤1+k. Put l=1/√3 and H=l+1/2. Then l≤y≤H, 1−ry≤x≤y and y≤z≤1+k−ty. This polytope is the convex hull of four points

    (l,l,l),   (l,l,2−μ),   (1−μ,H,H),   (H,H,H).

Indeed at each endpoint of y the rectangle in x,z collapses to a line, and the rectangle bounds are affine between endpoints. The left side of (2) minus the right side is convex, so it suffices to check the four vertices. The [algebra checker](check_four_color_triangle_gap.py) checks these inequalities exactly in the quadratic field. Integrating (2) over the small class gives Σ∫x_i(x_i−1)≤0. Also every coordinate is at least 1−μ>0 by the same polytope description.

## A half supported on the neighbors of one root and its color

Fix a large class i and a typical root u in it. Triangle-freeness makes the positive support of W(u,·) independent almost everywhere. Take class i in full and the profile θW(u,·) outside it, where θ=(1/2−a)/ρ. This is a half since the root has degree ρ. Our hypothesis gives 0<θ<1. All added mass on other large classes costs D per unit, while on the small class B it costs Dx_i per unit. There are no internal edges among the additions. The baseline D(1/2−a)=rX is β, so the trial cost minus β is

    θD ∫_B W(u,v)(x_i(v)−1) dv.

Integrate this over roots u in i, then sum over the three large classes. The sum is θD²Σ∫_B x_i(x_i−1)≤0 by (2). Every individual surplus is nonnegative by optimality, so almost every one is zero.

In such an optimal trial, the marginal cost must be constant on the positive support of W(u,·) outside i. One can move a sufficiently small mass between any two positive-measure regions with different marginal costs there, restricting to W(u,·) bounded away from zero if necessary. The existing selection is strictly below one, and independence of the support makes the cost exactly linear in this move. The support meets the other large classes with positive mass since D>0. Its marginal cost is therefore D throughout. In particular W(u,v)>0 for a small vertex v forces x_i(v)=1 almost everywhere. Integrating over roots shows x_i(v)=1 whenever its degree Dx_i(v) into i is positive. This degree is positive almost everywhere by (1), so x_i has mean one, contradicting its mean μ<1.

## Passing to finite graphs

Four-colored graphons are compact in the colored cut distance. Edge density, within-color edge mass and triangle density are continuous. The fractional half infimum is continuous as well: for profiles in [0,1], the change of quadratic cost is bounded uniformly by the cut norm using layer cake, and relabeling preserves mass. Finite graphs are represented by step kernels, with a profile on a vertex interval replaced by its average. Thus a sequence at densities at least 1/2−a+η whose ratios approach κ would give the prohibited equality graphon. For the final claim, if every positive ε failed, take ε tending to zero. The limit is properly four-colored, has β≥1/50 and density at most 3(2+√3)/50. The sharp bound forces equality and density exactly 3(2+√3)/50, which is strictly above 1/2−a. The preceding argument excludes this limit. Rounding a fractional half gives the stated floor-sized vertex set. [Grebík and Pikhurko, Theorem 7.1](https://pikhurko.github.io/E/GrebikPikhurko26ejp.pdf)
