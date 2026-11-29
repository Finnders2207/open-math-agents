# The sharp sparse-half bound with a four-colorable induced subgraph

Suppose that deleting at most rn vertices from a simple graph G leaves a four-colorable induced subgraph, with 0≤r≤1/5. There exists a set of floor(n/2) vertices spanning at most κ(r)e(G) edges, where

    κ(r) = [√(3+6r+4r²)−1]² / [3(1+2r)²].

For every r in the interval the coefficient is asymptotically sharp among all simple graphs satisfying this hypothesis. The four color classes may be unequal and the deleted vertices may induce any graph. At r=0 this recovers the [sharp four-color theorem](SHARP_FOUR_COLOR_HALVES.md). For the triangle-free sparse-half question, the n²/50 target holds through ordered density 2e(G)/n²≤1/[25κ(r)].

| Vertices covered by four colors | Approximate κ | Certified density, rounded down |
|---|---:|---:|
| 80% | 0.201340 | 0.198669 |
| 85% | 0.196253 | 0.203818 |
| 90% | 0.190797 | 0.209646 |
| 95% | 0.184936 | 0.216290 |
| 100% | 0.178633 | 0.223923 |

The upper bound combines an explicit random selection with a finite set of rational inequalities covering the whole two-dimensional parameter domain. The extremal construction explains the radical and supplies a matching lower bound for each real r.

## The cut and two selections

Normalize vertex mass to one, put s=1−r, and take a four-colorable core of mass s, trimming it if necessary. Fractional vertex mass and independent twins are allowed. On original vertices the selections on twins can be averaged back with unchanged mass and cost. Transferring mass between two fractional coordinates gives a concave edge cost along the transfer. Repeatedly take a cheaper endpoint and discard any final fractional vertex to obtain the floor-sized set.

Split the four core colors into two pairs. Choose a split for which the internal edge masses j,h of the two pairs satisfy 2(j+h)≤g, where g is their crossing edge mass. Each core edge is internal in exactly one of the three splits, so such a split exists. Let M≥s/2 be the global mass of the larger pair L, and N=s−M that of the other pair P. Let U,V be the edge masses from L,P to the uncovered part, respectively, and w the internal edge mass of that part. Write E=j+h+g+U+V+w. We may assume E>0.

For a chosen z∈[0,1], take fraction z uniformly on the uncovered part. The required mass inside the core is F=1/2−rz. Either core pair may be preferred. If its global mass v exceeds F, trim v−F from one of its colors chosen proportionally to color size. If v<F, take the pair in full and add F−v from one color in the opposite pair, chosen proportionally. These choices are feasible whenever the largest core color has mass at most min(F,s−F). Indeed, in the trim case both colors in the chosen pair have mass at least v−F. In the fill case both opposite colors have mass at least F−v. A zero-mass color has zero sampling probability.

For a preferred pair of mass v put f=min(1,F/v) and b=max(0,(F−v)/(s−v)). The expected edge coefficients, in the order preferred internal, opposite internal, pair crossing, preferred-to-uncovered, opposite-to-uncovered, uncovered internal, are

    max(0,2f−1),  0,  b,  zf,  zb,  z².                    (1)

The omitted mass in a trim and the added mass in a fill each lie in one independent color. This gives the first three coefficients directly. In the fill case f=1, and in the trim case b=0.

## How the sharp constant arises

Suppose N≤F≤M for the values of z used. Then preferring L always trims and preferring P always fills. Put D=1/2−N and define

    C = (1−M)(3M+2r−1)/[3M(1+2r)+4r²],     t=M+2rC.

Use the L trial with probability t, otherwise the P trial. Arrange the outside selections so that

    E[z 1_L]=E[z 1_P]=E[z²]=C,                            (2)

where the indicators denote the chosen trial. Then the mean coefficients of j,h are both 1−t. Indeed the first is t(1/M−1)−2rC/M. The mean g coefficient is b₀=[(1−t)D−rC]/M. The V coefficient is C, and that of U is [(1/2)C+DC−rC]/M=C. Equation (2) handles w. Algebra gives (1−t+2b₀)/3=C. Since b₀≤1−t and 2(j+h)≤g, the expected cost is at most CE.

To implement (2) on [l,1−l], prescribe conditional means C/t and C/(1−t). The minimum overall second moment is C²/[t(1−t)], attained by the conditional constants. The maximum is 2C−l(1−l), attained by randomizing between the endpoints at those same conditional means. Interpolate these two distributions. It suffices that both means belong to the interval, that l(1−l)≤C≤t(1−t), and that the whole interval supports the feasible trials just described.

For every M, C≤κ(r) when the denominator is positive. To see this, let c=4r²/[3(1+2r)], d=(1−2r)/3 and x=M+c. Then

    (1+2r)C = 1+c+d+c − x − (1+c)(d+c)/x.

The maximum occurs at x=√((1+c)(d+c)). Substitution gives κ(r) and the maximizing mass

    M*=[√(3+6r+4r²)−4r²]/[3(1+2r)].

## Covering all sizes

An independent set of mass a<1/2 supplies the bound β/E≤(1−2a)/[4(1−a)²] for the minimum half cost β. Take the uniform half on its complement with fraction c=1/[2(1−a)], and its complementary half, mixing them with probabilities 1−c and c. The independent set has zero internal cost and the mixture costs c(1−c)E. An independent half settles any larger size. The displayed coefficient decreases with a. Thus in each of the following bands we may assume every core color has mass strictly below the indicated a.

| Uncovered fraction r | a |
|---|---:|
| [0,0.15] | 0.35 |
| [0.15,0.19] | 0.32 |
| [0.19,0.20] | 0.31 |

The rational checker verifies the independent-set bound against κ at the lower endpoint of each band. The function κ increases: equivalently √κ=2(1+r)/[√3(1+√(3+6r+4r²))], whose derivative has the sign of √(3+6r+4r²)−r.

It remains to cover m=M/s between 1/2 and 2a/s≤7/8. The certificate divides each band times [1/2,7/8] by exact bisections. On 220 rectangles it verifies the moment construction (2), bounding C,t by rational intervals and checking N≤F≤M throughout the given support. One rectangle is empty since M≥2a. Each of the other 896 rectangles provides an integer-weighted mixture of rows (1), using z from the grid 0,1/40,…,1. The parameters r,m themselves vary continuously.

For a fixed z the required core fraction p=F/s increases with r for z<1/2 and decreases for z>1/2. In core units the coefficients in (1) increase with p and decrease with the preferred pair's mass fraction. The checker thus obtains an upper coefficient vector on an entire rectangle by endpoint substitution. In the actual edge order j,h,g,U,V,w call the mean coefficients A,B,G,J,H,W. Its worst possible cost divided by E is at most

    max{G,(A+2G)/3,(B+2G)/3,J,H,W}.

This follows from g≥2(j+h) by separating the excess g−2(j+h). The checker verifies the maximum is at most κ at the rectangle's lower r endpoint, using rational squaring with the sign checked before squaring. It also checks every trial's color-size requirement, every rectangle boundary, and the extremal masses below. Run `python3 check_continuous_four_core.py` in the directory containing the two files. [Checker](check_continuous_four_core.py) · [Certificate](continuous-four-core.json)

## Matching examples for every r

Use M=M*, three independent classes of mass A=M/2 and a fourth of mass B=s−3A. The remaining vertices have mass r. Start with the following relative edge masses, all subsequently rescaled by a common positive factor to give feasible constant densities between blocks. Between each pair of large classes put mass j=1; between each large and the small put mass h. Put mass 2r from each large class to the uncovered block, and mass Vₛ from the small class to the uncovered block. The latter block has internal edge mass w and constant internal density. Set

    h=(2−3M−2r)/(3M+2r−1),       g=2(1+h),
    D=M+r−1/2,                    Vₛ=r[(g−4D)/M−2],
    w=4r²/M.

All four classes have positive mass, h>0, and the bracket in Vₛ is positive. The checker encloses M* and these signs on 200 closed rational intervals in r using integer square roots. When r=0 the uncovered block disappears. For r>0 the proposed internal density is proportional to 2w/r², which is finite.

Fix the fraction z selected in the uncovered block, so total core mass must be F=1/2−rz. Whatever the internal arrangement of that selection, the conditional cost in this constant-density model depends only on class totals. An extreme minimizing selection on the core has at most one partial class by concavity under mass transfers. For a fixed total big-class mass Q, its minimum big–big edge cost is piecewise linear and convex, obtained by filling big classes successively. Its slope on [A,2A] is 1/A. Edges to the other blocks add linear functions of Q once the small class is either full or empty.

Consider first the supporting line for the small-empty case at Q∈[A,2A], as a function of total core mass. At F its value is

    (2F/M−1) + z(4r)F/M + z²w = (1−M)/M.

The supporting line for the small-full case, on the translated interval Q+B with Q∈[A,2A], has value at F equal to

    h + (F−N)g/M + z[2r+Vₛ+(F−N)4r/M] + z²w = (1−M)/M.

Both identities follow by substitution and hold even when F is outside the intervals where the lines are attained. The second line's slope exceeds the first by h/A>0. If an extreme profile has the small class partial, all big classes are whole. Varying that small fraction interpolates between a small-empty endpoint at core mass Q≤F and a small-full endpoint at Q+B≥F. At those two masses the corresponding supporting lines bound the endpoint costs from below. Interpolating gives at least their common value at F, since the larger slope occurs at the right endpoint. This handles every half and every z.

The total relative edge mass is 3(1+h)+6r+Vₛ+w=[3M(1+2r)+4r²]/[M(3M+2r−1)]. The last lower bound divided by this total is C(M*,r)=κ(r). Finally round the block sizes to integers, rounding the uncovered size down to ensure at least (1−r)n vertices in the four core classes. Sample the allowed simple edges independently at their block densities. With probability tending to one, all subset costs differ from expectation by o(n²) simultaneously, by a bounded-sum tail bound at n^(7/4) followed by a union bound over 2^n subsets. Rounding the five sizes and the half changes normalized costs by O(1/n). This yields the asserted sharpness for finite simple graphs. These general extremal examples may contain triangles.
