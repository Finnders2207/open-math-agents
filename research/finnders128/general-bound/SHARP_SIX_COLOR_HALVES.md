# The sharp sparse-half coefficient for six-colorable graphs

Every properly six-colorable graph has a set of floor(n/2) vertices spanning at most κe(G) edges, where

    κ=(1−√(3/10))² = 0.2045548849896678…

This coefficient is sharp for general simple graphs with six colors of arbitrary sizes. For triangle-free graphs the inequality is uniformly strict at ordered densities ρ=2e(G)/n²≥1/10. Consequently there is an absolute ε>0 such that the Erdős n²/50 conclusion holds for every triangle-free graph with a six-part partition spanning at most εn² edges within its parts and with

    ρ ≤ 1/(25κ)+ε,       1/(25κ)=0.1955465400008434…

The width of the strict extension is existential. The explicit endpoint improves the [six-color bound 34/175](FIVE_COLOR_HALVES.md).

## A balanced split of the color labels

Normalize vertex mass to one. Write E=e(G)/n² and β for the minimum fractional half cost. The usual pairwise concave transfer rounds a fractional half to a floor-sized set. Assume E>0. Since κ>1/5, it suffices to consider β>E/5. Every pair of color classes then has combined mass strictly below half. Indeed, if A,B are separate independent classes, take all of A, avoid B and fill the complement with a constant fraction p. The two complementary halves mixed with probabilities 1−p and p cost p(1−p)(E−J), where J is the edge mass from A to B. Hence J≤E−4β<β, and a half supported on A∪B is impossible. An independent half itself settles the case of a single large color.

Of the ten splits of the six labels into two triples, choose one whose within-triple edge masses j,h sum to at most 2E/5. Each edge has its two colors together in four of the ten splits. Write L for the larger triple, m for its mass, j for its internal cost, and x=m−1/2. Every color in L has mass at least x because the other two have mass below half. When x>0 choose one color in L with probability equal to its proportion of L and remove mass x uniformly from it. This produces a half and every removed vertex lies in a single independent class. The expected costs of this half and its complement are

    (1−m)j/m,       h+(x/m)(E−j−h).

These formulas also hold at x=0. Mix with probabilities m and 1−m. Since j+h≤2E/5, the cost is at most

    (1−m)[1−3/(10m)]E ≤ (1−√(3/10))²E

by the arithmetic–geometric mean inequality. The maximum occurs at M=√(3/10).

## Matching graphs

Take five big independent classes of mass a=M/3 and a sixth of mass b=1−5a. Put constant edge mass X between each pair of big classes and mass Y between each big class and the small one. An extreme minimizing half has at most one partial class, by concavity under transfers. Since 2a<1/2−b<1/2<3a, it either omits the small class and takes two big classes plus a fraction R=1/(2a)−2 of another, or includes the small class and takes two big classes plus T=(1/2−b)/a−2 of another. The two edge costs are X(1+2R) and X(1+2T)+Y(2+T). Set Y=2X(R−T)/(2+T)>0 to make them equal. For a split with three big classes on one side, all the trials used above have one of these costs and j+h=2E/5 by permutation symmetry. Thus the common cost is κE. Scaling X,Y to feasible probabilities and sampling each allowed edge independently realizes the ratio asymptotically in finite simple graphs. Concentration and the union bound over 2ⁿ sets give simultaneous error o(n²) for all half costs and the total edge count.

## Equality would force five equal large colors

Work in a triangle-free [0,1]-valued graphon with a marked proper six-coloring. Suppose β=κE>0. Every split must have j+h≥2E/5, since a smaller value would give a strict saving. By averaging, all ten splits have equality. Every larger triple has mass M, by strictness of the scalar maximization. Every triple mass therefore belongs to {M,1−M}. Comparing triples differing in one label shows any two unequal color sizes differ by 2M−1. There can be only two sizes. If both appeared at least twice, the possible numbers of big labels in a triple would include three consecutive values, giving three distinct masses. Thus there are five equal colors and one exceptional color. These sizes are all positive in either configuration since 1/2<M<3/5.

In any larger triple L, all trim trials and their complements attain β. The trim amount x=M−1/2 is strictly between zero and the size of each color in L. Replacing a uniform trim in a color by another of the same mass shows that the degree into L is constant almost everywhere on that color. Otherwise removing the costliest vertices would improve the trial. Comparing the equal trial costs across the colors shows that this constant is the same on all of L. The complementary trial likewise shows that the degree into the outside is constant on L. Since (1−M)j/M=β and the crossing mass is 3E/5, these constants are

    degree into L = 2j/M = (1−M)ρ,
    degree outside L = (3E/5)/M = Mρ.

If there were just one big color, each triple consisting of that color and two small colors would be large. For a typical vertex of the big color, its degrees into any two small colors sum to (1−M)ρ. Thus its degree into each of the five small colors is (1−M)ρ/2. The three outside a given large triple would then give 3(1−M)ρ/2=Mρ, requiring M=3/5, a contradiction.

We are left with five large colors of mass a=M/3. Every triple of large colors is a larger triple. By comparing pairs, a typical vertex of each large color has the same degree u=(1−M)ρ/2 into each of the other four large colors.

## A root and two possible half selections

Choose a typical root v in one large color I and choose another large color J. Let U be the positive-support neighbors of v in the three remaining large colors, with mass s. Triangle-freeness makes U independent up to null sets. The weighted degree of v into U is 3u. No independent set has mass at least 1/3. Indeed the complementary trials for an independent mass b≤1/2 give β/E≤(1−2b)/[4(1−b)²], decreasing in b and equal to 3/16 at b=1/3. Thus s≤1/3. Write y=1/2−2a. Directly from M²=3/10 and ρ≥1/10 we have

    3u > x,      1/9 < y < 3x,      s ≥ 3u.

If s>y, take I and J in full and fraction t=y/s of U. Every U vertex sees degree 2u in I∪J, and U is independent. The cost is therefore exactly that of filling from a single third large color, an optimal half. The marginal cost on U is 2u. But the root, already fully selected, has marginal cost u+3ut>2u because s≤1/3 and y>1/9 imply t>1/3. Moving a little selected mass from vertices near the root to the unfilled capacity on U improves the half.

If s≤y, take all three remaining large colors and remove fraction t=x/s from U. This has the cost of an optimal trim trial because all vertices in that triple see degree 2u inside it and U is independent. The retained portion of U has marginal cost 2u. The excluded root has marginal cost 3u(1−t)<2u since s≤y<3x. Here s≥3u>x ensures that some of U remains. Transferring a little mass from U to vertices near the root improves the half again.

For either transfer, almost every root is in the support of the distribution of its adjacency row conditional on its color, in the separable space L¹. After fixing such a root and U, a sufficiently small ball around its row therefore supplies positive mass of vertices in I with the same strict marginal inequality. The first-order saving dominates the quadratic error for sufficiently small transferred mass. This justifies the improvement for general graphons even when no two rows are identical.

If uniform strictness failed at ρ≥1/10, compactness of graphons with six marked colors would produce precisely such an equality graphon. The fractional half cost is continuous in cut distance by testing bounded profiles in a common representation; profiles on finite step kernels average back onto the original vertices. The same limit argument allows εn² edges inside the six colors. If the asserted extension failed for every ε tending to zero, the limiting coloring would be proper, the density at most 1/(25κ), and the half cost at least 1/50. The general six-color bound forces equality and density exactly 1/(25κ)>1/10, which the two transfers exclude. [Marked compactness argument and finite rounding](FIVE_COLOR_HALVES.md)
