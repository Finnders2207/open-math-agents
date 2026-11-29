# An explicit interval above one fifth for nearly five-colorable graphs

Let ε=10⁻¹⁴⁰. Suppose a triangle-free graph on n vertices has ordered density 2e(G)/n²≤1/5+ε and a partition into five classes with at most εn² monochromatic edges altogether. Then some floor(n/2) vertices span at most n²/50 edges.

The [five-color argument](FIVE_COLOR_HALVES.md) gave a positive interval by compactness. The finite argument below gives its width and constructs the exchange responsible for the strict saving. The width is small. The estimates keep track of enough slack for 18 successive restrictions of one color class.

Use vertex mass one, unordered edge cost normalized by n², E for the total edge mass and β for the minimum fractional half cost. Pairwise rounding followed by dropping a last fractional vertex converts a fractional half to the floor-sized assertion. Delete the monochromatic edges. If the original assertion failed, the proper five-color graph left after deletion would satisfy, with T=1/50,

    T−ε ≤ β,        1/10−5ε ≤ E ≤ 1/10+ε.

The lower bound on E uses β≤E/5 for a properly five-colorable graph. We allow independent twin splitting and real vertex weights throughout. Splitting preserves all half costs by averaging the final selections on twins. All degrees below are measured in the current global vertex mass.

## Recovering balanced classes quantitatively

Every union of two colors has mass at most 1/2+100ε. Indeed each independent color has mass below a half. For two disjoint independent colors with intervening mass j, the complementary half trials that take one and avoid the other give j≤E−4β≤T+5ε. If their mass m is above a half, taking a fraction 1/(2m) of their union costs j/(4m²), giving the estimate. In particular every triple has mass m between 1/2−100ε and 3/4+150ε.

Each triple with internal edge mass j satisfies

    j ≥ (T−101ε) m/(1−m).

For m<1/2 take the triple and fill the missing mass at cost at most 100ε. For m≥1/2 put h=m−1/2 and choose one of its three colors with probability equal to that color's mass w divided by m. The formal trial that omits h from that color has mean cost (1−2h/m)j. If w<h the formal retention 1−h/w is negative. Clamping it to zero changes the cost by at most h−w≤100ε, since the other two colors have combined mass at most 1/2+100ε and all degrees are at most one. The clamped selection has mass at least a half, so it can be trimmed. A zero-mass class contributes neither selection probability nor incident edges.

The ten triple masses have mean 3/5 and their edge masses sum to 3E. On [0,1) the function f(m)=m/(1−m) lies above its tangent at 3/5 plus (m−3/5)² because f''≥2. Thus

    Σ (m−3/5)² ≤ [3(1/10+ε)−15(T−101ε)]/(T−101ε) < 90000ε.

In particular all pair masses differ from 2/5 by at most 300√ε. Recover each single mass as half the sum of two incident pair masses minus half the third pair mass. Each color has mass 1/5±450√ε.

Reweight each color uniformly to mass exactly 1/5. The total variation distance between the two vertex laws is at most 1125√ε. For a fixed profile in [0,1], its vertex mass shifts by at most that distance, and its unordered edge cost shifts by at most twice that distance by the product measure bound. Correcting its mass back to a half costs at most the distance again. Write η=10⁴√ε=10⁻⁶⁶. In the new vertex law, reusing E and β,

    |E−1/10| ≤ η,       β ≥ T−η.

## Recovering crossing degrees

For distinct colors i,j,k take all of i,j and half the weight of each vertex of k. The thirty trials have mean E/5, since a fixed edge receives mean endpoint product 1/5. None costs below β. Hence each cost is between T−η and T+35η. Within one triple, comparing two choices of the partial class shows that any two incident class-pair edge masses differ by at most 72η. All ten pair masses therefore differ pairwise by at most 144η, and each is within 145η of 1/100.

For v in class k let d_i(v) be its degree into class i≠k. Put g=d_i+d_j on k. The chosen half of k can be varied while keeping i,j full. Replace the constant fraction 1/2 by

    1/2 − [sign(g−mean_k g) − mean_k sign(g−mean_k g)]/4.

This saves exactly one quarter of the global-mass integral over k of |g−mean_k g|. Hence that integral is at most 144η. Recovering d_i from three pair sums gives integral deviation from its own mean at most 216η. Its mean differs from 1/20 by at most 725η. Since k has mass 1/5, we obtain the useful bound

    ∫_k |d_i−1/20| ≤ 361η.

In each color discard as possible roots those vertices for which some outside class-degree differs from 1/20 by more than 1/10000. The discarded mass per color is at most 4·361·10000η. Fix any color i and initialize S to all its undiscarded vertices, of mass at least 19/100.

## Finding the vertices to exchange

Initially the possible neighbors of S are in a set L of mass 4/5, the four other colors. Throughout, all neighbors of every vertex in S lie in L. For each v define h(v) as its neighbor mass in S divided by |S|, and put D={v:h(v)≥1/1000}. If |D|>9/25, take a subset B of D of mass 9/25, splitting twins if necessary.

This B has edge cost at least 0.0045. To see this, let b=|B|. The two complementary uniform half trials on B and its complement give

    e(B) ≥ 4β(1−b)²−E(1−2b).

Indeed the half supported on the complement has uniform fraction c=1/[2(1−b)]. Mix this trial with its complement using probabilities 1−c and c, respectively, to get cost c²e(B)+c(1−c)E. At b=9/25, T and 1/10 give 0.004768, and the η errors leave the stated lower bound.

Thus there is a vertex u in B of degree at least 1/40 into B. Replace S by its intersection with N(u), retaining at least 1/1000 of its mass. Remove N(u) from L: triangle-freeness forbids every edge from the new S to N(u). Since B lies in D⊆L, the mass of L falls by at least 1/40. After at most 18 restrictions it is at most 7/20, below 9/25. Hence we stop with |D|≤9/25 and

    |S| ≥ (19/100)·1000⁻¹⁸ > 10⁻⁵⁵.

The quantities h,D at stopping refer to the current S. Choose a color j≠i of largest D mass. In the three remaining colors R, the D mass is at most 27/100. Every vertex of S has degree between 0.1497 and 0.1503 into R. By averaging, ∫_R h≥0.1497. Off D the integrand is below 0.001. Cauchy–Schwarz gives

    ∫_R h² ≥ (0.1497−0.001)²/0.27 > 0.0818.

For x sampled uniformly in S write U=N(x)∩R. The mean over x of ∫_U h equals ∫_R h². Choose an x attaining at least 0.0818. Its U is independent, with mass between 0.1497 and 0.1503. Take i,j in full and a fraction t=0.1/|U| of U. This half costs at most T+3000η. In fact the full pair costs at most 1/100+145η, and summing the integral deviation bound over the three colors in R bounds |∫_U(d_i+d_j−1/10)| by 2166η.

The mean degree into the selected half from S is at least

    0.0499 + (0.1/0.1503)·0.0818 > 0.104.

The mean degree into the selection from U is at most 0.1+2166η/0.1497 < 0.1001. Transfer λ=min(|S|,0.04) mass uniformly from S to U. The capacity on U is at least 0.0497. The first-order saving exceeds 0.003λ. The quadratic cost of this transfer is nonpositive because S and U are each independent and their changes have opposite signs. Since λ>10⁻⁵⁵, the saving exceeds 3001η. We have constructed a half cheaper than T−η, contradicting the lower bound after reweighting. This proves the explicit interval, including the allowed coloring error.

The [rational checker](check_explicit_five_color_gap.py) verifies the numerical margins. It also performs the restriction and exchange on triangle-free graphs of orders 40 and 80, both at density 1/5. In each, one restriction suffices and the constructed half costs 89/5000 rather than the starting 1/50.
