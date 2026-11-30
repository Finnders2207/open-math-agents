# Sparse halves from induced matchings and odd-cycle colourings

Use vertex mass one, edge mass e/n², ordered edge density ρ = 2e/n² and normalized maximum degree Δ. Let β be the minimum of the unordered edge cost over vertex profiles in [0,1] of mean 1/2. Transferring mass between two fractional coordinates makes this cost concave along the transfer. Rounding down a final fraction gives a floor-sized set of at most the same cost.

Write M for the probability that four independently sampled vertices x,y,u,v induce exactly the two specified edges xy,uv. Write P for the labelled homomorphism density of the pentagon and t(P₄), t(C₄) for the three-edge path and the square. In every triangle-free graph,

    M = ρ² − 4t(P₄) + 2t(C₄).

Indeed, in an ordered pair of edges, any one of the four additional cross edges specifies a three-edge path. Two cross edges can coexist only if they are disjoint, when they specify a square. The identity includes repeated sampled positions.

**Four-vertex sufficient condition.** For 0 < ρ < 2/5, a triangle-free graph has a sparse half whenever

    M ≤ ρ(2/5 − ρ) / [11000(1 − 2ρ)].

In addition, some absolute positive lower bound on M is necessary for a counterexample at any density. The proof gives an explicit estimate on how many edges must be deleted to map a graph into the pentagon. A separate analytic estimate uses the same induced matchings to improve the two-neighbourhood bound, including on graphs far from a pentagon. [Residual estimate](RESIDUAL_BALANCED_CUTS.md)

## A sharp edge-relative bound for every odd-cycle colouring

Let a graph map homomorphically into an odd cycle of length m = 2k+1 ≥ 3. It has a fractional half of cost at most **1/(2m) of its total edge mass**. There is a distribution on fractional halves such that the expected product of the weights on each edge is at most 1/(2m). The statement allows arbitrary class sizes, missing edges and nonnegative edge costs.

Index the classes modulo m, with masses wᵢ. Let Aᵢ consist of the k alternating classes i,i+2,…,i+2k−2. If any Aᵢ has mass at least one half, use an independent half. Otherwise put gᵢ = 1/2 − mass(Aᵢ) > 0. The two disjoint alternating sets Aᵢ,Aᵢ₊₁ cover all classes except i−1, so wᵢ₋₁ = gᵢ+gᵢ₊₁. Take all of Aᵢ and the fraction qᵢ = gᵢ/(gᵢ+gᵢ₊₁) of class i−1. The only edges used join i−1 to i. Choosing index i with probability proportional to 1/qᵢ gives the same expected product on every allowed edge. The reciprocal is

    Σᵢ 1/qᵢ = m + Σᵢ gᵢ₊₁/gᵢ ≥ 2m

by arithmetic-geometric mean. The complete cycle with equal class masses attains the coefficient. Rounding class occupancies gives k full classes and one half class, which costs at least half a rectangle since the independence number is k. Taking an alternating k-set realizes that cost. The known absolute bound for odd-cycle blow-ups concerns the normalization by n². The estimate here uses the actual edge weights. [Bedenknecht, Mota, Reiher and Schacht](https://www.math.uni-hamburg.de/home/schacht/2019/Andrasfai.pdf)

More generally, for every required mass p≤1/2 the sharp edge-relative coefficient is max(0,p−k/m). The alternating classes have mean mass k/m, so one suffices when p≤k/m. Otherwise exclude the easy independent case and take gᵢ=p−mass(Aᵢ)>0. The extra class now has mass gᵢ+gᵢ₊₁+1−2p, which suffices to fill the deficit gᵢ. The same reciprocal sum is at least 2m+(1−2p)m²/(mp−k)=m/(mp−k), using Σgᵢ=mp−k and the arithmetic-harmonic mean inequality. In the uniform complete cycle, class rounding gives k full classes and a fraction mp−k of one more. The independence number k forces edge cost at least that fraction of a full rectangle, and the displayed construction realizes it.

For m=5, if deleting Dn² edges makes G pentagon-colourable then

    β ≤ ρ/20 + 9D/10.                                      (1)

The good edges contribute at most one tenth of their mass, and the deleted edges at most their full mass. All statements extend to graphs with vertex weights by blow-up and continuity.

## Two explicit deletion bounds

For an ordered root edge xy take A=N(x), B=N(y) and U outside both. The first two sets are disjoint and independent. Delete edges internal to U. Assign each z in U to the shore A or B where it has fewer neighbours and delete those incident edges to that shore. With d_A,d_B normalized by the original order, the second deletion costs at most ∫_U √(d_A d_B). Averaging the first deletion over uniform ordered edges gives M/(2ρ). Averaging ∫_U d_A d_B gives P/ρ since the choices describe the pentagon x,y,b,z,a. The average mass of U is 1−2 E[d²]/ρ ≤ 1−2ρ. Cauchy–Schwarz across roots and vertices gives a bipartite deletion of cost at most

    D₂ ≤ M/(2ρ) + √[(1−2ρ)P/ρ].                            (2)

A bipartite graph has an independent half, so this also bounds β.

For a second deletion assume P>0 and sample an ordered pentagon h₀,…,h₄. It is simple in a triangle-free graph. Each vertex sees zero, one or two root positions. Those seeing two receive the unique pentagon label between their two nonconsecutive root neighbours. Adjacent two-neighbour vertices receive consecutive labels, since any two other labels share a root neighbour, including the case of equal labels.

Call the singleton mass s. Before division by P, its expected contribution is at most 5Δ²M/4. Indeed if v sees only hᵢ, the four vertices v,hᵢ,hᵢ₊₂,hᵢ₊₃ induce the specified matching. The two remaining root vertices must lie in N(hᵢ) ∩ N(hᵢ₊₂) and N(hᵢ) ∩ N(hᵢ₊₃). These sets are disjoint because hᵢ₊₂ and hᵢ₊₃ are adjacent. Their masses have product at most Δ²/4. Summing over the five possible indices proves the count. The incident edge mass of singleton vertices is at most Δs.

For edges incident to a zero-neighbour vertex, orient such an edge uv with u seeing no root. At least one of the five root edges has both endpoints outside N(v), since v sees at most two root vertices. This gives a specified induced matching with uv. Each marked root edge extends to a labelled pentagon in normalized mass at most Δ³ by choosing three consecutive neighbours around the other side of the cycle. The unconditioned total incident edge mass is thus at most 5Δ³M. Counting both orientations of an edge with two zero-neighbour endpoints only enlarges the bound.

Give every zero- or one-neighbour vertex an independent uniform random pentagon label. Each edge touching these vertices now violates the homomorphism rule with probability 3/5. Combining the two counts yields

    D₅ ≤ (15/4) Δ³ M/P,       β ≤ ρ/20 + (27/8) Δ³ M/P.   (3)

## Consequences for a possible counterexample

Every counterexample has Δ<2/5, since any open neighbourhood is independent and independence ratio at least 2/5 gives the sharp bound by Razborov. It also has ρ>4/25 by the uniform half. Equations (1)–(3), with m₀=M/ρ, give

    M > (25/108)(2/5−ρ) P,
    P/ρ > (1/50−m₀/2)²/(1−2ρ)     whenever m₀ < 1/25.

The second strict inequality follows from β>1/50 and (2), and it ensures P>0 whenever it is used in the first. To check the claimed numerical condition, set b = (2/5−ρ)/[11000(1−2ρ)] ≤ 1/27500. If m₀≤b, combining the inequalities gives m₀ > b (11000/10800)(1−25b)² > b, a contradiction. At densities sufficiently close to 2/5 the theorem of Norin and Yepremyan gives the sparse half directly. On the remaining closed density interval starting at 4/25 the explicit lower bound for M has positive minimum. This proves the absolute obstruction too. [Razborov, Theorem 3.6 and Corollary 3.7](https://arxiv.org/pdf/2104.09406) · [Norin and Yepremyan, Theorem 1.2](https://arxiv.org/pdf/1311.5818)

The deletion estimates also give a structural conclusion without a density hypothesis. With 0<M≤1 put h=M^(1/4). If ρ≤h, delete all edges. Otherwise, when P≤ρh², (2) gives D₂≤h+h³/2. Bipartite graphs map to an edge of C₅. When P>ρh², (3) with Δ≤1 gives D₅≤15h/4. Thus deleting at most (15/4) M^(1/4)n² edges always gives a pentagon-colourable graph. At M=0 use (2) if P=0 and (3) otherwise. The classical exact zero case is studied by Chung, Gyárfás, Tuza and Trotter. [Original structural result](https://www.renyi.hu/~gyarfas/Cikkek/48_ChungGyarfasTuzaTrotter_TheMaximumNumberOfEdgesIn2K2FreeGraphsOfBoundedDegree.pdf)
