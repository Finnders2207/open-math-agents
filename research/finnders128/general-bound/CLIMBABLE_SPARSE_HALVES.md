# Sparse halves for every weighting of a climbable graph

Start with a complete bipartite graph on indexed vertices aᵢ and bⱼ, and subdivide each diagonal edge aᵢbᵢ once by cᵢ. Every graph admitting a homomorphism to an induced subgraph of one of these hosts has a sparse half. Class masses may be arbitrary, the number of indices is unrestricted, and any allowed edges may be omitted. These are the climbable hosts in the structure theorem of Chudnovsky, Seymour, Spirkl and Zhong. [Definition](https://web.math.princeton.edu/~pds/papers/P6/paper.pdf)

More precisely, let α be the independence ratio of the input graph and β its minimum unordered fractional half cost divided by n². For α≤2/5 the result gives **β≤α²/8**. For α≥2/5 the usual independent-set completion gives β≤1/50, strictly below the target when α>2/5. The unique fractional equality graph in the climbable family is a balanced pentagon blow-up, up to empty classes and splitting twins. [Razborov, Theorem 3.6 and Corollary 3.7](https://arxiv.org/pdf/2104.09406)

## Three independent sets around each subdivision

Let xᵢ,yᵢ,zᵢ be the total masses of vertices mapped to aᵢ,bᵢ,cᵢ; missing labels have zero mass. Let X,Y,Z be their three respective totals and sᵢ=xᵢ+yᵢ. Each of the three parts is independent, so X,Y,Z≤α. For every i there are three further independent sets with masses

    X−xᵢ+zᵢ,       Y−yᵢ+zᵢ,       Z−zᵢ+sᵢ.

The third set contains both diagonal endpoints and all subdivision classes except i. Adding these inequalities gives 1+zᵢ≤3α. The third one alone gives sᵢ≤α−Z+zᵢ. In particular when α≤2/5,

    zᵢ ≤ 3α−1 ≤ α/2.

Consequently the joint edge mass from the subdivision part to both other parts is at most

    Σᵢ zᵢsᵢ ≤ Z(α−Z)+Σᵢ zᵢ² ≤ α²/2.                    (1)

For Z≤α/2, use Σzᵢ²≤Z². For α/2≤Z≤α, concentrating the total mass as much as the cap α/2 permits gives Σzᵢ²≤(α/2)²+(Z−α/2)². This follows by transferring from a smaller positive coordinate into a larger unsaturated coordinate. Substitution yields (1).

In this case X,Y<1/2 and Z>0. Put p=(1/2−X)/Z. Use the half consisting of the entire a-side and fraction p on every subdivision class, or the half consisting of the entire b-side and fraction 1−p there. Choose them with probabilities 1−p and p. No a-to-b edge is ever selected. The expected cost is at most p(1−p)Σzᵢsᵢ≤α²/8. Pairwise rounding gives the ordinary floor-sized half. This proves the theorem.

## Equality and perturbation

Equality at the target requires α=2/5, X=Y, and equality in (1). Either exactly one subdivision class is occupied, with mass 1/5, or two are occupied with masses 1/5 and Z−1/5>0. This follows from the equality cases of the cap calculation in (1). To check equality it suffices first to complete all allowed edges: the completion also has β≤1/50 and must attain the same value, so its own independence ratio is exactly 2/5.

If two subdivision classes are occupied, both displayed halves must minimize cost. Moving a little subdivision occupancy between them in the a-half forces their xᵢ to be equal, because the subdivision classes are independent and p=1/2 is interior. The b-half likewise forces their yᵢ to be equal. Thus both sᵢ are equal, and equality in sᵢ≤α−Z+zᵢ forces the two zᵢ to be equal. Both are 1/5, so Z=2/5 and each sᵢ=1/5. At least one inactive endpoint class has positive mass, since the total endpoint mass is 3/5. Adding it to all the subdivision vertices gives an independent set larger than 2/5, a contradiction.

With one occupied subdivision class, Z=1/5 and X=Y=2/5. The three independent-set inequalities force x₁=y₁=1/5 for the occupied index. The other a-classes and b-classes each have mass 1/5. Together these five parts map into a balanced pentagon. Every edge rectangle of the full balanced pentagon occurs at positive weight in one optimum half by edge-transitivity. Thus any positive missing edge mass gives a strictly cheaper half, proving the equality assertion also for the original graph.

Some absolute ε>0 permits adding εn² edges to any graph mapping to a climbable host, provided the resulting graph is triangle-free. Indeed in a putative counterexample sequence deleting o(n²) edges yields F with β(F)≥1/50−o(1). The α²/8 bound forces α(F)≥2/5−o(1), including when the independence ratios exceed 2/5 already. The resulting large vertex sets span o(n²) edges in the original graphs. The earlier marked-set lemma gives an exact sparse half, a contradiction. [Large sparse marked sets](APPROXIMATE_THREE_COLOURS.md)
