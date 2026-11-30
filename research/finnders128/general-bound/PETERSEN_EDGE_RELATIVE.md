# A sharp edge-relative half bound for Petersen colourings

Every graph admitting a homomorphism to the Petersen graph has a half of cost at most **2/15 of its actual edge mass**. The coefficient is sharp. This includes arbitrary vertex weights, missing edges and nonnegative edge costs. More generally, for mass p between 0 and 1/2 the sharp coefficient is max(0, (4/3)(p−2/5)). A graph with normalized ordered edge density ρ that becomes Petersen-colourable upon deletion of Dn² edges therefore satisfies

    β ≤ ρ/15 + 13D/15.

In particular, when ρ≤3/10, the sparse-half conclusion tolerates deletion cost up to (3/10−ρ)/13. The absolute sparse-half conclusion on exact Petersen colourings also follows from the independence ratio of at least 2/5. The estimate here takes account of the actual edge costs, including after edges are omitted. [Independence-ratio result](https://arxiv.org/pdf/2104.09406)

## A distribution on halves of odd Kneser graphs

Let m=2k+1. The odd graph KG(m,k) has the k-subsets of an m-set as vertices and disjoint pairs as edges. Suppose a graph maps to it, and let Sᵢ be the union of the classes carrying symbol i. Each Sᵢ is independent. Write aᵢ for its mass and aᵢⱼ for the mass of Sᵢ ∩ Sⱼ, with total vertex mass one. For 0≤p≤1/2 there is a distribution on mass-p profiles with expected product on every edge at most

    [2k/(k+1)] max(0, p−k/m).

If p≤k/m, one star already has enough mass by averaging. Likewise, if any independent set has enough mass, take a profile entirely inside it. In the remaining case every star has positive gap gᵢ=p−aᵢ. The complement of Sᵢ ∪ Sⱼ is independent for i≠j, since any two k-sets on the remaining 2k−1 symbols intersect. Its mass is less than p, so Sᵢ ∪ Sⱼ has mass greater than 1−p≥p. Thus for every ordered i≠j we may take all of Sᵢ and the fraction qᵢⱼ=gᵢ/(aⱼ−aᵢⱼ) of Sⱼ outside Sᵢ.

Choose the ordered pair with probability proportional to 1/qᵢⱼ. For any edge with disjoint labels A,B, a nonzero product occurs exactly when i belongs to one label and j to the other. There are 2k² such ordered choices, each contributing the same weighted product. Their common normalizing denominator satisfies

    Σᵢ≠ⱼ 1/qᵢⱼ = Σᵢ k(1−aᵢ)/gᵢ
                 = km + k(1−p) Σᵢ 1/gᵢ
                 ≥ km + k(1−p)m²/(mp−k)
                 = km(k+1)/(mp−k).

Here every label outside Sᵢ contributes its k symbols to the inner sum, and Σgᵢ=mp−k. Dividing 2k² by this last bound proves the claim. A finite fractional profile can be rounded to floor(pn) vertices at no larger cost along two-coordinate transfers.

## Sharpness for the Petersen graph

Petersen is KG(5,2), on ten vertices and fifteen edges. A pairwise intersecting family of four distinct pairs on five symbols is a star. Indeed, if a family contains three pairs forming a triangle, no fourth distinct pair meets them all. Otherwise all pairs share a symbol. Hence the independence number is four. An outside pair sees exactly two members of a full four-star, and any five-set spans at least two edges. If it spanned only one, deleting an endpoint would give a four-star, whose missing endpoint then supplies at least two edges.

With uniform vertex masses and 2/5≤p≤1/2, put t=10p−4. Rounding an optimal profile gives four full vertices and one of weight t, allowing t=0 or 1 at the endpoints. Its cost is (1−t) times the cost of the four-set plus t times the cost of the five-set, and is therefore at least 2t in raw edge units. A four-star and any outside pair attain 2t. Division by fifteen gives the coefficient above. For k≥3 the argument gives an upper bound, with sharpness left open here.

## Colouring from a marked pentagon

There is a direct way to produce Petersen colourings. In a triangle-free graph with a fixed dominating induced pentagon h₀,…,h₄, label every vertex seeing two root neighbours by their unique common position on the pentagon. Label a vertex seeing only hᵢ by i on a second pentagon ordered by steps of two. Join the two pentagons by the matching of equal indices. This is the Petersen template.

All edges between two-neighbour vertices respect these labels by triangle-freeness. An edge between one two-neighbour vertex of type i and one singleton of type j either has j=i, is forbidden by their common root neighbour for j=i±1, or makes a square with a consecutive root edge for j=i±2. Two singleton endpoints of the same type cannot be adjacent. An edge between singleton types one step apart makes a square with the corresponding root edge. The two-step singleton edges respect the inner pentagon. In each of the violating squares both opposite pairs have distinct root-neighbour sets. For the mixed case the two-neighbour endpoint differs on the root from the opposite root vertex of type j, and the singleton sees only one root vertex. For the all-singleton case each singleton differs from its opposite root vertex.

Thus the labelling is a homomorphism whenever in every square at least one opposite pair has identical neighbourhoods. This includes all blow-ups of square-free triangle-free graphs admitting the stated dominating pentagon. More generally, even with undominated vertices, the number of edges touching undominated vertices plus the number of violating edges just described bounds the deletion cost for this explicit Petersen colouring. The edge-relative theorem then applies to the resulting spanning subgraph.
