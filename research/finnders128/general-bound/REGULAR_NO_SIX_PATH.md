# Sparse halves in regular triangle-free graphs without an induced six-vertex path

**Every regular triangle-free graph with no induced six-vertex path has a set of floor(n/2) vertices spanning at most n²/50 edges.** This holds at all degrees. The proof gives the fractional version as well. At degree 3n/10 a connected graph in this class either maps to the eight-vertex Andrásfai graph or is a balanced Petersen blow-up.

For a related forbidden configuration, the regular four-chromatic triangle-free graphs with no induced disjoint union of an edge and a four-vertex path have precisely six connected types up to a common blow-up factor. Their exact fractional half costs appear below.

## Removing twins and applying the structural theorem

Use vertex masses of sum one and unordered edge mass in units of n². Write β for the minimum edge cost of vertex occupancies of mass 1/2. A two-coordinate transfer makes the cost affine or concave, so minimization requires at most one partial class. In an ordinary graph, rounding a final fraction down proves the floor-sized conclusion. It suffices to treat connected components: take a fractional half in each; if component masses are sᵢ their cost contributions scale by sᵢ² and Σsᵢ²≤1.

Collapse vertices with identical open neighbourhoods, giving each class its population mass. Distinct classes are complete or anticomplete to one another, so this preserves weighted degrees and β exactly. Choosing one representative from each class gives an induced subgraph. In a positive weighted regular quotient no distinct vertices have comparable open neighbourhoods: a proper inclusion would force strict inequality of the two degrees. Equality would mean the classes were twins already.

Apply Chudnovsky, Seymour, Spirkl and Zhong, Theorem 1.1, to the resulting connected triangle-free, induced-P₆-free graph without twins. Its outcomes are an induced subgraph of Clebsch, a climbable graph, a V₈-expansion, or a nontrivial simplicial homogeneous pair. The last outcome is impossible. For such a pair of independent sets A,B with an edge between them, every exterior vertex is complete or anticomplete to each set. Write C for outside neighbours of A and D for outside neighbours of B. They are disjoint and C is complete to D by the simplicial condition. If c belongs to C then N(b)⊆A∪D⊆N(c) for every b in B. If d belongs to D the symmetric inclusion holds for every a in A. At least one of C,D is nonempty by connectedness. Either case contradicts incomparability. [Structural theorem and definitions, Sections 1 and 3](https://web.math.princeton.edu/~pds/papers/P6/paper.pdf)

Here V₈ is the eight-cycle with antipodal chords, equivalently the Andrásfai graph F₃ (multiply labels modulo eight by three to change steps ±1,4 to ±3,4). Every V₈-expansion maps to V₈ by collapsing each substituted bipartite pair back to its host edge. Theorem 1.2 of Bedenknecht, Mota, Reiher and Schacht proves the sparse-half bound for every graph mapping to an Andrásfai graph. The fractional assertion follows by doubling a finite graph before applying their result, or by rational blow-up for class weights. [Andrásfai sparse-half theorem](https://arxiv.org/pdf/1609.05712)

## The climbable case has at most two active subdivisions

The host consists of a complete bipartite graph on two indexed sides aᵢ,bⱼ, with each diagonal edge aᵢbᵢ subdivided by cᵢ. An induced subgraph may omit vertices of any type. In a connected incomparable graph with more than two vertices, every included cᵢ has both its neighbours. A degree-one vertex would have its neighbourhood contained in that of any other neighbour of its neighbour. The two-vertex case is bipartite.

Let X,Y be the total a- and b-masses. At each included cᵢ write xᵢ,yᵢ,zᵢ for the three positive masses, and d for common normalized degree. Regularity at these three vertices gives

    xᵢ+yᵢ = d,      Y−yᵢ+zᵢ = d,      X−xᵢ+zᵢ = d.

Hence X+Y=3d−2zᵢ<3d. Each included subdivision vertex uses its own d mass of distinct endpoints. There are at most two. If there are none, the graph is bipartite.

Map the at most two active triples to positions (a₁,b₁,c₁,a₂,b₂,c₂) and all remaining a- and b-vertices to two further positions A*,B*. The resulting eight-position template has edges a₁b₂,a₂b₁, each cᵢaᵢ,cᵢbᵢ, each aᵢB*,A*bᵢ, and A*B*. In the indicated order a homomorphism into V₈ has labels (0,2,1,6,4,5,3,7). This concludes the climbable case.

The same argument gives a useful statement without regularity. Every graph of minimum degree at least 4n/15 that maps to a climbable graph has a sparse half. Use the actual label masses in a climbable host. If at least three subdivision labels occur, their three disjoint endpoint pairs each have mass at least 4/15. Hence X+Y≥4/5, and at least one of the independent a- and b-sides has mass at least 2/5. Razborov's independent-set theorem finishes this case. With at most two active labels the explicit V₈ map above still works. A separate irregular argument treats the full Clebsch support at minimum degree 3n/10. [Independent-set theorem](https://arxiv.org/pdf/2104.09406) · [Clebsch calculation](CLEBSCH_SURJECTIVE_HALVES.md)

## Exact finite calculation inside Clebsch

Represent the Clebsch vertices by the sixteen even five-bit strings, joining pairs at Hamming distance four. For any induced support S let A be its unnormalized adjacency matrix. Regular positive vertex masses w with degree d>0 correspond exactly to positive solutions of Ax=1: set x=w/d, d=1/Σx. The checker enumerates all 65,535 nonempty supports up to translations by even strings and coordinate permutations. It checks that the generators preserve edges and that the 150 enumerated orbits cover all supports. Supports with comparable neighbourhoods can be discarded after the twin reduction.

Exact rational row reduction leaves 18 supports up to symmetry with a unique positive solution, plus three consistent singular systems. For each isolated solution the checker clears the denominators of x and enumerates every full-set mask and remaining pivot, independently obtaining the exact fractional cost. Only the uniform pentagon and uniform Petersen supports reach β=1/50 among these 18. Their support masks are 0x358 and 0x177e. Of the other cases below degree 5/16, all are bipartite. The six four-chromatic supports are as follows; the masks use increasing integer order of the even strings.

| Support mask | Classes | d | Exact β |
|---|---:|---:|---:|
| 0x3ded | 11 | 10/29 | 15/841 |
| 0x3def | 12 | 13/38 | 11/722 |
| 0x3dff | 13 | 16/47 | 39/2209 |
| 0x7eff | 14 | 11/34 | 9/578 |
| 0x7fff | 15 | 8/25 | 11/625 |
| 0xffff | 16 | 5/16 | 1/64 |

The first singular support 0x776 maps into V₈. The solution line on 0x17bc has an identically zero coordinate and gives no positive solution. On the last support 0x3ffc all solutions have degree 1/3. Six normalized masses equal (1−t)/6 and six equal t/6, for 0<t<1. The following half costs are achieved on successive intervals:

    [0,1/3]: t(1−t)/12       [1/3,1/2]: (1−t)/36
    [1/2,2/3]: t/36          [2/3,1]: t(1−t)/12.

All four expressions are at most 1/54. Corresponding full-set masks in local vertex order are 1365,55,63,1365, with zero-based partial vertices 3 and 8 in the two middle intervals. The checker verifies feasibility at both endpoints of each interval, which suffices for affine capacities and occupancies. It identifies each quadratic cost by three rational evaluations. This finishes the finite reduction. [Standalone checker](check_regular_p6.py)

For the related edge-plus-path exclusion, the structural theorem for this class (Theorem 3) gives a Clebsch induced subgraph whenever the connected triangle-free graph is incomparable and fails to be three-colourable. The same enumeration therefore gives exactly the six four-chromatic cases in the table. Conversely, outside the two neighbourhoods of any Clebsch edge the induced graph is three disjoint edges, so no induced edge-plus-four-vertex-path occurs there. The excluded graph has no false twins and hence cannot be created by blowing up independent vertex classes. This proves that every listed type is realized. [Structural theorem for the edge-plus-path exclusion](https://arxiv.org/pdf/2509.14135)

## A single finite template for arbitrary degrees

The entire triangle-free induced-P₆-free case, with no regularity assumption, is equivalent to checking **all vertex weightings of the sixteen-vertex Clebsch graph**. The independent-set argument now settles every climbable host, even with arbitrary weights. [Climbable sparse-half theorem](CLIMBABLE_SPARSE_HALVES.md)

To prove the reduction, take a weighted counterexample with the fewest positive positions. It is connected by the component argument. No distinct nonadjacent u,v have N(u)⊆N(v): mapping u to v and adding its mass gives an induced graph on fewer positions with β at least as large, since the pullback of any half has at most its image cost. The simplicial-pair case is therefore excluded exactly as above. A V₈-expansion is settled by its Andrásfai homomorphism, and the climbable theorem rules out the other infinite family. The remaining induced Clebsch support is a weighting of the full graph with zeros allowed.

Conversely, Clebsch itself is induced-P₆-free: in a putative path on six vertices, choose its first edge. The last three vertices would form a three-vertex path outside its two neighbourhoods, which induce a matching. The forbidden path has no false twins, so blowing up the Clebsch vertices preserves its exclusion. Rational weights can be realized by blowing up classes, and strict violations persist under rational approximation and doubling to even order. This proves the equivalence for ordinary finite graphs as well.

For the three-colourable subclass the reduction gives just [two twelve-vertex templates](THREE_COLOUR_CLEBSCH.md). The same note proves a quantitative sparse-half result on one of them using an antipodal-pair inequality for weighted six-cycles.

On the sixteen-label target, any weighting invariant under a nonzero translation satisfies the conjecture. The exact optima under the two translation types are 1/64 and 1/54. A quantitative transfer also covers nearby asymmetric weights. [Translation proof and certificate](CLEBSCH_TRANSLATIONS.md)
