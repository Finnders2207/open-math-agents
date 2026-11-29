# The sharp bound for every sufficiently unbalanced half-biregular cut

Let X,Y partition a triangle-free graph into nonempty parts. Assume every vertex sees exactly half of the opposite part and let |X|≤|Y|. There is a set of floor(n/2) vertices spanning at most **|X||Y|/12** edges. This proves the conjectured **n²/50** bound whenever |X|≤2n/5, with arbitrary degrees inside either part. For all part sizes it gives at most n²/48.

Put x=|X|/n, b=1−x, c=1/(2b), and let p be the ordered edge density inside Y, so e(Y)=p|Y|²/2. Write β for the minimum normalized fractional half cost.

First select a uniform root from X. Its Y-neighborhood is an independent set of size |Y|/2. Omit fraction 2(1−c) of each vertex in that neighborhood and retain the rest of Y, selecting nothing in X. This has exactly mass n/2. Each vertex of Y has expected omission 1−c, since it sees half of X. The omitted profile has no internal edges. Each Y-edge therefore has expected retained product 1−2(1−c)=2c−1. Thus

    β ≤ (2c−1)e(Y)/n² = xb p/2.

Second, use the row and column sign classes of the crossing adjacency matrix as in BALANCED.md. They always give independent halves of each part, whether or not the two parts have equal size. For a fixed column root y, some pair of signs and row root gives a half costing at most xb(1−E_z[ρ(y,z)²])/8. Here ρ is the normalized inner product of sign columns. Group the columns up to sign, writing v_i for their masses in Y. Averaging over y, the squared correlation is at least Σv_i² because each same-type pair contributes one. The triangle-free condition forces each Y-edge to run between the two opposite columns of one type, and hence p≤Σv_i²/2. It follows that

    β ≤ xb(1−2p)/8.

For p≤1/6 the first expression is at most xb/12, and for p≥1/6 the second is at most xb/12. Rounding the fractional half gives the assertion. Since x(1−x)≤6/25 when x≤2/5, this proves the sharp conjectured coefficient in that range. BALANCED.md separately handles x=1/2 with the full coefficient 1/50.

The coefficient at x=2/5 is attained by the Petersen graph. In its disjoint-pairs model, take for X the four two-element subsets of {0,1,2,3,4} containing 0, and for Y the other six. Every X vertex has three neighbors in Y, every Y vertex two neighbors in X, and the cheapest five-vertex set spans two edges.
