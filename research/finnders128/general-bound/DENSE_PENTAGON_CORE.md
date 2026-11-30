# Finding a pentagon core from the density deficit

Suppose G is triangle-free, has independence ratio below 2/5 and has edge density e(G)/n²=1/5−δ, where 0<δ≤1/600. There is a pentagon whose two-neighbour classes together contain all but at most Rn vertices, with

    R = (5/4)[1/25+δ−sqrt((1/25+δ)²−16δ/25)].

In particular deleting fewer than n/50 vertices makes G homomorphic to a pentagon. This structural conclusion uses only the degree and edge counts in the [maximum-degree pentagon argument](DENSE_PENTAGON_BOOTSTRAP.md). It does not need a finite sparse-half certificate.

That argument gives a pentagon with minimum sum r of normalized degree deficits and r≤50δ, using 2/5−10δ>23/70. Its two-neighbour classes omit mass z≤r. Writing p=1/5−r, their missing permitted edge mass is at most z²+δ, and sampling a transversal gives F(r)≤0 for

    F(u) = u(1/25−2u/5+δ)−2δ/5.

The polynomial satisfies F(0)<0 and F(50δ)=δ(8/5−950δ)>0 throughout the stated range. Hence its smaller root is R and r≤R. Also F(1/50)=2/3125−19δ/50>0, so R<1/50. All five class masses lie in [1/5−z,1/5+z]. The upper bound follows because each nonconsecutive pair is independent. As δ tends to zero the bound is R=10δ+O(δ²). Thus the deleted mass decreases linearly in the density deficit, while the actual missing permitted edge mass on the core is at most δ+R². At δ=0 the assumption of independence ratio below 2/5 is impossible by the mean degree alone.
