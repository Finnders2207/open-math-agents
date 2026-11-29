# Independently orienting complementary neighborhoods

Let X,Y be nonempty parts of a finite triangle-free graph, each vertex adjacent to precisely half of the opposite part. On **both** sides assume that each crossing neighborhood occurs as often as its complement. There is a set of n/2 vertices spanning at most **0.0199 n²** edges. The numbers of different neighborhoods, the part sizes and the internal degrees may vary.

Choose Y to be the larger part. Put x=|X|/n, b=1−x, p=2e(Y)/|Y|². Group the columns up to sign and denote the fractions in these groups by v_i, with Q=Σv_i². Within Y an edge needs opposite columns, hence p≤Q/2. The neighborhood omission in [UNBALANCED.md](UNBALANCED.md) gives normalized half cost β≤xb p/2≤xb Q/4.

Independently choose one orientation ε_i of each Y group with fair signs. The selected set is independent and has exactly |Y|/2 vertices. Group X by its row types up to sign, of relative masses w_j. Choose the cheaper orientation in each X group. These choices are independent sets by the same disjoint-neighborhood observation, and together have exactly |X|/2 vertices. If s_ji is the crossing sign of two representatives, the resulting normalized crossing cost is

    (xb/8) [1 − Σ_j w_j |Σ_i v_i s_ji ε_i|].

For every j the signed sum has the same distribution as Z=Σ_i v_i ε_i. We have E Z²=Q and E Z⁴=3Q²−2Σv_i⁴. Jensen applied to the random value v_i with probability v_i gives Σv_i⁴≥Q³. Hölder gives E|Z|≥(E Z²)^(3/2)/(E Z⁴)^(1/2)≥sqrt(Q/(3−2Q)). Consequently

    β ≤ xb min{Q/4, (1−sqrt(Q/(3−2Q)))/8}.

For Q≤199/625 the first term gives β≤199/10000 because xb≤1/4. For larger Q the second term is decreasing and at 199/625 already gives strictly less than 199/10000: its square-root term exceeds 227/625. This proves the bound.
