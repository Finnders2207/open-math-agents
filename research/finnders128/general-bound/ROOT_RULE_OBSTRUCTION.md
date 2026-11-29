# Why more independent roots alone cannot prove the sparse-half bound

Let G be regular and triangle-free, with normalized degree r=deg(v)/n and 0<r<1/2. Sample any number k of independent uniform roots, with replacement. At every vertex use the same function f from its k adjacency bits to a selection fraction in [0,1]. The function is chosen before seeing the roots. If the expected selected mass is 1/2, the expected number of selected edges, in units of n², is at least

    r(1−2r)/[8(1−r)].

In particular this lower bound exceeds 1/50 for

    (29−sqrt(41))/100 < r < (29+sqrt(41))/100.

It applies to every number of roots and every choice of Boolean or fractional function in this model. It also applies to random mixtures of such functions chosen independently of the roots when the overall mean selected mass is 1/2. A proof using a particularly favorable outcome, the adjacencies between the roots, or their realized class sizes can use additional information beyond this expectation.

## Proof

Take a uniform oriented edge uv. For one root the pair (X,Y) of its adjacency bits at u,v has probabilities r,r,1−2r for (1,0),(0,1),(0,0), respectively. Adjacent vertices have disjoint neighborhoods. These probabilities are the same on every edge by regularity. For k independent roots the pairs have the corresponding product law.

For a single bit set b(x)=(x−r)/sqrt(r(1−r)). Then E b(X)=0, E b(X)²=1 and E b(X)b(Y)=−q, where q=r/(1−r). Products of b over coordinate subsets S form an orthonormal basis under the Bernoulli product law of X. If f has coefficients c_S in this basis, independence of the root pairs gives

    E[f(X)f(Y)] = Σ_S (−q)^|S| c_S²
                 ≥ m² − q Var(f(X)),     m=E f(X).

Every nonconstant eigenvalue is at least −q. Since 0≤f≤1, the right side is at least (1+q)m²−qm. This expression is convex in m, so mixing independent choices of the readout obeys the same bound at the overall mean. At m=1/2, multiply by r/2, the edge count divided by n². The result exceeds 1/50 precisely when 50r²−29r+4<0, giving the claimed interval.

For example take the Petersen graph, or any uniform blow-up, with r=3/10. The lower bound is 3/140, strictly above 1/50. There is a half attaining 1/50: label the ten vertices by the two-element subsets of a five-element set, with adjacency meaning disjointness. Choose the four pairs containing 1, and the pair {2,3}. Exactly two edges are selected. Thus the obstruction already appears on a small concrete graph with an explicit optimal-target half.

The [finite check](check_root_rule_obstruction.py) enumerates every Boolean rule on three roots at three densities. It evaluates the joint law directly, checks the bound at the actual marginal, and verifies the Petersen example.
