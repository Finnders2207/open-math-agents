# The two-fifths independence threshold for vertex-transitive graphs

There is an absolute ε>0 such that every finite vertex-transitive triangle-free graph G with independence number at least (2/5−ε)|V(G)| has a set of floor(|V(G)|/2) vertices spanning at most |V(G)|²/50 edges. This includes Cayley graphs of every finite group. The theorem does not require a lower bound on the degree. The proof gives an existence result for ε.

Razborov established the conclusion at independence ratio at least 2/5 and asked in Section 5 whether it extends to a fixed interval below 2/5 for all triangle-free graphs. The assertion above proves the vertex-transitive case of that question. [Razborov, Theorem 3.6 and Section 5](https://arxiv.org/pdf/2104.09406)

## Translates of a maximum independent set

Suppose there is a sequence of counterexamples with independence ratios tending to 2/5 from below. In each graph fix a maximum independent set I and a transitive automorphism group Γ. Use normalized mass and distance d(U,V)=|U△V|. Define

    H = {g in Γ : d(I,gI)<1/10}.

No translate has distance in [1/10,1/5] for sufficiently late indices. Otherwise along a subsequence the overlap |I∩gI|=|I|−d(I,gI)/2 would have a limit between 3/10 and 7/20. The [two-set theorem](TWO_LARGE_INDEPENDENT_SETS.md) would give a sparse half. The triangle inequality and invariance of d under automorphisms now give closure of H under products. Inverses preserve distance to I and the identity belongs to H. Thus H is a subgroup.

In fact the largest distance d(I,hI) for h in H tends to zero. Otherwise along a subsequence one of these distances would tend to a number in (0,1/10]. The overlap would tend to a number in [7/20,2/5), again excluded by the two-set theorem.

Distinct left cosets of H give translates of I at mutual distance at least 1/10. Their pairwise overlaps are at most |I|−1/20 < 2/5−1/20. The [packing consequence of the three-set theorem](THREE_LARGE_INDEPENDENT_SETS.md) with η=1/20 therefore bounds the index m=[Γ:H] by an absolute constant along the sequence.

## Recovering an exact independent set

For a vertex v let f(v) be the proportion of h∈H such that v belongs to hI. Set J={v:f(v)>1/2}. If v and w belonged to J and were adjacent, a uniformly sampled translate hI would contain both with positive probability by the union bound. Every such translate is independent, so J is independent. It is H-invariant by construction. Also

    |I△J| ≤ 2 mean_v |1_I(v)−f(v)| ≤ 2 max_{h in H} d(I,hI) → 0.

The mass of J tends to 2/5. Its translates indexed by the m left cosets of H form an invariant multiset. Transitivity means each vertex lies in the same integer number k of these translates. Double counting gives |J|=k/m. Since m stays bounded, these rational masses take values in a fixed finite set. Convergence to 2/5 forces |J|=2/5 for all sufficiently late indices. Razborov's independence bound now gives a sparse half, a contradiction.

The same argument applies if the transitive action is replaced by an action whose vertex-orbit masses are integer multiples of 1/q for a fixed q. The tolerance may then depend on q. Within each orbit O the coverage multiplicity is an integer k_O, so |J|=Σ_O |O|k_O/m has denominator dividing qm. The distance and coset arguments use only that Γ acts by automorphisms. In particular this includes actions with a fixed number of equally large vertex orbits.
