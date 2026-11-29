# Two random independent sets and fractional colorings

Every triangle-free graph of fractional chromatic number at most four and ordered density ρ=2e(G)/n²≤1/5 has a half spanning at most n²/50 edges, rounding the size down. More generally suppose there is a random independent set whose vertex inclusion probabilities are all at least p, for 0≤p<1/2. The same conclusion holds when

    ρ ≤ min(1/5, (4/25)(1−p)⁴/(1−2p)²).

A fractional coloring of total weight k supplies inclusion probabilities at least 1/k by sampling its independent sets proportionally to their weights. Thin each selected vertex with its own probability to make its final inclusion probability exactly p. Its selected set stays independent. No independence between vertices within one draw is required. For p=1/4 the second density bound is 81/400=0.2025.

## Two deterministic inequalities

Measure vertex and edge masses in units of n and n², respectively. Let T=1/50 and assume every fractional half costs more than T. Otherwise rounding two fractional coordinates at a time gives the desired ordinary half. All independent sets have mass less than one half.

For any two disjoint independent sets A,B with internal edge mass j between them, take a half containing A, avoiding B, and uniformly filling a fraction z of the remainder, and also take its complement. Mix these two profiles with weights 1−z and z. Their expected cost is z(1−z)(ρ/2−j)≤(ρ/2−j)/4. Consequently j<ρ/2−4T. Any bipartite induced set S has two such shores. Under ρ≤1/5=10T, its edge mass is less than T. If its mass m were at least 1/2, selecting a half inside S would contradict failure. Thus every induced bipartite set has m<1/2.

For any set S of mass m<1/2 and internal edge mass j, put c=1/[2(1−m)]. Take one half by selecting fraction c of its complement, and take the complementary half as the second trial. If the complement has internal edge mass h, their costs are c²h and cj+(1−c)ρ/2−c(1−c)h. As functions of h one increases and the other decreases; their minimum is bounded by their intersection value c²j+c(1−c)ρ/2. Failure therefore implies

    j > 4T(1−m)² − (ρ/2)(1−2m).

## Averaging over independent sets

Draw two independent copies of the random independent set and let S be their union. It is bipartite, since overlapping vertices can be put on either shore. The mean mass of S is 2p−p². An edge has both endpoints in S with probability exactly 2p². Its endpoints cannot occur together in one draw, and the two possible assignments of endpoints to different draws are disjoint events. Thus E j=ρp². Average the preceding inequality and use convexity of (1−m)²:

    ρp² > 4T(1−p)⁴ − (ρ/2)(1−4p+2p²).

Rearranging gives ρ(1−2p)²>8T(1−p)⁴, the desired contradiction. The inequalities apply even to a rounded half when n is odd by the usual fractional-to-integral argument.

For example, at density 0.19 a counterexample must have fractional chromatic number greater than 40/9. Indeed p=9/40 gives (4/25)(1−p)⁴/(1−2p)²>0.19. A graph can have many ordinary colors while admitting fractional colorings of small total weight, so this criterion also covers graphs without an ordinary four-coloring.
