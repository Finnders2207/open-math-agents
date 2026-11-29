# Deleting vertices from a triangle-free graph

Normalize vertex mass to one, and measure unordered edges in units of the square of the total mass. Write E=d/2 for the total edge mass. Vertex classes may be split into independent copies of the same vertex. Write T=1/50.

## A density-sensitive deletion bound

For 0≤p≤1/2 satisfying

    (2−3d)p² ≤ 2(1−2p)d²,

there is a set of mass 1−p with internal edge mass at most (1−2p)E. In an ordinary n-vertex graph the set can be rounded down to floor((1−p)n) vertices. In a regular graph the edge bound is sharp whenever the inequality holds and p≤d. For example, a balanced complete bipartite graph attains it for every admissible p, as a fractional selection. The sufficient range of p for arbitrary irregular graphs could be wider.

This is a direct discriminant version of the two neighborhood profiles in [the earlier omission lemma](RESULT.md). The degree-variance and sorting refinements in [the earlier analysis](DEGREE_EXCESS.md) also apply. The iteration below uses the elementary discriminant condition alone.

**Proof.** The cases p=0 and d=0 are immediate. Choose a vertex y according to vertex mass, write b for its degree by mass, and let L be the sum of the degrees over its neighborhood, weighted by vertex mass. Because the neighborhood is independent, L counts exactly the edges incident with it. Double counting gives mean b=d and mean L=mean b².

If b≥p, delete a p/b fraction of the neighborhood, covering pL/b edges. Failure of the conclusion implies L<db. If b<p, delete the whole neighborhood and thin its complement uniformly to mass 1−p. The retained edge mass is ((1−p)/(1−b))²(E−L). Failure now gives

    L < db + d(p−b)(p+b−2pb)/(2(1−p)²).

As a polynomial in b, the difference 2(1−p)²(b−d)²−d(p−b)(p+b−2pb) has positive leading coefficient and discriminant

    4(1−p)²d[(2−3d)p²−2(1−2p)d²].

Thus L<db+(b−d)² in both cases. Averaging gives mean L<mean b², a contradiction. In a regular graph, deleting mass p covers at most pd edges by summing degrees, and that bound is achieved by deleting from one neighborhood when p≤d. For finite unweighted rounding, move fractional mass between two fractional vertices until one becomes integral. The edge objective along the transfer is concave, so some endpoint has no greater cost. Round the final fractional vertex down.

## Iterating the bound on arbitrary induced sets

Suppose every fractional half costs more than T. Let B(m) be a strict lower bound on the ordered internal density of every induced set of mass m≥1/2, in its own units. Uniform thinning transfers that same bound to all larger masses, since a proportional thinning preserves density. Start at m=1/2 with B(m)=8T. Given a bound b at m and r=m/(1−p)≤1, assume p satisfies the deletion inequality with density b. The inequality persists for every larger density, since its left side decreases and its right side increases. Any r-set of density d therefore contains an m-set costing at most (1−2p)dr²/2 in global units. Every such m-set costs more than bm²/2. This proves

    B(r) = b(1−p)²/(1−2p),       j(r) > bm²r/[2(2m−r)].

The argument works for any intermediate r as well. The first interval has p≤19/125 and r≤125/212. Throughout it j(r)>Tr/(1−r), even for a cut whose larger side has no prescribed coloring. On each succeeding interval choose the largest admissible thousandth of deletion and stop at total mass one.

| End mass, rounded | Deletion proportion | Density lower bound at end, rounded |
|---|---|---|
| 0.589623 | 0.152 | 0.165311 |
| 0.699434 | 0.157 | 0.171251 |
| 0.835644 | 0.163 | 0.178002 |
| 1 | 6146323/37396323 | 0.185165 |

The last row yields a short independent proof through density 0.18516. The existing flag certificate reaches 0.193 for the whole graph. The bounds on every induced set give additional information to a search at higher densities.

## Complementary half

Write r=1/2+h, c=1/(2r), E=ρ/2. Let J be the larger side's internal edge mass, I the smaller side's, and G the saving guaranteed by the fixed-marginal partition trial and its complement, in global edge units. The complement contains all of the smaller side and a fraction 1−c of the larger side. Its expected cost is at most

    I+(1−c)(E−I−J)+(1−c)²J−G.

Thus I>2r(T+G)−2hE+(h/r)J. In particular each improvement to the lower bound on J also improves the lower bound on I by a factor h/r. This use of the complementary partition requires uniform marginals only for the earlier equitable-partition trial.

In the notation of RECURSIVE_PARTITIONS.md, take P=16r²G and D=4(j(r)−4r²T). The larger-side gain in twice the right-hand side of its one-sided cut inequality is max(P,D). The smaller-side gain is P+(h/r)(max(P,D)−P). Both are nondecreasing in the lower bounds for P, D and h/r. On each interval j(r)/r² is nondecreasing and at least 4T, hence D is nondecreasing. The exact implementation substitutes lower endpoints for the mass-dependent terms, retains the cell's certified partition saving, and bounds each orientation before selecting a rational linear tilt. A vertex profile can be fractional by splitting twins. Two independent fresh vertex indicators represent the quadratic imbalance term as before.

The standard-library program check_neighborhood_deletion.py checks the polynomial identity, trials on weighted triangle-free graphs, regular equality examples and the layer bounds. The generation of numerical candidates is independent of these checks.

## Applying the bounds to independent classes

For a profile of block fractions f, form its induced set S by splitting twins and let r≥1/2 be its total mass. The block edge counts give its exact internal edge mass J and its complement’s internal edge mass I. The layer inequality is J≥j(r). For the complementary inequality choose k≥3 equal parts in S with within-part edge mass at most Cr²/(2k²), using C=1/2 for three parts and C=35/48 otherwise. With c=1/(2r) and v=[c(1−c)−{kc}(1−{kc})/k]/(k−1), the guaranteed saving is v[J−Cr²/(2k)]. Substitution gives

    I + 2hE − (h/r + 2rv)J ≥ 2rT − vr³C/k.

Both constraints are linear in the observed block edge masses. The weighted certificates allow the initial marked set to have a small internal edge mass, counted in J, I and E with its actual coefficient. Triangle constraints, when used, follow by sampling independently in three marked blocks: the induced triple spans at most two edges, including when two draws come from the same residual block.

At ordered density at most 773/4000 (0.19325), failure forces independence ratio strictly less than 6/25, by the [nine-stage certificate](layer-extract-773_4000-6_25.json). At density at most 387/2000 (0.1935), the [ordinary extraction certificate](extract-387_2000.json) gives the strict cap 121/500. These are conditions on a putative counterexample. Run the following to replay both calculations:

    python3 check_independent_extraction.py layer-extract-773_4000-6_25.json extract-387_2000.json
