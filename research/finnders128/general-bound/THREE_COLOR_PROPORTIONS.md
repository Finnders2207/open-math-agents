# The sharp edge bound for every proportion in a three-colorable graph

Let G be any three-colorable simple graph with e edges. Some set of floor(pn) vertices spans at most K(p)e edges, where

    K(p) = 0                                           for 0 ≤ p ≤ 1/3,
           p−1/3                                       for 1/3 ≤ p ≤ 3/5,
           max(p−1/3, 1−8p(1−p)/(1+p)²)                for 3/5 ≤ p ≤ 1.

The coefficient is asymptotically sharp for every p. In particular K(1/2)=1/6 and K(2/3)=9/25. For triangle-free graphs the half coefficient has a strict uniform improvement at densities bounded above 1/6, proved below.

Use unit vertex mass and edge mass E=e/n². Select fractions of the individual color classes. Between classes i,j the resulting cost is their edge mass times the product of their fractions. Transferring mass between two fractional vertices makes cost a concave function of the transfer, so one may round to a set of floor(pn) vertices at no increase. For lower examples with constant densities on class pairs, the same argument on the class totals shows that a minimizing profile fills classes in some order, taking at most one partial class. Zero edges and the endpoints p=0,1 are immediate. A bipartite graph has coefficient max(0,2p−1): either one class already holds p, or both classes can hold 1−p and deleting that amount from one class chosen proportional to its size proves the bound. We assume the three class sizes are positive.

## All three pairs can supply the desired set

A class of mass at least p gives cost zero. Otherwise, for a pair of masses x≥y with m=x+y≥p, take x and a fraction (p−x)/y of the other. Writing β for the minimum cost, the pair's edge mass is at least βy/(p−x). Since x,y<p, with δ=x−y we have

    y/(p−x) = (m−δ)/(2p−m−δ) ≥ m/(2p−m).

If all pairs reach p, sum and use convexity of m/(2p−m) at their mean 2/3. This gives β≤(p−1/3)E for p>1/3. For p≤1/3 a largest class suffices. For p≤1/2 with all classes smaller than p, all pairs necessarily reach p.

Now assume 1/2≤p<1 and set t=1−p. A pair falls short of p exactly when its omitted color exceeds t.

## One color exceeds t

Write a for that color and Z for the edge mass of the other pair. Taking a and filling from either other color costs at most f(E−Z), where f=(p−a)/(1−a), by averaging the two choices with weights proportional to their class sizes. Taking both small colors and filling from a costs Z+g(E−Z), where g=(a−t)/a.

When a≥1/2 the first trial alone gives f≤2p−1. Otherwise f≥g and the larger possible value of the minimum of the two bounds occurs where they coincide. It gives

    β/E ≤ a(p−a)/[a(p−a)+t(1−a)].

The right side increases with a(p−a)/(1−a), whose derivative is 1−t/(1−a)². If 1−√t≤t the maximum on a≥t is at t and gives (2p−1)/(3p−1)≤p−1/3; the difference after clearing denominators reduces to (3p−2)²≥0. If p≥3/4 then a≥1−2t≥1/2, as both small colors are at most t. In the remaining case 1/2≤z=√t≤(√5−1)/2<5/8 and p>3/5. Even the unconstrained maximum at a=1−z gives at most 1−8pt/(1+p)². After clearing positive denominators this is

    −4+16z−12z²−16z³+17z⁴ ≥ 0.

Its degree-four Bernstein coefficients on [1/2,5/8] are 1/16, 5/64, 17/256, 37/1024, 1/4096, all positive.

## Two colors exceed t

Let those masses be a≥b with m=a+b, let c=1−m, and let xE be the edge mass between the two large colors. Selecting a and part of b costs at most fxE with f=(p−a)/b. Also take c and one large color completely and fill from the other large color. Choose a completely with probability b/m and b completely with probability a/m. The expected cost divided by E is 1−t(1+x)/m: the two edges from c have the same expected coefficient 1−t/m, and the large-large edges have coefficient 1−2t/m.

Intersecting these bounds yields β/E≤f(m−t)/(fm+t), which is increasing in f. At fixed m≥p the ratio (p−a)/(m−a) is largest at a=m/2. Substitution gives

    β/E ≤ 1−2pt/[p+tc−c²].

Here 0≤c≤min(t,2p−1,1/3), including limiting class sizes. When p≥3/5 the maximum occurs at c=t/2 and equals 1−8pt/(1+p)². When p≤3/5 the maximum occurs at c=2p−1, with a=b=t. At that endpoint every pair can supply p. Explicitly the ratio there is (2p−1)/(3p−1), already bounded by p−1/3.

If all three classes exceed t, delete mass t from one color chosen in proportion to its mass. The omitted set is independent and every vertex has deletion marginal t, giving cost (2p−1)E. In this case p≥2/3. For p≥3/5 the two-large-color formula dominates 2p−1 since its denominator p+t²/4 is at least p.

## Sharpness

In the balanced complete tripartite graph the minimum fraction of edges is zero up to p=1/3, then p−1/3 up to p=2/3, then 2p−1. To realize the other branch take c=t/2 and a=b=(1−c)/2, valid for 3/5≤p<1. Set f=(2p−m)/m and choose x=(m−t)/(fm+t). Give the large-large pair edge mass xE and the other two pairs (1−x)E/2 each. These nonnegative weights can be scaled to respect pair capacities. The extremal fills take part of the second large color after the first large color, or both the small color and a large color before part of the last one. Their costs equal the two intersecting bounds above. All other orders give the same or larger cost. For a finite simple realization, round the class sizes and sample each allowed edge independently at its designated pair density. Concentration and the union bound over all vertex sets give simultaneous errors o(n²) in all costs. The fractional class model therefore gives the limiting ratio. This sharpness statement concerns general three-colorable graphs.

## Strict half improvement for triangle-free graphs

Write d=2E. For each η>0, triangle-free three-colorable graphs with d≥1/6+η admit a half of cost at most (1/6−δ)E for some δ=δ(η)>0. Consequently there exists ε>0 such that the sparse-half conjecture holds for every three-colorable triangle-free graph through ordered density 6/25+ε. The same conclusion, with possibly smaller ε, allows a partition into three classes with at most εn² internal edges. For proper three-colorings a separate [codegree stability argument](TRIPARTITE_MOMENTS.md) gives ε=1/50000.

It suffices by colored graphon compactness to exclude equality when d>1/6. Let W be a symmetric [0,1]-valued triangle-free graphon with a proper three-coloring and β=E/6>0. The preceding all-pairs bound at p=1/2 applies because an independent half would cost zero. Strict convexity forces all three pair masses to be 2/3, so each color has mass 1/3. Each pair has the same edge mass and each trial taking one class and half of another attains β. Within the partially selected class, choosing vertices with smaller degrees into the full class cannot reduce the cost. Thus almost every vertex has constant weighted degree h into each other class. The equal pair masses give h=d/2.

Fix one color A, with others B,C. For almost every root v in A, let U be its positive-support neighbors in B and C, of total mass b. Triangle-freeness gives zero edge mass inside U. Write U_B=U∩B and U_C=U∩C. All edges from U_B to C land outside U_C. The h-regularity of the B,C pair therefore gives h|U_B|≤h(1/3−|U_C|). Hence d≤b≤1/3. In particular b>w=1/6 by hypothesis.

Select all of A and mass w from U. The cost of this half is exactly hw=β, for every fractional choice of the w mass, since all selected outside vertices have degree h into A. If the root has weighted degree into the selected fraction greater than h, this cannot be optimal. Indeed the root can be chosen in the support of the distribution of its adjacency row in the separable space L¹, conditional on A. Thus a set of positive mass in A has degree into the same selection greater than h+γ for some γ>0. Remove a small mass from those vertices and add that mass from the unused capacity in U. Added vertices have degree at most h into the retained portion of A and create zero edges inside U. The cost strictly decreases.

First select fraction w/b uniformly in U. The root then has degree wd/b, which exceeds h=d/2 if b<1/3. Hence b=1/3. Next give preference to the largest values of W(v,·) on U. Unless W(v,·) is constant almost everywhere on U, its top half has weight strictly greater than d/2, again impossible. Applying this argument to every color proves W=3d on its positive support almost everywhere. In particular each vertex has support of mass exactly 1/6 in each other color.

For a typical v, the sets B₁=U_B and C₂=U_C have mass 1/6 each, and B₂=B∖B₁, C₁=C∖C₂ have the same mass. There are no edges from B₁ to C₂. Since each vertex in B₁ needs support mass 1/6 in C, it sees almost all of C₁. This uses up C₁'s entire support degree into B. Thus the B,C support consists exactly of the two complete blocks B₁×C₁ and B₂×C₂. A typical vertex in A must see only one of B₁,B₂ by positive mass: seeing both would forbid neighbors in all of C. Its required support degrees force it to see that entire B block and precisely the opposite C block. Split A into A₁,A₂ according to which B block it sees. The support is bipartite with shores A₁∪C₁∪B₂ and A₂∪B₁∪C₂. A larger shore gives an independent half, contradicting β>0.

For the compactness step, convergence in colored cut distance preserves the integrals defining the three-color and triangle-free conditions, the density, and the fractional half minimum. For the last assertion, the cost of any profile changes by at most a constant times cut norm, uniformly over profiles, by integrating its level sets. Taking the minimum preserves this bound. Colors with vanishing internal edge mass become independent in a limit. A sequence violating the asserted ε-extension would have limiting density at most 6/25 and β≥1/50. The elementary 1/6 bound forces equality and d=6/25>1/6, which the argument excludes. Finite fractional rounding gives the claimed floor-sized sets.

## An explicit bound with an uncovered remainder

Suppose a triangle-free graph has three independent classes covering at least m of its mass, for 43/50≤m≤1. Let k be the positive root of

    m k² + (3/2−2m/3)k = 1/2−m/3.

The sparse-half conjecture holds for all such graphs of ordered density at most 1/(25k). Example density ceilings, rounded down, are 0.20518 for 86% coverage, 0.21369 for 90%, 0.22580 for 95%, and 0.23403 for 98%. At full coverage the formula gives 0.24, where the strict argument above extends the interval. The partial-coverage ceilings are sufficient bounds.

Trim the three classes to total mass m if necessary. A maximum independent class of mass at least 2/5 already gives the conjecture by [independent-set completion](INDEPENDENT_COMPLETION.md). Otherwise every class has mass less than 2/5. Write r=1−m, set z=2k/(1+k), and select fraction z on the uncovered remainder. The required fraction within the core is p=1/3+k, since m(1/3+k)+rz=1/2 is precisely the quadratic. The left side of that mass equation increases in k; it is at most 1/2 at k=1/6 and at least 1/2 at k=1/5 throughout the specified m range. Thus 1/6≤k≤1/5, z≥2/7 and 1/2≤p≤8/15. The required global mass F=mp satisfies both F≥m/2>2/5 and

    m−F = m−1/2+(1−m)z ≥ m−1/2+(1−m)2/7 ≥ 2/5.

Each single core class fits in F and every pair can supply F.

Normalize now within the core. For a pair of total mass u, choose one of its two colors proportional to its size, and delete mass u−p from that color alone. Either can supply the deletion since neither class mass exceeds p. The remaining p mass has uniform vertex marginal p/u inside the pair and internal edge coefficient (2p−u)/u. Write S=Σ u/(2p−u) over the three pairs, and choose the pair with probability (u/(2p−u))/S. Set k₀=1/S≤p−1/3=k by convexity. All core-core edge coefficients equal k₀. For a vertex in color i, let π be the probability of the pair omitting i. Its overall marginal is (1+2k₀−π)/2: each incident pair contributes half its probability plus k₀/2, by 2p/(2p−u)=1+u/(2p−u). Since each pair has u≥p, its probability is at least k₀. Consequently the marginal of every core vertex is at most (1+k)/2. Core-remainder edges have coefficient at most z(1+k)/2=k, and remainder-remainder edges have coefficient z²≤k by (1−k)²≥0. The expected half cost is at most kE as claimed.

The [exact arithmetic check](check_three_color_proportions.py) also computes the optimal class-pair game independently for rational masses and exhibits the matching lower examples.
