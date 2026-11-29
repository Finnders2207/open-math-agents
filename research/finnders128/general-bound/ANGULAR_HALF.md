# A sparse half through ordered density 0.183 by a hyperplane cut

Let G be any finite triangle-free graph of ordered edge density ρ=2e(G)/n²>0. Some floor(n/2) vertices span at most

    n² ρ / [8(1 + (2/π) arcsin(ρ/(1−ρ)))]

edges. In particular, the conjectured n²/50 holds throughout ρ≤183/1000. The argument below needs no graph enumeration, flag certificate or numerical optimization. Razborov's Theorem 3.4 gives the same sharp conclusion up to (33−√161)/116. [Razborov](https://arxiv.org/abs/2104.09406)

## The cut

Equip real functions on vertices with the uniform probability inner product. For each nonisolated vertex v let d_v=deg(v)/n and assign it the unit vector

    u_v = (1_{N(v)}−d_v)/sqrt(d_v(1−d_v)).

Assign any unit vector to isolated vertices. For an edge vw the two neighborhoods are disjoint, so their unit vectors have inner product −q_vw, where

    q_vw = sqrt(d_v d_w / ((1−d_v)(1−d_w))).

In particular 0≤q_vw≤1. A random hyperplane through the origin cuts this edge with probability 1/2+arcsin(q_vw)/π, by rotational symmetry in the plane of the two vectors. The formula includes antipodal vectors by continuity.

Take a uniformly random oriented edge vw. Each endpoint has probability d_v/(nρ) of being v. Hence

    E_edge log q_vw = (1/(nρ)) Σ_v d_v log(d_v/(1−d_v))
                     ≥ log(ρ/(1−ρ)).

Indeed the function t log(t/(1−t)) has second derivative 1/[t(1−t)²] and continuous value zero at t=0. Applying Jensen first to the exponential and then to the increasing convex arcsine gives E_edge arcsin(q_vw)≥arcsin(ρ/(1−ρ)). Thus there is a cut with internal edge count J n², counting both sides together, where

    J ≤ ρ/4 − (ρ/(2π)) arcsin(ρ/(1−ρ)) =: J₀.

## From this cut to a half

Write 1/2+h for the larger side's mass and j for its internal edge count divided by n². Select a uniform fraction c=1/(1+2h) of that side, or take the complementary profile. Both have mass one half. Their respective costs are c²j and J−j+(1−c)²j+(1−c)(ρ/2−J). As functions of j, the first increases and the second decreases. Their minimum is at most their common value at the intersection, giving

    β ≤ (J+ρh)/(2(1+2h)²) ≤ (J₀+ρh)/(2(1+2h)²).

Here β is the minimum fractional half cost in units of n². The last expression attains its maximum at h=1/2−2J₀/ρ=arcsin(ρ/(1−ρ))/π. Substitution gives the claimed formula. To round a fractional half, transfer mass between two fractional vertices until one reaches an endpoint. Cost is concave along this line, so one endpoint costs no more. Repeat, and discard a possible final fractional vertex to attain floor(n/2). The edgeless case is immediate.

## Exact endpoint

Write q=ρ/(1−ρ). For 0≤ρ≤183/1000 we have q<1/4. Since π<22/7 and arcsin(q)≥q+q³/6+3q⁵/40 by its nonnegative Taylor series, it suffices to show

    1 + (7/11)(q+q³/6+3q⁵/40) − (25/4)ρ ≥ 0.

This expression decreases on the interval. The derivative of its positive term is at most (7/11)(1+1/32+3/2048)(1000/817)² < 2. At ρ=183/1000 its value is strictly positive by rational substitution. The accompanying checker verifies the endpoint, differentiations used in the cut-to-half step, and both cost identities on every cut of every triangle-free graph with up to six vertices. The general identities follow from the argument above.
