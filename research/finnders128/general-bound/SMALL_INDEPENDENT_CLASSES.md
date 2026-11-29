# Sharp half bound from the sizes of several independent sets

Let A₁,…,Aₖ be disjoint independent sets in an arbitrary simple graph (k≥2). Write aᵢ for their fractions of the vertices and m=∑aᵢ. If m≤1/(1+floor(k/2)), there is a set of floor(n/2) vertices spanning at most

    e(G) / [4(1 + ∑ aᵢ²/(1−2aᵢ))]

edges. At aᵢ=1/2 the independent set itself gives zero. The coefficient is asymptotically sharp for every admissible set of proportions in the class of general simple graphs. For two or three independent sets the theorem covers any combined mass up to half.

In Erdős #128 this gives the target whenever 2e(G)/n² ≤ (4/25)(1+∑aᵢ²/(1−2aᵢ)). For instance, independent sets of proportions 3/10, 1/10 and 1/10 give the target through ordered density 1/5. Unlike the unconditional density certificate, this sufficient condition requires specific independent sets.

## A distribution on halves

Set h=floor(k/2), r=1−m, S=∑aᵢ²/(1−2aᵢ), and L=4(1+S). We construct an unnormalized measure of total mass L on subsets of the k labels. Start with the following mixture of uniform subsets.

* For odd k=2h+1, put mass 2k/(h+1) on subsets of size h+1.
* For even k=2h, put mass k/h on subsets of size h and mass k/(h+1) on subsets of size h+1.

In each case every label has marginal mass two and every distinct pair has joint mass one, by the usual counting formulas for a uniform fixed-size subset. The total mass so far is 4−2/(h+1). Add mass 2aᵢ/(1−2aᵢ) to the singleton {i}. Add the remaining mass 2/(h+1)−2m to the empty set. This is nonnegative under the hypothesis. The identity 2a/(1−2a)=2a+4a²/(1−2a) gives the required total mass L.

Let Xᵢ indicate the selected labels. Include Aᵢ in full when Xᵢ=1. Use the same fraction Z=(1/2−∑aᵢXᵢ)/r of every remaining vertex. Since m≤1/2, this is a fractional half for every outcome. Write ∫ for integration against the unnormalized measure. Then ∫Xᵢ=Pᵢ=2(1−aᵢ)/(1−2aᵢ) and ∫XᵢXⱼ=1 for i≠j. It follows that

    r∫XᵢZ = (1/2−aᵢ)Pᵢ−(m−aᵢ) = r,
    r∫Z = L/2−∑aᵢPᵢ = 2r,
    r∫Z² = (1/2)∫Z−∑aᵢ∫XᵢZ = r.

Consequently every edge has expected retained endpoint product 1/L after normalization. Some fractional half costs at most e(G)/L. Transferring mass between fractional vertices is a concave one-dimensional minimization, so one can round all but one to endpoints and drop any final fraction.

## Matching examples

Use independent classes of masses aᵢ and one unrestricted class of mass r. Put Pᵢ=2(1−aᵢ)/(1−2aᵢ) as above. Set edge probabilities between classes i,j to λ(Pᵢ+Pⱼ−2), between i and the remainder to λPᵢ, and within the remainder to 2λ. Choose any positive λ small enough for these probabilities to lie in [0,1].

For a half containing masses xᵢ in the independent classes, expand the expected normalized edge cost with mass 1/2−∑xᵢ in the remainder. The mixed terms cancel and the result is

    λ[1/4 + ∑ (Pᵢ−1)xᵢ(aᵢ−xᵢ)] ≥ λ/4.

The half supported on the remainder attains equality. The total edge mass is λ(1+S), giving the claimed ratio. To realize the model with finite simple graphs, approximate the prescribed class sizes to within one vertex and sample the edges independently with these probabilities. For any fixed positive error in units of n², Hoeffding's inequality and a union bound over at most 2ⁿ subsets show that with probability tending to one all half costs and the total cost approach their model values to within that error. Let the error decrease along a sequence of graph orders. The matching examples can contain triangles.
