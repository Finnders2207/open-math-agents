# A smaller internal edge cost for equal-sized parts

For every integer k≥2 and every triangle-free graph normalized to unit vertex mass, there is a partition into k parts of mass 1/k with total internal edge cost at most

    (1−(k−1)/k²)/(2k²).                                      (1)

Fractional splitting into twin copies is allowed. The previous partition estimate was 1/(2k²). [Earlier proof](SPARSE_EDGE_DENSITY.md)

Peel independent parts of size 1/k until this is impossible. In a remainder of mass m/k, normalize its mass to one. Its maximum degree is at most D=1/m since each neighborhood is independent. If m=0 the cost is zero. If m=1 weighted Mantel gives a total cost of at most 1/(4k²). Suppose m≥2 and write d for the normalized degree function, p for its mean, and A for the adjacency averaging operator on the unit-mass remainder. For root y put f=1 on its neighborhood and 0 elsewhere, less the constant d(y) everywhere. Give one part the profile D+(1−D)f. Assign the rest equally to the other m−1 parts. Each profile is in [0,1] and has mass 1/m. Splitting twin copies according to these weights implements the partition.

Use Q(f)=⟨f,Af⟩/2. The linear terms cancel on adding all m internal edge costs. Their sum is p/(2m)+(1−D)Q(f). Averaging over y, the independence of each neighborhood gives

    −E Q(f) = ⟨d,Ad⟩ − (p/2) E d² ≥ (2D−p/2)p²−D²p.

Indeed integrating (D−d(u))(D−d(v))≥0 over edges gives ⟨d,Ad⟩≥2D E d²−D²p, and E d²≥p². Put q=p/D in [0,1]. Rescaling the remainder to mass m/k, the expected sum in units 1/(2k²) is at most

    q − 2(m−1)/m² [(2−q/2)q²−q].

This increases on [0,1], since the derivative of the bracket is 4q−3q²/2−1≤3/2 and 2(m−1)/m²≤1/2. Evaluation at q=1 gives 1−(m−1)/m². This is nondecreasing in m for m≥2 and m≤k, proving (1). All peeled parts have zero cost. One may average the corresponding profiles on twins back to the original vertices in random-part selections, preserving edge products.

In the [general sparse-half replacement](BOUNDARY_REPLACEMENT.md), (1) improves the variance multiplier from (8T−1/k)/(k−1) to (8T−(1−(k−1)/k²)/k)/(k−1). The original exact certificates continue to use their original multiplier.
