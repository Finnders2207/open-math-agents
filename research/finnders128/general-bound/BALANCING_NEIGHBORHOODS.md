# Equal selection probabilities inside an irregular triangle-free graph

Let H be a finite triangle-free graph, with uniform vertex mass one, normalized degrees dᵢ, mean p>0 and L=mean |dᵢ−p|. For 0<a≤p, there is a random fractional selection of mass exactly a with selection probability (mean weight) a at every vertex and expected unordered edge cost at most

    a² t(1−t),    t=min(1/2,L/p).

The constant uniform selection also gives a²p/2. In a regular graph the construction costs zero, for every such a.

Start with the square matrix (a/p)H. Its rows are supported on independent sets. Entries are in [0,1], and at position i the row and column means both equal a dᵢ/p. Balance the rows to mean a by taking one row above and one below target. In columns where the larger row exceeds the smaller row entrywise, transfer mass between the two entries until one of the row means reaches target. The available positive differences sum to at least the gap between the two row sums. Restricting each transfer to the positive difference keeps both entries in [0,1]. Each step fixes a row and leaves column sums unchanged. Measured as a fraction of the whole matrix, these transfers move exactly aL/(2p). Now balance columns in the same way, preserving the new row means and moving another aL/(2p). A uniform random row of the final matrix has the required mass and marginals. Its expected weight b outside its original neighborhood is at most aL/p.

For a given row write s=a−b for its weight inside the independent neighborhood. When s≥b, its cost is at most sb. To see this, let E be the edge cost among the outside vertices and M the missing cross-edge mass between the two parts. For each inside vertex its adjacent outside vertices are independent, so every edge among outside vertices has an endpoint outside this adjacency set. Bounding the incident degree there by b and integrating over the inside vertices gives sE≤bM. Consequently the total cost is at most sb−M+E≤sb. When b≥a/2 weighted Mantel gives cost at most a²/4 (split rational weights into twins, then use continuity). The two estimates combine as a² times a nondecreasing concave function of b/a, equal to u(1−u) up to u=1/2 and constant thereafter. Jensen's inequality gives the claimed bound. The [exact finite check](balanced_boundary.py) constructs the actual matrix and tests all 387 nonempty triangle-free graphs on five labeled vertices at three different masses.

## Applying it across a cut

Let a cut have larger side Y of mass r=1/2+h. Write j for its internal edge mass, J for the total on both sides and ρ for the graph's ordered density. Put a=h/r and measure p,L within Y. If 0<a≤p, let ε be the smaller of p/2 and t(1−t) from the lemma. The smaller side together with a selected fraction a of Y gives a half of expected cost at most (1−a)J−j+aρ/2+h²ε. The complement costs at most (1−2a)j+h²ε. The costs of edges incident to the smaller side use only the vertex marginals. Intersecting the two affine bounds in j gives

    β ≤ (1−2a)(J+ρh)/2 + h²ε.

The trace experiments at targets 0.02481 and 0.02480 still left uncovered cases. The all-density coefficient established by our earlier proof is 0.02482.
