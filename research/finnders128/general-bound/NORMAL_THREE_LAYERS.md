# Sparse halves from three layers with a normal forward adjacency matrix

Let a simple triangle-free graph have three equal layers of size h. Every vertex has xh neighbors in its own layer and wh in each other layer. Direct the between-layer edges from layer i to layer i+1 modulo three, and let B be their directed adjacency matrix divided by h. Suppose B is normal, meaning BB*=B*B. Equivalently, the number of common forward neighbors equals the number of common backward neighbors for every vertex pair. If h(x−w) is the least adjacency eigenvalue, then x≤w−3w² and some floor(3h/2) vertices span at most 3(3h)²/160 edges. The bound permits different induced graphs on the three layers.

Let A be the within-layer adjacency divided by h, so the full normalized matrix is A+B+B*. In this proof normalization is by h throughout. Write D for the diagonal matrix with entries 1,ω,ω² on the three layers, where ω is a primitive cube root of unity. Then D*AD=A and D*BD=ωB. For any unit B-eigenvector e of eigenvalue v put u=e*Ae. The Rayleigh quotients on e, De and D²e give

    (x−w)|v|² ≤ u|v|² + 2 Re(v³).

Indeed the smallest of Re(v), Re(ωv), Re(ω²v) is at most Re(v³)/|v|² for v≠0, by writing its angle as π+δ with |δ|≤π/3 and comparing cos δ with cos(3δ). The inequality at zero is immediate.

The layer-constant subspace and its orthogonal complement are invariant under B and B*, by the prescribed degrees. Take an orthonormal eigenbasis of B respecting that decomposition, available by normality. Over the full basis

    Σ |v|² = tr(BB*) = 3w,
    Σ u|v|² = tr(ABB*) = 0,
    Σ v³ = tr(B³) = 0.

The first trace counts directed edges with their squared weights. The other traces count a within-layer edge whose ends have a common forward neighbor, and a directed triangle through three layers. Both vanish. The three layer-constant eigenvectors have v=w,ωw,ω²w and u=x. Remove them and sum the Rayleigh inequality. This yields (x−w)(w−w²)≤−xw²−2w³, so x≤w−3w² for w>0. If w=0 then x is the least eigenvalue of a zero-trace matrix, forcing x=0.

The profile with layer weights 1,1/2,0 has edge cost h²(5x/8+w/2), at most h²(9w−15w²)/8≤27h²/160. Moving mass between fractional vertices until one is integral cannot increase the minimum cost along that segment, by concavity. Drop the final fraction if needed.

The hypotheses also have an eigenvector formulation. In a nonempty regular graph, if a least eigenvector takes only the three cube-root values, its orthogonality to constants gives three equal layer sizes. In the eigenvalue equation at each vertex divide by that vertex's root value. The imaginary part shows equal forward and backward degrees. The real part and the fixed total degree then determine the same two degrees at every vertex. It remains to check normality of the forward matrix.

For abelian Cayley graphs with layers given by a character of order three, the forward matrix is convolution on the group and is normal. More generally the same holds for a Cayley graph on an arbitrary finite group with a homomorphism onto Z₃ if the forward slice T obeys TT*=T*T as a group-algebra element (here T is the sum of its steps). A conjugacy-invariant forward slice suffices. In particular this extends the order-three bound to normal Cayley graphs of nonabelian groups whenever a linear character of order three attains the least eigenvalue.
