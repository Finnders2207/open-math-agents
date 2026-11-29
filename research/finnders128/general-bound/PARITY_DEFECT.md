# A parity-density test for sparse halves and a spectral application

Consider a graph with a cut into parts X,Y of masses x,b. In each part partition its vertices into balanced bipartite pieces, with no edges between distinct pieces of the same part. The pieces may have missing internal edges. For each pair i,j of opposite pieces, measure the even- and odd-parity crossing edge fractions e_ij,o_ij by dividing their counts by the product of the two piece sizes. Parity refers to the two home colors, and the formula is invariant under flipping either pair of labels. Write u=e_ij+o_ij and p=|e_ij−o_ij|. Put A=67/250 and C=29/125. Define

    r_ij = max(0, u−1/2, [u−2Cp−A]/[1+2C]),
    f = xb Σ_ij w_i v_j r_ij,

where w_i,v_j are the relative piece sizes within their respective parts. Then G has a half with normalized edge count at most

    199/10000 + f/2.

In particular **f≤1/5000** gives the conjectured coefficient. This test uses only aggregate edge counts in the color blocks, and allows triangles.

To see this, reduce the smaller parity's edge mass by r_ij, permitting fractional edge weights for the comparison. The amount available is enough. Each parity has density at most one half because all color classes are balanced. If e≥o, then u−1/2≤o and (1−2C)e≤(1−2C)/2=A, which bounds the third term in r_ij by o as well. Deleting from the smaller parity decreases u−2Cp at rate 1+2C. The comparison crossing fractions now satisfy u≤1/2 and u≤A+2Cp, exactly the two local density inequalities used in the [all-size proof](ALL_BICLIQUE_CUTS.md). Internal edges are bounded above by completing each piece to a biclique.

Here is why the proof still works using just these two inequalities. The orientations depend on the signed parity counts. In the half which fills all of the Y tail, the fractional selection on X has the same marginal at every X vertex when the distinguished Y color is flipped. Its expected edge cost to the full tail is therefore at most hb(1−v)/2 by the **mean** crossing-density bound on each pair. The half using all of X likewise uses only the corresponding mean U. All Y-only bounds depend solely on the upper bounds on internal edge counts. These observations cover every profile used in the verifier.

For the sharper restoration cost, each candidate in that proof is a distribution of half profiles. A Y-only profile takes no crossing edges. An orientation profile comes paired with its simultaneous reversal. For a tail profile with h>0 the X selections in the two reversed outcomes have disjoint supports. For a profile using all of X the corresponding selections in Y have disjoint supports. This also applies to the uniform fill spread over all Y components. Thus each fixed crossing edge has expected product of its endpoint selections at most 1/2 in each candidate distribution. The exact cover proves that at least one of these distributions has mean comparison cost ≤199/10000: each inequality bounds the mean of a candidate and the proof excludes simultaneous failure of those bounds. Restoring all reduced crossing mass costs at most f/2 in that distribution. Rounding a realized half gives the claim. More generally, deleting any f n² crossing edges to meet the displayed local inequalities incurs this same penalty.

## A spectral sufficient condition independent of crossing density

Suppose now G is triangle-free. Let each internal component be a positive-degree regular bipartite graph, with color classes of the same size. For component H let d_H be its degree and λ_H the operator norm of its bipartite adjacency matrix on the subspace perpendicular to constants, under Euclidean norms on its two color classes. Set

    θ_H = λ_H/(d_H+λ_H).

There is a half with normalized edge count at most

    199/10000 + (xb/4)[Σ_i w_i θ_i + Σ_j v_j θ_j].

In particular the conjecture holds if **λ_H/d_H≤1/1249 in every component**, independently of cut ratio, number of components and crossing density. The weighted sum permits worse ratios on smaller pieces.

For a component with m vertices per color, take a vertex in the opposite part. Its two neighbor sets inside the two colors have sizes sm and tm and have no internal edge between them. Centering their indicator vectors and using the definition of λ gives

    d st ≤ λ sqrt(s(1−s)t(1−t)).

If both fractions are positive this implies min(s,t)≤λ/(d+λ), also immediate for a zero fraction. Delete the smaller of the two neighbor sets from this vertex's crossings to the component. Carry this out for both directions of every component pair, taking the union of the deletions. The global edge fraction removed is at most (xb/2)[Σ_i w_i θ_i+Σ_j v_j θ_j]. Each remaining crossing neighborhood in each opposite piece is monochromatic. Completing the internal bicliques produces a triangle-free comparison graph satisfying the pair inequalities, so the half-cost increase on restoration is at most half the deleted edge fraction. For λ/d≤1/1249 we have θ≤1/1250 and xb≤1/4, giving the stated coefficient.

One can replace θ_H by the largest value of min(s,t) among all pairs of mutually nonadjacent subsets of the two color classes, without regularity. For example, if a fraction δ_H of all edges of the complete internal biclique is missing then st≤δ_H and θ_H may be replaced by sqrt(δ_H). The proof uses the smaller color-neighborhood sizes directly.
