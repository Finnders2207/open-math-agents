# A half spanning at most 99n²/4000 edges

Every triangle-free n-vertex graph has a set of floor(n/2) vertices spanning at most 99n²/4000 = 0.02475n² edges. This improves the [degree-excess bound](DEGREE_EXCESS.md) by giving preference to large degrees when omitting part of an independent neighborhood. All expectations below refer to the weighted graph induced by the larger side Y of a maximum cut, using its own probability measure.

Let the notation a,p,d,t,δ,e,f,V₋,V₊ be as in the degree-excess proof. Write A for the adjacency kernel and require 0<a<p. Suppose every proposed omission fails to attain a retained cost of μ−a(p+δ). For a root of degree d≥a, select mass a from its neighborhood, giving priority to the vertices with highest degrees. This selection is independent, so its total removed edge mass is the sum of its selected degrees. With g=d_vertex−p−δ on the neighbors, its integral of g must be negative.

In particular the strictly positive values of g occupy mass m<a. One feasible choice keeps all of those and a common fraction of the remaining neighbors. If H and L denote the integrals of the positive and negative parts of g on the neighborhood, failure gives H<(a−m)L/(d−m). Consequently

    t−(p+δ)d = H−L ≤ −[(d−a)/d] L ≤ −[(d−a)/d] A e.

Suppose all internal degrees are at most D. For d>p and D>p the decreasing function (1+(p−a)/(d−p))/d is bounded below by λ=(1+(p−a)/(D−p))/D. Thus (d−a)/d≥λf at every positive-excess root. If D=p then V=0. On a parameter box use the lower bound on p, upper bound on a and upper bound on D to compute λ. One can always use λ=1/D as well.

For roots with d<a use the two bounds of the previous proof. Put weight min(1,(3+λ)e) on the bound by A f. In the integrated estimate this contribution is at most

    3(a+√a)V₊/2 + λ ∫ e A f.

Here ∫e times the per-root bound on A f gives the first term, exactly as before. The new second term cancels against −λ∫ f A e from the large neighborhoods by symmetry of adjacency. The quadratic estimate for deficient roots is now multiplied by (1−(3+λ)e)₊. This proves the variance bound with the same positive-moment coefficient and a smaller coefficient for the negative moment.

The rational checker uses 32 cells for the concave quadratic in the [coefficient calculation](degree_excess.py). In a maximum cut internal degrees on Y are at most the global maximum degree divided by 2b, where b=|Y|/n, because moving any one vertex cannot increase the cut. For the linear cutoff on a≤A₀, put L=max(0,A₀−1/100). When a≤L use the previous cutoff at L. On L≤a≤A₀ use the new cutoff at A₀ with internal degree bound (9/16−8T)(1−L), since 1/(2b)=1−a. The larger of the two resulting cutoffs suffices.

Run `python3 check_sorted_neighbors.py`. The lower-density range has 63 size-neighborhood checks, 57 slope checks, 6 empty ranges, 130 earlier-rule rectangles and 589 refined rectangles. The upper-density counts are 30, 24, 6, 61 and 193. The independent [sorting audit](check_sorted_identity.py) evaluates the actual highest-degree omissions on 1,025 weighted graphs and checks 6,408 local sorting inequalities. The density inputs, rounding and earlier portions of the proof are in [the preceding unrestricted argument](NONNEIGHBOR_CUT.md).
