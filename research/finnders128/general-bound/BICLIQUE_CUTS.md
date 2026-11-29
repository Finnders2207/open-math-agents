# Cuts into balanced complete bipartite components

Let G be triangle-free. Suppose X,Y partition its vertices and **each induced part is a disjoint union of balanced complete bipartite graphs**. Let u=e(X,Y)/(|X||Y|). A floor-sized half spans at most n²/50 edges if either

    u ≤ 8/25,  or  u ≥ 1/2 − 1/[50((1+2/sqrt(3))/sqrt(2)−1)].

In particular u≥0.462 suffices. Neither the number of components nor the sizes of the two sides are prescribed. For just one complete bipartite graph on each side the conjecture holds at every crossing density and for every choice of the four color-class sizes, including unbalanced ones.

## A sharp two-component constraint

Give the vertices within each of one X-component and one Y-component their uniform probability measures. Their two-color labels are ±1, each of mean zero. Every vertex's crossing neighbors in the other component are contained in a single color class by triangle-freeness and completeness. Assign each vertex its preferred crossing parity, the product of its own sign and the common sign of those neighbors. An isolated crossing vertex may choose either parity. Put a,b for the masses preferring even parity on each side. Write c,d for the integrals of the home color over the even-preferring sets on the two sides, respectively. Over their odd-preferring complements those integrals are −c and −d.

Adding all crossings allowed by these preferences gives even and odd edge fractions (ab+cd)/2 and ((1−a)(1−b)−cd)/2. Their sum is [ab+(1−a)(1−b)]/2. Write u_ij for the actual total fraction, f_ij for its smaller parity fraction, and T_ij for its signed parity sum. Then

    f_ij ≤ (1/2−u_ij)/sqrt(3),
    1/2−|T_ij| ≤ (1+2/sqrt(3))(1/2−u_ij).                      (1)

To verify the first bound one can exchange parity names by flipping the color convention on one component, so assume a+b≤1. Set h=(a+b)/2≤1/2. The even fraction is at most ab≤h². The deficit δ=1/2−u_ij is at least h−ab≥h−h². Also f_ij≤u_ij/2. Hence, for h>0 and δ>0, f_ij/δ is at most the minimum of h/(1−h) and 1/[4h(1−h)]−1/2. The former increases and the latter decreases. They meet at h=(sqrt(3)−1)/2 with value 1/sqrt(3). If h=0 or δ=0 the minority fraction vanishes. The second bound in (1) now follows from |T_ij|=u_ij−2f_ij. The constant in the first bound is attained in the weighted setting by a=b=c=d=(sqrt(3)−1)/2 with all allowed crossings filled. The even-preferring sets can then be chosen inside the positive home classes.

## A half chosen by component colors

Write x,b for the smaller and larger global side masses. Let w_i and v_j be component masses relative to the smaller and larger parts and put Q=Σ_j v_j². Taking one uniform orientation of every larger-side component and omitting the same fraction from these independent sets, as in the [component proof](COMPONENT_PARITIES.md), gives β≤xbQ/4. Thus Q≤8/25 suffices.

Next choose independent fair color orientations ε_j on the larger side, and choose orientations σ_i of all smaller-side components. The selected vertices form a half. Average its cost with the simultaneous reversal of all orientations. Each crossing edge whose parity agrees with σ_i ε_j is selected in exactly one of the two halves, and each disagreeing edge in neither. Optimizing σ_i separately therefore bounds β by

    (xb/4)[u−Σ_i w_i E|Σ_j ε_j v_j T_ij|].

In particular β≤xbu/4 covers u≤8/25. For the other density range use Szarek's Khinchin inequality to bound the expected absolute value below by the Euclidean norm divided by sqrt(2). The reverse triangle inequality gives

    ||(v_j T_ij)_j||₂ ≥ sqrt(Q)/2 − Σ_j v_j(1/2−|T_ij|).

Average this inequality over i and use (1). When Q≥8/25 this yields

    β ≤ (xb/4)[3/10 + ((1+2/sqrt(3))/sqrt(2)−1)(1/2−u)].

The stated threshold makes the bracket at most 8/25. This finishes the proof since xb≤1/4. [Szarek](https://www.impan.pl/en/publishing-house/journals-and-series/studia-mathematica/all/58/2/101277/on-the-best-constants-in-the-khinchin-inequality)

## A single biclique on each side

With arbitrary color-class sizes, label each vertex in X by A_ij, where i is its own binary color and j its crossing neighbors' color in Y. Label vertices in Y by B_ij, where j is the home color and i the chosen neighbor color in X. Empty crossing neighborhoods can take either choice. A crossing edge must join A_ij to B_ij. An internal X-edge must change i and an internal Y-edge must change j. The resulting eight-vertex template maps to the Andrásfai graph on the cyclic group of order eight with allowed differences 3,4,5. In lexicographic order 00,01,10,11 the labels of the four A types are 0,1,5,4, and the four B types have labels 3,6,2,7. Checking the three kinds of edges gives the asserted homomorphism. The sparse-half theorem for graphs homomorphic to Andrásfai graphs proves the full coefficient in this case. The same map works for arbitrary bipartite induced sides whenever the two home colorings make each vertex's opposite-side neighborhood monochromatic. [Bedenknecht, Mota, Reiher and Schacht, Theorem 1.2](https://www.math.uni-hamburg.de/home/schacht/2019/Andrasfai.pdf)
