# Exact examples for completing a prescribed independent set

For every rational independence ratio α in (1/3,1/2], there is a finite triangle-free graph and a maximum independent set A of size αn for which the [completion bound](INDEPENDENT_COMPLETION.md) is exact at every integer target size from |A| to n/2. In particular the coefficient 1/2 in the number of added edges cannot be lowered anywhere in this interval when the half must contain A.

Choose an even m=2k so large that α≥m/(3m−2). Form a weighted graph with m independent core vertices labeled by [m], each of weight α/m. Introduce a vertex for every k-subset S of [m], each of weight (1−α)/binom(m,k). Join S to the core labels it contains and to its unique complement in [m]. Within the subset vertices the edges form a perfect matching. The endpoints of a matching edge have disjoint core neighborhoods, so the graph is triangle-free.

An independent set with no core labels takes at most one end of each matching edge, for weight at most (1−α)/2. If it takes t≥1 core labels, precisely binom(m−t,k) subset vertices avoid those labels, and all of them can be taken together. The maximum weight at this t is therefore

    f(t) = αt/m + (1−α) binom(m−t,k)/binom(m,k),

where a binomial coefficient with upper argument below k is zero. The sequence binom(m−t,k) is convex in t, by two applications of Pascal's identity (for k=1 it is affine). Thus f has its maximum on the integer interval [1,m] at an endpoint. Its endpoint values are α/m+(1−α)/2 and α. The first is at most α exactly for α≥m/(3m−2). This proves that the whole core A is a maximum independent set. Taking m even suffices for every rational α>1/3, since m/(3m−2) tends down to 1/3.

Replace each weighted vertex by an independent twin class in proportion to its weight, clearing denominators and taking an even order n. This preserves the independence ratio. Every vertex outside A has exactly |A|/2 neighbors in A. Any y added vertices therefore introduce at least |A|y/2 edges. One side of each complementary pair gives an independent outside set of size (n−|A|)/2, from which we can take any y≤n/2−|A|. These extensions attain equality.

For example m=4 and α=2/5 give the ordinary Petersen graph. Taking m=8 and α=4/11 gives a finite example strictly below 3/8. The objective here requires the half to contain the designated set A. Other halves may have fewer edges.
