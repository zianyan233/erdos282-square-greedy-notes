# Short returns force many algebraic constraints

**Conditional paper theorem.** Assume the [truncated height comparator](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L292) (TV). This note combines the [chronological inequality](repo-latest/docs/r3/height/chronological.md), its [positive endpoint version](R2_HEIGHT.md#unbounded-codimension-from-a-single-loss-or-jump), and the prime recurrence problem. It applies simultaneously at all late positions and for any fixed return distance. The resulting exceptional varieties concern lists of roots. They do not yet count starting numerators.

## Statement

Take \(p/q\) reduced in \([1/20,1/12]\). Use \(n_i,r_i=a_i/b_i,w_i=\log n_i\) for roots, reduced incoming fractions and root logs. Fix an integer \(D\ge1\) and \(0<\epsilon<1\). For \(i\) having \(D\) further roots, let \(P_i(D)\) be the product of primes \(p'\) such that

* \(v_{p'}(n_i)=1\),
* \(p'\) divides neither \(q\) nor **any** earlier root, and
* \(p'\) divides none of the next \(D\) roots.

In a finite word each of these primes must occur again strictly after \(i+D\). Indeed at its first occurrence the outgoing reduced denominator acquires exponent two and this persists until another occurrence.

There are constants \(A,L_0\), independent of the length of the word, such that the following result holds. Consider any \(L\) consecutive roots starting at \(a\) with \(w_a\ge A(1+\log q)\). Test positions \(a+L_0\le i\le a+L-1-D\). A test fails if **any** of
\[
  \log P_i(D)\ge(1-\epsilon)w_i,\qquad
  w_{i+1}\le(3/2+\epsilon)w_i,\qquad
  \log b_i\ge(4-\epsilon)w_i                                    \tag{1}
\]
fails. There exists a fixed integer \(M\) depending on \(D,\epsilon\) such that for every \(L,k\) the lists having at least \(k\) failed tests lie in a finite union of algebraic sets of dimension at most
\[
                         L+1-\lceil k/M\rceil.                    \tag{2}
\]
The sets and their number may depend on \(L,k\). If testing **only the first two** inequalities, one can use \(M=D+1\). Constants may be ineffective.

In particular a positive proportion of positions carrying a fixed relative weight of short prime returns forces **linear codimension**, for each fixed bound on their span. Outside the corresponding exceptional sets, almost every tested position has nearly its entire mass on simple primes whose first recurrence is delayed. All three conclusions use the actual words. An unconditional restriction for every individual word, without any exceptional sets, is in [the cascade argument](R3_CASCADE.md).

## A uniform list of local relations

Write \(R_i\) for the product of primes of \(n_i\) absent from \(q\) and all earlier roots. Use
\[
         c_i=n_i-\frac1{r_i n_i}\in(0,2)
\]
at positive steps. For any fixed \(\eta>0\), call a step marked if it is terminal or
\[
          \log(n_i/R_i)\ge\eta w_i
                 \quad\text{or}\quad \log(2/c_i)\ge\eta w_i.      \tag{3}
\]
There are \(A_\eta,l_\eta\) and a finite list of polynomial relations over \(\mathbb Q\), each solving algebraically for the current root over \(r_{i-l_\eta},n_{i-l_\eta},\ldots,n_{i-1}\), such that every marked step with \(w_i\ge A_\eta(1+\log q)\) satisfies one of them with leading coefficient nonzero. Increase \(A_\eta\) to ensure the requisite past exists by the ceiling and denominator bounds. The relations need not use every variable.

Indeed, otherwise enumerate all candidate relations with any finite number of predecessors, taking successively later witnesses avoiding longer initial lists. A terminal step has the relation \(r_i n_i^2=1\). On a diagonal limit of the remaining witnesses the current root must be independent over its rational past. Use the chronological inequality with a fixed earlier cut \(h<i\), retaining this root. The positive endpoint extension applies, since the last defect is bounded and positive. The single-index radical in that inequality avoids the numerator and denominator of \(r_h\) and the intervening earlier roots. To require avoidance of the entire past and \(q\) costs at most
\(\log q+\sum_{j<h}w_j\). Thus
\[
 \log(n_i/R_i)+\log(2/c_i)
 \le 2h(r_h)+\log q+\sum_{j<h}w_j+o_{i-h}(w_i).
\]
Here \(h(\cdot)\) is height and the additional numerator term of the chronological inequality has been dropped. Divide by \(w_i\), take the limit for fixed \(i-h\) and then let \(i-h\to\infty\). The right side tends to zero by reverse growth and the prefix denominator bound. This contradicts (3). Align the finitely many resulting relations at one cut by substitution of the remainder identities, clearing nonzero denominators. This proves the local assertion.

## From local relations to dimension

Choose an integer \(T\) large and then \(0<\eta<\min(\epsilon,1/4)\) small so that
\[
       (2-4\eta)\sum_{h=1}^T(3/2+\eta)^{-h}>4-\epsilon,\qquad
       \eta\Big(2+\sum_{h=1}^D(3/2+\eta)^h\Big)<\epsilon .
\]
This is possible since the infinite sum in the first expression at \(\eta=0\) is 2 before multiplication by 2. Take \(A\ge A_\eta\) large. At any unmarked position in the interval, \(w_{j+1}\le(3/2+\eta)w_j\) since \(r_{j+1}=c_j/(n_j^2(n_j-c_j))\), by rounding and (3). Also \(g_j=\gcd(b_j,n_j^2)\le (n_j/R_j)^2\). Hence the [true denominator formula](repo-latest/docs/PAUSE_CHECKPOINT_2026-12-19.md) gives
\[
                 \log b_{j+1}\ge \log b_j+(2-4\eta)w_j .
\]
If the \(T\) steps before \(i\) are unmarked this proves the last bound of (1) by summation. If \(i,\ldots,i+D\) are unmarked the first two bounds hold. In fact
\[
     w_i-\log P_i(D)\le 2\log(n_i/R_i)
                         +\sum_{h=1}^D\log(n_{i+h}/R_{i+h}).
\]
The factor two covers exclusion of repeated powers at birth, since \(e\le2(e-1)\) for \(e\ge2\). Each remaining prime lost to a short recurrence is charged at its next occurrence.

With \(L_0=l_\eta+T\), each failure therefore witnesses at least one marked position in \([i-T,i+D]\), all of whose necessary predecessors are inside the window. Any such mark accounts for at most \(M=D+T+1\) failures. For just the first two tests use \(T=0\) in the attribution and take \(M=D+1\).

Adjoin the incoming fraction \(r_a\) as a single new coordinate and read the roots in order. A mark contributes no transcendence degree by the local polynomial list, expressing its incoming fraction via \(r_a\) and the intervening roots. Use one of finitely many choices of mark positions and relations. On the locally closed locus where the leading coefficients and denominators do not vanish, each component has dimension at most \(L+1-\lceil k/M\rceil\). Projecting to the roots and taking Zariski closure preserves this upper bound. This proves (2). The construction uses finitely many fixed local equations even as \(L\) varies, with their positions and the substitutions changing.

## Where the argument stops

For example, if at least \(\delta L\) tested positions have total prime log weight at least \(2\epsilon w_i\) on simple primes returning within \(D\) steps, the dimension bound is \(L+1-\lceil\delta L/(D+1)\rceil\). If instead the return time of most prime mass diverges, no such conclusion follows from the first test. Across any word an old obligation can survive past many subsequent roots without counting toward their overlap losses. Separately, the input height is far smaller than the root coordinates at a late cut. Even on a low-dimensional locus one needs a way of counting which earlier rational inputs reach its points. Neither the size of the first root of the cut nor the number of lists in (2) is bounded in terms of the original denominator.

