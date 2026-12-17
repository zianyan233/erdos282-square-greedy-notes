# A simultaneous inequality for independent steps in a terminal word

Assume the external [bounded-degree truncated height inequality](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L292). The proof adapts the [affine chart](../audit/saturation.md) to a general varying incoming rational, and allows algebraic dependencies anywhere. All asymptotic conclusions in this note are paper deductions.

## Statement

Take a fixed length \(k+1\) of strict positive greedy terms with incoming \(r=a/b\) reduced. Use the convention
\[
 r_i=r-\sum_{j<i}n_j^{-2},\qquad r_{k+1}=0,\qquad
 Q_i=r_i n_i^2,\quad P_i=Q_i-1,\quad
 c_i=n_i(1-Q_i^{-1}).
\]
For \(i<k\) let \(D_i\) be the positive reduced numerator of \(P_i\). At these indices \(0<c_i<2\). Put \(W=\log N\) with \(N=n_k\), \(B=\log\operatorname{rad}(ab)\). Work on an irreducible closure of a generic sequence with \(W\to\infty\). Then \(r\) is nonconstant by uniqueness of the greedy word. Start with \(r\), then read roots **forward**, retaining an index \(i\) in \(J\) exactly when \(n_i\) is transcendental over \(r,n_0,\ldots,n_{i-1}\) in the function field. Thus \(r,(n_i)_{i\in J}\) form a transcendence basis, \(k\notin J\), and omitted earlier coordinates are algebraic over earlier retained ones and \(r\).

For \(S\subseteq J\) write \(M_S=\prod_{i\in S}n_iD_i\). Write \(\operatorname{rad}_{\perp ab} M\) for the product of primes of \(M\) not dividing \(ab\). Then
\[
 \boxed{\displaystyle
 \log\frac{M_S}{\operatorname{rad}_{\perp ab} M_S}
       +\sum_{i\in J}\log\frac{2}{c_i}
        \ \le\ B+o(W).}                                            \tag{1}
\]
In particular the allowance for repeated prime factors and very large jumps at all independent indices together involves the input radical only once. For a single \(S=\{i\}\), one may replace \(\operatorname{rad}_{\perp ab} M_S\) in (1) by the smaller product of primes avoiding **also every earlier root**, even the algebraically dependent ones.

**Consequence for the last pair.** If the penultimate root is retained, then
\[
                         W\le 3 B+o(W).                           \tag{2}
\]
If \(3B\le (1-\delta)W\) with fixed \(\delta>0\), there are finitely many strata where **both** final roots are algebraic over \(r\) and the earlier roots. Their number per fixed list, including \(r\), is bounded by a uniform constant on this family. Such a list already determines a genuine greedy continuation. The useful gain here is an algebraic relation of bounded degree on finitely many varieties, valid irrespective of the particular input. The parameter \(r\) must remain in the assertion.

For a suffix in the setting of [Round 2](../../r2/polynomial/gauss.md), \(B\le2\log q+6\log n_0+o(W)\) and \(\log n_0\le(2/3)^k W+O(1)\). Thus a sufficient condition is
\[
                  6\log q/W+18(2/3)^k\le 1-\delta .             \tag{3}
\]
For \(\log q=o(W)\) take \(k=8\), and for \(N\ge q^{10}\) take \(k=10\). These thresholds concern dependence **over the incoming tail**. See [the two-dimension theorem](../core/rank.md) for a different assertion that counts dimension in the roots alone.

## The top form

Use a smooth proper resolution of the graph carrying all the displayed rational functions, including \(n_j\) whether independent or dependent. Resolve the reduced union \(\mathcal D\) of the following supports to simple normal crossings.

* Zeros and poles of \(r\), and poles of all roots.
* Zeros of \(n_i\) and \(P_i\) for \(i\in S\).
* For the moment take \(S=J\), so in particular every \(c_i\) for \(i\in J\) has its zeros in this boundary. Indeed \(c_i=n_iP_i/(1+P_i)\), and the fraction tends to one at a pole of \(P_i\).

We prove the formula first with \(S=J\). On the open with all roots finite the forms
\[
 \eta=d\log r\wedge\bigwedge_{i\in J} dn_i,\qquad
 \eta_U=d\log r\wedge\bigwedge_{i\in J}
   \begin{cases}
        \tfrac12d\log P_i,& i\in U,\\
        d\log n_i,& i\notin U
   \end{cases}
          \qquad (U\subseteq J)
\]
are sections of \(K+\mathcal D\). For \(\eta_U\) this needs a qualification at the poles of \(P_i\), since these poles need not be in the boundary. In the function field, triangular differentiation gives
\[
              \eta_U=\eta\left(\prod_{i\in J}n_i^{-1}\right)
                                  \prod_{i\in U} Q_i/P_i .        \tag{4}
\]
Indeed \(dr_i\) is in the span of \(dr\) and earlier retained differentials by separability. The formula proves regularity at every prime divisor outside the boundary, including poles of \(P_i\) since \(Q_i/P_i=1+1/P_i\). Along any boundary divisor the original logarithmic wedge has at most a simple pole. The codimension-one check suffices on the smooth resolution for sections of a line bundle.

At each finite good place the local norm of each \(\eta_U\) is at most one at integral root values, as in [the model argument](../audit/saturation.md). At a fixed bad place these norms are bounded by compactness. Choose \(U\) locally to contain the indices where \(P_i\) has positive order. Formula (4) then gives
\[
                   -\sum_{p<\infty}\log\|\eta\|_p
                          \ \ge\ \log M_J-O(1) .                \tag{5}
\]
There are only finitely many forms for each fixed length. These local choices do not change the common fibre vector \(\eta\) in the height computation.

At infinity use the other triangular change of variables
\[
         \eta=\left(\prod_{i\in J}\frac{c_i}{1+1/Q_i}\right)
                     d\log r\wedge\bigwedge_{i\in J} d\log c_i .
\]
All \(c_i\) are bounded and their zeros are marked, so the logarithmic wedge is bounded in the bundle norm on the compact inverse image of the real chart with \(0\le c_i\le2\). Therefore the archimedean contribution is at least \(\sum_{i\in J}\log(2/c_i)-O_k(1)\). The finite contacts cost at most \(B+\log\operatorname{rad}_{\perp ab} M_J+O(1)\). Truncated Vojta now gives (1) for \(J\). The total heights on every fixed graph here are \(O_k(W)\) by \(b\mid\operatorname{lcm}(n_i)^2\) and the fixed rational expressions. Shrinking \(S\) only decreases the first term in (1).

## Earlier dependent factors

To prove the stronger single-index inequality, retain the full boundary for \(J\) and all forms in (4). Every prime common to \(n_iD_i\) and a factor of \(M_{J\setminus\{i\}}\), or dividing \(ab\), already costs at least the full order in \(n_iD_i\) in \(\log(M_J/\operatorname{rad}_{\perp ab}M_J)\). We need to treat only primes avoiding these supports.

For an earlier root \(n_j\), \(j<i\), the vanishing \(n_j=0\) on the chart where all roots are finite forces a polynomial relation among \(r\) and the retained roots through \(j\), provided \(r\) is finite. Indeed take an algebraic equation for \(n_j\) over these functions, with nonzero constant term after clearing denominators. For a retained \(j\) just use its own coordinate. The constant term is a nonzero polynomial in earlier basis variables.

Principalize on the resolution the ideals of the intersections of \(n_j=0\) with \(n_i=0\) or with \(P_i=0\) on the corresponding finite charts. Include the graph of \(P_i\) and the coordinate \(\infty\) charts if necessary. At a prime where \(n_iD_i\) and an earlier root have positive order, avoiding \(ab\) and the other retained supports above, the reduced point then lies on a divisor over one such intersection. We claim \(\eta_U\) vanishes as a logarithmic section there for the local choice in (5), which uses \(U=\varnothing\) or \(\{i\}\). Indeed all the log differentials in this wedge except the one in position \(i\) are regular near this reduction, since their arguments are units. Their restriction to that divisor is dependent by the nonzero earlier polynomial relation, so the residue of the wedge is zero. This argument about the residue first takes place in characteristic zero. On the open where the other arguments are units, vanishing as a logarithmic section persists after spreading out, outside finitely many bad primes. Thus (5) gains at least \(\log p\) for every such prime. The lost finitely many \(\log p\)'s are bounded, regardless of their orders. This proves the claimed refinement, using the nonnegative losses from all other factors.

## Last-pair calculation

Write \(x=n_{k-1}\), \(g=(x,N)\), \(d=x/g\), and \(l=N/g\). Then \(P_{k-1}=d^2/l^2,\ D_{k-1}=d^2\). Let \(R\) be the product of primes dividing \(x\) but absent from \(ab\) and all preceding roots. If \(x\) is retained, the strengthened inequality gives
\[
        e+2\log d+\log(2/c_{k-1})\le B+o(W),\qquad e=\log(x/R).
\]
The incoming remainder \(r_{k-1}\) is integral at every prime of \(R\), by subtraction. Thus \(R^2\) divides the reduced numerator of \(Q_{k-1}\), which is \(d^2+l^2=xd^2/c_{k-1}\). Taking logs,
\[
     \log x\le 2e+2\log d-\log c_{k-1}\le 2B+o(W).
\]
Finally \(2\log N=3\log x-\log c_{k-1}+\log(1-c_{k-1}/x)\). Substituting the preceding sharper inequality before discarding \(e,d,c_{k-1}\) proves \(2\log N\le6B+o(W)\). This proves (2). When the penultimate root is omitted, the terminal identity determines \(N^2\) algebraically from the incoming remainder and the other roots. Noetherian induction as in [the original argument](../../r2/polynomial/gauss.md) gives the uniform algebraic statement.
