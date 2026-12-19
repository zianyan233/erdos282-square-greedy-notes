# A torus test and the pole boundary

The following elementary observations audit specific applications of the external statements. They do not assume the external theorems. Links point to the pinned comparator statements, whose proof placeholders supply no local verification.

## The obvious sum graph has no proper optimal locus through positive words

Use classical torus special subvarieties, meaning torsion translates of connected subtori. For fixed \(m\ge2\), embed the last \(m\) roots together with the incoming remainder as

\[
 X=\{(n_1,\ldots,n_m,r)\in\mathbb G_m^{m+1}:r=\textstyle\sum_j n_j^{-2}\}.
\]

Its projection to the root coordinates is an isomorphism onto a nonempty open of the torus. No nontrivial character is constant on \(X\). Indeed a nonzero power of the sum cannot be a Laurent monomial. The sum vanishes at some point with all coordinates nonzero, for example by choosing \(n_1=\cdots=n_{m-1}=1\) and \(n_m^2=-1/(m-1)\). A character in the roots alone cannot be constant on a dense open. Thus \(X\) has full special closure and defect \((m+1)-m=1\).

By the [optimality criterion in the Effective Zilber–Pink specification](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/EffectiveZilberPink.lean#L596-L618), any proper optimal irreducible subvariety would have to have defect zero. Its special closure would have the same dimension, so the whole closure would lie in \(X\), which is closed in the torus.

No such closure contains a point \(P\) with positive coordinates. In fact write a special coset through \(P\) as \(P T\), for a connected subtorus \(T\). On \(T\) the sum identity becomes
\[
 r(P)\chi_r=\sum_j n_j(P)^{-2}\chi_j^{-2}
\]
with coordinate characters restricted to \(T\). Distinct characters are linearly independent and all the coefficients on the right are positive. Thus every \(\chi_j^{-2}=\chi_r\). The ratios \(n_j^{-2}/r\) are constant on the coset. As the coset contains a torsion point, each ratio is a root of unity. Its value at \(P\) is positive, so all \(m\) ratios are 1, contradicting that they sum to 1. This also covers a zero-dimensional coset.

Consequently listing all proper optimal subvarieties of this graph misses every positive word, even if the listing is effective. The same character proof applies on the normalized hypersurface \(\sum t_i=1\) by omitting the \(r\) character. This obstruction does not treat a graph enlarged by extra independent equations.

## A pole-only application of strong Bombieri–Lang

Model the same root graph with \(r\), and optionally all intermediate remainders, in projective lines. Take a smooth projective resolution \(Y\) of the graph over \(B=(\mathbb P^1)^m\) and let \(D\) be the reduced inverse image of the infinity sections of the root coordinates. A birational morphism between these smooth models is an isomorphism away from a set of codimension at least two in the target. Sections restricted to this isomorphism locus extend over the target, by normality applied in local trivializations of line bundles. Consequently
\[
 H^0(Y,k(K_Y+D))\hookrightarrow
 H^0(B,k(K_B+\textstyle\sum_j\{n_j=\infty\}))
 = H^0(B,\mathcal O(-k,\ldots,-k))=0\quad (k>0).
\]
The same argument allows extra exceptional divisors on \(Y\) lying over codimension at least two. Thus the full graph with just this boundary fails the log general type hypothesis. Removing the zero sections as well forces integrality of the inverse coordinates in a fixed finite-type base ring. Varying integer roots do not automatically supply that. See the [strong Bombieri–Lang statement](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.lean#L406-L423). The calculation leaves open the geometry of proper exceptional components.

## Further interfaces

The [effective Vojta formulation](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/EffectiveVojta.lean#L1040-L1058) allows computation from a specified encoding. The graphs here change dimension with the number of roots. Even an effective exceptional equation for a fixed suffix still requires an argument controlling earlier inputs on its zero set. [Schanuel](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/Schanuel.lean#L40-L41) for the logarithms of primes concerns algebraic dependence of logarithms. The additive identity above is in their exponentials. The endpoint \(\pi^2/6\) restricts admissibility and drops out of every exact rational remainder relation. The [period subspace comparison](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/CurvePeriodSubspace.lean#L84-L94) needs a small product for fixed linear forms and places. For inputs staying a positive distance from the endpoint, endpoint error has no decay. For inputs approaching the endpoint, the greedy expansion of \(p/q\) alone gives no estimate sharper than the original error \(|\pi^2/6-p/q|\), or its translated version. None of these observations precludes another encoding.

## A separate restriction on monomial covers of a terminal family

The [earlier rank-one reduction](../../sq-repo/docs/r3/core/backward.md) describes certain terminal families on genus-zero curves. If two poles have appeared, a cover preserving the pole pair has monomial form after changing coordinates. The following elementary lemma controls the degree of a **forward** cover when the incoming rational function is invariant. A backward enlargement by earlier roots need not leave the new incoming value invariant.

Let \(k\) be a field of characteristic zero, and let \(n_i\in k[t,t^{-1}]\), \(0\le i\le m\), have pole orders \(d_i>0\) at infinity with \(2d_{i+1}\ge3d_i\). Suppose either all are polynomials, or each has an additional pole of order \(d_i\) at zero. Put \(r_i=\sum_{j=i}^m n_j^{-2}\). Suppose \(r_0\in k(t^e)\) for a positive integer \(e\), and assume primitivity
\[
 k(t^e,n_0,\ldots,n_m)=k(t).
\]
Then \(e\) is a power of two, and
\[
 e\le 2^{1+\#\{i<m:2d_{i+1}=3d_i\}}.
\]
If \(e\) is even, all \(n_i^2\) belong to \(k(t^2)\). Every degree loss in the argument below, except the possible final factor 2, requires an exact equality of pole orders and a nonzero constant coefficient of the corresponding root.

**Proof.** Suppose at step \(i\) that \(r_i\in k(t^D)\). Initially \(D=e\). At infinity the leading exponent of \(1/r_i\) is \(2d_i\), so \(D\mid2d_i\). Choose the formal square root with the same leading coefficient as \(n_i\). It has exponents \(d_i-Dj\) for \(j\ge0\) by the binomial series. Further,
\[
 (1/r_i)^{1/2}=n_i(1+n_i^2r_{i+1})^{-1/2}=n_i+O(1)
\]
as a Laurent expansion at infinity, setting \(r_{m+1}=0\). The error has strictly negative exponents at the last step and whenever \(2d_{i+1}>3d_i\). Thus all positive exponents of \(n_i\) are congruent to \(d_i\bmod D\). In the two-pole case apply the same argument at zero. All negative exponents then lie in \(-d_i\equiv d_i\bmod D\) as well.

If \(D\mid d_i\), both \(n_i\) and \(r_{i+1}\) belong to \(k(t^D)\). Otherwise \(D\) is even and \(n_i=c_i+y_i\), where \(c_i\) is constant and the exponents of \(y_i\) are all \(D/2\bmod D\). If \(c_i=0\), its square is invariant and we can retain the same \(D\) for the next step. If \(c_i\ne0\), the constant term is absent from the square root expansion. Thus this case requires \(i<m\) and \(2d_{i+1}=3d_i\). Replace \(D\) by \(D/2\) for the next step. Such a halving requires \(4\mid D\), since \(d_i\) must be even.

Every exponent of every root is therefore divisible by the odd part of \(e\), which must be one by primitivity. Let \(D_f\) be the final value of \(D\). Every \(n_i^2\) is in \(k(t^{D_f})\) and, if \(D_f\) is even, every \(n_i\) is in \(k(t^{D_f/2})\). Thus \(D_f\le2\), proving the bound. For even \(e\), \(D_f=2\) because the last factor 2 cannot be discarded, proving the square assertion.

The restrictions on the poles and on the starting subfield are substantive. For instance the polynomial triple \((t,t^2+1,t(t^2+1))\) has \(r_0=(t^2+2)/(t^2(t^2+1))\) and shows that even a primitive tuple can have \(e=2\). The lemma gives no decision on the existence of a moving sequence of such covers.
