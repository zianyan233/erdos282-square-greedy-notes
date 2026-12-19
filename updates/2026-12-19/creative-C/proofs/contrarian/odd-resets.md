# Odd square defects cannot recur arbitrarily often in one square-defect run, conditional on TV

The [auxiliary polynomial proof](../OddGapPolynomial.md) now establishes the claim unconditionally on paper. The alternative geometric proof below retains its TV hypothesis.

This is a paper deduction conditional on the bounded-degree truncated Vojta inequality (TV) in the [comparator used by the earlier work](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L292). It uses the inequality only over the rationals, on two fixed surfaces, together with log resolution and standard height theory. No proof of TV is supplied or imported here.

**Claim.** There is an absolute bound on the number of odd values of \(u\) in any consecutive run of ordinary strict greedy square steps with incoming values
\[
 r=\frac{1}{n^2-u^2},\qquad n,u\in\mathbb Z_{>0},\quad u^2+1<2n.
\]
Here \(n\) is the current greedy root. Even runs can be arbitrarily long. The claim in particular excludes a rational nonterminating construction with eventual positive integral square defects. It puts no bound on the number of intervening steps with nonsquare or nonintegral defect in a general trajectory, so it does not resolve the original problem.

## 1. Transitions and removal of long halving stretches

If the next incoming value is another reciprocal integer, then \(u^2\mid n^4\), hence \(u\mid n^2\). Write \(k=n^2/u\). The next inverse remainder is \(k^2-n^2=k^2-uk\). The next root is its square root rounded up. Indeed it is larger than \(n\) for large \(n\), which suffices below. For a successor still in the run, write \(m\) for its root and \(z\) for its positive square-defect root. Then
\[
\begin{array}{ll}
u\text{ even}:&m=k-u/2,\quad z=u/2,\\
u\text{ odd}:&m=k-(u-1)/2,\quad z^2=k+((u-1)/2)^2,\quad m=z^2-h(u),
\end{array}
\qquad h(u)=(u^2-1)/4.
\tag{1}
\]
These follow by squaring the candidates and their predecessors. For even \(u\) the excess is \(u^2/4<2m-1\) for large \(n\). For odd \(u\) the required inequality is \(k>((u+1)/2)^2\), which follows uniformly as \(n\to\infty\) from \(u^2<2n\). If one further step stays in the run, then in the odd case
\[
                 z\mid m^2,\qquad z\mid h(u)^2.                    \tag{2}
\]

Suppose there are runs with unboundedly many odd entries. Take blocks far from both ends in odd-entry count. Then every fixed offset under discussion has \(n\to\infty\), since the roots strictly increase. At an odd entry \(u>1\), equations (1) and (2) imply \(n^2\le u h(u)^4<u^9/256\).

An interior odd entry \(u=1\) is impossible at large \(n\). Coming directly from an odd entry would give \(z>1\), hence it was reached by halving \(2\), so \(n\) is odd by (1). The next entry has root \(n^2\) and defect root \(n\), and the following defect root \(w\) satisfies
\[
       4w^2=(n+1)(4n^2-3n+1),\qquad w\mid h(n)^2.
\]
Write \(F=4n^2-3n+1\). Then \(F\mid4(n^2-1)^4\) and \(\gcd(F,n^2-1)\le16\) by reducing modulo \(n-1,n+1\). Hence \(F\le4\cdot16^4\), a contradiction. Thus all interior odd defect roots tend to infinity.

Let \(u,v\) be successive odd entries, and put \(z=2^a v\), where \(a\) counts the halving steps between them. The first root after \(u\) is \(m=z^2-h(u)\). As \(z^2\ge n^2/u>u^3/4\), we have \(m\sim z^2\). If \(a\ge2\), two applications of (1) give successive roots asymptotic to \(z^3\) and \(2z^5\). Thus the root at \(v\) exceeds \(v^{9/2}/16\) for large \(v\), contradicting the odd-entry bound. Consequently every fixed interior stretch has \(a=0\) or \(1\) at each transition for all sufficiently late members of the sequence.

## 2. Two surfaces and a fixed algebraic relation

Write \(b=0\) or \(1\) for the corresponding count of halvings between the odd entry \(v\) and the following odd entry \(w\). Put
\[
       A_0=v^2-h(u),\qquad A_1=4v^2-h(u),\qquad B=A_1^2-2v^2.
\]
The root at \(v\) is \(A_0\) when \(a=0\), and \(B/(2v)\) when \(a=1\). Consequently
\[
\begin{aligned}
 P_0(u,v)&=A_0^2+v(v-1)^2/4 =v(2^b w)^2,\\
 P_1(u,v)&=B^2+v^3(v-1)^2 =4v^3(2^b w)^2
\end{aligned}                                                     \tag{3}
\]
in their respective cases. By (2), \(2^b w\mid h(v)^2\). In particular every prime of \(P_a(u,v)\) lies over \(v=0,1,-1\), up to 2. Moreover \(u/v\to0\) and
\[
            \log w/\log v\longrightarrow (3+2a)/2.               \tag{4}
\]

**Surface lemma.** All sufficiently late pairs in either case lie on a fixed finite union of algebraic curves over \(\mathbb Q\). More precisely this holds for integer pairs with \(v\to\infty\), \(0<u\le(4v)^{2/3}\) and the prime-support property of (3). The size bound follows from \(u^3<4z^2\le16v^2\).

Resolve the reduced divisor in \(\mathbb P^2\) given by infinity, the three lines \(v=0,1,-1\), and \(P_a=0\). Let \(X\) be the resolution, \(D\) the reduced total transform. Choose the resolution to be an isomorphism over the already simple-normal-crossings locus near the real limit \([0:1:0]\), where only infinity occurs. The lifts of the integer points have
\[
  N_D^{(1)}\le \log\operatorname{rad}(v(v^2-1))+O(1)
                      \le3\log v+O(1).                          \tag{5}
\]
Indeed the added exceptional divisors map inside the marked support, also after spreading out away from finitely many primes, whose truncated contributions are bounded.

For a lower bound on the log canonical height, write
\[
 \eta=\frac{du\wedge dv}{v(v^2-1)P_a},\qquad
 \omega_0=v(v-1)^2\eta^{\otimes2},\qquad
 \omega_1=v^3(v^2-1)\eta .
\]
In each case \(\omega_a\) is regular as a section of \(m_a(K_X+D)\) over the inverse image of the affine plane, for \(m_0=2,m_1=1\).

Here are details of that assertion. With \(A=A_a\), the \(u\)-derivative away from a constant is \(uA\) for case zero and \(uAB\) for case one. On \(u=0\), up to constants the two equations specialize to
\[
    (4v+1)(4v^3+1),\qquad(256v^3+1)(256v^5+1),
\]
both squarefree. At \(A=0\) the equations reduce respectively to \(v(v-1)^2/4\) and \(v^3(v+1)^2\). At \(B=0\) in case one the equation reduces to \(v^3(v-1)^2\). Thus singularities are confined to the three lines. At \(v=1\) the branches are ordinary transverse nodes, since \(A_0\) in case zero and \(B\) in case one are smooth parameters transverse to \(v-1\) at their zeros there. The correction factors remove the line from the form locally. At \(v=-1\), \(P_0\) has four simple roots in \(u\), so its intersections with that line are transverse. In case one the line is removed by the correction. Simple roots are harmless, and the double roots there are ordinary nodes by
\[
           P_1=A_1^4-4v^2 A_1^2+v^3(v+1)^2.
\]
Here \(A_1,v+1\) are local coordinates at the nodes. Logarithmic forms on these local crossing charts pull back to logarithmic forms on the resolution.

At \(v=0\) the only remaining points to check have \(u=\pm1\), with regular parameters \(x=A_a,v\). For a divisor over such a point put \(s=\operatorname{ord} x\), \(t=\operatorname{ord}v\), \(p=\operatorname{ord} P_a\), all positive. We have \(\operatorname{ord}(dx\wedge dv)\ge s+t-1\) by differentiating local parameter powers. In case zero the logarithmic order of \(\omega_0\), divided by two, is at least \(s+t/2-p\), nonnegative if \(p=\min(2s,t)\). If \(p\) is larger, then \(2s=t\), and \(dP_0\wedge dv=2x\,dx\wedge dv\) gives \(\operatorname{ord}(dx\wedge dv)\ge p+t-1-s\), sufficient since \(s=t/2\). In case one the logarithmic order of \(\omega_1\) is at least \(s+3t-p\), sufficient whenever \(p\le3t\). Otherwise \(4s=3t\) and \(dP_1\wedge dv=4x(x^2-2v^2)dx\wedge dv\). This gives the sharper lower bound \(3t-3s\ge0\) for the logarithmic order. The generic points of all affine components satisfy regularity directly. This proves the assertion.

At finite places the norms of these sections on integral lifts are bounded, with bound one outside a fixed finite set, by the affine regularity just proved. At the real place, in coordinates \(U=u/v, Z=1/v\), the ratio of \(\eta\) to \(dU\wedge dZ/Z\) vanishes to order \(\deg P_a+1\) in \(Z\) near \((0,0)\) with a nonzero unit factor. Thus the respective normalized orders of the corrected forms are \(5-3/2=7/2\) and \(9-5=4\). Evaluating the height using the common nonzero fiber vector at each point gives
\[
          h_{K_X+D}\ge (7/2)\log v-O(1).                         \tag{6}
\]
A big height pulled back from the plane is \(\log v+O(1)\). Even if an ample height is used it is \(O(\log v)\) on this open set by the rational inverse to the resolution map. Applying TV with sufficiently small fixed error off its proper exceptional locus contradicts (5) and (6). The image of this locus has dimension at most one. Taking finite unions and including isolated points in auxiliary curves proves the lemma.

## 3. Eliminating the exceptional curves by the odd parts of map degrees

Let \(C\) bound the degree of every curve component from the lemma for both cases, enlarging it to at least 1. Choose a fixed \(L\) with \(3^L>C\). If arbitrarily long runs exist in odd-entry count, take \(L+1\) consecutive interior odd entries \(u_0,\ldots,u_L\) together with a few extra entries before and after. Extract an infinite subsequence fixing the finite halving pattern and the component for each adjacent pair. Every coordinate tends to infinity. Take an irreducible curve supporting an infinite subsequence of the blocks. Such a curve exists since all adjacent pairs lie on fixed curves and the triple relation (3) makes every further coordinate algebraic over the preceding two. Equivalently, take the closure of these block tuples, then an irreducible component containing infinitely many of them. It has dimension one and each coordinate is nonconstant.

Work over \(\overline{\mathbb Q}\) on this curve with function field \(K\), and put \(d_i=[K:\overline{\mathbb Q}(u_i)]\). By the height comparison on a fixed projective curve, the limiting ratio of the heights of two nonconstant functions equals the ratio of their degrees. This follows by comparing the pole divisors in both directions up to an arbitrarily small positive rational error, using that positive-degree divisors have heights bounded below. By (4) applied to the appropriate predecessor, every \(d_{i+1}/d_i\) is \(3/2\) or \(5/2\).

On the other hand \(K\) has degree a power of two over the field generated by **any** adjacent pair. Indeed (3) determines the next entry by adjoining a square root. To go backwards one first recovers the root at the middle entry by a square root, then \(A_1\) by a square root if the intervening count was one, and finally the preceding odd entry by a square root from \(A_a\). All constants and halving counts are fixed. Each quadratic adjunction may be trivial. As each plane pair lies on a curve of degree at most \(C\), its field has degree at most \(C\) over either single coordinate. The odd part of every \(d_i\) is therefore at most \(C\).

But iterating the degree ratios shows that the odd part of \(d_L\) is at least \(3^L\). This contradiction proves the claim.

## Scope and checks

The proof does not use a height inequality with a growing number of variables. Only the two fixed surface applications use TV. The argument controlling exceptional curves is independent of that hypothesis once the surface lemma is assumed. The [symbolic replay](../../experiments/contrarian/check.py) verifies the fixed identities and some finite cases. It does not prove TV, certify the height argument, or formalize this result in Lean.

[DegreeEscape.lean](DegreeEscape.lean) checks the odd-factor growth, the length bound assuming the degree hypotheses, both identities in (3) after inserting the middle root, and the local octic identity. The [Lean log](lean.log) records the axioms. No part of the surface lemma or the passage from an actual sequence to a curve is assumed proved by that file.
