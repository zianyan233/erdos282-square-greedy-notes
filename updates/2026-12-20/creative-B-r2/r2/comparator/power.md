# A strict exponent saving at three-term returns

These are paper implications. The [Lean comparison](../../proofs/ReturnABC.lean) goes through the explicit inequality (2) below. The remaining estimates and the curve argument have not been formalized.

Write
\[
 \frac1{k^2}=\frac1{(k+1)^2}+\frac1{a^2}+\frac1{N^2},
 \qquad S=2k+1,\qquad M=k(k+1),\qquad
 a=1+\lfloor M/\sqrt S\rfloor,\quad k\ge4.
\]
Thus \(a\asymp S^{3/2}\) and \(N\gg S^{9/4}\) by greedy growth. As in the [integer reduction](../triple/RESULTS.md), let
\[
 a=tuz,\quad N=tvz,\quad M=tuv,\quad u^2+v^2=S z^2,\quad (u,v)=1,
\]
where \(u/v=a/N\) in lowest terms. In particular \((u,z)=(v,z)=1\).
Use the integers
\[
 p=Sv-4tu z^2=(z^2-Su^2)/v,\qquad W=p^2+4u^2,\qquad T=pz^2+2u^2v .
\]
They satisfy
\[
 T^2+4u^6=Wz^4,\qquad T>0,\qquad (T,u)=1. \tag{1}
\]

## Direct bound from effective abc

Assume the [explicit abc inequality](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/EffectiveABC.lean#L59-L69). For every \(\epsilon>0\),
\[
 W z^4\le 4\,\mathrm{cutoff}(\epsilon)(2T uW z)^{1+\epsilon}. \tag{2}
\]
Indeed the gcd of the two terms on the left of (1) divides 4, and after division the radical is at most \(2TuWz\). The formal statement uses the exact cutoff, checked by definitional equality in the audit.

Every variable is polynomially bounded in \(S\) since \(uv\mid M\) and \(u^2+v^2=S z^2\). In this note \(S^{o(1)}\) in an upper bound allows a factor \(O_\epsilon(S^\epsilon)\) for every fixed positive \(\epsilon\). From (2) and \(T\le\sqrt W z^2\),
\[
 z\le u\sqrt W\, S^{o(1)},\qquad
 \sqrt W\ll \frac z{\sqrt S}+\frac{u^2\sqrt S}z .
\]
For the latter inequality use \(v\asymp z\sqrt S\), since \(u<v\), and the formula for \(p\).
If \(u\ge S^{1/2-o(1)}\), then \(u z\ll S^{3/2}\) gives \(z/u\le S^{1/2+o(1)}\). Otherwise the second term must carry at least half the bound for \(z\), so \((z/u)^2\le u\sqrt S\,S^{o(1)}\), with the same conclusion when \(u\le\sqrt S\). Equivalently one can take any subsequence on which the logarithmic exponents converge and split at the limiting exponent \(1/2\) for \(u\). Therefore
\[
                 N=M z/u\ \le S^{5/2+o(1)}. \tag{3}
\]

## Removing the endpoint on the exceptional curves

Assume [sharp higher abc](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/SharpHigherABC.lean#L50-L63) and [bounded-degree truncated Vojta](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L292). Then there is an absolute \(\delta>0\) such that every three-term return satisfies
\[
                         N\ll S^{5/2-\delta}. \tag{4}
\]
The proof of (4) does not need (2).

**Reduction to polynomials or Laurent polynomials.** Otherwise choose returns with \(S\to\infty\) and limiting exponent for \(N\) at least \(5/2\). The [four-term argument](RESULTS.md#2-three-term-returns-need-extra-denominator-growth) puts an infinite subsequence on one irreducible curve. For clarity, the primitive entries after multiplication by \((Mz)^2\) have maximum \(((k+1)z)^2\) and radical at most \(Mz\) because the four roots have lcm \(Mz\). Already \(z\gg S^{1/4}\) by \(N=M z/u\), so the inequality with exponent \(1.1\) fails for all large \(k\). The first three coordinates of the homogeneous exceptional equation have ratios \(-(k/(k+1))^2,-(k/a)^2\), algebraically independent in free \(k,a\). Hence its pullback is nonzero, and \(N\) is algebraic over \(k,a\).

Normalize the curve and mark the union of poles of \(k,a,N\). The integral points have bounded truncated count, since the marked divisor lies over the infinities of these maps outside finitely many primes. On a curve, positive degree of the log canonical divisor contradicts the truncated inequality along this sequence, by taking an ample height and sufficiently small fixed error coefficient. Thus the genus is zero and there are one or two geometric poles. There are rational points off the finite singular locus, so use a rational parameter \([X:Y]\) with coprime integer coordinates.

Here is a way to keep the gcd data when passing to this model. For any coprime homogeneous pair of the same degree with integer coefficients the gcd of its evaluations at primitive pairs is bounded. Indeed the ideal contains nonzero integer multiples of powers of both \(X\) and \(Y\), by Bézout on the two affine charts. In particular each denominator form for \(k,a,N\) has bounded value, by integrality. A primitive integral form defining each irreducible pole orbit therefore has fixed nonzero value after passing to a subsequence. Two distinct rational poles would bound \(X,Y\), as would a definite quadratic. In the one-pole case the fixed linear value parametrizes an affine line. In the two-pole case a fixed nonzero value of an indefinite irreducible quadratic gives an affine conic. On that conic over its real splitting field, use \(w\) equal to one linear factor, the other being a nonzero constant times \(1/w\). The involution of the splitting field interchanges the two ends.

Apply the same homogeneous-pair argument to \(a/N\). Fix the bounded common divisor and the sign on a subsequence. Then \(u,v\) are polynomial functions in \(X,Y\) without common zeros on this affine line or conic. The functions \(t=M/(uv)\) and \(z=a/(tu)\) are integral along the sequence. They have no new poles there. On the line, the parameter belongs to a fixed lattice in \(\mathbb Q\), so a nonconstant reduced denominator cannot have bounded values. On the conic an extra pole would give at least three marked geometric points upon including the poles of \(X,Y\), contrary to the truncated inequality. This proof uses integrality of the lifted \(X,Y\) on the conic. Thus all functions are polynomials or Laurent polynomials. In the latter case every nonconstant rational function over the ground field regular on this conic has the same pole order at both ends by conjugacy. Constant nonzero functions have order zero in our degree convention. For polynomials use ordinary degree. The ratios of these degrees are the limiting ratios of logarithmic sizes.

**Logarithmic differentiation.** Let \(d=\deg S\), \(x=\deg u/d\), \(\lambda=(\deg z-\deg u)/d\). By the assumed limiting exponent, \(\lambda\ge1/2\). The identities give
\[
 \deg v/d=x+\lambda+1/2,\quad
 \deg t/d=3/2-2x-\lambda,\quad
 \deg p/d\le \nu=x+\lambda-1/2,\quad \deg W/d=2\nu .
\]
For \(\lambda>1/2\) the \(z^2\) term dominates in \(pv=z^2-Su^2\). At equality use \(W=p^2+4u^2\) over the reals, so no leading cancellation can occur. Write
\[
 V=2tu,\quad U=S-pV,\quad U^2-WV^2=1.
\]
In particular \(\deg U=\nu d+\deg V=d\). Write a prime for ordinary differentiation on the line and \(w\,d/dw\) on the conic. As \(U,V\) are coprime, \(V\mid U'\) by differentiating the Pell equation. Define
\[
             H=uU'/V+3(up'-pu').
\]
With \(y^2=W\), direct multiplication gives
\[
 T+z^2 y=(p+y)^3(U+Vy)/4.
\]
Take the logarithmic derivative after division by \(u^3\). The two factors \((p+y)/u,\ U+Vy\) have logarithmic derivatives \((up'-pu')/(uy),\ U'/(Vy)\), respectively. Comparing components gives
\[
 W(2uzz'-3u'z^2)+\tfrac12 W'uz^2=T H,\qquad
             uT'-3u'T=z^2 H. \tag{5}
\]
The [symbolic check](power_identity.py) verifies the norm and both polynomial components of (5) after clearing denominators. The computation is valid in the quadratic algebra even if it splits, since the factors are units there over the function field. The norm identity and coprimality of \(u,v\) imply \((u,z)=(T,z)=1\). Hence \(G=H/z\) is polynomial or Laurent polynomial. It is nonzero by the second identity in (5), since \(T/u^3\) is nonconstant by (1) and \(\nu+2(x+\lambda)>3x\).

The degree of \(G\) is at most \((x-1/2)d\) at either end, with a further subtraction of one for ordinary differentiation. But \(2x+\lambda\le3/2\). This is impossible except in the Laurent case
\[
                         x=\lambda=1/2,\qquad t\text{ constant},\quad
                         G\text{ a nonzero constant}.
\]
Finally \(z\) never vanishes on the connected interval \(0<w<\infty\), because \(S z^2=u^2+v^2\) and \(u,v\) never vanish together there. Likewise \(U\) has one sign there since \(U^2=1+W V^2\). At either end the possible order \(d\) terms in \(up'-pu'\) cancel, as \(u\) has order \(d/2\) and \(p\) has order at most \(d/2\). Thus \(G z=U'/(2t)+3(up'-pu')\) has opposite signs at the two ends, since \(U'/U\) tends to \(-d\) and \(d\). This contradicts the fixed sign of \(G z\). This excludes the chosen sequence and proves (4).

**Scope.** The possible range \(9/4\le\lim\log N/\log S<5/2\) remains. Also, if the strict algorithm returns to reciprocal squares at intervals longer than three subtractions including the ordinary closing term, these equations no longer describe those intervals.
