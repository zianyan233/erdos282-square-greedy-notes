# The first root after the large numerator jump is algebraically unrestricted

This lemma concerns the [singular family of Round 2](../../r2/polynomial/sparse.md). It uses the classical [Siegel theorem on integral points, including the branches at infinity on the smooth model](https://link.springer.com/content/pdf/10.1007/s00209-022-03030-7.pdf#page=3) and [Riemann–Hurwitz in characteristic zero](https://stacks.math.columbia.edu/download/curves.pdf#page=24). It does not require a Vojta conjecture.

Let \(u=2^b,\ T=9u/4,\ q=T^2-1\), \(b\ge4\), and start at \((q+81)/(16q)\). Put \(T_0=T,\ T_{i+1}=2T_i^2-1\). Write \(z=T_{b-1}\) and \(n=T_b=2z^2-1\). In particular \(z^2-1=q S_{b-1}^2\) for an integer \(S_{b-1}>0\), and \(q\equiv7\bmod8\). At the end of the exact quartering block the selected root is \(n\), with incoming remainder \(1/(n^2-1)\). The next two roots are
\[
              n^2,\qquad m=n^3-(n-1)/2 .
\]
Indeed after \(n\) the reciprocal remainder is \(n^2(n^2-1)\), strictly between \((n^2-1)^2\) and \(n^4\). After \(n^2\) it is \(n^4(n^2-1)\), and
\[
       m^2-n^4(n^2-1)=n^3+(n-1)^2/4\in(0,2m-1).
\]
Thus the incoming remainder for the following root \(w\) is
\[
 R(z)=\frac{1}{n^4(n^2-1)}-\frac1{m^2}
    =\frac{(4n^2-3n+1)/2}{2 n^4(n-1)m^2}.
\]
The displayed numerator and denominator are coprime since \(n\equiv1\bmod16\). The numerator is odd and coprime to \(n(n-1)\). Also \(2m=(n+1)(2n^2-2n+1)\), the undivided polynomial is \(8\bmod(n+1)\), and
\(4n^2-3n+1-2(2n^2-2n+1)=n-1\). These identities suffice for the odd prime checks. In fact the ratio has numerator degree 4 and denominator degree 22 in \(z\). Consequently
\[
              w=\left\lceil R(z)^{-1/2}\right\rceil,\qquad
              \frac{w}{z^9}\longrightarrow 16\sqrt 2 .
\]
All these roots use the ordinary greedy rule. The same \(n,m,R\) computation also appears in the [prior departure argument](../../prior-sq.lean).

**Proposition.** For every nonzero \(P\in\overline{\mathbb Q}[Z,W]\), the relation \(P(z,w)=0\) holds for at most finitely many \(b\). In particular every infinite subsequence, including any infinite set of hypothetical terminating members, gives a Zariski-generic sequence of pairs. This is an assertion about the varying family and does not assert algebraic independence of any individual rational numbers.

**Proof.** Suppose an irreducible geometric curve contains infinitely many of the pairs. It is defined over \(\mathbb Q\), since infinitely many rational points force it to coincide with all its conjugates. Let \(C\) be its smooth projective model and \(z,w\) its coordinate functions. Except at finitely many points the lifts are rational. Siegel's theorem gives genus zero and at most two geometric poles in the union of the pole sets of \(z,w\). Choose a real limit of the lifted sequence in \(C(\mathbb R)\). It is a pole \(P\) of \(z\), and \(w/z^9\) is regular there with value \(16\sqrt2\). Thus \(P\) is not rational. Its Galois orbit consists of precisely two points, both poles of \(z\), and its residue field is \(\mathbb Q(\sqrt2)\). In particular there are exactly two poles of \(z\). Let \(d=\deg(z:C\to\mathbb P^1)\).

For any fixed large \(J\), the sequence contains infinitely many points with
\[
 z=H_J(s),\quad s=T_{b-1-J}\in\mathbb Z,\qquad
 H_J=(2t^2-1)^{\circ J}.
\]
Take a component of the fibre product \(C\times_{\mathbb P^1_z}\mathbb P^1_s\) containing infinitely many such triples, and normalize, calling the result \(C_J\). Equivalently start with the affine curve of triples, discard its finitely many singular points, and take its smooth model. Siegel's theorem applies again to the integral triples \((z,w,s)\), giving genus zero. Both maps are nonconstant. Write \(a_J=\deg(C_J\to C)\), \(d_J=\deg(C_J\to\mathbb P^1_s)\le d\). Then \(a_J d=2^J d_J\), so \(a_J\ge 2^J/d\). These estimates apply even if the fibre product splits and the selected component varies with \(J\).

At any \(P'\in C\) over finite \(z\) with ramification index \(e\), and each \(R\in C_J\) over \(P'\), local degrees satisfy
\[
        e\,e_R(C_J/C)= e_{s(R)}(H_J)\,e_R(C_J/\mathbb P^1_s).
\]
At finite arguments \(H_J\) has local degree 1 or 2, and 2 occurs only over \(\pm1\). Indeed an orbit can pass through the critical point 0 only once. If \(z(P')\ne\pm1\) and \(e\ge2\), or \(z(P')=\pm1\) and \(e>2\), the rightmost local degree \(e_R(C_J/\mathbb P^1_s)\) is at least two. Its sum over \(R\) above \(P'\) is at least \(e a_J/2\). Therefore their total ramification is at least \(e a_J/4\), contradicting the bound \(2d_J-2\le2d-2\) for \(J\) large. This proves that all finite ramification of \(z\) is simple over \(\pm1\).

On \(C\), Riemann–Hurwitz gives total ramification \(2d-2\). The two points at infinity contribute \(d-2\), leaving \(d\). Each of the two finite branch values can contribute at most \(d/2\), so each preimage has degree two there. Consequently \(z^2-1\) has even divisor everywhere. Since \(C\) is genus zero with a rational point it is a rational projective line, hence \(z^2-1=Dg^2\) for \(D\in\mathbb Q^\times,\ g\in\mathbb Q(C)^\times\), by factoring numerator and denominator. At \(P\), \(D(g/z)^2=1-1/z^2\) specializes to 1. Thus \(D\) is a square in \(\mathbb Q(\sqrt2)\), giving square class 1 or 2 over \(\mathbb Q\). Our rational points would then have \(q\) of one of those square classes. An integer \(q\equiv7\bmod8\) has neither. This proves the claim. ∎

**Implication for the quartering test.** The defect at root \(n\) is 1. At \(n^2\) it is \(n^2\), then at \(m\) it is \(n^3+(n-1)^2/4\). Thus [the power test H](../../r2/height/POWER.md) no longer has small consecutive coefficients after the transition. At \(w\) the incoming numerator already has order \(n^2\), far above \(w^{10/79}\). The long pre-departure exceptional block cannot by itself furnish a contradiction.

**Input to the saturation lemma.** With \(x_1=w\) the proposition supplies the first independent coordinate required by [the saturation argument](saturation.md). In its notation \(\log z\asymp 2^b\log T\), so \(\log q=o(\log z)\), and \(\operatorname{rad}(z^2-1)\le q S_{b-1}\le\sqrt q\,z\). Under the independent prefix hypotheses there, the explicit logarithmic scales for \(1\le i\le t+1\) are
\[
\begin{split}
 \log x_i&=(9(3/2)^{i-1}+o(1))\log z,\\
 \log b_i&=(36(3/2)^{i-1}-14+o(1))\log z,\\
 \log a_i&=(18(3/2)^{i-1}-14+o(1))\log z.
\end{split}
\]
The proof uses only the degrees \((4,22)\) at \(i=1\) and the two recursions of the saturation proposition.
