# An algebraic restriction on the fixed-offset sparse prime inputs

Let \(d>0\) be any fixed integer. For inert primes \(\ell\in(X,2X]\) such that \(p=(\ell+d)/16\) is integral, the first four roots of \(p/\ell\) are \(4,n,m,h\) with
\[
 n=\lceil4\sqrt{\ell/d}\rceil,\qquad z=dn^2-16\ell,\qquad
 m=\lceil g_n(z)\rceil,\qquad g_n(t)=n\sqrt{dn^2/t-1}.
\]
Asymptotically \(n\asymp_d Y=\sqrt X,\ 1\le z\ll_d Y\). We can discard small \(z\) at a power saving as below. Otherwise \(m<\ell,\ z<\ell\) for large \(X\), so \(z m^2-16 n^2\ell>0\) by reducing modulo \(\ell\). The fourth root is then
\[
       h=\left\lceil\frac{m g_n(z)}{\sqrt{m^2-g_n(z)^2}}\right\rceil .
\]
The formulas agree with the [Round 2 sparse analysis](../../r2/polynomial/prime_density.md).

**Proposition.** For any fixed nonzero polynomial \(P\in\mathbb Q[L,N,M]\), the relation \(P(\ell,n,m)=0\) holds for at most \(O_{P,d}(X^{1-\delta})\) such primes, for some \(\delta>0\). For any fixed rational function \(G\in\mathbb Q(L,N,M)\), the same power-saving conclusion holds for \(h=G(\ell,n,m)\) with the function defined. This applies to each fixed offset in \(p=\lceil\ell/16\rceil+j\) by splitting according to the finitely many values of \(d\). The assertion does not extend by this proof to arbitrary growing \(d\) or a polynomial of degree two or more in \(h\).

**A fractional-part estimate.** Put \(\theta=z/n,\ v=m-g_n(z)\), both bounded. For any fixed nonzero real polynomial \(B(\theta,v)\), any \(0<a<1/4\) and any fixed \(C>0\), the number of integer \(z\in[1,C_d n]\) with
\[
                |B(\theta,v)|\le C n^{-a}
\]
is \(O(n^{1-\delta'})\) for some \(\delta'>0\). Constants may depend on the fixed data. To see this, let \(D\ge1\) bound the separate degrees. Put \(\sigma=a/2,\ c=\sigma/(2D),\ \eta=c/10\). Discard \(z<n^{1-\eta}\). Partition the remaining interval into \(O(n^\sigma)\) subintervals of length at most \(n^{1-\sigma}\), freezing \(\theta\) at a chosen endpoint in each. This changes \(B\) by \(O(n^{-\sigma})\). If the leading coefficient in \(v\), viewed as a polynomial in \(\theta\), is smaller in modulus than \(n^{-\sigma/2}\) at this endpoint, all the corresponding \(\theta\)'s lie within \(O(n^{-c})\) of a finite set of roots by factorization, costing \(O(n^{1-c})\) integers in total. A nonzero constant leading coefficient never triggers this step for large \(n\). On each other interval \(v\) must be within \(O(n^{-c})\) of a root of the frozen polynomial, with at most \(D\) choices, again by factorization. If the degree in \(v\) is zero there is no such point.

Fix one such narrow range of \(v\) per interval and list the matching \(z\)'s in increasing order. Gaps above \(n^{c/4}\), together with the last value per interval, cost \(O(n^{1-c/4}+n^\sigma)\) overall. For a remaining gap \(1\le l\le n^{c/4}\), the value \(g_n(z+l)-g_n(z)\) lies within \(O(n^{-c})\) of an integer. Throughout the retained range, differentiation of \(g_n(t)=\sqrt d\, n^2 t^{-1/2}(1-t/(dn^2))^{1/2}\) gives
\[
     n^{-1/2}\ll_d g_n''(t)\ll_d n^{-1/2+5\eta/2}.
\]
Thus the difference is strictly increasing with derivative between constant multiples of \(l n^{-1/2}\) and \(l n^{-1/2+5\eta/2}\). In one interval there are \(O(1+l n^{1/2-\sigma+5\eta/2})\) nearby integers. For each there are \(O(1+n^{1/2-c}/l)\) possible \(z\)'s. Summing this product over the gaps and intervals yields a power saving. In detail the four exponents are at most
\[
 \sigma+c/4,\quad \sigma+1/2-c\ \text{with one log},\quad
 1/2+5\eta/2+c/2,\quad 1+5\eta/2-3c/4,
\]
all strictly below 1. This proves the estimate.

**Applying the estimate.** For the polynomial assertion, substitute \(\ell=(dn^2-z)/16\) and eliminate \(m\) from the resulting polynomial and
\[
                       z(m-v)^2=n^2(dn^2-z).
\]
This gives a nonzero polynomial in \(n,z,v\). For example, the resultant is nonzero because over the algebraic closure of \(\mathbb Q(n,z)\) none of the fixed roots of the first polynomial satisfies the second identically in \(v\). When the first polynomial is independent of \(m\), take it directly. Substitute \(z=n\theta\) and divide by the highest power of \(n\). At a solution its nonzero leading coefficient polynomial in \(\theta,v\) has modulus \(O(1/n)\). The estimate applies.

For the rational-function assertion, substitute \(\ell=(dn^2-n\theta)/16,\ m=g_n(n\theta)+v\) and \(s=n^{-1/2}\). The resulting nonzero rational expression has a Laurent expansion in integral powers of \(s\) with coefficients in \(\mathbb Q(\theta,\sqrt{d/\theta},v)\). Nonvanishing follows from the independence of the indeterminates \(\theta,v,s\). Indeed \(m\) is a translate of \(v\) by a function of \(n,\theta\). For clarity, handle numerator and denominator separately after clearing denominators. Each is a finite sum of powers of \(s\) times a polynomial in \(\theta,v,\sqrt{d/\theta}\) and powers of \((1-s^2\theta/d)^{1/2}\). The latter analytic factors have uniform Taylor remainders on the bounded \(\theta\)-interval. After factoring off the initial power of \(s\), each expression is
\[
                     b(\theta,v)+O(n^{-1/2}\theta^{-C_1})
\]
for a fixed \(C_1\), with \(b\ne0\) in that field. For any small fixed \(\epsilon>0\) less than \(1/4\), discard the inputs where either \(\theta\) or \(v\) is below \(n^{-\epsilon}\), and those where either norm of the two leading coefficients, cleared of powers of \(\theta\), is below \(n^{-\epsilon}\). These are finitely many small-polynomial conditions and cost a power saving. On the retained set the two leading coefficients have magnitudes between \(n^{-C_2\epsilon}\) and \(n^{C_2\epsilon}\) for fixed \(C_2\), by their conjugate products and the lower bound on \(\theta\), increasing \(C_2\) for constants. Hence
\[
   |G|\;=\;n^{j/2+O_G(\epsilon)},\qquad
   h=n^{9/4+O_d(\epsilon)}
\]
for a fixed integer \(j\), since \(m-g_n(z)=v\) in the fourth-root formula. Taking \(\epsilon\) sufficiently small makes these ranges disjoint. The identically zero function cannot equal \(h\). Finally there are \(O(Y)\) possibilities for \(n\), each \(z\) determines \(\ell\), and summing \(O(n^{1-\delta'})\) bounds proves the proposition. ∎

**Scope.** Unlike the Chebyshev example, the freely varying \(\ell\) does not automatically supply a saturated base. Marking \(0,\infty\) on \(\mathbb P^1_\ell\) gives log canonical degree zero with a count \(\log\ell\). Marking only infinity gives degree \(-1\) and zero count, the same slack. The extra prime in the denominator has full logarithmic cost here. The sparse theorem gives a restriction on fixed algebraic descriptions across the primes, with no assertion of summability over terminal lengths.
