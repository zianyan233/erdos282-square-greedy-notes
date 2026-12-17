# Sparse lower bounds inside the prime-slice interval

Write \(I=[1/20,1/12]\) and \(N(x)=+\infty\) on nonterminating admissible rationals, the final root on terminating inputs. The following lower bounds concern a sparse family of numerators in this same interval. They give no positive-density claim and leave the all-depth tail open.

After a normal greedy root \(h\ge 4\), the remaining mass is strictly below
\((2h-1)/(h^2(h-1)^2)\). This is less than \(\min(1/h^2,4/h^3)\) for \(h\ge4\), so every further positive step is the ordinary ceiling of the inverse square root. The next root is at least \(h^{3/2}/2\). If an inert prime \(\ell\equiv3\bmod 4\) has odd valuation in the reduced denominator, the maximal \(\ell\)-valuation of the roots occurs at least three times in a terminating word. Indeed after clearing by the square of the root lcm, the right side vanishes modulo \(\ell\), while one or two unit squares cannot sum to zero there.

## A bound for every sufficiently large inert prime

For fixed \(0\le\beta<1\) and every sufficiently large inert prime \(\ell\), each
\[
 \lceil\ell/16\rceil\le p\le\lceil\ell/16\rceil+\lfloor\ell^\beta\rfloor
 \quad\text{satisfies}\quad
 N(p/\ell)\gg(\ell/d)^{81/32}\gg\ell^{81(1-\beta)/32},
 \qquad d=16p-\ell.
\]
In particular a bounded displacement from \(\ell/16\) gives exponent \(81/32\).

The first root is 4. The next two are
\[
 n=\lceil 4\sqrt{\ell/d}\rceil,\qquad
 m=\lceil 4n\sqrt{\ell/\Delta}\rceil,\qquad
 \Delta=d n^2-16\ell>0.
\]
Here \(n<\ell\), \(d<\ell\), so equality in the first ceiling is impossible. If \(m\ge\ell\), then \(\Delta<16 n^2\ell/(\ell-1)^2\ll 1/d\). Thus \(d,\Delta\) range over a bounded finite set and
\(m/\ell>16/\sqrt{d\Delta}\) with difference \(O(1/\ell)\), using \(d n^2=16\ell+\Delta\). None of these finitely many strictly right-hand intervals contains an integer for large \(\ell\). Hence neither root is a multiple. Termination requires three further roots, giving four growth steps from \(n\) and the claimed exponent.

## A prime family reaching \(117/32-\epsilon\)

Fix \(0<\beta<2/9\). For all sufficiently large \(X\), there are
\[
  \gg_{\beta}X^{1-\beta}/\log^2 X
\]
distinct reduced inputs \(p/\ell\in I\) with \(\ell\in(X,2X]\) prime, \(\ell\equiv 3\bmod 4\), such that
\[
                 N(p/\ell)\gg_\beta\ell^{81/32+81\beta/16}.
\]
The exponent can approach \(117/32\) from below. The number of distinct denominators is at least \(X^{1-\beta-o(1)}\).

**Prime supply.** Put \(U=X^\beta\). Use \(u=16v\in[U,2U]\) with \(v\) odd prime. The desired progression
\[
                       \ell\equiv u^2/16-1\pmod{u^2}
\]
is reduced and inert. By [Baier and Zhao, Theorem 4, equation (2.8)](https://arxiv.org/pdf/math/0602116#page=2), the sum over \(u\le Y^{2/9-\epsilon}\) of \(u\) times the maximal absolute error in approximating \(\psi(Y;u^2,a)\) by \(Y/\varphi(u^2)\), over reduced \(a\), is \(O_{\epsilon,A}(Y/\log^A Y)\). Choose \(\epsilon>0\) with \(\beta<2/9-\epsilon\). At \(Y=X,2X\) the summed errors without the weight over our \(u\)'s are \(O(X/(U\log^A X))\). The main term for the difference totals \(\gg X/(U\log X)\) by the ordinary prime number theorem applied to \(v\). Proper prime powers contribute \(O(U\sqrt X\log^2 X)=o(X/(U\log X))\), using \(\beta<1/4\). Removing the prime weight leaves \(\gg X/(U\log^2 X)\) pairs.

**The roots and the exceptional count.** For each pair put
\[
           \frac{p}{\ell}=\frac1{16}+\frac1{u^2}+\frac1{\ell u^2}.
\]
Indeed \(p=(\ell(1+u^2/16)+1)/u^2\) is integral since \(u\) is a multiple of 16, and \(0<p<\ell\). The first two roots are \(4,u\) for large \(X\), since \(\ell\gg u\). The next are
\[
 n=\lceil u\sqrt\ell\rceil,\qquad
 m=\left\lceil u n\sqrt{\ell/\Delta}\right\rceil,\qquad
 \Delta=n^2-u^2\ell>0.
\]
As \(n<\ell\), only \(m\) could be a multiple of \(\ell\). If \(m=k\ell\), then
\[
 (k\ell-1)^2\Delta<u^2 n^2\ell\le k^2\ell^2\Delta,\qquad
 0<u^2\Delta\le D\ell<(u^2+2k)\Delta,\qquad D=k^2\Delta-u^4.
\]
Because \(n\le2u\sqrt\ell\) and \(k\ell-1\ge k\ell/2\),
\[
 k^2\Delta\le16u^4,\quad k\le4u^2,\qquad
 1\le D\ll (u^6/k^2+u^4/k)/X .
\]
In particular \(D<v^2\) for all large \(X\), by \(\beta<1/4\). Thus \(v\nmid n\), since otherwise \(v^2\mid\Delta\) and \(v^2\mid D\). For fixed \(u,k,D\), the integer \(\Delta\) is determined. The progression for \(\ell\) fixes \(n^2\) modulo \(v^4\) because \(v^2\mid u^2\). A unit square has at most two roots modulo \(v^4\), so \(n\ll u\sqrt X\) leaves \(O(1+\sqrt X/u^3)\) choices for \(n\), and each determines \(\ell\). Summing the possible positive integers \(D\) over \(k\le4u^2\) costs \(O(u^6/X)\). Per \(u\), the total bad count is
\[
 O\big((1+\sqrt X/u^3)u^6/X\big)=o\big(X/(U^2\log^2 X)\big)
\]
with a power saving, again by \(\beta<1/4\). This preserves the asserted number of pairs. Each surviving input still needs three multiples of \(\ell\) after \(m\) if it terminates. Consequently \(N\gg n^{81/16}\), giving the stated inequality. Distinct pairs give distinct rationals by reducedness and uniqueness of the second root. Also \(u^2/16\mid\ell+1\), so any denominator occurs at most \(X^{o(1)}\) times. ∎

The same counting argument requires only \(\beta<1/4\) once a prime supply is established. The stated unconditional range uses precisely the square-modulus theorem cited above.

## An explicit composite family exceeding every fixed polynomial

This is a placement in \(I\) of the Pell doubling mechanism already present in [OMA.fast_departure](../../prior-sq.lean#L1212), which starts at \(1/(4^L-1)\) and controls the first large non-unit remainder. Here the aim is a lower bound in terms of the **reduced input denominator in \(I\)**, retaining a prescribed pair of starting roots and an unused inert factor.

For \(b\ge4\), set
\[
 u=2^b,\qquad T=9u/4,\qquad q=T^2-1,\qquad
 x=\frac1{16}+\frac1{u^2}+\frac1{q u^2}=\frac{q+81}{16q}.
\]
The numerator \(p=(q+81)/16\) is integral, since \(4\mid T\), and is coprime to \(q\), since \(3\nmid q\) and \(q\) is odd. This input lies in \(I\) with ordinary first roots \(4,u\) by the same estimates as above. Define positive integers
\[
 T_i+S_i\sqrt q=(T+\sqrt q)^{2^i},\qquad
 v_i=u S_i/2^i,\qquad h_i=u T_i/2^i\quad(0\le i\le b).
\]
The recurrence \(S_{i+1}=2S_iT_i\) gives \(v_{i+1}=v_iT_i\), including an integral \(v_{b+1}\). Before \(h_0\) the remainder is \(1/(qv_0^2)\). Inductively
\[
 0<h_i-v_i\sqrt q=\frac{u}{2^i(T+\sqrt q)^{2^i}}<1,
 \qquad h_i^2-qv_i^2=u^2/4^i,\qquad
 \frac1{qv_i^2}-\frac1{h_i^2}=\frac1{qv_{i+1}^2}.
\]
Hence each \(h_i\) is the greedy root. Now \(h_b=T_b\ge T^{2^b}\) by \(T_{i+1}=2T_i^2-1\). All roots through \(h_b\) are coprime to \(q\) because \(T_i^2\equiv1\bmod q\). As \(q\equiv3\bmod4\), it has an inert prime factor of odd valuation. At least three further roots are required on termination. This proves
\[
 N(x)\gg T^{(27/8)2^b}
       =\exp\big((3/4)\sqrt{q+1}\log(q+1)\big).
\]
The product of any fixed polynomial in \(q\) with a constant is eventually smaller. At \(i=b+1\), \(T_i\) is odd and \(uT_i/2^i\) is a half-integer, ending the exact formula. The family varies \(x\) with \(b\).

[Exact finite checks](sparse_check.py) exercise both constructions. They do not check the asymptotic prime estimate or establish any nontermination.
