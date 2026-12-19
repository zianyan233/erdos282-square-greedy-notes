# A restriction on rank-one terminal limits with two poles

This is a paper result. Its application to the greedy problem uses the [Round 3 rank-one reduction](repo-latest/docs/r3/core/backward.md), which assumes the [external truncated Vojta inequality](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L292). The sparse-pole lemma below is independent of the height conjectures. No proof of nontermination follows at present.

## Result

Use the moving terminal notation of [Round 3](repo-latest/docs/r3/height/backwards.md). Thus \(W=\log N\), \(\log q=o(W)\), \(n_0=N\), \(r_i=\sum_{i\le j\le0}n_j^{-2}\) and \(i\le0\) is a fixed offset. Write
\[
 w_i=\lim \frac{\log n_i}{W},\qquad
 H_i=\lim\frac{\log\operatorname{den} r_i}{W},\qquad
 C_i=H_i+2w_i-H_{i+1}\quad(i<0).
\]
The limits refer to the given diagonal sequence. One has \(w_i>0\), \(w_i\le (2/3)^{-i}\), \(2w_i\le H_i\le4w_i\) and \(C_i\ge0\).

**Theorem.** Assume the rank-one reduction applies, and some terminal window has two geometric poles in the union of its root pole sets. Then \(C_i>0\) at infinitely many offsets. In particular at *every* fixed offset
\[
             H_i<2\sum_{j<i} w_j\le4w_i.
\]
Indeed the first gap is \(\sum_{j<i}C_j\). A large jump in the root sizes alone does not count as a cancellation in this assertion.

Here is one arithmetic interpretation. If \(r_j=a/b\) is reduced, \(x=n_j\), \(g=(b,x^2)\), \(D=a x^2/g-b/g\) and \(d=(D,g)\), the exact denominator after the step is \(bx^2/(gd)\) by the [checkpoint](repo-latest/docs/PAUSE_CHECKPOINT_2026-12-19.md). Thus \(C_j\) measures \(\log(gd)/W\) in the limit. At each of the indicated infinitely many fixed offsets the gcd \(g\) itself has positive lower limit for its normalized logarithm, since \(d\mid g\).

An additional conclusion [in every rank](#a-finite-window-consequence-in-every-rank) gives arbitrarily many strictly subquadratic growth transitions in long enough fixed terminal windows, using either the exponent from Round 2, Theorem H, or an unspecified exponent from truncated Vojta alone.

The proof proceeds by excluding an infinite past with no degree cancellation. A sparse-pole lemma forces all sufficiently early Laurent polynomials in such a past to be binomials. Their principal parts force exact Pell quarterings, which the last part of the proof excludes. We give details of the lemma since the covering degrees may grow arbitrarily quickly compared with the offset.

## Sparse-pole lemma

Let \(R\in\mathbb C(t)\) be fixed. Let \(d,a\) be positive integers and let
\[
              x(s)=c s^{-a}\prod_{z\in S}(s-z)^{m_z},
 \qquad 0\notin S,\quad m_z\ge1,\quad \sum_{z\in S} m_z=2a=L>0.
\]
Assume \(c\ne0\) and \(R(s^d)+1/x(s)^2\) is regular at **every** zero of \(x\). Then for \(\delta=L/d\) sufficiently small in terms of \(R\),
\[
                              x(s)=A s^a+B s^{-a}.
\]
The same conclusion holds over any characteristic-zero field by embedding the finitely generated coefficient fields involved in a sequence of putative counterexamples into \(\mathbb C\), with one embedding on the coefficients of \(R\).

### Two coefficients at a pole

Each \(z\in S\) lies over a nonzero finite pole \(\alpha=z^d\) of \(R\) of even order \(2m_z\). In particular the multiplicities are uniformly bounded. For such a pole let \(A_\alpha,B_\alpha\) denote the first two nonconstant coefficients in the formal logarithm of \(v^{2m_z}R(\alpha e^v)\), after dividing by its nonzero constant term. Put
\[
       U(u)=\frac{1+u}{1-u},\qquad V(u)=\frac{u}{(1-u)^2},
\]
and assign value zero to both at \(u=1\) when summing on a finite group. Expansion at \(s=z e^h\) gives
\[
 \begin{aligned}
 -d A_\alpha &= \sum_{y\in S\setminus\{z\}} m_y U(y/z),\\
 -d^2 B_\alpha &= m_z/12-\sum_{y\in S\setminus\{z\}} m_y V(y/z)
                      &&(m_z\ge2).                                      \tag{1}
 \end{aligned}
\]
In fact the logarithm of \(x(ze^h)/h^{m_z}\), with its constant term normalized, has linear coefficient \(-a+m_z/2+\sum_{y\ne z}m_y/(1-y/z)\) and quadratic coefficient \(m_z/24-\sum_{y\ne z} m_y V(y/z)/2\). Matching the principal parts identifies the logarithmic coefficients through order \(2m_z-1\) after multiplication by \(-2\).

### Galois averages

Fix a finitely generated field \(K/\mathbb Q\) containing the coefficients of \(R\) and all its finite poles. Partition the nonzero finite poles into classes according to whether their ratio is a root of unity. Let \(M\) be a common multiple of the orders of those torsion ratios. Enlarge \(K\) to contain \(\mu_M\). The following elementary group facts will be used.

* The image fixing \(K\) on roots of unity contains all cyclotomic automorphisms congruent to \(1\) modulo a fixed \(m\) divisible by \(M\). Indeed over a pure transcendental subfield \(\mathbb Q(\mathbf t)\) the action is the full cyclotomic action, and passing to the finite extension \(K\) leaves a closed subgroup of finite index. Such a subgroup is open.
* For any fixed \(b\in K^\times\) of infinite multiplicative order, the conjugates of a chosen \(d\)-th root \(u\) of \(b\) over \(K(\mu_d)\) are \(u\mu_e\) with \(e\mid d\) and \(d/e\) bounded independently of \(d\). The subgroup statement follows since the extension is a splitting field and all \(d\)-th roots of unity are fixed. To see boundedness put \(r=d/e\), \(\beta=u^e\in K(\mu_d)\). Thus \(\beta^r=b\). On the abelian Galois group over \(K\) write \(c_\sigma=\sigma(\beta)/\beta\in\mu_r\) and \(\chi\) for the cyclotomic action. Commutativity yields
\[
      c_\sigma^{\chi(\tau)-1}=c_\tau^{\chi(\sigma)-1}.
\]
Choose \(\tau\) with \(g=\gcd(\chi(\tau)-1,r)\mid 2m\). This is possible by prescribing a unit congruent to \(1\) modulo \(m\) which has exact order of divisibility \(v_p(m)\) in its difference from \(1\) at \(p\mid m\), is \(2\) at odd primes outside \(m\), and \(3\) at 2 when \(m\) is odd. Using a Bézout combination with \(r\) gives \(c_\sigma^g=\xi^{\chi(\sigma)-1}\) for a fixed \(\xi\in\mu_r\). Hence \(\gamma=\beta^g/\xi\in K\) with \(\gamma^r=b^g\). If \(b\) is transcendental, take it as part of a transcendence basis. The valuation at \(b=0\) extended to \(K\), normalized to have integer values, bounds \(r\le g|v(b)|\). For algebraic \(b\), \(\gamma\) belongs to the fixed number field of algebraic elements in \(K\) and has height \((g/r)h(b)\). Bounded degree and height leave finitely many choices by the coefficient bound for the minimal polynomial. None is torsion, which bounds \(r\).

Average (1) over automorphisms fixing \(K\) in a finite splitting field containing the \(d\)-th roots of every pole and \(\mu_{Md}\). The labels \(m_z,A_\alpha,B_\alpha\) are fixed. When \(y^d/z^d\) is nontorsion, average first over the subgroup fixing \(\mu_d\). With \(u=y/z\), the averages over the orbit are
\[
    \frac1e\sum_{\xi\in\mu_e}U(u\xi)=U(u^e),\qquad
    \frac1e\sum_{\xi\in\mu_e}V(u\xi)=eV(u^e).
\]
These follow by the geometric series and logarithmic differentiation. The possible \(u^e\) belong to a fixed finite set avoiding 1. Thus after division by \(d,d^2\) respectively the combined contributions from outside the torsion class are \(O_R(\delta)\) at each \(z\).

For ratios in the same torsion class \(U(y/z)\) is purely imaginary. The first equation therefore gives \(\Re A_\alpha=O_R(\delta)\) at every occurring label, so \(\Re A_\alpha=0\) there when \(\delta\) is small. Returning to the unaveraged equation, choose \(z\) of largest modulus. Since \(\Re U(y/z)=(1-|y/z|^2)/|1-y/z|^2\), all \(y\in S\) have the same modulus. Consequently each \(V(y/z)<0\) for \(y\ne z\), and the second equation implies \(B_\alpha\ne0\) for every occurring multiple zero.

### Few exceptional zeros

Call \(z\) exceptional if \(m_z\ge2\) or \(A_{z^d}\ne0\). We show
\[
                  \#\{z\text{ exceptional}\}\ll_R \delta^{10}d.          \tag{2}
\]
Write \(n=Md\) and set \(\zeta_n=\exp(2\pi\mathrm i/n)\). Within each torsion class the possible \(z\)'s lie in one translate of \(\mu_n\). Record the multiplicities as a function \(f\) on \(\mathbb Z/n\) by identifying this translate with the cyclic group. Its normalized \(L^2\) norm is \(O_R(\sqrt\delta)\). For the in-class terms in (1) the averaged, divided sums, up to fixed factors, are normalized convolutions with the Galois averages of
\[
                    U(\zeta_n^j),\qquad V(\zeta_n^j)/n .
\]
Reflection \(j\mapsto-j\) does not affect the estimates.

We detail a uniform bound for these two operators. Use Fourier coefficients normalized by \(1/n\). The multipliers before Galois averaging, at \(0\le k<n\), are
\[
 \begin{split}
  &0\ (k=0),\quad 1-2k/n\ (1\le k<n),\\
  &-(1-n^{-2})/12 + k(n-k)/(2n^2).
 \end{split}                                                         \tag{3}
\]
The formulas follow by taking differences in \(k\), using \((1-u)U=1+u\) and \((1-u)V=(U-1)/2\) away from \(u=1\), and using that the sum over all \(k\) is zero. In particular the functions of \(k/n\) have bounded variation and integral \(O(1/n^2)\).

At frequency \(k\) of order \(r=n/\gcd(n,k)\), Galois averaging samples \(k/n\) over a union of equally weighted classes of reduced residues \(a/r\) with \(a\) fixed modulo \(g=\gcd(r,m)\). This holds by the congruence subgroup above and the Chinese remainder theorem. On each such class the average differs from the integral by \(O_m(\tau(r)/\varphi(r))\). Indeed expand coprimality by Möbius inversion. Each divisor prime to \(g\) gives a progression, with discrepancy in the sum bounded by the variation times an absolute constant, and the class contains \(\varphi(r)/\varphi(g)\) residues. Thus the averaged multiplier has magnitude \(O_{R,\epsilon}(r^{-1+\epsilon})\), using \(r/\varphi(r)\le\tau(r)\) and the elementary divisor bound. The exception \(r=1\) is harmless.

It follows that the multipliers have bounded counting \(\ell^{20/9}\) norm uniformly in \(n\), since there are at most \(r\) frequencies of order \(r\) and \((20/9)(1-\epsilon)>2\) for small \(\epsilon>0\). Fourier inversion with Hausdorff–Young, Hölder and Plancherel gives
\[
       \|T f\|_{L^{20}}\le\|\widehat{Tf}\|_{\ell^{20/19}}
           \le \|\widehat T\|_{\ell^{20/9}}\|\widehat f\|_{\ell^2}
           \ll_R \sqrt\delta
\]
for either convolution, with normalized spatial measure. Since the relevant nonzero \(A_\alpha,B_\alpha\) belong to a fixed finite set, an exceptional zero requires at least one averaged convolution to have magnitude bounded below by a fixed positive constant when \(\delta\) is small. The out-of-class terms \(O_R(\delta)\) and \(m_z/(12d^2)\) tend uniformly to zero. Summing the twentieth-moment bound over the fixed classes proves (2).

### Removing the exceptional zeros

For each pole \(\alpha\) write the principal part
\[
              R(\alpha e^v)=\sum_{p=1}^{2m_\alpha} c_{\alpha,p}v^{-p}+O(1)
\]
at the occurring even-order poles, inserting zero coefficients up to a common fixed maximum \(P\). At every \(1\le k<L\), the differential \(s^k x(s)^{-2}\,ds/s\) is regular at 0 and infinity. The residue theorem, or partial fractions, and the principal part matching give
\[
          \sum_{z\in S} z^k \sum_{p=1}^P
                 \frac{c_{z^d,p}}{(p-1)!}(k/d)^{p-1}=0.                 \tag{4}
\]
Indeed the logarithmic coordinate \(h\) gives \(ds/s=dh\), \(s^k=z^ke^{kh}\) at \(z\), with a common factor \(-1/d\) in the residue. Equation (4) splits into separate identities for the torsion classes. To verify this, the subgroup fixing \(K(\mu_d)\) acts on each \(z^k\) by a character. Across different classes these characters are distinct because the ratio has a conjugate multiplier group of order \(e\gg_R d\) before taking the \(k\)-th power, and \(k<\delta d<e\). Projecting onto the character spaces proves the assertion, allowing several characters within a single class.

In a class divide by a fixed representative raised to \(k\) and write the ratios as \(\xi_z\in\mu_n\). Define
\[
                      S_p(k)=\sum_{z\text{ in class}} c_{z^d,p}\xi_z^k.
\]
If the orbit of \(k\bmod n\) under the cyclotomic action fixing \(K\) contains at least \(P\) distinct indices \(l\) with \(1\le l<L\), then \(S_p(k)=0\) for every \(p\). Indeed use (4) at each such \(l\) and apply an automorphism carrying the \(l\)-th powers back to the \(k\)-th powers. The single polynomial with coefficients \(S_p(k)/(p-1)!\) vanishes at all \(l/d\), forcing its vanishing.

Only \(O_R(\delta^{-4})\) indices \(k\in[1,L)\) can fail this test. In fact, with \(r=n/\gcd(k,n)\) the orbit contains the reduced residue class of \(k/\gcd(k,n)\) modulo \(\gcd(r,m)\) as above. The number of its representatives with \(0<a/r<L/n\) is at least
\[
                  (\delta/M)\varphi(r)/\varphi(\gcd(r,m))-O_m(\tau(r)).
\]
For \(r\ge C_R\delta^{-2}\) this exceeds \(P\) when \(\delta\) is small, by the same divisor estimates. Summing the bound \(r\) on the number of frequencies for each smaller order proves the claim.

If even one exceptional zero exists, (2) gives \(d\gg_R\delta^{-10}\). There is now a consecutive run of \(\gg_R\delta^5d\) indices passing the test after removing the \(O_R(\delta^{-4})\) possible failures from the interval of length \(L-1\). For each \(p\ne2\), only exceptional zeros can have \(c_{z^d,p}\ne0\). A simple zero with \(A_\alpha=0\) has \(c_{\alpha,1}=0\) by the definition of \(A_\alpha\). The run is longer than the number of exceptional zeros by (2). The Vandermonde matrix on the distinct \(\xi_z\) therefore gives \(c_{z^d,p}=0\) for **every** \(z\) and \(p\ne2\), contradicting exceptionality.

Thus all zeros are simple with \(A_{z^d}=0\). Writing \(D=s\,d/ds\), the missing simple-pole coefficient of \(x^{-2}\) at each zero says \(D^2x(z)=0\). The polynomial \(s^a(D^2x-a^2 x)\) has degree below \(2a\) and vanishes at all \(2a\) zeros. Hence \(D^2x=a^2x\), proving the lemma.

## Application to the terminal tower

We spell out some field and sign details. Use \(F,E\) of the [rank-one reduction](repo-latest/docs/r3/core/backward.md). The base \(E\) consists of functions of height \(o(W)\) and is relatively algebraically closed in \(F\). We may take the compatible terminal curves over \(E\), extending to an algebraic closure to compute degrees. Geometric integrality and degrees over \(E\) follow by extending the finitely generated models of that reduction. Write \(X_j\) for the curve with field \(E(n_j,\ldots,n_0)\). Once there are two pole points, all earlier curves have two, with transition maps monomial between coordinates placing the poles at \(0,\infty\).

The two poles must be conjugate over \(E\). If each is rational, the genus-zero curve has a coordinate \(t\) over \(E\) with exactly those zero and pole. Both \(t,1/t\) are integral over \(E[n_j,\ldots,n_0]\). For instance a linear combination of the roots with poles at both points defines a finite map to the affine line on the complement of the two points. The monic equations for \(t,1/t\), evaluated on the sequence, have coefficients whose common denominator has log \(o(W)\), since the roots are integers and all the finitely many coefficient constants are in \(E\). The rational root bound for denominators applied to both gives \(h(t)=o(W)\), contradicting \(t\notin E\). Thus each nonconstant root has both poles with the same order.

We may use real coordinates and positive transition constants in a real closed field. One justification is to order \(F\) using the eventual signs of nonzero elements after a further diagonal extraction. In the real closure of \(F\) take the real closure \(E^{\rm rc}\) of \(E\) for the induced ordering. Each \(n_j\) exceeds every element of \(E^{\rm rc}\), by \(w_j>0\) and a polynomial root bound. The valuation ring of elements bounded by some positive member of \(E^{\rm rc}\) has formally real residue field containing \(E^{\rm rc}\). Its center on the proper curve after extension to \(E^{\rm rc}\) is a pole point of the roots. This point is rational over \(E^{\rm rc}\), since the residue field is formally real. Both poles then split there. Choose the coordinate on each curve to have a pole at this center and to be positive at the ordered generic point. A transition has the form \(t=c s^d\) with \(c>0\), which becomes \(t=s^d\) after rescaling the source for any one fixed target. This construction does not require an order-preserving embedding of the whole coefficient field into the real numbers.

Suppose \(C_j=0\) for every \(j<i\), taking \(i\) early enough to be in the two-pole regime. The degree formula in [Round 3](repo-latest/docs/r3/core/backward.md) gives
\[
                  \deg r_{j+1}=\deg r_j+2\deg n_j
\]
on each common curve. The formula uses \(h(r_j)=\log\operatorname{den}r_j\) eventually. Since \(r_{j+1}=r_j-1/n_j^2\), equality of degrees means the pole sets of \(r_j\) and \(1/n_j^2\) are disjoint. Indeed a common pole reduces the upper bound on the degree by at least the smaller order. Induction on any finite interval shows that, at **every** zero of \(n_j\) on \(X_j\), the pulled-back \(r_i\) has exactly the principal part of \(-1/n_j^2\).

Fix \(R(t)=r_i\) on \(X_i\). For the transition \(X_j\to X_i\) of degree \(d\) one has \(L=\deg_{X_j} n_j\) and \(L/d=w_j\deg_{X_i} N\to0\) as \(j\to-\infty\). The sparse-pole lemma therefore applies and makes \(n_j=A s^a+B s^{-a}\) for every sufficiently early \(j\). Binomiality is unchanged by rescaling the parameter. Also \(AB>0\). Otherwise there is a positive real zero of \(n_j\) where \(R(s^d)\) has negative leading coefficient at a double pole, impossible since \(R\) is a sum of reciprocal squares of real rational functions. For a zero \(z\) the coefficient of \(h^{-2}\) in \(-1/n_j(ze^h)^2\) is \(1/(4a^2 AB)>0\), and the coefficient of \(h^{-1}\) vanishes.

Now choose a new fixed cutoff \(l\) so early that every \(j<l\) is binomial. On \(X_l\) every finite nonzero pole \(\alpha\) of \(r_l\) must receive the principal part of one such earlier root on some pullback. Indeed, if none did, all preimages of that pole on \(X_h\) would be poles of \(r_h\) for every \(h<l\), by the disjoint decompositions. Their total multiplicity divided by \(\deg(X_h\to X_l)\) would be at least one, whereas \(\deg_{X_h}r_h/\deg(X_h\to X_l)=H_h\deg_{X_l}N\to0\). The covers are unramified at nonzero finite points. In the logarithmic coordinate at \(\alpha\) we obtain
\[
                r_l(\alpha e^v)=C_\alpha/v^2+O(1),\qquad C_\alpha>0.
\]

We next show why the possible positive real poles matter. Such a pole can persist on a single real branch through the entire tower. One cannot discard it by a degree comparison. In fact, the binomials force a Pell doubling sequence.

### Classification of the binomial past

Keep \(t\) on \(X_l\). For each \(j<l\) write \(t=s^{d_j}\) and
\[
 n_j=A_j s^{a_j}+B_j s^{-a_j},\quad A_jB_j>0,\qquad
 \lambda_j=2a_j/d_j=p_j/b_j
\]
in lowest terms. After the positive rescaling, coordinates on two levels of the tower over \(t\) differ by the corresponding power map. This follows by raising the transition to the covering degree and using positivity to remove a root of unity. The \(\lambda_j\)'s increase forward by a factor at least \(3/2\).

Write \(\rho_j=(B_j/A_j)^{1/\lambda_j}>0\) in the ordered real closed field. Each zero of \(n_j\) maps to a pole of \(r_l\) of the form \(\rho_j\) times a root of unity. Thus only finitely many radii occur. Fix one radius \(\rho\) and describe the fiber angles by rational numbers \(y\) with \(t=\rho\exp(2\pi\mathrm i y)\). Here exponential notation denotes compatible roots of unity, so no complex embedding preserving the ordering is needed. On the cover of degree \(d_j\) use \(s=\rho^{1/d_j}\exp(2\pi\mathrm i y/d_j)\). The zeros at this radius are exactly the progression
\[
                         y=\frac{b_j}{2p_j}(2k+1),\qquad k\in\mathbb Z.      \tag{5}
\]
Progressions at the same radius are disjoint. A common rational angle would give a shared pole on a common cover. Two sets of the form (5) meet if the corresponding \(\lambda_j\)'s have equal 2-adic valuation, by writing their ratio as a quotient of odd positive integers. Thus each 2-adic valuation occurs at most once per radius. Moreover \(p_j\) is bounded by the number of poles of \(r_l\), since (5) gives exactly \(p_j\) angles modulo 1.

For every angle \(\theta\bmod1\) of a pole at this radius, the disjoint progressions have total density one inside \(\theta+\mathbb Z\). Indeed on \(X_h\), count the preimages \(y=\theta+k\bmod d_h\). Each progression from \(h\le j<l\) hitting this angle accounts for fraction \(1/b_j\), by (5) and \(b_j\mid d_h\). Every remaining preimage is a pole of \(r_h\). The latter fraction tends to zero by the preceding degree bound. This establishes an identity of sums of nonnegative real numbers without requiring literal coverage of every preimage.

Some \(b_j\) is even. Otherwise distinct valuations and bounded \(p_j\) would allow only finitely many offsets. At a radius having even \(b_j\) there is a phase-zero pole, since \(p_j\) is odd. The progressions hitting phase zero have precisely the even denominators. Their total density satisfies
\[
            1=\sum_{j:\,\rho_j=\rho,\ 2\mid b_j}\frac1{b_j}
                    \le\sum_{v\ge1}2^{-v}=1 .
\]
It follows that exactly one \(b_j=2^v\) occurs for each \(v\ge1\), with no other even denominators. The phases hit by such a progression are all \(p_j\)-th roots of unity. A progression with odd denominator hits only phases whose reduced denominators are even. Consequently *each* phase hit by one of the even-denominator progressions must be hit by *all* of them, again by density one. The odd numerators \(p_j\) on this radius are therefore the same integer \(p\). The corresponding frequencies are \(p/2^v\) for every \(v\ge1\).

There can be only one such radius. Inserting another frequency between consecutive frequencies of this family would require their ratio to be at least \((3/2)^2>2\), which is impossible. All other radii have only finitely many offsets, as do all odd-denominator progressions. Hence for every sufficiently early \(j\), the only progressions belonging to the past \(k<j\) have this same radius and frequencies \(\lambda_j/2,\lambda_j/4,\ldots\).

We recover \(r_j\) on \(X_j\) for such \(j\). Its poles are exactly
\[
                            s^{2a_j}=B_j/A_j.                         \tag{6}
\]
To see this, the phases from earlier progressions (5) are \(y=2^{v-1}(2k+1)/\lambda_j\), \(v\ge1\). These give all integer multiples of \(1/\lambda_j\) modulo \(d_j\), including zero since \(d_j\lambda_j\) is an integer. Every pole arises from one of these earlier progressions by the same degree argument as at \(l\). The coefficients of \(v^{-2}\) in the logarithmic coordinates at the poles (6) are equal. Indeed the coefficient pulled back from the phase-zero pole of \(r_l\) is divided by \(d_j^2\), and the coefficients of \(r_l\) at all the phases in this family agree because each earlier binomial covers them all with the same coefficient. The principal parts have no simple term.

The rational function \((n_j^2-4A_jB_j)^{-1}\) has precisely the poles (6) with equal logarithmic double-pole coefficients and no simple terms, by factoring \(n_j^2-4A_jB_j=(A_js^{a_j}-B_js^{-a_j})^2\). Both this function and \(r_j\) vanish at zero and infinity. Matching their principal parts up to a common factor and comparing their leading terms at infinity therefore gives
\[
                      r_j=\frac1{n_j^2-4A_jB_j}.                       \tag{7}
\]
Here \(r_j n_j^2\to1\) at infinity by the strictly increasing pole orders. The phase-zero coefficient on \(X_l\) is \(1/(\lambda_j^2 A_jB_j)\), by pulling back to a zero of \(n_j\). Hence \(4A_{j+1}B_{j+1}=4A_jB_j/4\) for every sufficiently early \(j\).

This proves that no cancellation in an infinite past would force infinitely many consecutive exact quarterings. We now exclude this last alternative, even without the two-pole hypothesis.

### Two special cases with one pole

The conclusion about infinitely many \(C_j>0\) also applies to the following two types of one-pole towers.

1. Suppose a finite point of some \(X_l\) has only one geometric preimage on each earlier curve. Any earlier cutoff has the same property by lifting that point. Under a no-cancellation past choose \(l\) sufficiently early, and center coordinates at the unique preimages, with the root pole at infinity. The transitions to \(X_l\) become \(t=s^d\) over algebraically closed constants. The root \(x=n_j\) is now an ordinary polynomial of degree \(L\), still with \(L/d\to0\) and exact principal part matching at every zero to \(-R(s^d)\), \(R=r_l\). It cannot have a zero at zero once \(2L<d\), since any pole order contributed by \(R(s^d)\) there is at least \(d\). The first equation of (1) for an ordinary polynomial becomes
\[
                  -d A_\alpha=L+\sum_{y\ne z}m_y U(y/z).
\]
The same Galois average gives \(\Re A_\alpha=0\) for each occurring label when \(L/d\) is small. At a zero of largest modulus the right side has real part at least \(L>0\), impossible.
2. Suppose there are compatible real coordinates \(t_j\) with root poles at infinity, in which every sufficiently early transition is a Chebyshev polynomial \(T_d\) defined by \(T_d((z+z^{-1})/2)=(z^d+z^{-d})/2\). Pull back each curve by \(t_j=(s_j+s_j^{-1})/2\). This doubles every degree and preserves every degree equality. Each polynomial root becomes a Laurent polynomial with equal orders at the two poles, and the covering transitions lift to positive power maps. The sparse-pole argument and binomial classification above apply verbatim to the lifted rational functions, since only these Laurent properties, positive real coefficients of the coordinate changes, and the sum of reciprocal squares were used. This again forces (8), which is excluded below on the original one-pole tower.

## No infinite past of exact quarterings

**Proposition.** Under the [Round 3 moving-stop theorem](repo-latest/docs/r3/height/backwards.md) and the associated rank-one reduction, no moving terminal limit of any rank can satisfy
\[
 s_{j+1}=s_j/4\quad\text{for every sufficiently negative }j,
               \qquad s_j=n_j^2-1/r_j.                              \tag{8}
\]
In particular the preceding classification and this proposition prove the theorem.

### Reduction to a single departure

All statements below are identities of functions, so they specialize to exact identities for all sufficiently late members of the diagonal sequence at each fixed offset. For \(j<0\), \(s_j>0\), and \(s_0=0\). The remainder equation gives
\[
        1/r_{j+1}=n_j^4/s_j-n_j^2 .
\]
At an exact quartering, \(n_{j+1}=n_j^2/\sqrt{s_j}-\sqrt{s_j}/2\) with the positive root. Thus \(\sqrt{s_j}=(2n_j^2-s_j)/(2n_{j+1})\) is rational on specialization. It satisfies the monic polynomial \(X^2+2n_{j+1}X-2n_j^2=0\), so is an even integer. Put \(Q_j=\sqrt{s_j}\). During quartering \(Q_{j+1}=Q_j/2\) and \(u_j=n_j/Q_j\) satisfies \(u_{j+1}=2u_j^2-1\).

Assume (8) and take \(i\) the first index with \(s_{i+1}\ne s_i/4\). Necessarily \(i<0\). Put \(Q=Q_i,\ x=n_i,\ u=x/Q\). In particular \(Q\) is a positive integer on specialization, by quartering at \(i-1\). All the \(Q_j\) for \(j\le i\) belong to \(E\) because for every earlier \(h\) we have \(Q_h=2^{i-h}Q\) and \(Q_h<n_h\), so the normalized height of \(Q\) is bounded by \(w_h\to0\). The Chebyshev recursions make all predecessors algebraic over \(E(x)\), and \(r_i=1/(x^2-Q^2)\). By the moving-stop theorem the remaining roots are algebraic over \(E(r_i,n_j:j<i)\). Thus \(F/E\) has rank one.

The following two models allow us to use positivity and polynomial parts.

* If a window has two poles, choose a fixed early window \(X_l\), \(l<i-1\), with the two conjugate poles and oriented real coordinates as above. On it \(u^2-1\) has no odd-order zero. Otherwise such a zero would have \(\deg(X_h\to X_l)\) distinct preimages on every earlier \(X_h\), since the transition is monomial away from zero and infinity. But \(u^2-1\) is \(u_h^2-1\) times a square by iterating the quadratic recurrence, and \(\deg_{X_h}(u_h^2-1)/\deg(X_h\to X_l)=2w_h\deg_{X_l}N\to0\). The two poles have even orders for \(u^2-1\). Thus over algebraically closed constants \(u^2-1\) is a square by factorization on the projective line. Consequently
\[
          u=(T+T^{-1})/2,\qquad v=(T-T^{-1})/2,\qquad v^2=u^2-1,         \tag{9}
\]
where \(T=u+v\) is a positive constant times a positive integral power of the oriented parameter. In fact \(T,T^{-1}\) have no poles away from the two marked poles. Choose \(v\sim u\) at the selected pole. Both \(T,v\) are defined over the quadratic field splitting the poles because the choice of leading sign is unique and invariant under automorphisms fixing that pole. Conjugation over \(E\) interchanges \(T,T^{-1}\), since the leading sign reverses at the other pole. The same construction applies to \(u_{i-1}\) if needed. In particular \(u\) assumes all real values greater than 1 on the positive parameter ray over the real closed coefficient field.
* If all windows have one pole, it is rational and the roots on each window are polynomials in a parameter with that pole at infinity. On some sufficiently early window every root is a polynomial in the earliest \(u_h\) itself. To prove this, begin at \(h=i\) with \(x\) and \(r_i\) rational in \(u_i\). Inductively suppose a finite initial list through some post-departure position has been expressed polynomially in \(u_h\), making the next incoming remainder rational in \(u_h\). Replace \(h\) by \(h-1\). The order of this remainder at infinity as a function of \(u_{h-1}\) is even by substitution \(u_h=2u_{h-1}^2-1\). Its positive inverse square root has a Laurent expansion with integral exponents at infinity. The next root differs from its polynomial part by a bounded amount at the chosen pole. Since on the curve both expressions are polynomials with only this possible pole, their difference is a constant. Iterating over the finitely many remaining roots proves the assertion. All polynomials descend to \(E\) by uniqueness, since their argument is transcendental over \(E\). This also identifies the window function field as \(E(u_h)\). Thus in this case too \(u\) assumes all real values greater than 1 by taking \(u_h>1\).

For clarity, statements about polynomial parts use the order at the pole through which the sequence escapes. A function bounded there in the ordered field cannot have a pole, since a local coordinate at the point has infinitesimal absolute value relative to every positive constant. Equivalently one can truncate the finite formal expansion and compare squares, using the order of the inverse remainder and its positive leading coefficient. Conjugate poles transfer the principal part algebraically. A function without poles on a projective curve is constant. In both models **no root in the suffix can vanish at a real point with \(u>1\)** since the sum of the reciprocal squares would then have a pole with positive leading coefficient, whereas \(r_i=1/(Q^2(u^2-1))\) is finite there.

### The second and third roots

The next root \(y=n_{i+1}\) has a bounded difference from
\[
       (r_{i+1})^{-1/2}=Q u\sqrt{u^2-1}
                          =Q(u^2-1/2)+O_E(u^{-2}).
\]
Here and below the subscript permits constants from the ordered coefficient field, and all displayed expansions concern the branch \(u\to+\infty\). The polynomial part has coefficients in \(E\), so agrees with the principal parts at both poles in the two-pole case. It follows that
\[
           y=Q(u^2-1/2)+e,\qquad e\in E,\quad 0<e<1.                \tag{10}
\]
Indeed a negative constant violates the lower greedy bound at the pole, zero is the excluded quartering, and the true inverse root is strictly below the displayed polynomial part. The choice \(y\) leaves a positive remainder. Put
\[
   K=2e/Q,\qquad c=(K-1)/2,\qquad \lambda=c^2/K.
\]
On specialization, \(Q^2 K=2Qe\) is a positive integer strictly below \(2Q\), congruent to \(Q^2-2x^2\) modulo \(2Q\). Hence \(K\le1\) and \(c\le0\), using the congruence if \(Q=1\).

For \(z=n_{i+2}\) the incoming remainder and its positive inverse square root are
\[
 r_{i+2}=\frac{K u^2+c^2}{Q^2 u^2(u^2-1)(u^2+c)^2},\qquad
 L=\frac{Q}{\sqrt K}\sqrt{u^2-1}(u^2+c)(1+\lambda/u^2)^{-1/2}.    \tag{11}
\]
The leading coefficient \(Q/\sqrt K\) of \(z/u^3\) lies in the residue field of the pole, either \(E\) or the quadratic splitting field. In the latter case suppose first that \(\sqrt K\notin E\). By (9) and conjugation,
\[
             z=\frac{Q}{\sqrt K}v(u^2+c-\lambda/2)+f,\qquad f\in E .
\]
The prescribed term matches the principal part at the selected pole by (11), and hence at its conjugate as the expression is invariant. It has opposite infinite signs as \(T\) runs from \(0^+\) to \(+\infty\), so \(z\) has a real zero on that ray. Only \(T=1\) is allowed, forcing \(f=0\). Here \(c<0\), since \(c=0\) gives \(K=1\). But
\[
 (u^2+c)(1+\lambda/u^2)^{-1/2}
 =u^2+c-\lambda/2+
       (3\lambda^2/8-c\lambda/2)u^{-2}+O_E(u^{-4})
\]
has strictly positive first omitted coefficient. This makes \(z<L\), impossible.

Therefore \(\sqrt K\in E\), and \(m=Q\sqrt K\) specializes to a positive integer since its square is integral. Now the principal part is symmetric and gives
\[
 z=\frac{Q^2}{m}(u^3+b u)+f,\quad
 b=c-(1+\lambda)/2=\frac{3-6D-D^2}{8D},\qquad
 D=1/K=Q^2/m^2,\quad 0\le f\le1 .                                 \tag{12}
\]
The bounds on the constant \(f\in E\) follow from \(0\le z-L<1\) and the error of order \(u^{-1}\) in this polynomial part.

We claim \(Q=1\). If \(Q\ge9\), then \(D>Q/2\ge9/2\), so
\[
                 1+b=(3+2D-D^2)/(8D)<-1/5.
\]
Since \(Q^2/m=Q\sqrt D>9\), (12) is negative at \(u=1\) and positive for sufficiently large \(u\), giving a forbidden root with \(u>1\). For \(2\le Q\le8\) the congruence
\[
                0<m^2<2Q,\qquad m^2\equiv Q^2-2x^2\pmod {2Q}
\]
leaves only \((Q,m)=(3,1),(6,2)\), by testing \(x\bmod Q\). Both give \(D=9\) and the same contradiction.

### The fourth root

With \(Q=1\) one has \(m=1,\ y=x^2\). Also \(x=n_{i-1}^2/2-1\) is odd, since \(n_{i-1}\) is integral and even. Formula (12) forces
\[
               z=x^3-(x-1)/2
\]
by integrality. Thus the next remainder is positive, and for \(w=n_{i+3}\)
\[
 L_4=(r_{i+3})^{-1/2}
     =\sqrt{x-1}\,\frac{2x^2z}{\sqrt{4x^2-3x+1}}.
\]
Set \(u'=u_{i-1}=n_{i-1}/2\), so \(x=2(u')^2-1\). The leading coefficient of \(w/(u')^9\) is \(16\sqrt2\). Since every element of \(E\) evaluates to a rational, \(\sqrt2\notin E\). This rules out the single rational pole. In the other case the splitting field is \(E(\sqrt2)\). Use (9) for \(u'\), with corresponding parameter \(T'\) and \(v'=(T'-(T')^{-1})/2\). Both \(\sqrt2\) and \(v'\) change sign under conjugation, so their product is invariant. Direct expansion gives
\[
 \frac{2x^2 z}{\sqrt{4x^2-3x+1}}
 =P(x)+\frac{9005}{262144x}+O_E(x^{-2}),\qquad
 P(x)=x^4+\frac38x^3-\frac{53}{128}x^2+
                       \frac{311}{1024}x+\frac{4019}{32768}.
\]
At the selected pole \(\sqrt{x-1}=\sqrt2\,v'\). Thus \(w=\sqrt2\,v'P(x)+g\) with \(g\in E\), again by matching at both poles. The expression crosses zero somewhere on the positive \(T'\)-ray, by its opposite signs at the ends. Only \(T'=1\) can give a zero because \(x=2(u')^2-1>1\) everywhere else on this ray. Therefore \(g=0\), and the positive omitted coefficient gives \(w<L_4\). This contradicts the greedy inequality and proves the proposition. In the real closed coefficient field the zero-crossing arguments above use only the polynomial intermediate value property, after clearing nonvanishing denominators.

## A finite-window consequence in every rank

Assume in addition [Round 2, Theorem H](repo-latest/docs/r2/height/POWER.md), either via its external four-term input or the alternative comparison given there. Take the exponent \(0<\eta\le10/79\) of that theorem. We obtain
\[
                  \liminf_{j\to-\infty}\frac{w_{j+1}}{w_j}
                            \le 2-\eta/16.                            \tag{13}
\]
The earlier near-quadratic gap in Theorem H concerned a single infinite *forward* rational expansion. For the moving *backward* limit, an infinite string of exact quarterings is arithmetically possible at successively earlier offsets because the integer coefficients double going backward. The proposition excludes this configuration by using the finite stop.

Indeed put \(\rho=2-\eta/16\), and suppose \(w_{j+1}\ge\rho w_j\) for every sufficiently early \(j\). Write \(B_j=\sum_{k<j}w_k\), so \(B_j\le w_j/(\rho-1)\). At an actual input with denominator \(q\), let
\[
           A_j=q\left(\prod_{k<j}n_k^2\right)r_j
\]
where the product runs over the whole preceding word. For fixed \(j\), \(\log A_j/W\to2(B_j-w_j)\). Indeed \(\log q/W\to0\) and the contribution to the normalized prefix sum from indices before an early fixed cut \(h\) is at most \(2w_h+o(1)\) by the same reverse-growth bound as in Round 3. Also \(\log r_j/W\to-2w_j\).

For \(a=0,1,2\), at each sufficiently early fixed \(j\),
\[
 B_{j+a}-w_{j+a}
       \le \rho^a\frac{2-\rho}{\rho-1}w_j .
\]
For \(a=2\) use \(B_j+w_j-(\rho-1)w_{j+1}\) as an upper bound. Thus every coefficient \(A_j,A_{j+1},A_{j+2}\) has limiting log relative to \(\log n_j\) at most \(2\rho^2(2-\rho)/(\rho-1)<\eta\). Theorem H forces \(s_{j+1}=s_j/4\) at each such fixed \(j\), giving the excluded configuration (8). This proves (13).

In the fixed-margin windows, for **every** positive integer \(s\) there exist \(k,A,N_*\) such that every finite stop with \(N>N_*\) and \(N\ge q^A\) has at least \(s\) transitions
\[
                            n_{j+1}< n_j^{\,2-\eta/32}
\]
among its last \(k\) roots. Otherwise take \(k,A,N_*\) growing to infinity and witnesses with fewer transitions. The lengths tend to infinity by the elementary repeated ceiling bound, so every fixed offset is eventually available. Extract the diagonal limit. By (13) there are \(s\) fixed offsets with limiting ratio strictly below \(2-\eta/32\). Their inequalities all hold in the selected windows eventually, a contradiction. This gives neither an effective bound for \(k\) nor a positive proportion of transitions.

**Removing the extra four-term input.** The qualitative version with an unspecified absolute \(\eta>0\) follows already from the rank-one curve comparison under truncated Vojta. In fact, for any three positive consecutive remainders with first roots \(x,y\) and defects \(s=x^2-1/r\), \(t=y^2-1/r'\), one has, for some absolute \(\kappa>0\) and all sufficiently large \(x\),
\[
        t=s/4 \quad\text{or}\quad \max(h(s),h(t))\ge\kappa\log x .
\]
Otherwise extract a sequence of failures with heights \(o(\log x)\), and take the diagonal function field and negligible-height field on \((s,t,x,y)\) at scale \(\log x\). All tuple heights are \(O(\log x)\) by \(y^2=x^4/s-x^2+t\). Over the negligible-height field the integer coordinates \(x,y\) have rank one. The genus-zero conclusion of the [rank-one comparison](repo-latest/docs/r3/core/backward.md) applies directly because its proof uses only a finite tuple of negligible-height base functions, integral coordinates of comparable bounded heights with at least one of positive normalized height, and truncated Vojta. Equivalently take the relative algebraic closure of \(\mathbb Q(s,t)\) in the tuple field as the small base. Yet \(y^2=x^4/s-x^2+t\) is a double cover with four distinct simple branch points, as \(st\ne0\) and \(4t\ne s\). It has genus one by Riemann–Hurwitz, a contradiction. Since \(s_j=A_{j+1}/A_j\), the preceding coefficient bound now gives (13) and its finite-window consequence for \(\eta=\min(\kappa,10/79)\). This latter choice makes no claim about computability.

### Length and height

There is a uniform asymptotic consequence for whole words. Let \(m\) be the number of selected roots. Along any family in the fixed-margin windows with \(\log q=o(\log N)\) and \(N\to\infty\),
\[
               \frac{\log N}{2^m\log(2q)}\longrightarrow0,
  \qquad m-\log_2\!\left(\frac{\log N}{\log(2q)}\right)
                  \longrightarrow+\infty.                              \tag{14}
\]
To see this, temporarily index the roots by \(j=1,\ldots,m\) and set
\[
         M_j=\tfrac12\log q+C+\sum_{h<j}\log n_h .
\]
With \(C\) a sufficiently large fixed constant depending on the margin, \(\log n_j\le M_j\). Indeed the positive remainder at entry is at least \(1/(q\prod_{h<j}n_h^2)\) and the ceiling costs at most a fixed factor. The bounded initial consecutive prefix is absorbed by \(C\). Hence \(M_{j+1}\le2M_j\). For each of the selected transitions,
\[
    M_{j+2}\le M_j+(3-\eta/32)\log n_j\le(4-\eta/32)M_j.
\]
Among \(2s\) transitions one can take \(s\) disjoint pairs of consecutive indices. The uniform bound above gives at least that many pairs eventually, so \(M_{m+1}\le2^m(1-\eta/128)^s M_1\). Now take the limit for fixed \(s\), then let \(s\to\infty\), proving (14).

For the prime bins of the question, restrict \(E_\ell(j)\) to stops using at most
\[
                 \log_2\big(7/3+j\log 2/\log\ell\big)+B
\]
roots, where \(B\) is any fixed real constant. This restricted count is zero for \(j/\log\ell\) sufficiently large depending on \(B\), by the lower endpoint of the bin and (14). The implicit threshold is independent of \(\ell\). The unrestricted bins allow longer words.

### An unconditional specialization

Suppose a moving terminal sequence gives a diagonal field \(F\) of transcendence degree **one over \(\mathbb Q\)**. Under this additional restriction the theorem, its two one-pole special cases and the exclusion of (8) are unconditional paper results, using classical Siegel as in the [Round 3 departure proof](repo-latest/docs/r3/audit/departure.md). Indeed the only elements of \(F\) algebraic over \(\mathbb Q\) are rational by rational specialization. Every nonconstant function \(f\in F\) makes \(N\) algebraic over \(\mathbb Q(f)\), so the root height bound gives \(W\ll_f 1+h(f)\). Thus \(E=\mathbb Q\). Each fixed window is an affine curve of integral tuples with infinitely many distinct points. Siegel gives genus zero and at most two geometric points at infinity on its smooth projective model, which are precisely the union of the root pole sets. A rational point off the singularities supplies a rational parameter on this model. Standard height functoriality on the projective line gives \(h(f)/W\to\deg(f)/\deg(N)\) on the window. These are all the curve facts used above, and the step deducing rank one from the moving-stop theorem is unnecessary under the present hypothesis. The restriction on \(F\) has not been proved for a general moving terminal family.

## Scope and remaining gap

The sparse-pole lemma, the classification of the binomials and the local calculation at departure are paper arguments. [A symbolic replay](experiments/reachability/checks.py) tests the coefficient identities, the small congruence enumeration and the Fourier multipliers in finite examples. It does not verify the limiting argument or the external height inequality.

The remaining cases include higher rank, general one-pole towers and two-pole towers with infinitely many genuine denominator losses. The quartering proposition excludes one type of past in all ranks. It permits the departure to be arbitrarily far from a finite stop, exactly the possibility in the singular family after the [Round 3 forward theorem](repo-latest/docs/THEORY_REPORT_R3.md). The argument gives no summable bound for the number of distinct initial numerators. In particular it does not establish a conditional disproof.
