# All-prime pricing for square-greedy families

**The unconditional disproof remains open.** I found an integral probe whose Smith factors detect every outside prime of every terminating word, including primes private to one word. The probe also shows why this detection alone cannot finish the count. For whole words its forced divisor cancels *exactly* out of the determinant, leaving a Vandermonde expression in the original numerators. The remaining unknown is how to bound the outside height or constrain the set of primes that can occur.

The main Lean results are [`smith_layers` and `lcm_budget`](proofs/SmithLayers.lean), [`cancellation`](proofs/WholeWord.lean), [`outside_mass` and `threshold`](proofs/OutsideMass.lean), and [`orbit_count`](proofs/RankSupport.lean). The finite inequalities are unconditional for families satisfying their stated hypotheses. Section 4 spells out the additional estimates that would suffice for a disproof. [SIEVE.md](SIEVE.md) gives a separate count for families sharing a prime set, with unrestricted terminal heights and multiplicities.

Write \(a_i/q\) for the inputs, \(p\) for a prime, \(M\) for the number of inputs, \(Q=\log q\), and \(I=[1/20,1/12]\). All logarithms here are natural. Throughout, the geometric half-perimeter is denoted by \(\Delta\), reserving \(W_i(S)\) for the arithmetic cost of word \(i\).

## 1. Which adelic comparisons apply

The supplied [Simultaneous adelic comparison](ref-atg-texts/sim-adelic.txt) of December 14 contains the matrix formula on page 1, Definition 1.2 on page 2 and Theorem 1.3 on page 3. The companion [Arithmetic tensor geometry](ref-atg-texts/atg.txt), dated December 9 in this copy, states the shared-index cost in binary units. The text extractions include the later window theorems.

### Integral matrices

Let \(T\) be a rectangular integer matrix of positive rational rank \(r\), with nonzero Smith entries \(d_j>0\). Put \(F=\|T\|_F\). For every \(\lambda>0\),
\[
 \ell_p(d,\lambda)=\log\frac{r}{\sum_{j=1}^r p^{-\lambda v_p(d_j)}},
 \qquad
 \boxed{\sum_p\ell_p(d,\lambda)
   \le \frac{\lambda}{r}\log\prod_j d_j
   \le \lambda\left(\log F-\tfrac12\log r\right).}
\tag{1}
\]
This strengthens the introduction's bound \(\lambda\log F\). A nonzero integer multiple of the identity gives equality throughout (1). As \(\lambda\to\infty\) the denominator approaches \(r_p=\operatorname{rank}_{\mathbf F_p}T\). The derivative of the loss at zero is \(\sum_j v_p(d_j)\log p/r\), at least \((r-r_p)\log p/r\), as in Corollary 2.2. The direct Lean proof of the rank bound gives \(\sum_{p}(r-r_p)\log p\le r(\log F-\tfrac12\log r)\) over any finite set of primes. Only the primes dividing the diagonal product can contribute.

[SimAdelicMatrix.lean](proofs/SimAdelicMatrix.lean) constructs a positive diagonal and integral restrictions both ways from Mathlib's PID basis theorem for the column lattice. No ordering of the diagonal is required. The inequalities work for every such presentation, including the usual ordered Smith form. Expanding determinants of rectangular products produces an actual nonzero \(r\)-minor. Every \(r\)-minor is divisible by \(\prod_j d_j\). For a square minor \(B\), AM–GM on the eigenvalues of \(BB^*\) gives
\[
 |\det B|^2\le(\|B\|_F^2/r)^r\le(F^2/r)^r.
\]
Log-sum-exp bounds the loss at each prime by its linear charge. Factorization of positive integers sums that charge exactly. The proof uses no pre-existing adelic comparison. `Presentation.compare` keeps the rank discount on every finite set, `loss_off_support` reduces the infinite sum to a finite set, and `simultaneous` gives the preprint's all-prime sum with one diagonal for all scales. Nonprime indices contribute zero. `rank_loss` uses the ranks of the actual reductions.

### Placed direct sums

Definition 1.2 assigns zero tensors value \(-\infty\). On nonzero tensors it requires addition under products, scalar value \(-\mathrm{val}\), monotonicity under integral maps at each site, and a soft maximum for direct sums in disjoint blocks at every site. For a finite nonempty planar set \(A\),
\[
 \Delta(A)=\tfrac12\int_0^{2\pi}\max_{x\in A}x\cdot(\cos\theta,\sin\theta)\,d\theta,
 \qquad
 \operatorname{soft}_w(a)=w\log\sum_i e^{a_i/w}\quad(w>0).
\]
At \(w=0\) use the maximum. The integral is half the hull perimeter, counting a segment twice. A shared label of size \(m\) costs \(\Delta(A)\log m\). Enlarging the hull to that of \(B\) increases the soft value by at most \((\Delta(B)-\Delta(A))\log m\), the direct-sum case of Proposition 3.5.

[PlacedPricing.lean](proofs/PlacedPricing.lean) implements the support integral, hull invariance, monotonicity, the singleton case, the Gibbs variational formula and the label and tap bounds. For a fixed geometric vector \(a\), choose **one** maximizing probability vector \(u\) for \(u\cdot a+w\,\mathrm{entropy}(u)\). Using it as a competitor at each prime proves
\[
 \sum_p(\operatorname{soft}_w(a)-\operatorname{soft}_w(b_p))\le\sum_i u_i H_i
 \quad\text{whenever}\quad \sum_p(a_i-b_{pi})\le H_i.
\]
Here one may take any finite prime set. In `integral_blocks` the inner blocks are placed Smith scalars, \(a_i=\Delta(A_i)\log r_i\),
\(b_{pi}=\operatorname{soft}_{\Delta(A_i)}((-\lambda v_p(d_{ij})\log p)_j)\), and \(H_i=\lambda(\log F_i-\tfrac12\log r_i)\). The same \(u\) works for every set and scale. The block weights average the heights. They do not grant a fresh copy of the height for each prime.

**Scope of the specialization.** Theorem 1.3 on arbitrary algebraic-integer tensors supplies a homogeneous geometric \(H\) over \(\overline{\mathbf Q}\) and one probability law on pairs \((v,P_1)\) per prime, inducing the local degree weights in every number field. On its support \(P_\lambda(T;x)=\lambda P_1(T;x/\lambda)\le H(T)\), simultaneously for all nonzero integral tensors and all positive scales. The sum over primes of the expected losses is at most \(\lambda h_\infty(T)\), where the height averages log Frobenius norms over embeddings. The Lean development proves the integral matrix and explicit finite placed direct-sum comparisons used here. The general existence of these laws for arbitrary tensors is outside that formalization.

### Why the polynomial window cost cannot be charged to these inputs

In the rescaled limit system of Theorems 10.3 and 13.7, take a common sector, floor zero and \(d\mu_*=(n\cdot e)\,d\theta\,dr/(2r)\). A window \(F\) has capacity \(\int F\,d\mu_*\), and the additional increment of \(G\) on that input is \(\int(G-F)_+\,d\mu_*\). For independent fresh full-ring variables tapped at zero and \(P=\sum_\nu c_\nu X^\nu\) with fixed finite possible exponents, put \(\beta=\min_{\nu\ne0}\lim_b b\,\mathrm{val}(c_{\nu,b})\). The increment is
\[
 \int (F-\beta/r)_+\,d\mu_*.
\]
A constant has \(\beta=\infty\) and zero increment. A nonconstant coefficient with rescaled valuation zero gives full capacity. Greedy roots are constrained by the input and all preceding choices. A fixed list of rational orbits supplies neither independent full-ring variables nor the required iterated limit. For example \(X^p-X\) has unit coefficients and vanishes on all of \(\mathbf F_p\). Importing full capacity into a fixed finite sampling problem would therefore require a separate argument.

## 2. A probe on actual terminating orbits

[GreedyTrace.lean](proofs/GreedyTrace.lean) starts with the upstream recursion `Erdos282.greedyUnitFractionRem {d | IsSquare d}`. For \(0<a_i/q\le 1/12\) a zero hit gives a finite word \(\mathcal N_i\) of distinct increasing roots, all at least 4. Its sum of reciprocal squares is the input. The remainder after a root \(n\) is strictly below \(4/n^3\). The argument keeps track of the still available squares. It was developed using the trace problem in [InertUpstream.lean](ref-lane5-inert/proofs/InertUpstream.lean) as a reference. The only upstream conjectures module imported is the one defining the recursion. [`from_hits`](proofs/WholeWord.lean) extracts an entire family and permits any choice of nonempty subwords.

### What clearing denominators forces

Choose a nonempty block \(\mathcal B_i\subseteq\mathcal N_i\) for each input. It need not be consecutive. Define
\[
\begin{aligned}
 x_i&=\min\mathcal B_i,& L_i&=\operatorname{lcm}\mathcal B_i,&
 E_i&=\operatorname{lcm}(\mathcal N_i\setminus\mathcal B_i),\\
 R_i&=\operatorname{lcm}(q,E_i^2),&
 J_i&=\gcd(L_i^2,R_i),&G_i&=L_i^2/J_i,\\
 A_i&=\sum_{n\in\mathcal B_i}(L_i/n)^2,&
 B_i&=(L_i/x_i)^2,& z_i&=A_i/B_i-1 .
\end{aligned}
\]
The empty lcm equals one. [BlockGain.lean](proofs/BlockGain.lean) proves
\[
 G_i\mid A_i,\qquad
 g_{ip}:=v_p(G_i)=[2v_p(L_i)-\max(v_p(q),2v_p(E_i))]_+,
 \qquad 0\le z_i<4/x_i\le1.
\tag{2}
\]
Indeed \(R_i A_i/L_i^2\) is integral by subtraction of the complementary reciprocal squares. The slope is \(x_i^2\) times the sum of the selected squares' reciprocals after the first one. Thus the greedy gap controls every subword.

### Coupling the orbits

Use a centered projective Vandermonde with one extra factor in each row,
\[
 T_{ij}=A_i(A_i-B_i)^j B_i^{M-1-j},\qquad 0\le j<M.
\]
For \(i<j\) set
\[
 C_{ij}=A_j B_i-A_i B_j=B_iB_j(z_j-z_i),\qquad
 h_{ij}=\gcd(G_j B_i,G_i B_j).
\]
Then \(h_{ij}\mid C_{ij}\), so distinct slopes have spacing at least \(h_{ij}/(B_iB_j)\) and strictly below \(\max(4/x_i,4/x_j)\). The determinant and its simultaneous divisor are
\[
 \det T=\prod_i A_i\prod_{i<j}C_{ij},\qquad
 D_*=\prod_i G_i\prod_{i<j}h_{ij}\mid\det T.
\]
Writing \(b_{ip}=v_p(B_i)\), the exact charge for this divisor is
\[
 d_p^*=v_p(D_*)=\sum_i g_{ip}
    +\sum_{i<j}\min(g_{jp}+b_{ip},g_{ip}+b_{jp}).
\tag{3}
\]
Everything defining \(D_*\) uses only integer arithmetic and gcds. No guess of the outside primes is needed. With distinct slopes, [OrbitProbe.lean](proofs/OrbitProbe.lean) and [Normalization.lean](proofs/Normalization.lean) give
\[
\begin{aligned}
 \sum_p d_p^*\log p&\le \log|\det T|
 =\sum_i\log A_i+\sum_{i<j}\log(B_iB_j|z_j-z_i|)\\
 &\le M(\log\|T\|_F-\tfrac12\log M),\\
 \|T\|_F^2&\le M\sum_i(A_iB_i^{M-1})^2 .
\end{aligned}
\tag{4}
\]
`all_families` handles coincident slopes by keeping every \(G_i\) and all pairs with unequal slopes on both sides of the first comparison. A vanishing minor supplies no logarithmic budget. `rank_drop` gives \(r_p\le\#\{i:p\nmid G_i\}\) without a slope hypothesis. When \(T\) is nonsingular this is a loss relative to rank \(M\).

### Individual Smith factors at all scales

A determinant charge alone allows all valuations to concentrate in one factor. [SmithLayers.lean](proofs/SmithLayers.lean) proves a more precise conclusion. For pairwise distinct slopes put
\[
 c_i=G_i\gcd(G_i,B_i)^{M-1}.
\]
There is a single integral diagonal \(d\) with \(\prod_j d_j=|\det T|\). At each prime there is a permutation \(\sigma_p\) such that
\[
 \boxed{v_p(d_j)\ge v_p(c_{\sigma_p(j)})\quad\text{for all }j.}
\tag{5}
\]
To see this, \(c_i\) divides every entry in row \(i\). Write \(T=L\operatorname{diag}(d)R\). Both outer determinants are units by the product identity. Some permutation term in \(\det L\) is a unit at \(p\). Right multiplication by the adjugate of \(R\) preserves the row divisibilities and isolates the matched coefficients. The argument works for arbitrary row divisors of any full-rank integral square matrix with the same presentation property.

The permutation may depend on \(p\), and works for every valuation layer and scale at that prime. In particular
\[
 \sum_p\ell_p(c,\lambda)\le \sum_p\ell_p(d,\lambda)
       \le (\lambda/M)\log|\det T|.
\]
The sums over all primes reduce to the finite support of the determinant. `placed_price` gives the corresponding soft loss at any placement of the diagonal. For whole words, at primes \(p\nmid qx_i\) the valuation matched to row \(i\) is at least \(2M v_p(L_i)\). Thus every orbit reaching depth \(k\) at such a prime forces a different Smith factor of depth at least \(2Mk\).

## 3. Exact cancellation and the obstacle to an upper bound

For every block write \(K_i=A_i/G_i\), \(U_{ij}=J_i x_j^2\), and \(H_{ij}=\gcd(U_{ij},U_{ji})\). [`Block.known` and `normalized_det`](proofs/Normalization.lean) prove
\[
 K_i=J_i\left(\frac{a_i}{q}-\sum_{n\in\mathcal N_i\setminus\mathcal B_i} n^{-2}\right),
 \qquad
 \frac{\det T}{D_*}
 =\prod_i K_i\prod_{i<j}\frac{K_jU_{ij}-K_iU_{ji}}{H_{ij}} .
\tag{6}
\]
Lean uses a cross-multiplied identity that covers collisions. Once \(x_i,J_i\), the inputs and the exterior roots are fixed, the quotient has no further dependence on the selected lcms. In particular \(J_i\mid R_i\) is controlled by the exterior and \(q\).

For whole words at reduced inputs, split \(I\) by the common first root \(x=4\) or \(5\). Then \(J_i=q\), \(G_i=L_i^2/q\), \(K_i=a_i\), and \(z_i=x^2 a_i/q-1\). Distinct numerators automatically have distinct slopes. [`cancellation`](proofs/WholeWord.lean) gives the signed identity
\[
 \boxed{\det T=D_*\prod_i a_i\prod_{i<j}(a_j-a_i).}
\tag{7}
\]
At each \(p\nmid qx\), equation (3) becomes \(d_p^*=2M\sum_i v_p(L_i)\). This is also the sum of the matched row valuations. If \(p\) divides none of the numerators or their differences, (5) is an equality at every matched entry, by (7). For example, this applies to all \(p>q\) with \(q\ge 5\). This explains exactly how the probe detects arbitrarily deep large primes while giving no uniform upper bound on those depths.

In (4), removing the forced factors from the whole-word determinant simply leaves the log of the absolute numerator product and differences. At finite scale the general inequality \(M\ell_p(d,\lambda)\le\lambda v_p(|\det T|)\log p\) still applies. Replacing the determinant height by the Frobenius estimate further increases the permitted budget. These facts explain the limitation of *this* probe and its forced charges. Other integral matrices might give different constraints.

## 4. Exact thresholds for the pigeonhole step

Choose reduced inputs in \(I\). Prime denominators give \(q/30+O(1)\) candidates and powers of two give \(q/60+O(1)\) odd candidates. A proof that the number of terminating candidates is \(o(q)\) along either sequence would produce a counterexample to the universal eventual-zero assertion in `Erdos282.erdos_282.variants.sq`. The interval lies inside its lower component. Eventual zero implies a finite hit. It suffices to rule out a positive-density terminating family with a common first root, since the grid splits into just two such classes.

The two reference counts below are paper results. They use prescribed sets \(S\) containing 2 and all primes of \(q\), with at most \(q^{o(1)}\) choices and \(\max |S|=o(\log\log Q)\). Adding 5 allows both first roots and preserves these conditions. The finite Lean inequalities do not assume either paper count.

### Outside product, including all multiplicities

Use distinct slopes and let \(\mathcal P\) be the union of all root primes outside \(S\). Define
\[
\begin{aligned}
 W_i(S)&=\sum_{n\in\mathcal N_i}\sum_{p\notin S} v_p(n)\log p,
 &m_p&=\sum_i\sum_{n\in\mathcal N_i}v_p(n),\\
 H_S&=\log|\det T|-\sum_{p\in S} v_p(|\det T|)\log p,
 &R_t(e)&=\sum_{p\in\mathcal P}(m_p-t e_p)_+\log p.
\end{aligned}
\]
Here \(H_S\) removes exactly the determinant valuations in \(S\). For any \(t\ge0\) and any integers \(0\le e_p\le d_p^*\), [`weighted_mass`](proofs/OutsideMass.lean) proves
\[
 \boxed{\sum_i W_i(S)\le tH_S+R_t(e).}
\tag{8}
\]
Indeed \(\sum_{\mathcal P}e_p\log p\le H_S\), and the positive part covers the remaining multiplicities prime by prime. `mass_eq` checks agreement with the log of the outside root products. `outside_mass` uses \(e_p=d_p^*\) for the full charge of (3). At \(t=0\) the residual is the entire unknown mass. The useful case needs independent control of both terms at a positive \(t\).

For whole words, writing \(f_{ip}=v_p(L_i)\) and \(u_{pk}=\#\{i:f_{ip}\ge k\}\), one can also use
\[
 e_p=2\sum_i f_{ip}+2\sum_{i<j}\min(f_{ip},f_{jp})
      =\sum_{k\ge1}u_{pk}(u_{pk}+1).
\]
`demand_le` and `layer_mass` use the left expression for \(p\nmid q\). The right expression follows by counting singles and pairs at each layer. This works even at primes dividing the first roots. When \(S\) contains those primes, (3) gives the stronger \(d_p^*=2M\sum_i f_{ip}\) on \(\mathcal P\).

[SHARING.md, (1)](ref-synthesis-sq/SHARING.md) bounds the count with \(W_i(S)\le cQ\) by \(q^{833c/2500+o(1)}\). [`threshold`](proofs/OutsideMass.lean) gives the exact finite interface. If for fixed \(0\le d<c<2500/833\)
\[
 \boxed{tH_S+R_t(d^*)\le d M Q,}
\tag{9}
\]
then at least \((1-d/c)M\) inputs have \(W_i(S)\le cQ\). Thus \(M\le (1-d/c)^{-1}q^{833c/2500+o(1)}=o(q)\). At \(c=3\) the exponent is \(0.9996\). Any fixed margin below \(2500/833=3.00120048\ldots\) in the average is sufficient, since \(c\) can be chosen strictly between the average bound and the endpoint. A larger fixed multiple of \(Q\) can already fall outside this argument.

For example, if \(m_p\le\kappa\sum_i f_{ip}\) simultaneously on \(\mathcal P\), take \(t=\kappa/(2M)\) for whole words and include the first-root primes in \(S\). The excess vanishes. The needed condition is then \(\kappa H_S/(2M^2 Q)\le 2500/833-\epsilon\). There is no established uniform bound on this expression for large terminating families.

### Outside lcm, with no multiplicity assumption

Take whole words with distinct slopes and let \(S\) include the primes of \(q\) and the first roots. Put \(\Lambda_i=\log\big((L_i)_{\perp S}\big)\), meaning the logarithm of the outside part of \(L_i\). Using (5) at every prime of \(\mathcal P\), [`lcm_budget`](proofs/SmithLayers.lean) gives
\[
 \boxed{2M\sum_i\Lambda_i\le H_S.}
\tag{10}
\]
The theorem works for any finite prime set disjoint from \(S\) satisfying the stated exclusions. Taking \(\mathcal P\) captures the whole outside lcm. [COUNTING.md, (3a)](ref-synthesis-sq/COUNTING.md) bounds the number of inputs with weighted lcm cost \(w/2+2T/3+V\le cQ\) by \(q^{c+o(1)}\). Here \(w\) counts log prime powers with maximum exponent at least two, \(T\) counts log simple primes on exactly two roots, and \(V\) counts those on at least three. The weighted cost is at most \(\Lambda_i\).

Consequently \(H_S\le 2d M^2 Q\) with fixed \(d<1\) would suffice. For any \(d<c<1\) with \(c>0\), `lcm_fraction` puts at least \((1-d/c)M\) inputs below \(cQ\) in outside lcm. This avoids the multiplicity issue completely, at the price of the stronger height requirement. In fact (7) gives, in each common-first-root group,
\[
 H_S=2M\sum_i\Lambda_i+
 \log\left(\left|\prod_i a_i\prod_{i<j}(a_j-a_i)\right|_{\perp S}\right).
\tag{11}
\]
Here \(|z|_{\perp S}\) removes the prime powers in \(S\) from the positive integer \(|z|\). The unknown quantity appears at full scale on the right. Moreover the outside denominator of the first remainder below \(1/q\) divides the square of the outside lcm of the word. Thus [FIRST_CUT.md, (1)](ref-synthesis-sq/FIRST_CUT.md) already forces \(\Lambda_i\ge(1-\epsilon)Q\) outside \(o(q)\) exceptions for every fixed \(0<\epsilon<1\) among terminating candidates. This shows how strong a uniform improvement of (10) would have to be.

### The unavoidable cost of the numerator differences

Here is a further paper consequence of the exact Lean identity (7). Suppose \(M\ge\delta q\) for fixed \(\delta>0\) in one common-first-root group and \(|S|=o(Q)\) with \(S\) containing the denominator and first-root primes. Write \(V_S\) for the last log term of (11). Then uniformly in the choice of the distinct numerators,
\[
 V_S=(\tfrac12+o(1))M^2Q .
\]
Indeed, sort the numerators increasingly. Each difference is at least the difference of its indices and at most \(q\). Thus the unrestricted log product of differences lies between \(\sum_{j=1}^{M-1}\log(j!)=\tfrac12 M^2\log M+O(M^2)\) and \(\binom M2Q\). The factorial estimate follows by summing \(\log(j!)=j\log j+O(j)\), or by integral comparison. For a fixed smaller numerator there are at most \(\lfloor q/p^k\rfloor\) larger ones congruent to it modulo \(p^k\). The log weight removed from all differences by \(S\) is at most
\[
 M q\sum_{p\in S}\frac{\log p}{p-1}\le M q |S|=o(M^2Q).
\]
The positive numerator factors add at most \(M Q\).

For a positive-density terminating family, the first-cut estimate above also gives \(\sum_i\Lambda_i\ge(1-o(1))M Q\). Therefore
\[
 \frac{H_S}{M^2Q}=\frac{2\sum_i\Lambda_i}{M Q}+\tfrac12+o(1)
 \ \ge\ \tfrac52-o(1).
\]
In particular any attempt at (9) with this probe has to work at \(t=O(1/M)\). Even ignoring the residual, \(Mt\le 2d/5+o(1)\) is necessary for that budget on such a family. The extremal coefficient as \(d\) approaches \(2500/833\) is \(1000/833\).

One can locate the slack in (8) exactly for whole words. The identity \((m-te)_+=m-te+(te-m)_+\), together with (11), gives
\[
 tH_S+R_t(d^*)-\sum_i W_i(S)
   = tV_S+\sum_{p\in\mathcal P}(t d_p^*-m_p)_+\log p.
\]
For \(0\le t\le1/M\) the last sum vanishes. At an outside prime, a positive maximum valuation in any word must be attained at least twice. Otherwise, multiplying the sum of reciprocal squares by the squared root lcm and reducing modulo \(p\) would leave a single nonzero term against zero, since \(p\nmid q\). Hence \(m_p\ge2\sum_i f_{ip}=d_p^*/M\). At \(t=1/M\) the unavoidable extra cost per input is \((1/2+o(1))Q\) in a positive-density family. Even subtracting the known numerator term then recovers precisely the unknown mass. This pinpoints the need for information beyond the divisibilities in (3).

### A count using just the union of prime supports

There is also a bound with **no upper bound on \(W_i(S)\)**. Take \(D\) to be the primes of \(q\) together with all prime divisors of the whole-word \(G_i\). This set may be selected after seeing the entire family. This set contains every root prime. Each \(p\in D\) with \(p\nmid q\) kills at least one row. The size of the common set enters the bound through an Euler product.

Write \(E=\prod_{p\in D}(1-p^{-\sigma})^{-1}\), \(0<\sigma\le1\), \(Y\) a positive integer, and \(K=2k+4\) with \(2^{2^k}>q\). For distinct positive numerators with \(a_i/q\le1/12\), [`orbit_count`](proofs/RankSupport.lean) proves
\[
 M\le (q/12)^\sigma(Y^\sigma E+q/Y^2+1)^{1-\sigma} E^K\exp(4^\sigma).
\tag{12}
\]
The proof combines a prefix interval estimate with a finite Euler product. The prefix and crossing root together determine at most one grid point. [`support_count`](proofs/SupportCount.lean) only needs support through the first cut. Neither argument requires distinct slopes.

With \(Y=\lceil q^{1/(2+\sigma)}\rceil\), a sufficient condition for a power saving at fixed \(\sigma<1\) is
\[
 (K+1-\sigma)\log E\le\left(\frac{2(1-\sigma)}{2+\sigma}-\epsilon\right)Q .
\]
[SIEVE.md](SIEVE.md) derives \(M\le q^{1-2/(3\alpha-1)+o(1)}\) for \(|D|\le Q^{\alpha+o(1)}\), \(\alpha\ge1\), and a separate interval estimate giving \(M=o(q)\) for \(|D|=q^{o(1)}\). Near-complete coverage on the prime or odd dyadic grid requires at least \(q^{1/3-o(1)}\) distinct primes. The limiting estimates and the interval arguments are on paper.

**Remaining gap.** A family can use many distinct primes and pay arbitrarily large heights in (4), (8) and (10) as far as these bounds show. The support argument gives a lower bound on the diversity necessary for coverage. None of the arguments supplies the needed upper bound on that diversity, on (9), or on \(H_S/(2M^2Q)\). No nonterminating input is certified.

## 5. Bounded checks and reproduction

[experiments/probes.py](experiments/probes.py) uses exact Python integers and rational numbers with FLINT determinants and Smith forms. The deterministic control set includes 90 small rectangular and square matrices, 45 each of ranks one and two. At scales 1, 2 and 3 the script compares rational products after clearing powers. Floating-point logarithms are for display only.

The terminating families are constructed with roots \((4,m2^{u-k},m2^u)\) where \(m^2\mid4^k+1\). The script checks every greedy choice, the final zero and the reduced denominator \(q=2^{2u}\). It tests both the last two roots and the whole word. These inputs were selected to exhibit cancellation and shared primes. They provide no estimate of how frequently arbitrary inputs terminate.

| \(q\) | \(M\) | block | defect / Smith depth at 5 | \(\log D_*\) | \(\log\lvert\det T\rvert\) | upper bound in (4) | primes in scale checks |
|---|---:|---|---:|---:|---:|---:|---|
| \(2^{128}\) | 6 | last pair | 5 / 26 | 720.883 | 1259.849 | 2739.488 | all 50 |
| \(2^{128}\) | 6 | whole | 4 / 51 | 1431.285 | 2827.608 | 3292.830 | 2, 5, 13, 17 |
| \(2^{460}\) | 5 | last pair | 4 / 18 | 1583.761 | 3256.405 | 6754.161 | 2, 5, 13, 17 |
| \(2^{460}\) | 5 | whole | 3 / 41 | 3304.760 | 7113.825 | 8106.574 | 2, 5, 13, 17 |

In all four cases the full determinant, Smith product, divisibility and Gram comparisons are exact. The last column identifies which local profiles were tested. For the whole words and \(S=\{2\}\), each outside power occurs twice, so \(t=1/M\) makes the excess zero. The two observed values of \(\sum_i W_i/(M Q)\) were 0.04447 and 0.01807. The corresponding upper bounds \(H_S/(M^2 Q)\) were 0.39244 and 0.49288.

The script also checks collisions of projected slopes, 230 pairs of same-prime blocks, 1,045 prefix intervals including 49 clipped by a preceding constraint, and the finite grid count on 5,565 reduced inputs. Grid replays stop at the first cut. No conclusion about later termination is drawn from them.

Run `./verify.sh > verify.log 2>&1` in this directory. The [saved run](verify.log) used Lean 4.33.1, Python 3.12.3, python-flint 0.9.0 and FLINT 3.6.0. All 13 local Lean files compiled with warnings treated as errors. The scan found no forbidden proof tokens. The dependency audit checked 204 declarations including 154 theorems, with only `propext`, `Classical.choice` and `Quot.sound`. All bounded checks and final source-hash comparisons passed. The reference counts, preprint statements beyond the specializations above and the asymptotic arguments in [SIEVE.md](SIEVE.md) remain outside the Lean audit.
