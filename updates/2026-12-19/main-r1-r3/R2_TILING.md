# Round 2 • Three late roots and simultaneous inert primes

All the counting arguments here are unconditional paper proofs. The endpoint in §1 is open. Large final roots in this note include nontermination, for which we put \(N=+\infty\). None of the bounds implies that a particular rational fails to terminate.

## 1. Positive proportion beyond any fixed exponent below \(27/8\)

**Theorem.** Let \(I=[1/20,1/12]\) and \(0<x<27/8\). There exist \(c,\delta>0\), depending only on \(x\), such that, for all sufficiently large \(Q\), all but \(O_x(Q^{1-\delta})\) integers \(q\in[Q,2Q]\) satisfy
\[
 \#\{p:(p,q)=1,\ p/q\in I,\ N(p/q)>q^x\}\ \ge c\,\varphi(q).         \tag{1}
\]
This includes a positive proportion of reduced admissible inputs in the aggregate. For a dyadic family of \(Q^{1-o(1)}\) denominators the exceptional fraction tends to zero. Thus (1) applies to almost all inert primes and almost all balanced or staggered products, for any fixed number of primes and fixed positive logarithmic weights summing to 1. The usual prime number theorem in the progression \(3\bmod 4\) gives the required family sizes by taking the primes in fixed-ratio bands about \(Q^{\lambda_i}\) with products in \([Q,2Q]\). Equal weights can use separate bands or distinct choices with bounded multiplicity.

The proof uses two independent observations. First, a positive total length of greedy cylinders of length much greater than \(Q^{-2}\) transfers to almost every denominator, even when the individual cylinders are much shorter than \(Q^{-1}\). Second, we can require a large inert prime in each of the last few prefix roots. With just three subsequent roots, one of them and a single product of earlier inert primes encode the entire word. The two unknown large roots impose a simultaneous congruence on that product.

### 1.1. A uniform transfer lemma

Let \(U_Q\subset (0,1)\) be a union of at most \(Q^{2-\eta}\) disjoint intervals with total length at least \(c_0>0\), where \(0<\eta<1\). For all but \(O(Q^{1-\eta/8})\) denominators in \([Q,2Q]\), at least \(c_0\varphi(q)/2\) reduced grid points belong to \(U_Q\).

Indeed take any set \(A\) of at least \(Q^{1-\eta/8}\) such denominators and average their uniform probability measures on the reduced grids. The resulting measure \(\mu\) on the circle satisfies, for \(0<|h|\le Q^3\),
\[
 |\widehat\mu(h)|
 \le {Q^{-1+o(1)}\over |A|}\sum_{Q\le q\le2Q}\sum_{d\mid(q,h)}d
 \le Q^{-1+\eta/8+o(1)} .
\]
Here Möbius inversion gives the inner bound on a Ramanujan sum, \(\varphi(q)\ge q/\tau(q)\), and the double sum is at most \(2Q\tau(|h|)\).

Put \(H=\lfloor Q^{2-\eta/2}\rfloor\) and \(t=Q^{-2+3\eta/4}\). Shrink the intervals by \(t\) at each end, discarding those too short, to obtain \(V\) with length \(\ge c_0-o(1)\). Convolve its indicator with the nonnegative kernel
\[
 K_H(y)=H^{-1}\left|\sum_{j=0}^{H-1}e^{2\pi i j y}\right|^2 .
\]
It has mass 1 and frequencies of absolute value less than \(H\). Its mass outside distance \(t\) from 0 is \(O(1/(Ht))=o(1)\), by the geometric sum bound. Hence \(f=1_V*K_H\le1_{U_Q}+o(1)\), including at endpoints. Since \(0\le f\le1\), orthogonality gives \(\sum_h|\widehat f(h)|^2\le1\). Cauchy–Schwarz bounds the nonconstant contribution to \(\int f\,d\mu\) by
\(O(\sqrt H\,Q^{-1+\eta/8+o(1)})=o(1)\).
The average is at least \(c_0-o(1)\), so the set of deficient denominators cannot have the prescribed size.

### 1.2. Real cylinders with a prescribed phase

Choose \(x<x'<27/8\) and
\[
      x'(2/3)^4<a_-<a_+<2/3,\qquad \beta=3/2.
\]
For each sufficiently small fixed \(\varepsilon>0\), we construct a union of disjoint full prefix cylinders in \(I\), of total length bounded below independently of \(Q\), whose last root \(m\) lies in \([Q^{a_-},Q^{a_+}]\). Each prefix has the following form.

* It starts with 4. The last \(J=O_\varepsilon(1)\) roots are \(h_j P_j\) with distinct primes \(P_j\equiv3\bmod4\). The product \(F\) of **all** roots before these and all the \(h_j\) is at most \(Q^\varepsilon\). Every \(P_j\) is coprime to \(F\).
* Its root product is at most \(Q^{3a_++o(1)}\). Its length is \(O(\log\log Q)\).

Here is a construction. Write \(g(m)=(m-1)^{-2}-m^{-2}\). An entire child cylinder of root \(n\) fits under a full cylinder of root \(m\) as soon as \((n-1)^{-2}\le g(m)\). The length of the child is \(g(n)\), by translation. The children with \(n\ge\lceil g(m)^{-1/2}\rceil+1\) cover a proportion \(1-O(m^{-3/2})\) of the parent by telescoping. All these roots increase strictly, so the least-unused convention gives the same choices. After root 4 choose a single large integer \(m_1\in[M,M^2]\), with \(M\) fixed sufficiently large. Its full translated cylinder lies in \(I\).

Use \(k\) roots \(m_1,\ldots,m_k=m\) after 4. For the transition \(j\to j+1\), take the above full children up to \(C(j+1)^2m_j^\beta\), for fixed large \(C\). Except for the last \(J\) transitions the lost proportions are \(O(m_j^{-3/2}+C^{-2}(j+1)^{-4})\), summable and individually below \(1/2\). On each of the last \(J\) transitions restrict instead to
\[
 T=m_j^\beta,\quad T\le n\le 2T,\quad
 P\mid n,\quad P\equiv3\pmod4,\quad T^{1-\alpha}\le P\le T^{1-\alpha/2}
\]
for a fixed small \(0<\alpha<1/4\). These are full children for large \(M\). At most one such prime divides each \(n\). The sum of the counts of multiples is \(\gg_\alpha T\), by the [Mertens estimate in the inert progression used in the earlier prime slice](repo-latest/docs/PRIME_SLICE.md) and \(O(T^{1-\alpha/2})\) rounding errors. The relative mass is therefore bounded below. All \(P\)'s exceed the preceding root, and by choosing \(\alpha\) sufficiently small after \(J\) we ensure every cofactor \(h\le 2T^\alpha\) is below the smallest of these primes for large \(Q\).

Uniformly along these cylinders,
\[
 \left|\beta^{1-k}\log m_k-\log m_1\right|
 \le D
\]
for an absolute constant depending on \(C\), since the normalized errors are \(O(\beta^{-j}\log(C(j+1)))\). Put \(a=(a_-+a_+)/2\). Choose \(k\) so \(a\beta^{1-k}\log Q\in[\tfrac{11}{10}\log M,\tfrac{33}{20}\log M]\), and take \(m_1\) nearest to the exponential of that value. This is possible because the ratio of the endpoints is \(\beta\). For \(M\) sufficiently large the error \(D+1\) is a small enough fraction of this value to give the required phase. The initial length has a fixed positive lower bound. Thus the full selected union has length \(\gg_{x,\varepsilon}1\).

The reverse bound \(\log m_{k-i}\le\beta^{-i}\log m_k+O(1)\) follows from the lower transition bound. This proves the product claim and bounds the product before the last \(J\) terms by \(Q^{3a_+\beta^{-J}+o(1)}\). Take \(J\) large then \(\alpha\) small to obtain the stated bound on \(F\). The lower phase bound for \(m_{k-J+1}\) follows from the upper transition bounds over fixed \(J\), giving \(\log m_{k-J+1}\ge (a_-\beta^{1-J}-o(1))\log Q\). This also justifies the preceding cofactor choice. Each final cylinder has length \(\gg Q^{-3a_+}\), so §1.1 applies with any sufficiently small \(\eta>0\).

### 1.3. Counting all terminating inputs in these cylinders

We count across \(Q\le q\le2Q\). Discard \(s(q)=\prod_r r^{\lfloor v_r(q)/2\rfloor}>Q^\varepsilon\). This affects \(O(Q^{1-\varepsilon})\) denominators by summing over square divisors. Suppose \(N\le q^x\le Q^{x'}\). Four roots after the chosen prefix are impossible. Indeed the reverse growth bound would give \(m\le4Q^{x'(2/3)^4}\), contradicting the lower phase. Call the remaining roots \(n_0,n_1,n_2\) in reverse order, padding missing slots with 1 of **zero contribution**. In particular \(n_2\le4Q^{4x'/9}\).

Specify \(F,s(q)\), the small prefix factors and their positions, at cost \(Q^{2\varepsilon+o(1)}\). For a product of at most \(O(\log\log Q)\) factors of polynomial size, when the product is fixed and polynomially bounded, the ordered splitting count is \(Q^{o(1)}\). For example, primes up to \(\sqrt{\log Q}\) cost at most \(\exp(O(\sqrt{\log Q}(\log\log Q)^2))\) by exponent lists. The larger primes have \(O(\log Q/\log\log Q)\) occurrences with multiplicity, each assignable to \(O(\log\log Q)\) slots.

Remove the prime factors of \(2Fs(q)\) from the later roots, leaving \(b_i\). The removed parts have subpower cost by stars and bars on \(o(\log Q)\) primes and total exponent \(O(\log Q)\). Also identify any \(P_j\) in that prime set by divisors. Below, all valuation arguments refer to an odd prime \(r\nmid 2Fs(q)\), so \(v_r(q)\le1\).

Every occupied layer of the \(b_i\) occurs on at least two later vertices. At a prime with no earlier occurrence this follows by the unique-maximum argument. At an earlier prime \(P_j\), the earlier valuation is 1 at exactly one root. The maximum among the entire word must occur at least three times, since \(-1\) is a nonsquare and \(v_r(q)\le1\). In particular **every** unremoved \(P_j\) occurs later.

Specify \(b_2\). Put
\[
 T=\prod_r r^{(\min(v_r(b_0),v_r(b_1))-v_r(b_2))_+}.
\]
Repeated maxima imply \(b_0/T\mid b_2\) and \(b_1/T\mid b_2\), so specify both as divisors. At this point the numbers \(n_0/T,n_1/T,n_2\) are known, as are the earlier primes dividing \(b_2\) and their positions after subpower divisor choices. Define
\[
  Y=\prod_{P_j\nmid 2Fs(q)b_2}P_j,\qquad Z=T/Y.
\]
Every factor of \(Y\) occurs in both \(b_0,b_1\) and divides \(T\). To see that \(Z\) is cheap to specify, let \(d=\gcd(n_0/T,n_1/T)\) and
\[
  B=(n_0/(Td))^2+(n_1/(Td))^2 .
\]
Then \(Z\mid B\). Indeed for \(r^h\parallel T\) the exponents of \(r\) at 0 and 1 both equal \(e+h\) where \(e=v_r(b_2)\). Those two slots are actual roots. Put \(b=\max(e,\mathbf1_{r\text{ earlier}})\). All other summands have valuation at least \(-2b\), and the input has valuation at least \(-1\). Clearing the two denominators thus gives
\[
 v_r(B)\ge 2(e+h)-\max(1,2b)\ \ge\ h-\mathbf1_{r\mid Y}.
\]
In particular this handles higher powers of a prefix prime. The known positive integer \(B\) has polynomial size. Paying a divisor cost fixes \(Z\), hence \(n_0/Y,n_1/Y\).

**The remaining product satisfies one congruence modulo the entire \(b_2\).** Let \(r^e\parallel b_2\). In the original sum, let \(D_r\) be \(n_2^{-2}\) plus the earlier term containing \(r\) if one exists. This is known. Its valuation is exactly \(-2e\). In the only possible tie, \(e=1\) and the earlier prime is inert, so the sum of the two unit squares is nonzero. Multiply the representation by \(Y^2\) and subtract two candidates with the same disclosed data. The terms at 0 and 1 cancel. The two inputs have valuations at least \(-1\) and all other terms except \(Y^2D_r\) are integral at \(r\). Consequently
\[
       Y^2\equiv (Y')^2\pmod{r^{2e-1}} .
\]
Both products are units at \(r\). This leaves \(Q^{o(1)}\) residue classes modulo \(b_2\), including the trivial case \(b_2=1\).

Since \(Y\le Q^{3a_++o(1)}\), summing \(O(Q^{o(1)}(1+Q^{3a_++o(1)}/b_2))\) over \(b_2\le4Q^{4x'/9}\) gives at most
\[
          Q^{2\varepsilon+\max(4x'/9,3a_+)+o(1)}                  \tag{2}
\]
complete records including the initial costs. Indeed every remaining earlier prime is a divisor of \(Y\), the assignments cost a subpower, and the roots determine the input. Choose \(\varepsilon\) so the displayed exponent is strictly below 2.

This gives a power saving among all terminating pairs in the selected cylinders, after the square-part exception. Each denominator for which more than \(c_0\varphi(q)/4\) such pairs occur accounts for \(Q^{1-o(1)}\) of the count. Thus these denominators also have a power saving in number. Applying §1.1 proves (1).

The hypothesis on \(x\) enters through the need for at most three late roots. At four late roots, specifying the lcm of the other two before solving for the unknown pair can already cost more than \(Q^2\). Also the outside coefficient analogous to \(D_r\) can have more than two maximal terms. These are genuine gaps in extending this proof.

## 2. A power saving for every balanced pair at \(12/5\)

**Theorem.** There exists a fixed \(\kappa>0\) such that, for \(q=\ell_1\ell_2\) with distinct inert primes and
\[
      |\log_q \ell_i-1/2|\le 1/10000,
\]
the number of reduced admissible inputs in the two full windows with \(N\le q^{12/5}\) is \(O(q^{1-\kappa})\). This includes all sufficiently large balanced pairs with \(\log_q\ell_i\to1/2\), and some power-separated pairs. This count is uniform in the stated band. It gives density zero of short stops there, whereas §1 gives positive-proportion survival at a higher exponent outside a sparse set of denominators.

Set \(X=12/5\). Use the [full-window endpoint reduction](repo-latest/docs/ENDPOINTS.md) and [inert-slice layer setup](COUNTING.md#4-an-inert-prime-count-through-ell12750). In reverse order after removing the consecutive prefix, \(n_i\le4q^{X(2/3)^i}\). The removed prefix ends at \(K=O(\log q)\). Strip the parts on primes dividing \(2q\) or at most \(K\) to obtain \(b_i\), at subpower total cost as in that setup. The primes of \(q\) are absent from the removed prefix.

### Support masks and the cost of incomplete recovery

Each denominator prime occurs on at least three suffix roots by the inert valuation test. All occurrences are on \(0,1,2,3\) since \(X(2/3)^4<0.4999\). Both primes cannot occur at 3 since \(X(2/3)^3<1\). Thus one prime has support \(\{0,1,2\}\) and the other has one of the five supports of size at least three on these four vertices. We record a set as its binary mask, with vertex \(i\) worth \(2^i\). The two masks are \(7,d\) with \(d\in\{7,11,13,14,15\}\). This uses supports of **all** positive valuations. Exponents exceeding one are permitted.

For any disclosed set \(S\), let \(G(S)\) be the total \(\log_q\)-weight of the primes with support contained in \(S\). For each such prime \(\ell\), put \(E=\max v_\ell(n_i)\) and \(e_i=v_\ell(n_i)\). Then
\[
  \sum_{e_i>0}\ell^{2(E-e_i)}(n_i/\ell^{e_i})^{-2}
     \equiv \ell^{2E-1}p(q/\ell)^{-1}\pmod{\ell^{2E}} .             \tag{3}
\]
Hence the disclosed roots determine \(p\) modulo the product \(Q_*\) of those primes. There are \(O(q/Q_*)=O(q^{1-G(S)})\) candidate numerators. If the disclosure count costs exponent \(C\), the saving is \(G(S)-C\), requiring \(C<G(S)\). This accounts for the entire loss from partial recovery.

### Early repetition costs density

Group the indices \(i\ge7\) into three bins of geometric capacity \((2/3)^7\) each, denoting them by 7,8,9, as in [the preceding inert count](COUNTING.md). A nonempty valuation layer at a stripped prime marks at least two vertices before grouping. We may discard, at power-saving cost for each fixed \(\tau>0\), inputs for which
\[
 \log_q\left(\prod_{i\ge5} b_i\big/\operatorname{lcm}_{i\ge5} b_i\right)>\tau.       \tag{4}
\]
Indeed, for \(n_5\asymp M\), the earlier product over indices \(\ge5\) is at most \(M^3q^{o(1)}\) by reverse growth, and \(M^3\ll q^{3X(2/3)^5}=q^{128/135}\). If (4) holds, its stripped lcm is at most \(M^3 q^{-\tau+o(1)}\). Specify this lcm, the stripped roots as divisors, and the set-aside data. The divisor assignments cost \(q^{o(1)}\) as in [the original slice estimates](repo-latest/docs/r2/slices/findings.md). In detail one uses the divisor bound for a fixed leading segment, and the geometric product bound on all remaining indices, then lets that fixed length tend to infinity. Each earlier word puts \(p/q\) in a cylinder of length \(O(M^{-3})\), hence gives \(O(1+q/M^3)\) choices. The asserted saving follows by summing dyadic boxes. If index 5 is absent (4) is impossible.

Omit all layers occurring at least twice among indices \(\ge5\), even within a single group. By (4) the total omitted layer weight is at most \(\tau\). The retained masks \(m\subseteq\{0,\dots,9\}\) have size at least two and at most one bit at positions \(5,\ldots,9\). There are 181 possible masks. Let \(w_m\ge0\) be their total weights, with each layer of prime \(r\) worth \(\log_q r\), and write
\[
 L(S)=\sum_{m\cap S\ne\varnothing}w_m,\quad
 D_i(S)=L(S\cup\{i\})-L(S)-2\sum_{i\in m\subseteq S\cup\{i\}}w_m .
\]
When all layers are included, \(L\) is the log lcm of the stripped roots of the disclosed set.

### Two kinds of disclosures

First, disclose all roots of \(S\) at lcm cost \(L(S)\), then append up to three successive individual vertices \(i<7\). The cost of each append is at most
\[
         [D_i(S)-G(S\cup\{i\})+G(S)]_+                              \tag{5}
\]
with \(S\) updated after each append. For the off-denominator moduli this is precisely the gcd and layer-difference calculation of [the sequential pivot argument](COUNTING.md). At each newly completed denominator prime \(\ell\), the two-candidate comparison at the pivot gives congruent stripped quotient squares modulo \(\ell^{2e_i-1}\), since all other occurrences of \(\ell\) have already been disclosed and the two inputs have valuation at least \(-1\). Hence at least the first digit is usable, simultaneously over all newly completed primes by CRT. The set-aside prime parts are fixed, and the quotient is a unit at every prime of its modulus. The cost of an order is the initial cost plus (5) summed over the order. Omitted layers add at most \(\tau\) to this total because each increases the first disclosure of its range only once and can only help at the last disclosure. As usual, dyadic sizes, set choices and the bounded number of pivot orders cost \(q^{o(1)}\).

Second, for \(S\subseteq\{0,1,2,3\}\) one may remove any disjoint list of masks \(m\subseteq S\) from the lcm cost, obtaining
\[
                         L(S)-\sum_{m\text{ removed}}w_m .         \tag{6}
\]
Here the subtraction is valid for prime-power **layers**, including primes with other layers of larger or smaller support. For one removed mask let \(T\) be the product of its layers. Specify all nonremoved lcm factors touching \(S\) in one product, and the stripped parts of each known root after removal as divisors. Thus \(n_i/T\) is known for every \(i\in m\), since the masks removed are disjoint. Let \(d_0\) be the gcd of these quotients and \(u_i=n_i/(Td_0)\). For a prime \(r^h\parallel T\), its levels with support exactly \(m\) are consecutive from \(t+1\) to \(t+h\), with \(t\) the largest exponent outside \(m\). Thus \(v_r(d_0)=t\). Outside terms have valuation at least \(-2t\), and the input is integral at \(r\). Multiplication by \((Td_0)^2\) shows that \(\sum_{i\in m}u_i^{-2}\) has valuation at least \(2h\). Clearing denominators shows
\[
         T^2\mid\sum_{i\in m}\prod_{j\in m\setminus\{i\}}u_j^2 .
\]
The integer on the right is known, positive and polynomially bounded. This recovers \(T\) at divisor cost. Layers excluded by (4) do not have a removed mask and add at most \(\tau\) in total.

### Exact finite lemma and perturbation

Temporarily use weight \(1/2\) for each denominator prime, with corresponding function \(G_0\). Put
\[
    U_i=X(2/3)^{\min(i,7)}-\tfrac12\mathbf1_{i\in7}
                            -\tfrac12\mathbf1_{i\in d}
\]
where membership in a mask means its bit is set. For nonnegative weights on the 181 masks with \(L(\{i\})\le U_i\), one of (5) with its initial set, or (6), ending at a set \(S\), costs strictly less than \(G_0(S)-1/1000\).

The [exact verifier](experiments/r2_tiling/verify.py) and [tree](experiments/r2_tiling/balanced.json) prove this finite lemma. Run `python3 experiments/r2_tiling/verify.py` with assertions enabled. Here are the explicit rules.

* A row labeled `c` is a capacity bound. A row `d` is the negated bound for (6), assuming that disclosure fails to give the saving. A row `p` gives the initial mask, a list of appended vertices, and a bit pattern selecting the terms of (5) to include before taking positive parts. The sum of positive parts is the maximum over these bit patterns. If the order fails, at least one pattern thus attains the target. A pattern whose upper bound from the sum of vertex capacities less the selected digit deductions falls strictly below the target is impossible. For mask 14 this alone proves the result using initial mask 12 and pivot 1.
* A remaining pattern row is the inequality that the initial lcm plus the selected linear terms reaches the target. Single surviving patterns are unconditional under the failure assumption. Each internal node of the tree uses one order with all surviving patterns as branches. At each leaf a positive integral combination of the available rows, expressed with left sides at most right sides, has nonnegative left coefficients and strictly negative right side. The verifier uses only rational and integer arithmetic, independently of the floating-point search that found the combinations. For \(d=7,11,13,14,15\) the respective leaf counts including the immediate case are \(1,4179,417,1,1\), with maximum depth 31. This certificate has not been formalized in Lean.

For the actual prime sizes put \(\zeta=1/10000\). Each single-vertex capacity can exceed the balanced value by at most \(\zeta+o(1)\) for vertices 0 through 3 and \(o(1)\) elsewhere. Trim weights at overfull vertices, removing at most \(4\zeta+o(1)\) total weight, to apply the finite lemma. Restoring a layer increases a fixed order's cost by at most its weight, by the same first-encounter argument as in (5). Each prime contributes to at most one digit deduction, so the total change in deductions costs at most \(2\zeta\). The final \(G\) changes by at most \(\zeta\). Taking \(\tau=1/10000\), the combined error including (4) is at most \(8/10000+o(1)\), smaller than the saving in the lemma. Multiplication by \(O(q/Q_*)\) and addition of the discarded cases prove the theorem.

## 3. What staggered prime bands can and cannot do

For arbitrary fixed \(r\) and distinct inert factors of fixed positive limiting weights, equation (3) and the completion rule still hold. The same rule holds for any cut beyond the last multiple of every selected prime, without a restriction on later root heights. For individual large primes [the new single-prime theorem](R2_INERT.md) applies through \(N\le\ell_i^{641/250}\), giving \(O(q\ell_i^{-\delta+o(1)})\) at that cutoff. For a fixed \(q\) the ranges expressed as upper bounds on \(N\) are nested. Their union reaches the **largest** \((641/250)\log_q\ell_i\) in base-\(q\) exponent. Using a last multiple instead requires the later-overlap hypotheses in [the earlier count](COUNTING.md). Other primes can have distinct last multiples. The conditions do not force them to have distinct ones.

In particular, once \(x\ge9/4\) the coarse capacity constraints admit the pattern in which **all** prime factors occur to exponent one on exactly \(0,1,2\). Each of the three roots then pays total weight 1, and the joint first-digit modulus has weight 1. This is the same profile as for one inert prime. A subset of the primes gives no more digits and leaves the loss \(q/Q_*\). The elementary raw triple cost of first specifying 1 and 2 and using the first digit on 0 is \(19x/9-4\) for \(x\ge9/4\), which reaches 1 at \(45/19\). The off-denominator constraints improve this cost, as the earlier single-prime certificate shows. Any argument using only these repeated-support capacities and digit weights must still handle the coincident case regardless of how many inert primes are used. This is an obstruction to a tiling argument at the level of those necessary conditions. It asserts no existence of a terminating word realizing that profile.

The stronger result of §1 works across both regimes through a different use of the inert primes, placing them in earlier roots with controlled cofactors. For individual inert-prime denominators see also [the independent fixed-prime result](R2_INERT.md). For fixed products farther from balance, the exceptional denominators of (1) remain a limitation. In particular no estimate here is summable over all heights, and the disproof remains open.

## 4. Beyond the fourth power for almost all inert prime denominators

**Theorem.** For any fixed \(0<x<1539/376=4.093085\ldots\), there exist \(c_*,\delta_*>0\) such that all but \(O_x(Q^{1-\delta_*})\) primes \(q\equiv3\bmod4\) in \([Q,2Q]\) satisfy
\[
       \#\{p:p/q\in I,\ N(p/q)>q^x\}\ge c_* q .                    \tag{7}
\]
In particular the exponent \(4\) is included. This statement concerns a positive proportion of numerators, with an exceptional set of prime denominators. The density-zero count of short stops for **every** single inert prime in [R2_INERT.md](R2_INERT.md) has the smaller exponent \(641/250\).

### 4.1. Phase and the four-root setup

By monotonicity take \(4\le x<x'<1539/376\). Use §1.2 with \(a_-,a_+\) now just above \((2/3)(16x'/81)\). We no longer require \(a_->x'(2/3)^4\). Keep a contiguous interval of remainders at the end of each prefix with
\[
                 (3m^{3/2})^{-2}<\text{remainder}<(2m^{3/2})^{-2}.
\]
This lies in the full greedy cylinder and has length a fixed proportion of it. The next root \(d\) is between \(2m^{3/2}\) and \(3m^{3/2}+1\). Thus §1.1 still applies, and we can arrange for \(\alpha=\log_Q d\) to lie in a compact subinterval of
\[
     \frac{16x'}{81}<\alpha<\frac56,\qquad
     10\alpha+6\bar\beta<13,\qquad
     \bar\beta=4x'/9-1 .                                         \tag{8}
\]
Indeed the last strict inequality at the lower phase bound is \(376x'/81-6<13\). Choose the two endpoints sufficiently close to the lower phase bound, then choose the cylinder parameters of §1.2. The prefix product is at most \(Q^{2\alpha+o(1)}\), and the prime on the \(i\)-th preceding root, counting backwards from \(d\) starting at 1, has weight at most \(\alpha(2/3)^i+o(1)\).

Suppose \(N\le q^x\le Q^{x'}\). There are at most four roots after the prefix because a fifth forces \(d\le4Q^{16x'/81}\). All prefix roots and \(d\) are below \(q\), and the maximal \(q\)-valuation must occur at least three times. Thus there are exactly four later roots. Write them in reverse order as
\[
                        n_0,\quad n_1,\quad q c,\quad d .
\]
The \(q\)-valuations on the first three are all 1, since the third-largest root is \(\le4Q^{4x'/9}<q^2\). Put
\[
         \beta=\log_Q c\le\bar\beta+o(1),\quad
         w=\log_Q\gcd(c,d),\qquad 0\le w\le\min(\alpha,\beta).
\]
In this section \(\beta\) denotes a cofactor weight, replacing the growth constant from §1.2.

### 4.2. Isolating the primes absent from both smaller roots

Pay \(\varepsilon+o(1)\) in the exponent for the prefix data \(F\) of §1.2 and its assignments. Pay \(\alpha+\beta-w+o(1)\) for the lcm of \(c,d\), then specify \(c,d\) and all earlier special primes \(P_j\) meeting \(cd\) as divisors with their locations. Define
\[
                        Y=\prod_{P_j\nmid cd}P_j,\qquad
                        y=\log_Q Y\le2\alpha+o(1),\qquad V=qY .
\]
At subpower additional cost we can specify
\[
                        u=n_0/V,\qquad v=n_1/V.
\]
To verify this, each prime of \(Y\) must occur on both large roots, exactly to exponent 1. The earlier occurrence is single and the prime is inert, so a higher maximum confined to two roots is impossible. For other primes outside \(2Fq\) put \(t=\max(v_r(c),v_r(d))\). Any power above \(t\) on a large root must be shared equally by both, by cancellation of the highest valuation. Let \(T\) be the product of these excess layers over all primes outside \(2Fq\), including \(Y\). After dividing both large roots by \(qT\), the remaining parts away from \(2F\) divide \(\operatorname{lcm}(c,d)\). Their parts on \(2F\) cost a subpower. At any prime \(r\mid T/Y\) the earlier and both smaller terms have valuations at least \(-2t\), since any earlier occurrence requires \(r\mid cd\). Just as in §1.3, the square of \(T/Y\) divides the known positive sum of squares obtained from \(n_0/(qT),n_1/(qT)\) by removing their common gcd. Thus one more divisor choice gives \(u,v\). No knowledge of \(q\) itself is needed here.

Write \(S\) for the sum of the prefix terms. The exact equation is
\[
       u^{-2}+v^{-2}+Y^2/c^2+V^2(d^{-2}+S)=p qY^2 .               \tag{9}
\]
An entire record fixing \(V\) costs only subpower more to complete by factoring \(V\), choosing \(q\) and assigning the primes of \(Y\). A record fixing just \(Y\) also suffices. Indeed \(q\) divides the numerator of
\[
                            u^{-2}+v^{-2}+Y^2/c^2
\]
because (9) is integral at \(q\) and the other terms vanish modulo \(q\). This positive rational is known and of polynomial height. The recovered roots determine the input.

### 4.3. First order of recovery, using the fourth root and selected earlier primes

The unknown \(V\) is restricted to a subpower number of residue classes modulo
\[
                       \left(\frac d{\gcd(d,cF)}\right)^2.         \tag{10}
\]
In fact at a prime \(r\mid d\), let \(e=v_r(d)\). The known coefficient \(d^{-2}\) together with any earlier term carrying \(r=P_j\) has valuation exactly \(-2e\) by inertness in the only tie. All other earlier terms have valuation at least \(-2v_r(F)\). Subtract (9) for two candidates with the same data. The fixed \(u,v\) terms cancel and \(Y^2/c^2\) has valuation at least \(-2v_r(c)\). This proves equality of the unit squares of \(V\) at least to the claimed precision. At 2 use the at-most-four square roots of a unit modulo any power of 2. The log modulus is at least \(2(\alpha-w-\varepsilon)\).

Independently, select some primes of \(Y\) of total weight \(\rho\) and disclose them with their earlier locations at cost \(\rho+o(1)\). For each selected prime \(r\), with earlier root \(rh\), (9) gives
\[
               u^{-2}+v^{-2}+(V/r)^2 h^{-2}\equiv0\pmod{r^2}.     \tag{11}
\]
Here \(u,v,h\) are units and all other earlier terms after multiplication by \(V^2\) vanish modulo \(r^2\). The term \(Y^2/c^2\) vanishes because \(r\mid Y\), \(r\nmid c\). Thus \(V\) lies in at most two classes modulo **\(r^3\)**. All these moduli are coprime to (10). Using the size \(V\le 2Q^{1+y}\), the complete cost, up to \(O(\varepsilon)+o(1)\), is at most
\[
    \alpha+\beta-w+\rho+
                 [1+y-2(\alpha-w)-3\rho]_+ .                      \tag{12}
\]
In particular it is below 2 when
\[
       L=\frac{\beta+y+w-\alpha-1}{2}<\rho<
                  U=2-\alpha-\beta+w .                           \tag{13}
\]

### 4.4. Second order of recovery, using the third root

Let \(P'=\prod_{P_j\mid cd}P_j\). Its log weight is at most \(2\alpha-y+o(1)\). At each prime of \(c\), subtract (9) for two candidates again. The total valuation of every term in \(V^2(d^{-2}+S)\) is bounded below by \(-2v_r(dFP')\), since no unknown prime of \(Y\) divides \(c\). Thus \(Y^2\) is fixed modulo
\[
                       \left(\frac c{\gcd(c,dFP')}\right)^2.
\]
The unit condition holds. This gives a subpower number of classes for \(Y\) itself, and \(q\) follows by the positive divisor test in §4.2. The resulting complete cost, again up to \(O(\varepsilon)+o(1)\), is at most
\[
 \begin{aligned}
   \alpha+\beta-w+[y-2(\beta-w-2\alpha+y)]_+
         &=\max\{\alpha+\beta-w,\ 5\alpha-\beta-y+w\}.
 \end{aligned}                                                    \tag{14}
\]
A negative lower bound on the log modulus is harmless.

### 4.5. Selecting a subset and proving a uniform gap

Work first with exact limiting weights, suppressing the \(o(1)\) terms. The bounds in (8) imply
\(\alpha+\beta<5/3\) and \(2\beta<1+\alpha\) by direct substitution of the ranges. More explicitly, \(\bar\beta<0.82\), \(64/81<\alpha<5/6\). Hence \(U>0\), \(y>L\) and \(U-L\ge(5-3(\alpha+\beta))/2>0\).

If \(L<0\), select the empty set. Otherwise let \(K\) be the largest subset weight of the primes of \(Y\) not exceeding \(L\). Suppose there is no subset with weight in \((L,U)\). Every prime outside the chosen subset then has weight at least \(U-K\), and at least one remains since \(y>L\). Let \(k\) be the largest index among those remaining primes, indexing backwards from \(d\) as above. The geometric bounds give
\[
        y-K\le\sum_{i=1}^k\alpha(2/3)^i
          =2\alpha-2\alpha(2/3)^k\le2\alpha-2(U-K).
\]
Thus \(y\le2\alpha-2U+3L\), or equivalently
\[
                           y-w\ge 11-5\alpha-7\beta .              \tag{15}
\]
The second cost in (14) is now at most \(10\alpha+6\beta-11<2\), by (8). The first is below 2 as well. Without (14), the very same (15) and \(y\le2\alpha\) would suffice whenever \(\alpha+\beta<11/7\), yielding the intermediate threshold \(729/182>4\).

For completeness the strict gap is uniform before choosing \(\varepsilon\) and hence before choosing \(J\). Otherwise there is a sequence of profiles where both orders have best cost tending to at least 2. Pass to limits for \(\alpha,\beta,w,y\) and, by diagonal subsequence, for each earlier prime weight in backwards order, padding by zeros for nonmembers of \(Y\). Geometric tail bounds give the limiting sum \(y\). The estimates for finitely many coordinates suffice for (13), since any chosen subset with strict margins can be truncated. Equivalently the largest sum \(K\le L\) in the limiting sequence is attained by compactness of binary sequences and uniform convergence. The remaining primes of weight at least \(U-K>0\) form a finite set, so (15) still follows. In either case there is a contradiction. For this argument the geometric \(o(1)\) errors may be removed first for each fixed \(J\) by passing to limits as \(Q\to\infty\). The resulting strict uniform gap allows \(\varepsilon\) small enough to absorb all the displayed \(O(\varepsilon)\) errors.

The parameters of either order, including the selected subset of locations, can be recorded in dyadic boxes at subpower cost for fixed \(J\). Hence the number of stopping pairs in the selected cylinders is \(O(Q^{2-\delta'})\) for some fixed \(\delta'>0\). Apply §1.1 and the final exceptional-denominator count of §1.3 to obtain (7). This proof still leaves the union of all higher bins uncontrolled.

### 4.6. Verification boundary

The six theorems in [R2Four.lean](proofs/R2Four.lean) check the modular cancellation and cube lift after reducing the selected-prime equation to a unit congruence, the geometric sum and subset-gap estimates, the numerical two-order alternative, and the phase range. The cylinder construction, transfer, extraction of the modular equations from the greedy input, and asymptotic counting remain paper arguments.
