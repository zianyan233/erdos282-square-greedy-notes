# Erdős 282 · Greedy square denominators · Session 1

**The problem remains open.** We found no infinite rational greedy orbit and no proof of universal termination. In particular there is no declaration of `OMA.disproof` or `OMA.solution`. The main advance is a pair of ways to exploit the *size* of the input denominator. One rules out whole families of candidate infinite orbits. The other counts possible terminating inputs, uniformly over all prefixes, up to a final-root cutoff.

| Result | Scope | Evidence |
|---|---|---|
| [P · explicit Padé bound](PADE.md) | A specified five-root pattern entering at root \(x\) forces incoming denominator at least \(x^{11/2}/1600\), including with an arbitrary allowed tail. | Full finite theorem in [Lean](proofs/PadeHeight.lean) and exact SymPy search |
| [M · changing errors](MOVING.md) | At polynomial entry height, a long block cannot follow a delayed product recurrence even with independently chosen small integer errors. | Paper proof, existential constants |
| [G · count of short terminations](ENDPOINTS.md) | Among all reduced admissible inputs with \(q\le Q\), at most \(O(Q^{2-1/10000+o(1)})\) finish with last root \(\le Q^{37/20}\). | Paper proof with [Lean arithmetic lemmas](proofs/PairMod.lean) |
| [S · numerator recovery](PRIME_SLICE.md) | On **each** sufficiently large prime denominator \(\ell\), only \(o(\ell)\) numerators finish by root \(\ell^{45/19-\varepsilon}\) for fixed \(\varepsilon>0\). | Paper proof with exact local tests |
| [Inverse obstructions](inverse/findings.md) and [C1–C2](COUPLED.md) | One-parameter rational dynamics and several higher-dimensional iterations cannot give a rational infinite sum. Some have growth exponents arbitrarily close to \(3/2\). | Paper proofs, exact elimination in small degrees |
| [Gap classes](SQUARECLASS.md) and [elliptic estimates](inverse/quartic_refinement.md) | New necessary conditions in the near-quadratic regime, including a geometric-mean bound without a parametrization. | Paper proofs with cited integral-point estimates |
| [Real and rational crossing times](CYLINDERS.md) | Transfer of a limiting real observable to height-\(Q\) inputs up to roots \(Q^\theta\), \(0<\theta<2/3\). | Paper proof and finite histograms |

The linked notes form the proof appendices. All session results are proposed with their proofs here, without a claim of bibliographic priority. The new ingredients relative to the [prior development](prior-sq-STATUS.md) are the explicit small linear form with a controlled sign, the argument allowing varying recurrence errors, the simultaneous recovery of prime labels on a terminating word, and recovery of an input numerator from just the last few roots. The auxiliary-polynomial method, Chinese remainder theorem, elliptic estimates and Farey spacing used in these arguments are established tools.

## 1. The exact inverse problem

Let \(a=\pi^2/6-1\), \(\mathcal I=[0,a)\cup[1,1+a)\), and \(r_0=p/q\in\mathcal I\) in lowest terms. Index \(i\) refers to the remainder **before** choice \(i\). In the [upstream Lean source]($FORMAL_CONJECTURES_DIR/FormalConjectures/ErdosProblems/282.lean) the value at index \(i\) is \(r_{i+1}\). The [problem statement](https://www.erdosproblems.com/282) and the upstream square variant concern greedy termination. A rational may have a finite representation whose first affordable root is skipped in that representation.

After removing an initial root 1 when present, the least affordable unused root at positive remainder is
\[
 n_i=\max\{n_{i-1}+1,\lceil r_i^{-1/2}\rceil\},
 \qquad r_{i+1}=r_i-n_i^{-2},
\]
with the first term of the maximum omitted when there is no preceding root. Earlier skipped roots stay unaffordable. The ordinary interval \(n_i^{-2}\le r_i<(n_i-1)^{-2}\) can fail initially. For instance \(1/2\) chooses \(2,3,4\), with \(r_2=5/36>1/9\). A skip at a root \(n_i\ge5\) perpetuates skips, since
\[
 r_{i+1}<\frac{2n_i-1}{n_i^2(n_i-1)^2}
          <\min\{4/n_i^3,1/(n_i+1)^2\}.
\]
Every infinite admissible word eventually enters this regime, by the consecutive-prefix argument in [G](global/findings.md). Thus any infinite counterexample has a rational suffix satisfying the strict inverse inequalities at every step. Conversely, injective roots \(n_i>1\) with strict inequalities and rational \(r_i\) satisfying the subtraction identity yield a counterexample whenever \(r_0\in\mathcal I\). The inequalities force the tails to tend to zero. [`OMA.Transfer.disproof_of_orbit`](proofs/GreedyTransfer.lean#L213) proves the sufficient direction directly against the upstream type. The missing hypothesis is the infinite orbit itself.

### Where the denominator enters

Put \(L_i=\operatorname{lcm}_{j<i} n_j\), with \(L_0=1\). At every positive step
\[
 \operatorname{den}(r_i)\mid q L_i^2,\qquad
 1\le q L_i^2 r_i.
\]
On ordinary late steps \(r_i\le2/n_i^2\), so \(n_i^2\le 2q L_i^2\). Reverse growth gives \(L_i\le n_i^{2+o(1)}\) along a fixed orbit. These estimates imply
\[
   (3/2)^i\ll_x \log n_i\ll_x 2^i
\]
for any infinite rational greedy orbit. Indeed \(\log(n_i/4)\) grows by at least \(3/2\) per step after the first large skip, and \(\log n_i\le\sum_{j<i}\log n_j+O_q(1)\) for the upper bound. Thus greediness alone gives a lower rate, and the geometric upper rate for a rational total has base **2**. In particular if the ratio of successive logarithms converges, its limit lies in \([3/2,2]\). A constant-coefficient linear recurrence for the roots, or a hypergeometric term with polynomially bounded consecutive ratio, is too slow.

[`OMA.terminating_approximants`](prior-sq.lean#L691) retains prefixes, finite congruences and odd denominator valuations modulo 2 while multiplying the denominators by \(B^2\). Applied to the estimates above, that operation increases the available height by \(B^2\). It can therefore pay for P or evade M. In the counting results it also changes the population being counted. None of the proofs passes from long prefixes at unbounded height to a single rational by compactness.

## 2. A finite, effective obstruction and its moving version

### Theorem P

Let \(x\ge10^7\), \(y\ge x^{3/2}/2\) be integer roots and set \(z=xy+1,\ t=yz+1,\ h=zt+1\). For **every** rational \(r\) equal to their five reciprocal squares summed with an extra tail in \([0,4/h^3]\),
\[
    200\,\operatorname{den}(r)\ge \min(xy^3,x^4 y^2),
    \qquad (1600\,\operatorname{den}(r))^2\ge x^{11}.
\]
This is [`OMA.PadeHeight.five_root_height`](proofs/PadeHeight.lean). In a fixed compact subwindow, the preceding lcm is at most \(x^{2+o(1)}\). Consequently the **original** denominator must satisfy \(q\ge x^{3/2-o(1)}\). Such a block can occur only finitely often on any one rational trajectory.

Here is the mechanism. In \(u=1/x,v=1/y\), solve for two bidegree-\((5,5)\) polynomials \(A,B\) using the weights \(i+\varphi j\), \(\varphi=(1+\sqrt5)/2\). The 89-by-72 matrix has nullity one. After clearing the factors of the last three summands, the minimal terms are
\[
 -92u^6v^8-5u^9v^7+u^5v^9.
\]
The third is bounded by \(u^6v^8\). The [coefficient arrays and remainder estimates](PADE.md) give
\[
 -100(u^6v^8+u^9v^7)\le A+B r<0.
\]
Multiplication by \(x^5y^5\operatorname{den}(r)\) now gives a strictly negative integer. This achieves the desired gain over the product estimate *within this block*. The sign check matters because a small auxiliary value that vanishes gives no lower bound. The obstruction is nonvacuous. For any large integer \(m\) take \(x=m^2,\ y=m^3\), append \(z,t,h\) as above, and stop. Each next root is at least the \(3/2\) power of its predecessor. For the product-plus-one steps this follows from \(y\le x^2,\ z\le y^2,\ t\le z^2\). The tail after a root \(n\) is then \(<2/n^3\), by geometric comparison, so this is a strictly greedy terminating word with a rational sum. Its input denominator grows as required. No evidence forces an arbitrary rational trajectory to contain the block.

### Theorem M

Fix \(d\ge2\), integers \(a_j\ge0\) with \(a_0a_{d-1}>0\), and irreducible \(P(T)=T^d-\sum_{j<d}a_jT^j\) over \(\mathbb Q\). For every \(C>0\) there exist \(l,\delta,N_*>0\), \(l\) an integer, such that any block of \(l+d\) roots starting at \(n_0\ge N_*\) with
\[
 \operatorname{den}(r_0)\le n_0^C,\quad n_j^{-2}\le r_j\le2n_j^{-2},\quad
 n_{j+1}\ge n_j^{3/2}/2
\]
and the subtraction equations, wherever defined within the block, satisfies
\[
 \max_{0\le j<l}\frac{|n_{j+d}-\prod_{t<d}n_{j+t}^{a_t}|}{n_j^\delta}>1.
\]
The error at each position may depend on the entire word. Taking \(C=5\) covers all sufficiently late blocks at fixed rational input. In particular no infinite rational greedy word can eventually obey \(n_{j+2}=n_jn_{j+1}+O(n_j^{o(1)})\).

The [proof](MOVING.md) centers arbitrarily long hypothetical blocks and uses the positive root \(\lambda\) of \(P\) to obtain the log direction \((1,\lambda,\ldots,\lambda^{d-1})\). A subsequence decides whether each polynomial in finitely many errors eventually vanishes. Taking the fraction field of the resulting prime quotient gives a coefficient field in which each fixed nonzero coefficient specializes at subpower cost. The formal tails satisfy
\[
 f_i=U_0^2+f_{i+1}\circ\sigma_i,\qquad
 \sigma_i U=(U_1,\ldots,U_{d-1},U^a/(1+c_iU^a)).
\]
The auxiliary system has \(O_M(D^d)\) equations through weight \(MD\) and \((D+1)^{d+1}\) unknowns. Specializing a finite truncation at the center would contradict the entry height unless **all** formal tails have uniformly bounded algebraic degree and coefficient degrees. The monic minimal degrees then stabilize. Taking the second coefficient yields rational telescopers, and the positive weights force the formal tails themselves to differ from these by a common constant. Finally the normalized polynomial denominators have nonincreasing last-variable degrees. A positive stabilized degree would propagate dependence into a variable the leading coefficient cannot involve. Degree zero forces polynomial tails, impossible for either infinitely many nonzero errors or an eventual exact product. The proof gives no effective \(l,\delta,N_*\).

## 3. Counting terminal words at fixed height

Let \(N(x)\) be the final root, \(N(0)=0\) and \(N(x)=\infty\) if the word never terminates. Write \(\mathcal R_Q\) for reduced admissible inputs with \(q\le Q\), so \(|\mathcal R_Q|\sim aQ^2/\zeta(2)\).

### G. Prime powers and simultaneous congruences

Reverse the roots within the ordinary suffix, writing \(m_0=N>m_1>\cdots\). When \(N\le X\), the size bounds are \(m_i\le4X^{(2/3)^i}\) and \(\prod_{i\ge1}m_i\le X^{2+o(1)}\). First consider inputs separated from the two upper endpoints by a fixed margin, so the initial consecutive portion has bounded length. For each maximal prime power \(\ell^e\) in the lcm, a unique maximum would force \(v_\ell(q)=2e\). Assign the powers giving this equality to \(U\), remaining powers with \(e\ge2\) to \(W\), simple primes occurring at exactly \(m_0,m_i\) to \(d_i\), and the rest to \(R\). Let \(D=\prod_i d_i\). Then
\[
   D W R^2\le X^{2+o(1)},\qquad
   m_0=u_0D,\quad m_i=u_i d_i,\qquad u_i\mid UWR.
\]
Writing \(c_i=(d_i,q)\) for the gcd gives the decisive constraints
\[
   d_i^2/c_i \mid u_0^2(D/d_i)^2+u_i^2.
\]
Split the labels \(d_i\) among three bins of products \(\le\sqrt D\), handling a larger single label by division into a known sum of two squares. With a bin of product \(A\) specified, all its congruences concern **one** unknown \(D/A\). The combined modulus \(M=A^2/\prod_{\rm bin}c_i\) allows at most \(\tau(M)\) residue classes. Encoding the labels costs \((A+D/M)X^{o(1)}\) possibilities. The divisor assignments have subpower cost even as the word grows, by using divisor bounds only at a fixed number of largest vertices and the geometric size bounds at the rest.

The [base argument](global/findings.md) yields the cutoff exponent \(11/6\) at density one. It also gives a count \(\le X^{1+o_\eta(1)}/\sqrt{H(q)}\) on a **single** denominator in fixed-margin windows, with
\[
 H(q)=\prod_{v_\ell(q)\ {\rm odd}}\ell^{\lceil v_\ell(q)/2\rceil(1+\mathbf1_{\ell\equiv3\bmod4})}.
\]
The [matching refinement](audit/PairDeletion.md) removes additional pair labels on disjoint edges among the next eight vertices outside the selected bin. Once the CRT step has recovered all \(d_i\), each omitted edge label divides a known positive sum of squares. Seven perfect matchings cover the edges. The worst remaining encoding exponent at \(X=Q^{37/20}\) is at most \(2755388281/1377810000<2-1/10000\), up to \(o(1)\), after excluding \(O(Q^{2-1/10000})\) inputs with a large square divisor of \(q\).

The [endpoint argument](ENDPOINTS.md) gives uniformity. If \(K\) is the last root before the first large skip, every prime in \((K/2,K]\) for large \(K\) must return in the suffix or contribute its square to \(q\). Hence \(\exp(cK)\le\sqrt q X^{3+o(1)}\), and \(K=O(\log Q)\) at this cutoff. Removing all primes \(\le K\) from the suffix costs \(Q^{o(1)}\) choices and leaves the same congruences with the original \(q\). In particular
\[
 \boxed{\#\{x\in\mathcal R_Q:N(x)\le Q^{37/20}\}
       \le Q^{2-1/10000+o(1)}.}
\]

### S. Recovering the input itself

For an odd prime \(\ell\) occurring once in \(q\le\ell^C\) and \(\ell^2\le X\le\ell^{5/2}\), only the last three roots can contain \(\ell\). The maximum valuation has to be shared and is one. If the multiples are \(\ell a_j\), then
\[
  \sum_j a_j^{-2}\equiv \ell p(q/\ell)^{-1}\pmod{\ell^2}.
\]
Reduction modulo \(\ell\) gives at most two classes for the largest cofactor once the rest are known. The next digit gives \(p\bmod\ell\). The [proof of S](PRIME_SLICE.md) bounds the count for this \(q\) by
\[
 \ll_C (q/\ell)
 \big(\mathbf1_{\ell\equiv1\bmod4}X^{5/3}/\ell^3 + X^{19/9}/\ell^4\big).
\]
This gives the prime-denominator result in the table. For \(\ell\equiv3\bmod4\) every terminating numerator already needs \(N\gg\ell^{9/4}\), since all three roots must be multiples. More generally for any \(0<\xi<45/19\) and \(\max(1/2,19\xi/45)<\alpha<1\), the lower proportion in \(\mathcal R_Q\) with \(N>Q^\xi\) is at least \(\log(1/\alpha)\). This uses denominators with a prime factor \(>Q^\alpha\).

**Quantifier check.** All these counts concern a bounded final root. They allow every rational to terminate later. The prime digit argument loses its three-root restriction when much earlier roots can carry the prime, and the general encoding cost still grows with \(X\). In particular there is no summable upper bound here for the number terminating in successive large-root ranges.

## 4. Auditing inverse constructions

**Single parameter.** Suppose \(t_{i+1}=G(t_i)\) is a rational point orbit on a smooth projective geometrically integral curve over \(\mathbb Q\), and \(n_i=N(t_i)\) are positive integers tending to infinity, with \(n_{i+1}\gg n_i^{1+\epsilon}\), \(\epsilon>0\). Then \(\sum n_i^{-2}\) is irrational of finite irrationality exponent. For polynomial iteration and polynomial output on the line the sum is transcendental.

The [one-parameter proof](inverse/findings.md) takes a periodic accumulation point at a pole. Superlinear growth forces ramification there, excluding positive genus. On the line integrality bounds the denominator form of \(N\) on primitive parameter pairs. Its poles form a single Galois orbit. An auxiliary polynomial at a contracting pole forces a rational function \(F\) for the tails if the sum is rational. The degree inequalities force \(\deg G=2\), \(\deg F=2\deg N\) and \(N^2-1/F=C\ne0\) constant. Thus
\[
 (N\circ G)^2=(N^4-CN^2+C^2)/C.
\]
The four distinct roots of the quartic require at least \(2\deg N\) ramification, exceeding \(2\deg N-2\). This covers rational self-maps on Pell conics and excludes elliptic self-maps at the growth stage. A correspondence with a chosen branch remains outside the theorem.

**Polynomial blocks.** Let a polynomial transition of degree \(d\) emit \(L\) integral roots from polynomials of degrees \(m_j\), obeying eventual greedy growth. An algebraic total would force a block-start rational tail function of degree \(f\), and
\[
   (3/2)^L\le d<2^L,\qquad
   2m_0\le f,\qquad (d-1)f\le 2\sum_{j<L}m_j.
\]
Equality at \(2^L\) would make a nonzero constant quarter itself around the cycle. For \(L=2\), \(d=3\). The [degree and parity argument](inverse/findings.md) and [exact resultants](inverse/block_search.py) exclude \((m_0,m_1)=(1,2),(2,3)\). The final subsection of that note also excludes \(f=2m\) at **every** pair \((m,2m)\) by reducing to two polynomials with six simple roots. At \((2,4)\) only \(f=5,6\) remain from these tests.

**Coupled recurrences.** For the same \(d,a,\lambda\) as in M, any fixed nonnegative integer \(c\) and any integer seeds \(\ge2\), the iteration
\[
 n_{i+d}=c+\prod_{t<d} n_{i+t}^{a_t}
\]
has transcendental reciprocal-square sum of finite irrationality exponent. For \(\lambda>3/2\) it is eventually strictly greedy for its own tail. In [C1](COUPLED.md), taking \(d=2^r+1\ge5\) and \(P(T)=T^d-T^{d-1}-T-h\), where \(h\) is the first \(1\bmod4\) integer strictly above \((3/2)^{d-1}/2-3/2\), gives \(\lambda\to3/2\) from above. The shift \(P(T+1)\) is Eisenstein at 2. This tests the actual growth range where the simple product estimate fails.

[C2](COUPLED.md) allows a nonempty finite list of real algebraic Laurent polynomial outputs on \((X,Y)\mapsto(Y,XY)\) at positive algebraic starting points with positive expanding log component. If every output is nonzero on the orbit and diverges in absolute value, the sum of their reciprocal squares is transcendental of finite irrationality exponent. A putative rational telescope would sum a uniformly positive quantity on arbitrarily long real orbit segments in a compact region with regular endpoints of the telescope. This contradicts bounded endpoint values even if the telescope is singular at the fixed point. The specialization arguments in C1 and C2 use weighted versions of [Mahler's auxiliary-polynomial method](https://annals.math.princeton.edu/2026/204-2/p01).

These results address structured ansätze. A general birational or cluster recurrence need not have rationally independent log directions, and an arbitrary greedy word has no known bounded-dimensional algebraic model. Growing \(P_i,Q_i\) alone poses no contradiction.

## 5. Heights and prime classes without a recurrence ansatz

### Exact cancellation and an escape test

Use \(r_i=a_i/M_i^2\) with \(M_i\) minimal. Equivalently no \(d>1\) divides \(M_i\) with \(d^2\mid a_i\). Put \(g_i=\gcd(n_i,M_i)\) and define the defect \(s_i=n_i^2-1/r_i\). A strict subtraction gives an integer \(d_i\mid g_i\) with
\[
 M_{i+1}=\frac{M_i n_i}{g_i d_i},\qquad
 a_{i+1}=\frac{a_i s_i}{(g_i d_i)^2},\qquad
 n_{i+1}^2=\frac{n_i^4}{s_i}-n_i^2+s_{i+1}.
\]
Here \(d_i\) is the common factor removed from the denominator root after cancelling \(g_i\) first. A prime dividing \(d_i\) is coprime to both \(n_i/g_i\) and \(M_i/g_i\), by minimality. See [the audit](audit/findings.md) and [the Lean transfer lemmas](proofs/GreedyTransfer.lean). The defects modulo rational squares telescope. For \(s_i=u^2\) with \(u\) a positive integer,
\[
 (2u n_{i+1})^2-(2n_i^2-u^2)^2=4s_i s_{i+1}-s_i^2.
\]
If the right side has absolute value less than \(2n_i^2-s_i\), the squares agree and \(s_{i+1}=s_i/4\), forcing \(2\mid u\). A run of \(k\) such tests requires \(2^k\mid u\). This gives an exact limit on the rigid part of an integral telescope. Once a test fails, the argument says nothing about the rest of the orbit.

### Square-class rank and elliptic height

Use **different** integers \(A_i=q(\prod_{j<i}n_j^2)r_i\), so \(s_i=A_{i+1}/A_i\). The next results apply to any convergent infinite reciprocal-square sum with rational total, under the indicated additional hypotheses.

* [R1](SQUARECLASS.md) shows that if \(0<s_i\le B\) eventually, then for every \(0<\epsilon<1/2\) all sufficiently late windows beginning at \(i\) of length \(\lfloor(1/2-\epsilon)i\rfloor\) consist of linearly independent classes in \(\mathbb Q_{>0}/\mathbb Q_{>0}^2\). The formal iterates \(U_{j+1}=U_j^2/s_j-U_j+s_{j+1}\) starting from \(U_0=X\) are pairwise coprime. A square relation makes a subproduct have square leading coefficient and square value at \(n_i^2\). An explicit polynomial approximation to its square root forces a polynomial square, leaving only the excluded dyadic steps. The finite version gives an explicit height threshold. Typical defects as large as the roots are outside this argument.
* Divide \(A_i,A_{i+1},A_{i+2}\) by their common gcd to get \(a,b,c\), \(H_i=\max(a,b,c)\). Then \(bY^2=aX^3-bX^2+cX\) at \(X=n_i^2,Y=n_i n_{i+1}\). Except at \(s_{i+1}=s_i/4\), the [cubic argument](inverse/cubic.md) with the [quartic-field refinement](inverse/quartic_refinement.md) gives \(\log n_i\ll H_i^8\log^7(2H_i)\). For bounded defects this forces \(q L_i^2/n_i^2\gg\operatorname{num}(r_i)\gg_B(\log n_i)^{1/8}/(\log\log n_i)^{7/8}\) eventually. This is a quantitative constraint on lcm collapse.
* With **no** growth or parametrization assumption beyond convergence,
\[
 \liminf_i\left(\prod_{j<i}\frac{n_{j+1}}{n_j^2}\right)^{1/i}
        \le 2^{-1/16}.
\]
Indeed a larger liminf would give \(\log n_i\gg 2^i\) and \(A_i\ll \theta^{-2i}\) for some \(2^{-1/16}<\theta<1\). The refined elliptic bound would then give \(2^i\ll i^7\theta^{-16i}\) at infinitely many nonexceptional indices. The ordinary \(3/2\) regime easily satisfies the displayed necessary condition.
* [R2](SQUARECLASS.md) treats the related [Erdős 243](https://www.erdosproblems.com/243) setting. If positive integers \(b_i\to\infty\) satisfy \(b_i^2/b_{i+1}\to1\) and \(\sum 1/b_i\) is rational, then \(\liminf_i i^{-1}\log\operatorname{sf}(b_i)\ge(\log 2)/2\), where \(\operatorname{sf}\) retains primes of odd valuation. There is a weaker positive bound for every fixed nonempty block subproduct. This excludes even sparse square denominators under that growth assumption.

For context, [Koizumi's work on doubly exponential sequences](https://arxiv.org/abs/2504.05933) treats uniqueness under restrictions on successive ratios and almost-everywhere irrationality. The estimates here use square structure to control individual rational sums under explicit hypotheses.

The elliptic refinements use [Hajdu and Herendi, Lemma 1](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf#page=3) and [Bugeaud and Győry, Theorem 3](https://matwbn.icm.edu.pl/ksiazki/aa/aa74/aa7437.pdf). Passing from the quartic form's discriminant to that of its root field saves a fourth power of the squarefree twist by tame ramification and parity. The general subproduct estimate uses [Bérczes, Evertse and Győry, Theorem 2.2](https://publi.math.unideb.hu/paper/1797/download/10_5486_PMD_2013_5748.pdf#page=4). All improved exponents here refer to the final refinements in the appendices.

## 6. What transfers from real dynamics

Remove the initial 1 when applicable, choose uniformly on \(\mathcal R_Q\), and let \(T_Q\) be the first root index with \(n_i\ge Q^\theta\), or infinity on earlier termination. For \(0<\theta<2/3\),
\[
 \Pr(T_Q=\infty)=o(1),\quad
 T_Q=\log_{3/2}\log Q+O_{\mathbb P}(1),\quad
 (2/3)^{T_Q}\log(n_{T_Q}/4)\ \Longrightarrow\ W,
\]
using zero on the exceptional event in the last formula. Here \(W\in(0,\infty)\) almost surely is the limit of \((2/3)^i\log(n_i/4)\) on a uniform real input in the same windows.

The [cylinder proof](CYLINDERS.md) bounds \(\sum n_i^{-3}\) over distinct prefixes by \(C_\eta C^i\) away from the endpoints. Exceptionally large jumps then have summable real measures. Two different height-\(Q\) rationals are separated by at least \(1/Q^2\), so the extra cost of counting one point per short cylinder up to crossing is \(Q^{3\theta-2}(\log Q)^{O_\eta(1)}\). This is where the transfer stops. We proved no independence of arithmetic residues along the real dynamics. Real almost-sure nontermination by itself has no implication for the rational sample.

### Other attempts and their failure points

* Tracking \(u_i=1/r_i\) alone just gives \(u_{i+1}=n_i^4/(n_i^2-u_i)-n_i^2\). At a nonterminal step with integral \(u_i\), staying integral is equivalent to \(n_i^2-u_i\mid n_i^4\). Pell examples and square gaps produce finite runs. The [integral-gap calculation](global/findings.md) includes both parities, and the [prior Lean work](prior-sq-STATUS.md) shows why even very long runs and large numerator jumps leave the ultimate question open.
* Unstructured simultaneous approximation gave no guarantee that the small auxiliary value would be nonzero at the point of specialization. We used exact rational nullspaces with forced supports and signs. No general theorem about all possible LLL or Padé searches follows.
* The [earlier counting attempts](global/findings.md) gave cutoffs \(4/3\) from the lcm and \(162/97\) from disjoint pairs alone. Overlapping pair conditions share variables. Multiplying their putative independent probabilities is unjustified. G uses one unknown for a whole family of congruences.
* A finite-state model on residue classes would have to account for the real square-root rounding and the changing cancellation factor. We have no closed transition law for these data. No automata or continued-fraction obstruction was obtained.

## 7. The next round

**1. Prioritize an all-depth bound on a prime denominator.** Fix \(I=[1/20,1/12]\) and primes \(\ell\equiv3\bmod4\). Let \(E_\ell(j)\) count \(p/\ell\in I\) with finite \(N\) in
\([2^j\ell^{7/3},2^{j+1}\ell^{7/3})\), \(j\ge0\). By S there are \(O(\ell^{25/27})\) numerators below the first bin. A sufficient target for a disproof is
\[
  \liminf_{\ell\to\infty,\ \ell\equiv3\bmod4}
      \ell^{-1}\sum_{j\ge0} E_\ell(j)<1/30.
\]
Indeed \(|I|=1/30\). A stronger working hypothesis is uniform tightness of the finite part, \(\lim_{J\to\infty}\limsup_{\ell\to\infty}\ell^{-1}\sum_{j\ge J}E_\ell(j)=0\) on these primes. S already controls every fixed initial set of bins. The genuine new estimate would be for the remaining unbounded tail. A concrete first step is to extend numerator recovery to four and more multiples, combining prime powers outside \(\ell\) with the last-digit congruence. Merely multiplying the ranges of all cofactors loses the gain.

**2. Test a fixed orbit by numerator loss.** For \(1/2\), conjecture that every *nonterminal* subtraction with \(i\ge11\) satisfies
\[
 s_i^2\ge n_i,\qquad g_i^8\le n_i.
\]
These imply \(s_i\ge g_i^4\ge(g_i d_i)^2\). Since \(a_{11}>1\), induction prevents a return to normalized numerator 1, which is necessary for a terminal subtraction. The weaker target is that the product of \(s_i/(g_i d_i)^2\) over every such initial stretch starting at 11 stays strictly above \(1/a_{11}\). The two pointwise inequalities held for \(11\le i\le25\). They fail earlier, including \(g_{10}=540\). The numerator itself stayed nondecreasing from \(i=7\) through 25. This short exact sample supplies **no** statistical basis for an infinite assertion. A proof would need simultaneous control of the rounding defect and common factors with the past. Growth of \(M_i\) alone permits a return to \(M_i=n_i\).

**3. Close the smallest outstanding polynomial block.** Seek or exclude \(N,U,G\in\mathbb Q[t]\) of degrees \(2,4,3\) and \(F\) of degree \(5\) or \(6\) satisfying \(F-F\circ G=N^{-2}+U^{-2}\) with order four at infinity. Write \(F=R/P,\ P=N^2R-S\), \(\deg R=\deg S=f-4\), \((R,P)=1\). Clearing gives the necessary polynomial identities
\[
     V P(G)=N^2PU^2,\qquad V R(G)=S U^2-N^2 P,\qquad \deg V=12-2f.
\]
Indeed \(V\) is the common cancellation polynomial since \(P(G),R(G)\) are coprime. In degree six \(V\) is constant, so the first identity gives a polynomial self-map on the double cover \(w^2=P(t)\) over \(\mathbb C\). If its squarefree part has degree at least four, ramification at infinity contradicts Riemann–Hurwitz on the normalization. The remaining cases have squarefree part of degree zero or two. An identity would still need an escaping rational parameter orbit producing positive integer outputs with the strict greedy inequalities.

**4. Make M effective.** For \(d=2\) and errors in \(\{-1,0,1\}\), search for a uniform block length and a finite list of linear forms as in P, one for each possible error word. Target a sign and denominator exponent \(>4\) uniformly in the entering ratio \(y\ge x^{3/2}/2\). M guarantees a bounded run at entry exponent 5 but gives neither the length nor linearity of a witness. Another useful target is a cylinder count saving a power over one rational per exceptional prefix at \(\theta=2/3\).

## 8. Verification and limitations

Run `bash verify.sh > verify.log 2>&1` here. The [combined log](verify.log) records the upstream commit, hashes, Python 3.12.3, SymPy 1.14.0, Lean 4.33.1, all test outputs and the axiom dependencies. The session used parallel inverse, global and adversarial/Lean investigations. The shared lock was used for every Lean run against commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

* **Lean passed, 51 theorems.** [GreedyTransfer](proofs/GreedyTransfer.lean) has 18, including normalization, telescoping, dyadic escape and the conditional upstream reduction. [PairMod](proofs/PairMod.lean) has 11, including the pair divisibility and simultaneous residue count. [PadeHeight](proofs/PadeHeight.lean) has 22, including the full explicit P bound. A temporary second pass checks the target type and prints every theorem's axioms. All depend only on subsets of `propext`, `Classical.choice` and `Quot.sound`. No open upstream statement is used as a proof.
* **Exact Python tests passed.** [Global census](global/check_counts.py) found 864 terminations within eight choices among 190,116 reduced inputs in \((0,5/8]\) with \(q\le1000\). The others are unresolved by that census. [Matching checks](audit/check_deletion.py) covered all 6,561 bin assignments and 16 constructed greedy endpoints. [Prime checks](experiments/prime_slice.py) covered 200 constructed endpoints, 12 with full cancellation. [Padé search](experiments/pade.py) checked the exact kernel, the displayed arrays, coefficient sums and 24 boundary evaluations. [Generation check](experiments/build_pade_lean.py) compared the Lean data to that search.
* [Block elimination](inverse/block_search.py) used rational polynomial arithmetic. [Cubic checks](inverse/cubic_check.py) covered 32,032 finite-word triples and 1,274 greedy-prefix triples. [Framework checks](experiments/framework_checks.py) bracketed six Perron roots, tested 1,792 subproducts from 256 gap lists, checked the R2 cubic identity, tested 3,128 prefix prime sets, and computed the displayed rational samples and crossing histograms.
* **Paper proofs remain subject to review.** The global asymptotics, moving and autonomous Mahler arguments, integral-point applications and distributional limits are outside the Lean verification. The finite tests verify exact calculations and selected hypotheses. No extrapolation of finite trajectories or cutoff counts has been used to claim an answer to the open problem.
