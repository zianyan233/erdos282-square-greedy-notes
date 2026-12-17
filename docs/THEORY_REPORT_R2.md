# Erdős 282, greedy squares · Round 2

**Status — open.** We have no proof of `OMA.disproof` or of universal termination for `Erdos282.erdos_282.variants.sq`. We closed the proposed polynomial block. We can count terminating inputs across unbounded lengths when the last multiple of the denominator prime is small enough. For all large primes \(\ell\equiv3\bmod4\), the cited higher abc theorem forces any termination of \(p/\ell\in I=[1/20,1/12]\) with at least six roots onto a fixed algebraic locus. The number of distinct numerators on that locus is still unknown.

The attached notes in [r2](r2/) contain the proofs, with [reproducible checks](verify_r2.sh) and [verification log](verify_r2.log). All asymptotic claims below are paper results. Sections 3–4 specify the external mathematical inputs where used. The count and polynomial results are independent of ATG. The terminology “new” here records progress relative to [Round 1](THEORY_REPORT.md), without claiming publication priority.

| Question | Strongest conclusion this round | Evidence |
|---|---|---|
| Full inert prime slice and composites with one large inert factor | For \(q=\ell m\le\ell^C,\ \ell\nmid m\), only \(o(\varphi(q))\) finish by \(\ell^x\) for each \(x<159/65\). | [S2](r2/slices/findings.md), exact checks, a local difference lemma in Lean |
| Sparse prime inputs | For almost all inert primes, \(p=\lceil\ell/16\rceil\) satisfies \(N\gg\ell^{243/64}\). Equation (4) allows a growing set of offsets. | [Determinant proof](r2/polynomial/prime_density.md), §1.3 |
| Squarefree composite inputs | For any prescribed large inert prime there are squarefree multiples with a forced root exceeding every fixed power of the denominator along the family. | [Chebyshev recurrence and sieve](r2/slices/long.md) |
| All admissible reduced inputs of denominator \(\le Q\) | Only \(o(Q^2)\) finish by \(Q^{(37-\sqrt{10})/18}\), including equality. | [G2/G3](r2/slices/findings.md), [ordering proof](r2/audit/ordering.md) |
| Unrestricted length | Joint numerator recovery at any valuation pattern. A fixed six-root equation and, using truncated Vojta, boundedly many last roots per list of seven predecessors on late inert prime slices in \(I\). | [Valuation patterns](r2/slices/findings.md), [height analysis](r2/height/ATG.md), [differential argument](r2/polynomial/gauss.md) |
| Smallest two-output polynomial block | No rational function identity at degrees \((2,4,3)\), including both outstanding pole patterns. | [Proof](r2/polynomial/findings.md), [symbolic certificate](r2/polynomial/checks.py) |
| Fixed \(1/2\) orbit | The two pointwise inequalities hold at \(11\le i\le39\). The last tested root has 4,843,055 bits. | [GMP records](r2/experiments/orbits.csv), [independent checks](r2/experiments/checks.py) |
| Lean | Finite S for the actual upstream recursion on the small window, including the \(25/27\) exponent, plus local CRT. | [47 theorems](proofs/PrimeSlice.lean), [axioms](r2/audit/lean.log) |

## 1. What remains of the all-depth problem

Use the [upstream]($FORMAL_CONJECTURES_DIR/FormalConjectures/ErdosProblems/282.lean) windows \([0,\pi^2/6-1)\cup[1,\pi^2/6)\), with positive roots used at most once. Write \(N(x)\) for the final root, \(+\infty\) for an infinite expansion and 0 at zero. For \(I=[1/20,1/12]\), all steps follow the ordinary ceiling rule as long as the remainder is positive. The first root is at least 4. After any such ordinary root \(n\), the remaining mass is below \(1/(n-1)^2-1/n^2<\min(1/n^2,4/n^3)\). This gives \(n_{\rm next}\ge n^{3/2}/2\). We use the [endpoint prefix argument](ENDPOINTS.md) when counting the full windows.

Throughout the prime-slice discussion, “inert” means a prime \(\ell\equiv3\bmod4\). Put
\[
 E_\ell(j)=\#\{p:p/\ell\in I,\quad 2^j\ell^{7/3}\le N(p/\ell)<2^{j+1}\ell^{7/3}\}.
\]
The [Round 1 criterion](THEORY_REPORT.md#7-the-next-round) is correct. Below the first bin there are \(O(\ell^{25/27})\) terminating numerators. There are \(\ell/30+O(1)\) numerators in \(I\). Thus a liminf strictly below \(1/30\) for \(\ell^{-1}\sum_{j\ge0}E_\ell(j)\) would suffice. S2 now controls a growing initial set of bins. For every fixed \(0<\epsilon<22/195\),
\[
 \sum_{\substack{j\ge0\\ j+1\le(22/195-\epsilon)\log_2\ell}} E_\ell(j)=o(\ell),
 \qquad \frac{22}{195}=\frac{159}{65}-\frac73 .
\]
**The remaining sum has no proved nontrivial uniform density bound.** Each \(\ell\) has finitely many numerators. This fact alone gives neither a uniform cutoff nor uniform tightness as \(\ell\to\infty\).

### 1.1 Arbitrarily many prime multiples

Here is the full pattern estimate from [the slice proof, (9)–(10)](r2/slices/findings.md). Choose any finite set \(\mathcal P\) of odd primes with \(v_\ell(q)=1\) and put \(Q_*=\prod_{\ell\in\mathcal P}\ell\). Specify the valuations \(v_{\ell i}=v_\ell(n_i)\) and bounds \(n_i\le Y_i\) for roots divisible by at least one such prime. Other roots can occur in any number. For a processing order on the selected roots put
\[
 d_i=\prod_\ell\ell^{v_{\ell i}},\qquad
 M_i=\prod_{\ell:\, i\ {\rm last\ processed\ multiple\ of}\ \ell}\ell^{2v_{\ell i}-1}.
\]
The number of numerators for this pattern is at most
\[
 \boxed{\quad 2(q/Q_*)\,2^{|\mathcal P|}
             \prod_i(1+Y_i/(d_iM_i)).\quad}                       \tag{1}
\]
Indeed, for \(e=\max_i v_{\ell i}\),
\[
 \sum_{v_{\ell i}>0}\ell^{2(e-v_{\ell i})}
    (n_i/\ell^{v_{\ell i}})^{-2}
   \equiv\ell^{2e-1}p(q/\ell)^{-1}\pmod{\ell^{2e}} .
\]
Before the last digit we get at most two classes for the last processed unit modulo \(\ell^{2v_{\ell i}-1}\), even for a nonmaximal valuation. The last digit then recovers \(p\bmod\ell\). CRT multiplies these savings when several primes have the same pivot. For \(r^e\parallel L\), \(L\) the root lcm, a unique maximum requires \(v_r(q)=2e\). At an inert prime with odd denominator order there must be at least three maxima. A maximal pair outside \(q\) gives cancellation modulo \(r^{2(e-f)}\) after stripping the power, with \(f\) the largest outside valuation. The full square of \(r^e\) follows by this argument only when \(f=0\).

**Exact loss.** At \(N\le\ell^x\) with \(s\ge3\) simple multiples in the top \(s\) positions, \(x\ge2,\ x(2/3)^{s-1}\ge1\), use the largest last. The size exponent on the right of (1) for prime \(q\) is
\[
 3x(1-(2/3)^s)-s-1 .
\]
For \(s=4,\ x=27/8\) it is \(25/8\), already \(17/8\) above the scale \(\ell\). For \(s=3\) the dyadic bound grows like \(2^{19j/9}\ell^{25/27}\) up to constant factors. These are upper-bound costs, with no lower bound on realizations. Capping them by \(\ell\) does not give summability.

One all-length consequence survives. Let \(B_\ell\) denote the largest multiple of \(\ell\) in a **finite** word. On \(I\), Round 1 S may cap \(B_\ell\) alone. The number of terminating numerators with \(B_\ell\le\ell^{45/19-\epsilon}\) is \(o(\ell)\) regardless of \(N\), since all later terms vanish in the digit equation. Extending S2 to such a cutoff costs at most \(4\log_\ell Z\) of the slack in (3) below, where \(Z\) is the common factor of the stripped triple lcm and the lcm of all later roots. This last statement has an explicit small-overlap condition in [the proof](r2/slices/findings.md). Ignoring the later roots at other primes would be unjustified.

### 1.2 Joint use of the input digit and the other primes

Here is how S2 improves the power. For \(45/19\le x<159/65\) number the roots in reverse order after the consecutive prefix. Exactly \(n_0,n_1,n_2\) carry \(\ell\), all once. Write \(n_i=\ell a_i\) there. Strip the primes of \(q\), 2 and the small prefix primes from every remaining root at \(\ell^{o(1)}\) cost, calling the results \(b_i\). Write \(u_i=\log_\ell b_i,\ A=\sum_{i=0}^2u_i,\ S=A-\log_\ell\operatorname{lcm}(b_0,b_1,b_2),\ V=\sum_{i\ge3}u_i\). Specifying \(b_1,b_2\) before using the digit on \(a_0\) costs exponent at most \(\max(u_1+u_2,A-S-1)+o(1)\). Only \(S\le A-2+\delta\) needs more work.

For a selected group \(J\) of earlier vertices set \(V_J=\sum_{i\in J}u_i\), \(d=\gcd(b_0,\operatorname{lcm}_{i\in J}b_i)\) and
\[
 h=\prod_{r\mid b_0}r^{(v_r(b_0)-\max_{j\ne0,\ j\notin J}v_r(b_j))_+}.
\]
Specify the group and \(b_2\). Then \(h\mid d\), both available as divisors. Subtracting two input identities cancels the entire specified group. For the two possible largest cofactors this forces
\[
        (b_0/d)^2\equiv (b'_0/d)^2\pmod{h^2}.
\]
There are only subpower many classes. The input digit can now recover \(a_1<\ell\) in at most two ways. Thus an alternative cost is
\[
            u_2+V_J+\max(0,u_0-\log_\ell(dh^2))+o(1).             \tag{2}
\]
The group \(\{3,7\}\) has weight 1. Each union of two of \(\{4\},\{5,8\},\{6\}\cup\{j\ge9\}\) has weight \(1/2\). Every earlier vertex is covered with weight one. Layer counting gives \(\sum_J\lambda_J\log_\ell(dh^2)\ge 3u_0-5S-V+A\). Inserting the reverse capacities in the outstanding case gives
\[
 \sum_J\lambda_J(\log_\ell(dh^2)-V_J)-\tfrac52(u_0+u_2-1)
 \ge \underbrace{53/2-65x/6}_{\text{available slack}}-5\delta-o(1). \tag{3}
\]
Also \(u_2+V_J\le140441/142155+o(1)\). Taking \(\delta=\min(1/100,(53/2-65x/6)/8)\) gives cost at most \(1-\delta+o(1)\) for some choice. The digit leaves \(O(m)\) numerators per triple for \(q=\ell m\le\ell^C\). This proves the bound \(q\ell^{-\delta+o(1)}=o(\varphi(q))\) on the full windows. Smaller \(x\) follow by monotonicity. **The slack vanishes at \(159/65\)**. This argument does not attain exponent 3 for the full slice.

For \(0<\xi<159/65\) and \(\max(1/2,65\xi/159)<\gamma<1\), the lower proportion of all admissible reduced inputs of denominator \(\le Q\) with \(N>Q^\xi\) is at least \(\frac12\log(1/\gamma)\). Use the unique inert prime divisor \(>Q^\gamma\) when present, as in [the prime-slice summation](PRIME_SLICE.md) and [Mertens in arithmetic progressions](https://arxiv.org/pdf/0906.2132#page=1). For a squarefree product of inert primes, even without a dominant factor, the audited \(H(q)\) bound below gives \(X^{1+o(1)}/q\) on \(I\), hence a saving up to \(X=q^{2-\epsilon}\).

### 1.3 A determinant estimate for sparse numerators beyond the cubic cutoff

A different approach keeps track of the earliest occurrence of the prime. The estimates in this subsection apply to selected numerators and allow \(N=\infty\).

* For every sufficiently large inert \(\ell\), \(p=\lceil\ell/16\rceil+j\) with fixed \(j\ge0\) has \(N\gg_j\ell^{81/32}\). The [first two ceilings after 4](r2/polynomial/sparse.md) are prime to \(\ell\).
* For \(0<\beta<2/9\) the [square-modulus construction](r2/polynomial/sparse.md) gives \(\gg_\beta X^{1-\beta}/\log^2 X\) pairs with \(\ell\in(X,2X]\) and \(N\gg_\beta\ell^{81/32+81\beta/16}\), approaching exponent \(117/32\). It uses [Baier–Zhao, Theorem 4](https://arxiv.org/pdf/math/0602116#page=2) to supply primes for \(\ell\equiv u^2/16-1\bmod u^2\).
* **For each fixed \(j\)**, all but \(O_j(X^{1-1/400})\) inert primes in \((X,2X]\) satisfy
\[
       N\left((\lceil\ell/16\rceil+j)/\ell\right)\gg_j\ell^{243/64}.
\]
The [five-column determinant proof](r2/polynomial/prime_density.md) excludes a fourth root divisible by \(\ell\) outside that exceptional set. This argument counts integers and needs no prime distribution theorem except to interpret relative density.

Here is a uniform extension of the last result. For all but \(O(X^{1-1/500})\) such primes we have **simultaneously**
\[
  1\le d=16p-\ell\le X^{1/2000}
   \quad\Longrightarrow\quad N(p/\ell)\gg(\ell/d)^{243/64}.          \tag{4}
\]
This gives a growing set of numerators, still a vanishing proportion. We record the uniformity details because applying the fixed-\(j\) statement with growing \(j\) would leave an uncontrolled constant.

**Proof of (4).** Use \(Y=\sqrt X\), \(d\le Y^{.001}\), and the notation \(n,z,m,h,k,f_k\) of [the determinant proof](r2/polynomial/prime_density.md). The first four roots are \(4,n,m,h\), with
\[
 n=\lceil4\sqrt{\ell/d}\rceil,\quad z=dn^2-16\ell,\quad
 m=\lceil4n\sqrt{\ell/z}\rceil,\quad
 h=\lceil4mn\sqrt{\ell/(zm^2-16n^2\ell)}\rceil
\]
whenever the displayed residuals are positive. We have \(n\asymp Y/\sqrt d,\ 1\le z\ll Y^{1.0005}\). As before discard \(z<Y^{.995}\). Thus \(Y^{1.49925}\ll m\ll Y^{1.5025}\), so \(n,m,z\) are all prime to \(\ell\), ensuring positive residuals. If \(h=k\ell\), then \(k\gg Y^{.248875}\). The estimates (1) of that proof hold with absolute constants. On the enlarged \(t\)-range the derivative bounds in its (2) use the leading factor \(\sqrt d\,n^2\) between constant multiples of \(Y^{1.9995}\) and \(Y^2\), with the same relative \(O(Y^{-.995})\) error after scaling each derivative by \(t^i\). This follows directly from \(dn^2\asymp Y^2\).

For \(k>Y^{.28}\), the same \(Y^{-.05}\) tolerance and gaps \(a\le Y^{.02}\) apply. Gaps above this cost \(O(Y^{.9805})\) per \(n,d\). The derivative of \(f_\infty(t+a)-f_\infty(t)\) is between constant multiples of \(aY^{-.50175}\) and \(aY^{-.4875}\). Thus the small gaps cost
\[
 O\left(\sum_{a\le Y^{.02}}(1+aY^{.513})(1+Y^{.45175}/a)\right)
       =O(Y^{.98475}).
\]
For \(k\le Y^{.28}\), use the integer columns \(1,z,z^2,m,zm\) on intervals of length \(Y^{.29}\). Normalize the \(z,m\) columns at \(Y^{1.0005},Y^{1.5025}\), respectively, scaling monomials accordingly. Their scale product is \(Y^{7.007}\). The Taylor width is \(Y^{-.705}\) and the normalized error is \(O(Y^{-2.995})\). Each determinant has size \(O(Y^{7.007-7.05})<1\) eventually. The resulting relation \(A(z)+B(z)m=0\) has \(\deg A\le2,\deg B\le1\). The divisor argument of the fixed-offset proof applies uniformly because its minors have polynomial size. In the polynomial graph case the third derivative is \(\gg Y^{-1.50225}\) in modulus whereas \(|m-f_k(z)|\ll Y^{-2.239125}\), so the divided-difference exclusion still holds. This costs at most \(Y^{.28+.7105+o(1)}\) per \(n,d\). Including the discarded \(z\)'s gives \(O(Y^{.995})\) per \(n,d\), hence \(O(Y^{1.996})\) in total. When the first four roots are units, three more multiples are necessary. Five growth steps from \(n\) prove (4). ∎

### 1.4 Why a fixed polynomial can be much too small

We extended the [prior `OMA.fast_departure` mechanism](prior-sq-STATUS.md) to \(I\). Take \(q=M^2-1,\ u=4M/9\) with \(36\mid M\), and
\[
             x=(q+81)/(16q)=1/16+1/u^2+1/(qu^2).
\]
This has reduced denominator \(q\). After roots \(4,u\), write \(T_i+S_i\sqrt q=(M+\sqrt q)^{2^i}\). The next roots are \(uT_i/2^i\) through \(i=v_2(u)\), all coprime to \(q\), with incoming remainders \(1/(q(uS_i/2^i)^2)\). For \(u=2^b\), [the explicit family](r2/polynomial/sparse.md) gives
\[
 N(x)\gg\exp\!\big((3/4)\sqrt{q+1}\log(q+1)\big).
\]
At the next step the putative Chebyshev root is a half-integer. The formula gives a long positive segment.

[The squarefree extension](r2/slices/long.md) works for **each** sufficiently large inert \(\ell\). For example there are \(\ell^{11/4-o(1)}\) or more distinct squarefree \(q\asymp\ell^{10}\) divisible by \(\ell\), with no prime factor \(\le\sqrt{5\log\ell}\), for which an explicit \(p/q\in I\) reaches a root \(\ge\exp(cq^{1/8}\log q)\) before using any prime of \(q\). This follows by taking \(\alpha=1/5,\gamma=1/4\) in that note. The inputs vary and \(q\) is composite. We have no evidence here that any of these very late trajectories actually terminates. A polynomial upper bound just for the finite ones throughout that family would therefore suffice for a disproof.

## 2. Audit and global counts

The [independent audit](r2/audit/findings.md) found no gap in S or G at their stated scopes.

* **S.** In the range \(\ell^2\le X\le\ell^{5/2}\) a fourth reverse root is too small to contain \(\ell\) for large \(\ell\). The second largest cannot contain \(\ell^2\). Nonuniqueness of the maximum excludes that power on the largest as well. The two- and three-multiple costs on a prime denominator are \(5x/3-3\) and \(19x/9-4\) at \(X=\ell^x\). At \(45/19\) these are \(18/19,1\), so the old saving required strict inequality. At \(7/3\) the three-term cost is \(25/27\).
* **G.** The [matching deletion](audit/PairDeletion.md) and [endpoint argument](ENDPOINTS.md) respect the order of recovery. The omitted pairs touch neither the pivot nor its chosen bin. At \(x=37/20,\ \sigma=1/10000\) the old worst exponent is \(2755388281/1377810000\), below \(2-\sigma\) by \(46969/688905000\). The consecutive prefix is \(O(\log Q)\) in the polynomial range. Assigning factors on a growing number of vertices requires truncation to fixed leading positions before sending that number to infinity.
* **One denominator.** On a fixed window separated from the upper endpoints the bound is \(X^{1+o(1)}/\sqrt{H(q)}\), with
\[
 H(q)=\prod_{r:\ v_r(q)\ {\rm odd}}
          r^{\lceil v_r(q)/2\rceil(1+\mathbf1_{r\equiv3\bmod4})}.
\]
At least one maximizer lies off the largest root, and at least two do for inert primes of odd input order. For full windows this proof retains only factors above the prefix bound \(C\log X\) when \(q\le X^{O(1)}\). A small prime could already occur in the removed prefix.

**G3.** Each simple pair label \(D_{ij}\) outside \(q\) gives the congruence
\[
 D_{ij}^2\mid(n_i/D_{ij})^2+(n_j/D_{ij})^2 .
\]
Ordering the vertices, process each unknown label once at its earlier endpoint. If incoming and outgoing total log weights are \(u,w\), the product of new labels is determined up to subpower many classes modulo the square of the incoming product. Splitting a product back into its labels costs a subpower for fixed graph size. This saves \(\min(2u,w)\) in the exponent.

An early draft doubled the mean of \(uw\). The correct value is \((a^2-\sum z_i^2)/6\) for incident weights \(z_i\) of sum \(a\). We discarded the proposed \(17/9\) consequence. The replacement proof decomposes into equal-weight levels. At a level with \(k\) neighbors the mean saving is \(\lfloor k^2/3\rfloor/(k+1)\ge(k-1)/3\). Combining the resulting order with a matching saves at least \(1/4\) of the total edge weight, giving \(15/8\). [The stronger ordering lemma](r2/audit/ordering.md) first deletes a heavy edge recursively if possible. Otherwise it orders matched pairs and the vertices pointing to them. Balancing the two order bounds gives the smaller root of \(2(1-\alpha)(1-3\alpha)=3\alpha^2\), namely \(\alpha=(4-\sqrt{10})/3\).

In [the three-bin count, (8)](r2/slices/findings.md), set \(b=\log_Q\prod_{r\mid q,\ r=2\ \mathrm{or}\ r\equiv1\bmod4}r\). After excluding the large square parts at cost \(O(Q^{2-\sigma})\), the remaining counting exponent is at most
\[
       \xi+\sigma+\frac{1-\alpha}{6}b+o(1).
\]
The \(q\)-supported secondary pairs were removed **before** summing over bins. They do not supply a square modulus. Thus for \(11/6\le\xi<\xi_*=(37-\sqrt{10})/18\), one may take \(\sigma=(\xi_*-\xi)/2\), giving \(O(Q^{2-\sigma+o(1)})\) endpoints. At equality, \(b\le1-\eta\) when \(q\) has an inert prime factor between \(Q^\eta\) and \(Q^{1/4}\). The missed denominators have upper density tending to zero with \(\eta\) by [the density lemma](global/findings.md). This gives \(o(Q^2)\) at \(\xi_*\).

## 3. Which external height results give a restriction?

The calculations below use the three supplied preprints and the statements identified in the [OpenAI formalization scope](https://github.com/openai/math/blob/main/lean/docs/383.md). The comparator files specify the results. They contain placeholder proofs and are separate from the announced solutions. We did not rebuild or audit those solutions. Conclusions using these statements are **deductions from the cited external results**, distinct from the local Lean theorems. The [full scaling calculations](r2/height/ATG.md) include the hypotheses of each test.

### 3.1 One hypersurface for the entire late tail

Take the last \(m\) roots of a finite word in \(I\), in forward order \(x=t_1<\cdots<t_m=N\). Write \(r=a/b=\sum t_i^{-2}\) reduced, \(L=\operatorname{lcm}(t_i),\ u_i=L/t_i,\ S=\sum u_i^2\). The primitive zero-sum tuple \((u_1^2,\ldots,u_m^2,-S)\) has
\[
 h=\log S=2\log L+\log r,\qquad R\le\log\operatorname{rad}(La).
\]
For the full word this reads \(h=2\log L+O_I(1),\ R\le\log L+\log q+O_I(1)\). The [sharp higher abc comparison](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/SharpHigherABC.lean#L50-L63) has a length-dependent exceptional polynomial and constant. Positive terms exclude vanishing proper subsums but leave general exceptional equations possible.

Fix \(m\) instead. Reverse growth gives \(x\le4N^\rho,\ \rho=(2/3)^{m-1}\). The preceding lcm has size at most \(x^{2+o(1)}\), so \(b\le qx^{4+o(1)}\), \(a\le qx^{2+o(1)}\), up to constants. Off the fixed hypersurface,
\[
       [1-\epsilon-(4+2\epsilon)\rho-o(1)]\log N
                       \le(1+\epsilon)\log q+O_{m,\epsilon,I}(1).  \tag{5}
\]
The limiting cutoff powers at \(m=5,6\) are \(81/17\) and \(243/115\). For \(m=6,\epsilon=1/100\) the margins at \(N\gg q^{9/4}\) and \(N\ge q^{7/3}\) are \(19/1620\) and \(787/28350\) respectively. Thus at \(q=\ell\) inert the pointwise lower bound \(N\gg\ell^{9/4}\) forces every sufficiently large termination of at least six terms to satisfy
\[
                  P_{6,1/100}(t_1^{-2},\ldots,t_6^{-2})=0.         \tag{6}
\]
This is a nonzero rational function of independent variables, with one fixed \(P\) for all depths. The elementary bound for at most \(k\) terms is \(O_k(\ell^{1-2^{-k}})\) with no root cap, by cutting the \(j\)-th root at \(\ell^{2^{j-1-k}}\) and counting first overshoots. See [the fixed-depth proof](r2/height/ATG.md). The hard remaining count is **on** (6).

[Truncated Vojta](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L292) on the sum hyperplane gives the same main terms because the log canonical class has degree one and the boundary counts the radical. In the [varying-field form](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/UnboundedVojta.lean#L285-L299) the rational height is unchanged. A reduction of the normalized radical at ramified primes is bounded by the normalized log discriminant of the base or the relative ramification charge. The stated error terms absorb this potential gain. Computability of exceptional equations alone gives no count of their solutions.

### 3.2 A restriction inside exceptional varieties

A second use of truncated Vojta works on each irreducible terminal subvariety. The [logarithmic derivative proof](r2/polynomial/gauss.md) resolves the coordinate boundary, bounds the height of the vector of maximal minors of the logarithmic differentials by \(\log\operatorname{rad}(aL)+o(\log N)\), and uses the differentiated sum relation. On a component where \(N\) were transcendental over its \(k\) predecessor coordinates, the only outside differential that can replace \(d\log N\) in a basis built from those predecessors and \(N\) is \(d\log r\). A common-denominator application of Cramer's rule then gives
\[
               2\log N\le\log\gcd(b,N^2)+\log L+o(\log N).
\]
Put \(s(q)=\prod p^{\lfloor v_p(q)/2\rfloor}\), \(t(q)=\prod_{p\equiv3\bmod4,\ v_p(q)\ {\rm odd}}p\). Maximal valuations give \(L_{\rm all}^2t(q)\mid s(q)\prod n_i\). The preceding bound is impossible if, with a fixed margin \(\delta>0\),
\[
       4(2/3)^k+
       \frac{\log q+\tfrac12\log s(q)-\tfrac12\log t(q)}{\log N}
           \le\tfrac12-\delta .                                 \tag{7}
\]
Noetherian induction on the vanishing leading coefficients gives **uniformly boundedly many possible \(N\)** per fixed preceding list. For \(q=\ell\) inert and \(N\gg\ell^{9/4}\), \(k=7\) works since \(4(2/3)^7+2/9<1/2\). For \(\log q=o(\log N)\), \(k=6\) suffices. The proof gives no numerical bound on this finite number. The count of predecessor lists remains uncontrolled. Even for seven predecessors their crude range product has an exponent \(2(1-(2/3)^7)\) in \(N\) before the prime restrictions.

### 3.3 What the tensor and spectral tests lose

* **Dyadic precision.** [ATG, Theorem 1.1 and Corollary 1.2](atg-ref/atg.pdf#page=2) charge a scalar zero shared-index cost. Replicating it along a shared diagonal charges that dimension to both sides. The real relative error is \(O(1/n)\) at an ordinary step. The many separate prime-power congruences give no matching high-precision dyadic error with a cheaper tensor realization. The [transfer tests in §16](atg-ref/atg.pdf#page=82) also need extra places or low-cost certificates and precision separation. In a fixed suffix the nonzero integral witnesses have \(O(\log N+\log q)\) bits, which already bound all their valuation bits.
* **A matrix detecting all cancellations.** For [simultaneous adelic comparison, Theorem 1.3](atg-ref/sim-adelic.pdf#page=1), start at \(C_1=[u_1]\) and adjoin \(u\) by \(C\mapsto\left(\begin{smallmatrix}C&uI\\-uI&C^\top\end{smallmatrix}\right)\). The final matrix has size \(d=2^{m-1}\), \(CC^\top=SI\). For primitive \(u_i\) and \(m\ge2\), exactly half the Smith entries are 1 and half are \(S\). The proof uses rank \(d/2\) modulo every \(p\mid S\), the inverse and the determinant. Thus at every \(\lambda>0\) the total loss is exactly
\[
 \frac\lambda2\log S-\sum_{p\mid S}\log\cosh\!\left(\frac{\lambda v_p(S)\log p}{2}\right)
       \ \le\ \frac\lambda2\log(dS)
\]
with the right side already allowed by the comparison. On the diagonal matrix of the \(u_i^2\), Jensen alone leaves at least \(2\lambda\log(N/x)/m\) of slack. Independent fresh variables in the local window theorem cannot be assumed for roots of this deterministic recursion.
* **Spectral height.** For the final pair \(x<N\) put \(g=(x,N),\ A=N/g,\ B=x/g\). [Theorem 1.1](atg-ref/spec-height.pdf#page=1) requires a nonrational mark. At an unramified prime of order \(v>0\), the second layer is \((v-1)\log p\) when \(p\nmid v\), and \(v\log p\) otherwise. For \(\mathrm i(A/B)^2\) with \(A,B\) odd squarefree the comparison reads \(\log AB<\log(A^4+B^4)-0.8588\). For the actual rational mark \([B^2:A^2]\) in [Theorem 2.1](atg-ref/spec-height.pdf#page=7) take the order-two profile on \([1,2)\). With coordinate flag masses \(u,v\), stability says \(u+v\ge1,\ |u-v|\le1\). The finite gain is at most \(2\log B+(\log2)(u-v)\). For every common determinant-one metric the height cost is at least \((1+u-v)\log A+(1+v-u)\log B\). The difference is at least \(\log2\) for \(A/B\ge2\), before fixed profile constants. These tests give no logarithmic excess or primewise bound. Other profiles remain open.

### 3.4 A power gap where one can remove the exceptions

[Theorem H and its proof](r2/height/POWER.md) use the [four-term exceptional-locus statement](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/MinimalFourTermException.lean#L283-L385). Positive integers satisfying
\[
              ax^4-bx^2+c-by^2=0,\qquad 4ac\ne b^2
\]
obey \(\max(a,b,c)=H\gg x^\eta\) for an absolute \(\eta>0\). Off the exceptional set, \(4\log x-\log H\le(9/8)(3\log x+(7/2)\log H)+O(1)\), giving exponent \(10/79\). On it, the chart lies on \(v=(ac/b^2)u^2\). These smooth conics have four boundary marks, so none passes the exceptional-curve test. Substitution into the product equation of degree \(D\) and the integer root bound give \(x^2\le1+O(H^D)\). Thus \(\eta=\min(10/79,2/\max(1,D))\) works. We have not computed \(D\). The note also gives an alternative deduction by restricting truncated Vojta to a line with four marks.

For three consecutive positive incoming tails \(r_i,r_{i+1},r_{i+2}\) of a rational sum define \(s_i=n_i^2-1/r_i,\ P_i=\operatorname{num}(r_i)\). The result becomes
\[
    s_{i+1}=s_i/4 \quad\text{or}\quad
    P_i\max(1,s_i,s_i s_{i+1})\gg n_i^\eta .
\]
The first case requires \(s_i\) to be an even integer's square and cannot persist forever. In particular any infinite convergent rational sum of reciprocal squares has
\[
         \liminf_i\frac{\log n_{i+1}}{\log n_i}\le2-\eta/16 .
\]
This excludes a range near quadratic growth even with no recurrence assumption. In the ordinary \(3/2\) regime the defects can already be of order \(n_i,n_i^{3/2}\). This is why H cannot settle the \(1/2\) orbit. The long family in §1.4 shows why the singular case must be retained.

## 4. Fixed rational checks and effective abc

Use \(r_i\) **before** subtraction \(i\), starting with \(r_0=1/q\). Let \(r=a/M^2\) use the least possible positive integer \(M\), and set \(g=(n,M), e=n/g,\ m=M/g,\ s=n^2-1/r\). At a nonterminal step with next minimal numerator \(b\) and square cancellation \(d\), [the exact transfer](proofs/GreedyTransfer.lean) gives
\[
       ae^2=m^2+d^2b,\qquad as=(gd)^2 b,\qquad d\mid g,\quad(d,me)=1.
\]
For the question's other convention with preceding lcm \(L\), write \(A=qL^2r\) and \(D=An^2-qL^2=A s\). Then \(qD=(qL/M)^2(gd)^2 b\). In particular \(\gcd(D,n^2L^2)\) can include factors introduced by the nonminimal presentation. It is different from \(g\) in the pointwise conjecture.

With \(f=(a,m^2)\), one has \(f\mid b\). Set \(C=ae^2/f,\ \tau=\delta/(1+\delta)\). [EffectiveABC](https://github.com/openai/math/blob/main/lean/ComparatorChallenges/EffectiveABC.lean#L59-L69) on the primitive triple yields
\[
 C^{1-\tau}\ll_\delta\operatorname{rad}\!\big((m^2/f)(d^2 b/f)C\big)
       \le me(a/f)d(b/f),\qquad
 g^2df\ll_\delta a^{3/2}sC^\tau .
\]
But \(b\ge f\) already gives \(g^2d^2f\le as\). Even with ideal constants, the crude radical conversion loses \(\sqrt a\,d\) before \(C^\tau\). At \(a\asymp n^2,\ s\asymp n,\ g=d=f=1\) the height is of order \(n^4\) and the radical upper estimate of order \(n^8\). At the terminal subtraction \(s=0\) one term vanishes. For the final pair of §3.3 the reduced incoming numerator is \(P=(A^2+B^2)/\gcd(A^2+B^2,g^2)\). The bound \(A/B\ll A^{2\tau}\operatorname{rad}(gP)\) loses to \(A/B\le g\sqrt P/B\) after the trivial radical estimate. See [the detailed conversion](r2/height/ATG.md). No simultaneous pointwise control follows. We found no implication from Schanuel's conjecture or a density estimate on varying inputs to this individual rational orbit.

[Exact GMP computation](r2/experiments/orbits.cpp) used integer square roots, the unused-root constraint, gcds and full factorization of the small common part needed for cancellation. The following are finite contiguous ranges ending at the last tested index.

| Input | \(s_i^2\ge n_i,\ g_i^8\le n_i,\ a_{i+1}\ge a_i\) | Bits of \(n_{39}\) | \(n_{39}\bmod 1000000007\) |
|---|---:|---:|---:|
| \(1/2\) | 11–39 | 4,843,055 | 800672189 |
| \(1/3\) | 8–39 | 12,204,932 | 573237943 |
| \(1/5\) | 7–39 | 10,285,804 | 210866861 |
| \(1/7\) | 6–39 | 20,332,189 | 184886227 |

All 160 subtractions left positive remainders. For \(1/2\), \(s_7^2<n_7,\ g_{10}=540\), and the numerator stayed nondecreasing at 7–39. The only \(d>1\) in the entire sample occurred at \(1/3\), with \(d_8=3,\ d_{17}=d_{20}=2\). The [CSV](r2/experiments/orbits.csv) stores sizes, residues and exact test outcomes. The [script](r2/experiments/orbits.sh) recomputes the full integers. Independent reduced-fraction arithmetic agreed through index 22 for all four inputs. The \(1/2\) induction would require both pointwise bounds at **all** later nonterminal steps, or a cumulative bound keeping \(a_i>1\).

## 5. Resolution of Round 1 §7.3

**Theorem.** There are no \(N,U,G\in\mathbb Q[t]\) of degrees \(2,4,3\), respectively, and \(F\in\mathbb Q(t)\) satisfying
\[
                       F-F\circ G=N^{-2}+U^{-2}.
\]
This holds before imposing greedy inequalities or an integral orbit. The [proof](r2/polynomial/findings.md) and [exact elimination](r2/polynomial/checks.py) close all cases. The [Round 1 repeated-block argument](inverse/findings.md#repeated-blocks-and-a-finite-exact-search) therefore excludes even an algebraic total for a rational escaping orbit of this block with integral positive outputs and the required growth.

Subtract \(F(\infty)\), which exists by comparing pole orders. For \(F=R/P\) reduced, write \(f=\deg P,\ S=N^2R-P\). Then \(\deg R=\deg S=f-4\) and
\[
       V P(G)=N^2 P U^2,\qquad V R(G)=S U^2-N^2P,\qquad
       \deg V=12-2f.
\]
Thus \(4\le f\le6\). If \(O,J\) are the odd-multiplicity roots of \(P,V\), odd-degree preimages of \(O\) form \(O\triangle J\). Finite ramification gives \(3|O|-|O\triangle J|\le4\).

1. **\(f=5\).** A simple root of \(V\) would have to be a simple pole of \(F\). Parity forces a unique odd pole and a double root of \(V\). Positivity at real points forces the odd pole to be fixed with multiplier one. Normalize \(G=t(t+1)^2\). The other fixed point \(-2\) has multiplier 5 and consumes both degrees of \(V\). The principal parts then force \(P\propto t(t+1)^2(t+2)^2\) and \(NU\propto(t+2)(t^2+1)(G+1)\). The only possible quadratic \(N\) is proportional to \(t^2+1\). For monic \(P\) its remainder modulo \((t^2+1)^2\) is \(11t^3+3t-6\), impossible since \(\deg S=1\).
2. **\(f=6\), two odd poles.** Now \(V\) is constant, so the zeros of \(P,N,U\) are disjoint. Normalize the odd poles to \(\pm1\). Then \(G^2-1=(t^2-1)D^2\) and \(G'^2=9D^2\). Every periodic cycle has multiplier of modulus \(3^r\) or \(9^r\) for period \(r\). The finite forward-invariant pole set contains a cycle where the right side is regular. Telescoping around it forces a root-of-unity multiplier, a contradiction.
3. **\(f=6\), no odd poles.** Over \(\mathbb C\) normalize \(P=Q^2,\ N=t^2+h,\ Q=N(t+B)+(t-B),\ R=(t+B)^2+2\). Put \(d=2(h+B^2)-1\ne0\). The coefficient system in [equation (4) of the proof](r2/polynomial/findings.md#degree-six-with-square-denominator) has successive linear pivots \(2d,3,-1/(2d)\) with multiplicities \(4,3,1\). At \(B=0\) the residual degrees are 6 and 8 with gcd 1. Otherwise three pairwise resultants in \(B^2\) have degrees \(24,33,33\) in \(d\) with monic gcd \(d^4(d+1)^4\). The only remaining value \(d=-1\) gives \(Q(B)=N(B)=0\), contradicting disjointness. The certificate checks denominators and allows extra freedom in the cubic leading coefficient, so it does not drop specializations.
4. **\(f=4\).** The earlier constant-gap case reduces to a square of a composition equal to a polynomial with six simple roots in the inner variable. Two distinct translates of that nonconstant variable would both have to be squares, impossible by taking their difference. The proof appendix includes this case.

This eliminates one precise two-output construction. It leaves multivariate systems, other degree patterns and unrelated rational orbits open.

## 6. What is formally checked

Run `bash verify_r2.sh > verify_r2.log 2>&1` from this directory. The [combined log](verify_r2.log) records exit 0, source hashes, the PDF versions by hash, the formal-conjectures commit and the upstream target type. The two compiler calls use `flock /tmp/math-sprint-lean-build.lock lake env lean ...`. In [PrimeSlice.lean](proofs/PrimeSlice.lean) the predicate `Stops` requires zero remainder at the indicated upstream time and each positive input or earlier remainder to be at least \(1/X^2\). On a positive terminating trajectory the smallest such value is the last reciprocal square.

* `OMA.PrimeSlice.upstream_count` proves \((\#P)^9\ell^{36}\le4^{17}m^9 X^{19}\) for any finite set \(P\) of numerators satisfying the stop condition at \(p/(\ell m)<1/9\), \(\ell\nmid p m\), for an inert prime \(\ell\ge64\), \(\ell^2\le X,\ X^2\le\ell^5\).
* `OMA.PrimeSlice.upstream_seven_thirds` proves \((\#P)^{27}\le4^{51}\ell^{25}\) with \(0<p/\ell\le1/12,\ \ell^2\le X,\ X^3\le\ell^7\) and the corresponding prime and stop hypotheses.
* `OMA.PrimeSlice.pivot_difference` proves the prime-power difference congruence underlying (2) from local integrality. The audit checks all 47 theorems for dependencies using only `propext`, `Classical.choice`, `Quot.sound` or subsets. The source has no `sorry`, `admit`, added axiom or `native_decide`.

Finite tests include 4,083 valuation masks, 4,095 weighted four-vertex graphs under every order, all 720 orders in a joint \(3,7,11\) example, and the polynomial elimination. The [density test](r2/polynomial/density_check.py) checked 108,445 inert primes for each of four offsets. One of 433,780 cases had a fourth root divisible by \(\ell\). The input \(35439/566999\) starts with \(4,603,13448,1700997\), and \(1700997=3\ell\). The script checks the rational exponents in (4). There were also 355 primitive Smith-form examples and seven prescribed-prime squarefree examples. These tests verify finite identities and reproducibility. The analytic estimates, uniform extension (4), external height applications, graph optimization and full polynomial theorem are paper arguments. No local Lean file asserts the unrestricted target.

## 7. Most direct next tests

1. **Count just the sparse interval in (4).** For a prime outside its exceptional set there are \(\ell^{1/2000+o(1)}/16\) choices at the indicated scale. It suffices to prove that along an unbounded sequence of those primes fewer than all of them occur among finite words with \(N\gg(\ell/d)^{243/64}\). A first test is to rule out a fifth root divisible by \(\ell\) outside a power-saving exceptional set. The fifth-root quotient ranges over a much longer interval, so the five-column estimate would need another independent relation.
2. **Combine (7) with arithmetic conditions on the predecessors.** On \(I\) with \(q=\ell\), count the seven-predecessor lists that admit any algebraic last root from the finitely many strata, imposing the modular digit and all prime-power difference conditions before summing scales. A bound \(O(\ell^{1-\delta}(1+j)^{-1-\delta})\) on the resulting distinct numerators per late bin for some fixed \(\delta>0\) would suffice. Bounded final fibers by themselves cannot give that estimate.
3. **Use the singular family as a direct challenge.** For \(q=(9\cdot2^b/4)^2-1,\ p=(q+81)/16\), show that finite termination would require \(\log N=o(\sqrt q\log q)\) along every unbounded terminating subsequence. This contradicts §1.4 on any such subsequence. An equivalent strategy is to exclude all possible completions after the first half-integer failure of the formula. It matters that the argument allow a long segment of exact quartering.
4. **Fixed \(1/2\).** It would be enough to keep every product \(\prod_{i=11}^{h}s_i/(g_i d_i)^2\) over successive positive transitions strictly above \(1/a_{11}\). To use effective abc one would need an actual saving on the radical in §4, or a different relation controlling simultaneous defect and overlap. The endpoint test \(s=0\) cannot itself supply an abc triple.

The strongest unresolved point is the passage from restrictions on very late terminations to a bound on the **number of distinct inputs** having any such termination. The fixed-height obstruction from [`OMA.terminating_approximants`](prior-sq-STATUS.md) still applies to every certificate using just a finite prefix and congruences.
