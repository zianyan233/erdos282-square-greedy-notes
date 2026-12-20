# A strict reciprocal-square expansion and a test for ordinary termination

**Outcome.** There is a conditional Lean proof of the negation of [the pinned square statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/282.lean). The open hypotheses concern gcds associated to one explicit integer sequence. I have no unconditional counterexample or proof of universal termination.

## 1. A rational sum with only one possible failure of greediness

Start with \(A_0=2,\ M_0=2^{44}\). Compute without fraction reduction or any stopping test,
\[
 \begin{aligned}
 n_i&=1+\left\lfloor\sqrt{\left\lfloor M_i^2/A_i\right\rfloor}\right\rfloor,\\
 A_{i+1}&=A_i n_i^2-M_i^2,\qquad M_{i+1}=M_i n_i.
 \end{aligned}
\]
The auxiliary rule always takes the first integer **strictly above** the inverse square root. Define
\[
 r_i=A_i/M_i^2,\qquad k_i=n_{i+1}-1,\qquad g_i=\gcd(n_i,k_i).
\]
Thus \(r_i\) is the tail **before** subtraction \(i\). The root \(n_i\) stands for the square denominator \(n_i^2\). By construction
\[
  \frac1{n_i^2}<r_i\le\frac1{(n_i-1)^2},\qquad
  r_{i+1}=r_i-\frac1{n_i^2}>0 .
\]
The initial value \(r_0=2^{-87}\) has \(n_0=12439554047902\) and both cuts strict. This seed makes the growth estimates below uniform from the outset. All tails lie in the lower window since \(r_i\le 1/9\) and \(\pi>3\).

Indeed, whenever \(n_i\ge4\),
\[
 r_{i+1}\le(n_i-1)^{-2}-n_i^{-2}<4/n_i^3,\qquad
 n_i^3<4n_{i+1}^2.
\]
Thus the roots grow strictly, \(r_i\to0\), and summing the differences gives the **unconditional** identity
\[
                 2^{-87}=\sum_{i\ge0}\frac1{n_i^2}.
\]
The sole missing condition for this series to answer the question is strictness of the upper cut at every index. At equality the ordinary algorithm can take the preceding root and finish. The auxiliary rule proceeds past that option. Its positivity alone therefore cannot prove nontermination.

Suppose equality occurs only finitely often. Start over from a rational \(r_j\) after all equalities. At every subsequent step the strict cuts identify \(n_i^2\) as the smallest eligible square. The roots are increasing so the unused-square condition is automatic. The upstream remainder at time \(t\) is \(r_{j+t+1}>0\). This is a counterexample even if the ordinary process at the original seed stopped. The Lean proof [disproof_of_avoidance](proofs/StrictOrbit.lean#L277) uses the existing [orbit lemma](sq-repo/lean/GreedyTransfer.lean) to justify this restart with the exact upstream indexing.

**Consequently universal termination would force infinitely many equalities on this single auxiliary trajectory.**

## 2. An arithmetic condition at every equality

Suppose \(r_{i+1}=1/k_i^2\). Write \(n=n_i,\ k=k_i,\ g=g_i,\ n=gu,\ k=gv\), where \(\gcd(u,v)=1\). The two-term equation at entry to this step is
\[
 \frac{A_i}{M_i^2}=\frac1{n^2}+\frac1{k^2},\qquad
 M_i^2(u^2+v^2)=A_i g^2(uv)^2.
\]
Since \(uv\) is coprime to \(u^2+v^2\), this forces \(uv\mid M_i\), equivalently \(nk\mid M_i g^2\). This [divisibility lemma](proofs/StrictOrbit.lean#L142) requires no minimality of \(M_i\). Also \(A_{i+1}k^2=M_{i+1}^2\) implies \(k\mid M_{i+1}\).

The inductive estimate \(M_i\le4^i n_i^2\) holds at zero and propagates by \(M_{i+1}=M_i n_i\) and the growth inequality. Hence \(k\le4^i n g^2\). At the equality we also have \(n^3<4k^2\) from the remainder bound. Combining gives
\[
 \boxed{\quad n_i<4\cdot16^i g_i^4\quad\text{and}\quad k_i\mid M_{i+1}.\quad}       \tag{1}
\]
In particular \(n_i<g_i^5\). To see the latter, \(n_i\ge2^{42}\) implies \(n_{i+1}>16^5 n_i\), so \(n_i\ge(4\cdot16^i)^5\) by induction. If \(g_i^5\le n_i\), the right side of the strict inequality in (1) would be at most \(n_i\).

### How much of the current root must occur again?

Let \(h_i=\gcd(n_i,M_i)\), where \(M_i=2^{44}\prod_{j<i} n_j\) uses only earlier roots. The same equality requires
\[
                         \boxed{n_i\mid h_i g_i.} \tag{2}
\]
Indeed \(u=n_i/g_i\) divides \(M_i\) by the two-term lemma, so \(u\mid h_i\). Equivalently, after stripping off \(h_i\), the **whole** remaining part \(n_i/h_i\) must divide \(n_{i+1}-1\). For example if \(h_i=1\), the next root must be congruent to 1 modulo \(n_i\). Conversely (2) and \(k_i\mid M_i n_i\) imply \(u\mid M_i\) and \(v\mid M_i\) respectively, hence \(uv\mid M_i\) by coprimality.

A sufficient bound independent of the fourth-power estimate is
\[
                    h_i g_i<n_i\qquad\text{eventually}.
\]
It would suffice for both gcds to be strictly below \(\sqrt{n_i}\) eventually. Upper bounds with unequal exponents whose sum is less than one work as well. The [Lean proof](proofs/StrictOrbit.lean#L378) directly uses \(n_i^2\mid (M_i k_i)^2\) at equality and splits the resulting divisibility between the two gcds.

### Exact Lean implications

The [Lean file](proofs/StrictOrbit.lean) uses the namespace `OMA.StrictOrbit`. Every hypothesis below is an ordinary theorem parameter. The statements use the type of the upstream conjecture without invoking its proof.

| Result | Hypothesis | Conclusion |
|---|---|---|
| [seed_positive](proofs/StrictOrbit.lean#L327) | \(g_i^5\le n_i\) for **every** \(i\) | All upstream remainders for \(2^{-87}\) are positive |
| [disproof_of_eventual_gcd](proofs/StrictOrbit.lean#L296) | \(g_i^5\le n_i\) for all sufficiently large \(i\) | Negation of the upstream statement |
| [disproof_of_overlap](proofs/StrictOrbit.lean#L401) | \(h_i g_i<n_i\) for all sufficiently large \(i\) | Negation of the upstream statement |
| [disproof_of_either_test](proofs/StrictOrbit.lean#L354) | Eventually at each \(i\), either \(4\cdot16^i g_i^4\le n_i\) or \(k_i\nmid M_{i+1}\) | Negation of the upstream statement |
| [frequent_overlap](proofs/StrictOrbit.lean#L411) | The universal statement | All conditions in (1) and (2) occur together at arbitrarily large indices |

For instance a proof of \(\limsup_i\log g_i/\log n_i<1/4\) would suffice. Indeed \(\log(n_i/4)\ge(3/2)^i\log(n_0/4)\), so \(4\cdot16^i=n_i^{o(1)}\). This asymptotic corollary is on paper.

[Exact integer replay](experiments/strict.py) checks the pairs \(i=0,\ldots,29\). Each passes the fifth-power bound, the weighted fourth-power bound and the nondivisibility test. The largest shifted gcd is 22 at \(i=13\). The maximum of \(h_i g_i\) is 15,821 at \(i=23\), below even \(n_0\). The root \(n_{30}\) has 8,580,414 bits. The [recorded data](experiments/strict.log) give the root size at \(i\) and the sizes of \(A,M\) **after** the subtraction.

**Open step.** I cannot bound these gcds or exclude the simultaneous events (1) and (2) indefinitely. The first 30 pairs give no tail estimate. [The real-variable analysis](METRIC.md) shows that the simultaneous events can recur without any equality. For the analogous strict process on \(0<x\le1/16^2\) and fixed \(M_0=B\), their limsup set has Hausdorff dimension \(2/3\), even after removing every rational. For comparison, the event (2) alone has limsup dimension \(7/9\), and \(g_i^5>n_i\) alone gives \(43/45\). No such upper bound can exclude a specified rational. The lower construction gives no rational witness either.

## 3. Which global invariants survive the approximants?

**One state can be copied exactly up to squares.** From \(ae^2=m^2+d^2b\) with positive \(a,b\), the expression \(a=(m/e)^2+b(d/e)^2\) is a rational norm. Thus \((a,-b)_p=+1\) at every place automatically. The [GMP replay](quadratic/probe.py) covered 16 inputs and 51 terminating controls, including the requested small fractions and values near both upper endpoints. \(2/3\) is an out-of-window control. The [data](quadratic/orbits.csv) include 2-adic and 3-adic information, Legendre tests, form reductions and continued-fraction tests. All 5,984 Hilbert evaluations gave \(+1\). The terminating word \(9,84,7779,60512853\) has a nonprincipal form at its second step.

There is a stronger rigorous obstruction to this approach. [PellStep.lean](quadratic/PellStep.lean) and [PellTail.lean](quadratic/PellTail.lean#L254) extend [OMA.terminating_approximants](sq-repo/lean/LocalObstructions.lean#L691). Given any positive surviving prefix at \(x\), modulus and tolerance, and **one** rational \(P<x\), a terminating \(y<x\) can share that prefix and the reduced coordinate congruences, acquire a common square denominator multiplier and satisfy
\[
                  y-P=(x-P)q^2,\qquad q\in\mathbb Q^\times .
\]
Taking \(P\) to be a prefix sum preserves the entire squareclass of the chosen positive state. [The construction and limits](quadratic/FINDINGS.md) include the form-class and continued-fraction analysis.

**Three states can isolate a seed.** For roots \(2,3,4\), let \(s_j\) be the remainder after \(j\) subtractions. Among rationals with this prefix and \(s_3>0\), the product \(s_1s_2s_3\) is a square exactly at \(19/36\). [The descent proof](THREE_STATES.md) determines the rational points of \(Y^2=X(X+9)(X+25)\) with \(X=144x-61>0\). This defeats any attempt to preserve that product at a distinct approximant. But already \(s_4/s_1=231/1000\) is nonsquare. The moving triple loses the property immediately. [Thirty positive subtractions](experiments/three_states.log) leave the eventual fate of this seed open.

## 4. Inverse series tested

* [Cluster exchanges](inverse/CLUSTER.md) produce the integer roots \(2,9,41,7658,1430365,\ldots\) with all greedy cuts strict. The paper proof gives transcendence of the sum for a family of periodic rank-two polynomial exchanges. It uses escape in both time directions to exclude rational telescoping and a weighted auxiliary polynomial to pass to values at integer seeds. The same note explains the growth failure of ordinary fixed-width Somos sequences.
* [Cubic Frobenius](inverse/FROBENIUS.md) obstructs two-output identities \(F-c^2F\circ G=N^{-2}+U^{-2}\) with nonconstant rational polynomials \(N,U\), rational function \(F\), \(G\) integral at 3 reducing to \(t^3\), and \(c\) a 3-adic unit. It also treats selected powers, weighted and Chebyshev constructions. These are paper results for specified families.
* [Formal root extraction](inverse/FORMAL.md) allowed the degrees and coefficients to change. Each of two rules was checked on 289,016 parameter tuples. Every case in those finite ranges ended, failed a necessary condition, or led to a Pell recurrence whose specialization eventually loses integrality.
* [The gap-root argument](wildcard/DISCOVERY.md) studies \(u_i^2=n_i^2-1/r_i\) and \(d_i=2n_i/u_i=2\sqrt{r_i/r_{i+1}}\). [HalfIntegral.lean](wildcard/HalfIntegral.lean) excludes an infinite strict chain with \(u_i,d_i\) both positive integers throughout. The stronger paper result forces \(\operatorname{den}(d_i)>n_i^{1/10000}\) infinitely often if \(d_i\) is eventually rational. It leaves open paths with nonsquare ratios or large denominators.

## 5. Certifying extremely long finite runs at the endpoints

Put \(\alpha=\pi^2/6-1=\sum_{n=2}^\infty n^{-2}\), \(S_K=\sum_{n=2}^K n^{-2}\), \(T_K=\alpha-S_K\). The [endpoint script](experiments/endpoint.py) encloses the tail using only rational arithmetic. Integrate \(t^{n-1}(-\log t)\) from zero to one to get \(n^{-2}\) and sum. This gives
\[
 T_K=\int_0^1 t^K\frac{-\log t}{1-t}\,dt,\qquad
 \frac{-\log t}{1-t}=\sum_{j\ge0}\frac{(1-t)^j}{j+1}.
\]
Truncating before \(j=m\) yields
\[
 L=\sum_{j=0}^{m-1}\frac{j!}{(j+1)(K+1)\cdots(K+j+1)},\qquad
 0<T_K-L<\frac{m!}{(m+1)K(K+1)\cdots(K+m)}.
\]
For the error, bound the omitted series by \((1-t)^m/((m+1)t)\) and use the beta integral. A modest finite sum and this estimate with \(m=K\) enclose \(\alpha\) as tightly as needed.

For each rational \(0<x<\alpha\), the integral comparison \(1/(K+1)<T_K<1/K\) places the cutoff \(S_K\le x<S_{K+1}\) at \(K=q\) or \(q-1\), where \(q=\lfloor1/(\alpha-x)\rfloor\). For the tested inputs the two rational bounds certify
\[
                  0<x-S_K<1/(K+1)^2 .
\]
All roots \(2,\dots,K\) are taken consecutively, since all are affordable in order and the remainder always stays below 1. Root \(K+1\) is skipped. For six more steps the two interval endpoints have the same greedy root and strict cuts. For \(1+x\) one first takes root 1 and then follows exactly this calculation.

The Apéry-type trials use \(A_0=1,A_1=3,B_0=0,B_1=5\) in the recurrence
\[
 (j+1)^2 U_{j+1}=(11j^2+11j+3)U_j+j^2U_{j-1}.
\]
Here these letters refer only to the endpoint experiment. The location of each \(B_j/A_j-1\) was checked independently of convergence of the approximants.

| Input below \(\alpha\) | Reduced denominator | Last consecutive root \(K\) |
|---|---:|---:|
| \(B_2/A_2-1=49/76\) | 76 | 5,069 |
| \(B_4/A_4-1\) | 6,672 | 70,970,140 |
| \(B_6/A_6-1\) | 75,570,480 | 1,041,504,555,527 |
| \(\lfloor10^{128}\alpha\rfloor/10^{128}\) | \(10^{128}/4\) | approximately \(1.42755\cdot10^{128}\) |

The [complete log](experiments/endpoint.log) records all cutoffs as exact integers. It also covers 5, 20 and 60 decimal places and \(1/k^2+1/(2^d-1)\) for \((k,d)=(1,1024),(2,1536),(97,2048)\). Proximity to a unit square alone is inconclusive. For instance \(1+10^{-80}\) terminates in exactly two steps.

The long consecutive runs explain how to certify more than \(10^{128}\) positive subtractions with small computations. They are finite and provide no evidence about avoidance at every later index.

## Verification boundary

[verify.sh](verify.sh) rebuilds the Lean modules and replays the exact computations. [verify.log](verify.log) records the upstream type, the hypotheses of the principal results, the source hashes and the axiom audits. The asymptotic, elliptic, metric and transcendence arguments here are paper proofs. The sufficient gcd hypotheses and the eventual disjunction in Section 2 remain unproved.
