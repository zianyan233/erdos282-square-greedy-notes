# Erdős 282 and greedy reciprocal squares

**OPEN_PARTIAL · 19 December 2026.** The inert-prime law holds, including resets to higher powers. The proposed forced regeneration at repayment fails on explicit terminating greedy inputs. Neither an unconditional disproof nor a disproof under EffectiveABC or truncated Vojta follows from these results.

The target is [`Erdos282.erdos_282.variants.sq`](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/282.lean). Disproving it requires an admissible rational whose remainders never settle at zero. The time convention reports the first subtraction at index zero. The results below distinguish necessary conditions for all finite words, counts with restrictions, and calculations on two individual words.

## 1. The proposed branching step fails on an exact example

Take the five roots
\[
                  4,\quad 48,\quad7168,\quad21\cdot2^{42},\quad21\cdot2^{91}.
\]
The sum of their inverse squares is
\[
      x=\frac{385784587058953824724928400987642110671020733217485961}{2^{182}}
           \in[1/20,1/12].
\]
These are exactly its greedy choices. Each next square exceeds the previous cube, so the tail after \(n\) is at most \(4/(3n^3)<(n-1)^{-2}-n^{-2}\). The denominator and exact choices are also checked in [counting/check.py](counting/check.py). After 7168, the factors 3 and 7 are both solitary records, born at different steps. The last two roots pay both records together. Removing 21 leaves only powers of 2.

[COUNTING §4](COUNTING.md#4-arbitrarily-delayed-simultaneous-repayment-on-actual-dyadic-inputs) constructs arbitrarily many separate births and an arbitrary intervening delay before two simultaneous payments. One may require an arbitrarily large common new quotient \(5^h\) in both payments. [ORBITS §4](ORBITS.md#4-genuine-dyadic-hits-paying-every-old-inert-prime-at-once) gives another construction with multiple prime powers on a single root. The denominators vary and are large relative to the final roots. This leaves open a statistical bound for words with \(\log n\gg\log q\) and a ratio tending to infinity.

### Exact accounting of a payment

Put \(\Phi_i=\log(\mathcal D_2(i)^2\mathcal D_1(i))\). At the next root \(n\) write \(e_p\) for the old record, \(v_p=v_p(n)\), and \(c_p\) for the old count. Restrict to inert primes outside \(q\). Define
\[
 J=\prod_{v_p>e_p}p^{v_p-e_p},\qquad
 P=\prod_{v_p=e_p>0,\ c_p\in\{1,2\}}p^{e_p}.
\]
A reset belongs to \(J\). It keeps at least the old log weight and adds twice the increase. An equal-level payment reduces the weight by exactly \(e_p\log p\). Consequently
\[
 \Phi_{i+1}-\Phi_i\ \ge\ 2\log J-\log P,\qquad PJ\mid n .
\]
Even a hypothetical \(\log J\ge\tfrac12\log(n/P)\) would only give a lower bound \(\log n-2\log P\), which can be negative. The examples above have \(J=1\) at both payments. Summing the inequality from the empty cut to a finite stop gives \(3\sum\log J\le\sum\log n\), the global three-copy constraint. No lower bound forcing positive drift has been proved.

## 2. What is forced at every cut

For the finite word \(x=p_0/q=\sum_{j=1}^m n_j^{-2}\) let \(B_i=\operatorname{lcm}_{j\le i}n_j\). Fix \(p\equiv3\bmod4\) prime, \(p\nmid q\). If \(e=v_p(B_i)>0\), the final maximum is at least \(e\). After clearing by \(B_m^2\), only unit squares at the final maximum survive modulo \(p\). One cannot vanish and two cannot cancel, so at least three positions attain that maximum. Earlier positions at level \(e\) can account for at most their old count. A strictly higher level always starts with one occurrence. This proves the requested two subsequent positions after a reset as well as
\[
 \mathcal D_2(i)^2\mathcal D_1(i)\mid\prod_{j>i}n_j,\qquad
 \mathcal D_2(m-1)=1,\qquad
 \mathcal D_2(m-2)\mid\gcd(n_{m-1},n_m)
\]
at the indicated cuts when defined. Deleting any one future position still leaves \(\mathcal D_2(i)\) dividing the lcm of the other future roots. [InertDebt.lean](proofs/InertDebt.lean) and [GreedyDebt.lean](proofs/GreedyDebt.lean) prove these results for exact sums and transfer the product law to all cuts of an actual upstream run.

**Stronger residue test.** Let the remaining fraction be \(a/b>0\) in lowest terms. For each prime \(p\), let \(e=\lceil v_p(b)/2\rceil\), and let \(f\) be the maximal suffix exponent. The suffix product is divisible by
\[
                   \prod_p p^{e d_p+(f-e)\lambda_p}.
\]
The rates \(\lambda_p\) are 4 at 2, 3 at inert primes and 2 at split primes. The factors \(d_p\) depend on the leading residue. For example, an inert odd denominator exponent needs three copies, and a nonsquare residue at positive even exponent needs two. This can restore two copies after a paired record. The full table and proof are in [COUNTING §1](COUNTING.md#1-a-stronger-ledger-from-the-actual-remainder). [DebtBridge.lean](proofs/DebtBridge.lean) proves that the original product divides the \(d_p\) part alone. Multiplying the two full lower bounds would double count.

**Ten-step recurrence.** The [existing recurrence](refs/main-sq/R3_CASCADE.md) traces prime-power layers surviving from an earlier step \(s\) among the previous ten. If fraction \(\theta\) of their log weight still has \(d_p\ge2\) at the outgoing cut, the forced later log weight rises from \(0.23\log n_s\) to at least \(0.23(1+\theta)\log n_s\). For two positive steps the coefficient is \(0.04(1+\theta)\). The calculation in [COUNTING (2)](COUNTING.md) combines disjoint layers before rounding. The ten-step bound controls how recently some layers were added. Repayment can be much further away.

## 3. Counting starting numerators

All results in this section are paper proofs. The finite arithmetic underlying the first two results is partly formalized. Write \(I=[1/20,1/12]\) and \(N\) for the last root, set to \(+\infty\) for a nonterminating input.

| Scope | Result | Remaining restriction |
|---|---|---|
| Inert primes \(q\in[Q,2Q]\) outside \(O_x(Q^{1-\delta_x})\) exceptions | For every fixed \(0<x<177147/41336\), at least \(c_xq\) inputs \(p/q\in I\) have \(N>q^x\) | Finite height cutoff, with \(c_x,\delta_x>0\) depending on \(x\) |
| Same inputs, any finite stopping height | If the last \(q\)-multiple is \(\le q^x\), more than \(q^{1.227}\) in marked debt, counting multiplicity, divides the later product | Later payments may be arbitrarily large |
| All heights, restricted prime support | At most \(q^{c/3+o(1)}\) terminating numerators in \(I\) when the product outside a prescribed small prime set is \(\le q^c\) | Gives \(o(q)\) for fixed \(c<3\) only on that class |
| Prefix \(2,\ldots,K\) at the upper endpoint | If \(\log q=o(K)\), a finite stop has \(\log N\ge(1/2-o(1))K\) | These are shrinking intervals outside \(I\) |

[DISCLOSURE](DISCLOSURE.md) improves the [previous power \(729/173\)](refs/main-sq/R2_SPLIT.md) to \(177147/41336=4.2855380298\ldots\). The proof chooses a single marked inert prime on the last prefix root and many small marks on each of several preceding roots. A known marked root sharing the maximal prime exponent with a later one restores a congruence modulus because two inert unit squares cannot cancel. This permits a different order for specifying whole groups and part of a final group. The exceptional count of early-stopping pairs pertains to the selected intervals, which have total length bounded below.

For the last-multiple constraint let \(D\) be the product through that cut, \(b\) the reduced remainder denominator, and \(R\) any inert part of the prefix lcm prime to \(q\). With \(Z=\gcd(R^2,\mathcal D_2^2\mathcal D_1)\), [Passage.lean](proofs/Passage.lean) proves
\[
                     bq^6R^4\mid(DZ)^2,\qquad Z\mid\prod_{\rm later} n_j .
\]
Taking \(R\) to be the selected marks yields [DISCLOSURE (11)](DISCLOSURE.md#6-what-survives-the-last-multiple-of-the-input-prime). This argument applies even with a long tail after the cut.

[COUNTING (3) and (3a)](COUNTING.md#2-counting-over-unbounded-height-with-restricted-prime-support) allow a union over \(q^{o(1)}\) prescribed sets \(S\), each containing 2 and the primes of \(q\), with maximum size \(o(\log\log\log q)\). For a prime \(\ell\) one can take \(S=\{2,\ell\}\). The proof combines the moving-set estimate of [R3_CASCADE §4](refs/main-sq/R3_CASCADE.md) with the [weighted graph ordering lemma](refs/main-sq/GLOBAL.md). It bounds the choices of small squarefree divisors of potentially very large integers by restricting their total weight. The stronger version (3a) counts certain repeated factors just once.

The [endpoint bound](COUNTING.md#3-extra-charge-at-a-consecutive-prefix) improves the earlier \(1/3\) coefficient. On each fixed range \(K/(j+1)<p\le K/j\), the leading residue is the reduction of a fixed negative rational, hence is nonsquare for half the prime log weight asymptotically. Lower continued-fraction convergents \(p/q\) to \(\pi^2/6-1\) therefore need \(\log N\ge(1/2-o(1))q^2\) at a finite stop. A separate endpoint count in (6) retains the exact finite weighted sum.

## 4. Single-orbit tests

For any clearing root \(L\) divisible by the prefix lcm with \(q\mid L^2\), write the current remainder as \(a/L^2\). In a two-root completion \(n,k\), put \(g=\gcd(n,L)\), \(u=L/g\), \(v=n/g\). The [shared quotient](proofs/DebtOverlap.lean) and [strengthened gate](proofs/DebtGate.lean) give
\[
 \begin{gathered}
 v=k/\gcd(k,L),\qquad p\mid v\ \Longrightarrow\ p\equiv1\bmod4
                      \quad(p\text{ prime}),\\
 \mathcal D_2 v\mid\gcd(n,k),\qquad
 \mathcal D_2^2\bigl(v^2-(u^2\bmod v^2)\bigr)\le g^2\gcd(u^2,a).
 \end{gathered}
\]
The gate follows by using the two required copies inside \(u^2+T^2=av^2\), \(T=L/\gcd(k,L)\). For \(1939857/2^{24}\) after root 3, the prospective pair \(15,120\) passes the shared quotient and the old residue inequality. Its left side in the improved inequality is \(81\), exceeding the right side \(9\). [ORBITS §1](ORBITS.md#1-what-the-ledger-forces-at-a-hit) gives the calculation and a stronger paper variant using the remainder.

**How many more steps are forced?** At a positive cut \(i\), the optimal bound using only the requested copy counts is \(1+\mathbf1_{\mathcal D_2(i)>1}\). The same two positions can contain every prime power. If a known solitary power misses the next \(j\) positive roots, the bound is \(j+2\). The exact separate-prime local minimum \(k_{\rm loc}\) in [ORBITS §2](ORBITS.md#2-sharpness-of-the-number-of-remaining-terms) is at most five, attained on an actual five-term word. It permits different local roots at different primes. A verified extension to cut \(t\ge i\) gives \(m-i\ge t-i+k_{\rm loc}(r_t)\). Determining the absolute minimum under the full greedy recurrence would require deciding the actual stopping time.

| Input | Positive roots verified | Final root bits in replay | Complete \(\mathcal D_2\) through cut | Final \(\mathcal D_2\) bit length at least | Final \(\mathcal D_1\) | Additional steps required | Total if finite |
|---|---:|---:|---:|---:|---:|---:|---:|
| [\(1/2\)](orbits/half.csv) | 41 | 7,264,582 | 16 | 631 | 7037 | 4 | \(\ge45\) |
| [\(2^{-87}\)](orbits/power87.csv) | 30 | 5,720,276 | 5 | 560 | 47 | 3 | \(\ge33\) |

The replay uses exact integer arithmetic with python-flint. It handles deletion of 2 at the initial reciprocal threshold for \(1/2\). Every common factor of a root and the previous clearing root was verified to have all prime divisors \(\le20000\). Thus \(\mathcal D_1\) is exact at every cut. Beyond the complete prefixes each seed has 25 unclassified residual cofactors at the endpoint. Their inert parts occur singly, so the known \(\mathcal D_2\) divisors have 459 and 374 bits respectively. The table also uses parity modulo 4 of the remaining cofactors. The two final step bounds follow from the dyadic unit 7 at valuation \(-12\) for the first seed and valuation \(-1\) at 3 for the second. The gate and shared quotient fail at all 35 and 30 tested pair cuts. See [the replay log](orbits/replay.log) and [the endpoint product constraints](ORBITS.md#3-exact-replay-and-endpoint-obligations).

## 5. Audit of the disproof routes

* **Unbounded depth.** If \(E_\ell(j)\) counts inputs terminating at step \(j\) in \(I\), a strict deficit against the exact number of available numerators for one denominator suffices. That number is \(\lfloor\ell/12\rfloor-\lceil\ell/20\rceil+1=\ell/30+O(1)\). The restricted estimate sums all depths only with a prime-factor budget. The finite cutoff estimate leaves all larger stops possible. Their combination leaves the inputs with both high stopping height and a large outside product.
* **Sparse returns.** The log-weight model in [COUNTING §5](COUNTING.md#5-why-a-late-cascade-can-still-wait-in-the-weight-inequalities) places half the preceding weight on fresh inert labels at every earlier position. All are paid at once on the final pair. With penultimate log weight 1 the preceding logs \((2/3)^j\) sum to 2, so the inert weight exactly fits the penultimate root. This model tests the necessary inequalities alone. Only the separate dyadic constructions are actual full greedy examples.
* **Truncated Vojta.** [R3_LOCAL](refs/main-sq/R3_LOCAL.md) obtains linear codimension when a positive density of positions fails fixed-window tests. Earlier marks can wait beyond each fixed window. The conditional [R3_FOUR](refs/main-sq/R3_FOUR.md) and [R3_SEPARATION](refs/main-sq/R3_SEPARATION.md) restrict the last four roots relative to a varying past. There is no resulting bound here on how many distinct initial rationals reach those histories.
* **EffectiveABC and one seed.** The normalized pair equation \(U^2+t^2=Av^2\) gives the conditional necessary inequality in [ORBITS §5](ORBITS.md#5-what-the-comparators-add). The radical of \(A\) varies with the incoming numerator. No bound here forces the inequality to fail eventually. By [the strict-return reduction](refs/lab-B/DISCOVERY_R2.md) and [the gate analysis](refs/lab-D/DISCOVERY_R2.md), universal termination would yield arbitrarily late strict hits. A finite run of missed hits cannot rule those out.

No candidate passed these four objections. In particular neither `OMA.disproof` nor a conditional disproof is asserted.

## 6. Reproduction

Run `./verify.sh >verify.log 2>&1` from the workspace with the supplied upstream checkout and python-flint. The [log](verify.log) records the pinned commit, tool versions, source hashes, and every theorem dependency. The script builds in a fresh temporary directory and runs each Lean command under `flock /tmp/math-sprint-lean-build.lock`. All **73** theorem audits in **10** modules passed using only standard axioms or none. The [module guide](LEAN.md) identifies the imported upstream definition and the origins of adapted lemmas.

The same run compares the regenerated [counting log](counting/check.log), [two CSV files](orbits/), and [local arithmetic checks](orbits/checks.log) with the saved results. It checks 255,032 suffix-prime cases and 5,000 exact rational profiles for the four-root inequalities. All 2,763 sampled windows on 921 inputs with inert prime denominators between 500 and 1,000 satisfy both recurrence bounds. Among 708 payments with nontrivial cofactor in the small-root data, 222 introduce no fresh inert layer. These samples supply no distribution law for very late roots.

The work is local. No upstream target was edited, pushed, or submitted as a pull request.

