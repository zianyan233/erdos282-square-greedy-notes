# Greedy reciprocal squares · Denominators at an intermediate cut and terminal counts

**19 December 2026 · Open.** A new counting argument forces a large remainder denominator at the first cut below \(1/q\) for almost every numerator. It works even if the subsequent orbit is infinite. A separate count improves the exponent for finite words with restricted prime factors across all terminal heights. Neither unconditional nor conditional nontermination follows.

## Deep continuation

Let \(I=[1/20,1/12]\) and take reduced inputs \(p/q\in I\) with fixed \(q\) tending to infinity. The two new estimates are paper theorems. The finite arithmetic supporting them is checked in Lean.

### The first remainder below \(1/q\)

Let \(i\) be the first cut with \(0\le r_i<1/q\), and let \(b_i\) be the reduced denominator of \(r_i\), with denominator 1 at zero. Fix any set \(S\) of \(o(\log q)\) primes containing 2 and every prime of \(q\). Write \(b_{i,\perp S}\) for the part outside \(S\). Then
\[
 \#\{p:b_{i,\perp S}\le Y\}\ \le\ q^{1/2+o(1)}Y^{1/4}
                    \qquad(1\le Y\le q^2).
\]
For **dyadic \(q=2^k\)**, the full denominator satisfies
\[
          \#\{p:b_i\le q^{3-\delta}\}
                     \ \le\ q^{1-\delta/5+o(1)}\qquad(0<\delta\le1).
\]
Thus almost every dyadic input in this interval reaches a remainder with denominator larger than \(q^{3-\delta}\) for every fixed such \(\delta\). Any finite continuation then needs a later root lcm exceeding \(q^{(3-\delta)/2}\), since \(b_i\) divides its square. This result makes no assumption on how long the later roots can wait to pay old debts. It does not give a conclusion for a specified numerator or for the two individual seeds below.

[First-cut proof](FIRST_CUT.md) · [FirstCut.lean](proofs/FirstCut.lean) · [Exact tests](experiments/first_cut.py)

The proof uses two counts for the same prefix. A grid estimate penalizes a large powerful part of the earlier product. In the second count the last inspected root \(X\) shares labels \(M_j\) with single earlier roots \(n_j\). If \(D_j\) is the part of that label occurring once in the remainder denominator, then
\[
             M_j^2/D_j\mid (n_j/M_j)^2+(X/M_j)^2 .
\]
The free cofactor of \(X\) participates in the unknown product constrained by these congruences. Theorems `FirstCut.pair`, `select`, `price` and `combine` verify the modulus, the group choice and the final balancing inequalities.

### Finite words of any height

Under the smaller-set hypothesis of [COUNTING §2](COUNTING.md#2-counting-over-unbounded-height-with-restricted-prime-support), write \(W(S)=\sum_j\log(n_j)_{\perp S}\) over the whole finite word. For each fixed \(c\ge0\) the count with \(W(S)\le c\log q\) improves from \(q^{c/3+o(1)}\) to
\[
                    \boxed{q^{833c/2500+o(1)}} .
\]
In particular at \(c=3\) the new bound is \(q^{0.9996+o(1)}\). This saves a power of \(q\) throughout \(c<2500/833\). Powers of primes in \(S\) are unrestricted. The argument also gives a weighted lcm version and an improvement for the shrinking intervals after long consecutive prefixes. Words with unbounded outside prime cost remain uncontrolled.

[All-height proof](SHARING.md) · [SlopePacking](proofs/SlopePacking.lean) · [BlockNorm](proofs/BlockNorm.lean) · [ShareCosts](proofs/ShareCosts.lean) · [Finite checks](experiments/sharing.py)

The central Lean theorem `BlockNorm.count` handles two groups of roots \(Mya_i\) and \(Mxb_j\) with fixed internal ratios. The other roots and the input denominator can vary subject to the clearing and coprimality hypotheses in [§1 of the proof](SHARING.md#1-an-exact-bound-for-two-groups-of-roots). For odd \(M\), the number of possible primitive pairs \(0<x\le X,\ Y\le y\le2Y\) is at most
\[
                    2^{\omega(M)}\big(1+\lfloor4XY/M^2\rfloor\big).
\]
This finite bound permits repeated prime powers and arbitrarily large coefficients. Using it on primes occurring exactly twice saves \(7/20\) of their log weight. An alternative encoding saves \(7/820\) on primes occurring exactly three times. The global graph argument takes the better of the two savings.

## Earlier results retained

| Question | Result | Evidence |
|---|---|---|
| How soon can \(1/2\) stop? | At least **53** subtractions, up from 45 | [HalfBurn.length](proofs/HalfBurn.lean) |
| How soon can \(2^{-87}\) stop? | At least **41** subtractions, up from 33 | [PowerBurn.length](proofs/PowerBurn.lean) |
| What does the preceding cut add? | Both old debt classes, a cube of the new inert part, a common norm congruence and two growth constraints | [TripleDebt](proofs/TripleDebt.lean), [Triple.rigid](proofs/Triple.lean) |
| Can different numerators give one record? | Yes, with worst-case multiplicity \(\exp(\Theta(\log H/\log\log H))\) in the sense below | [Fiber proof and examples](BURN_FIBER.md) |
| How many reduced inputs stop at \(W\le Y\)? | At most \(Y^{2+o(1)}\) across all denominators in the indicated interval | [Direct count](BURN_FIBER.md#counting-distinct-inputs-directly-when-w-is-bounded) |
| How large is the final root for many inputs? | For every \(0<x<24057/5600\), a positive fraction exceed \(q^x\) or never stop for almost every inert prime \(q\) | [Counting proof](BURN_COUNT.md), [BurnRoute](proofs/BurnRoute.lean) |

## Orbit results

Cut \(i\) is just after the first \(i\) subtractions. At a pair cut we compute the next root \(N\) and ask whether **any** \(K\) could finish the word \(N,K\). At a triple cut we compute the next **two** roots \(X,N\) and leave \(K\) unknown. The first six roots of \(1/2\) are \(2,3,4,5,6,11\) under the upstream deletion convention. The comparison range starts at cut 6 for \(1/2\), at cut 0 for \(2^{-87}\).

| Exact check | \(1/2\) | \(2^{-87}\) |
|---|---:|---:|
| Positive prefix, old → new | 41 → 49 | 30 → 39 |
| Bits of last computed root | 186,183,277 | 219,906,616 |
| Pair cuts | 6–48 | 0–38 |
| Character contradictions | 43 of 43 | 38 of 39 |
| Additional character contradictions from extending the run | 8 | 9 |
| Cuts rejected by the cap \(N\le2W^2+1\) | none | 3 |
| Cuts triggering \(2N>W^2+2\) with a failed forced norm | 7, 9 | 3 |
| Triple cuts | 6–47 | 0–37 |
| Old unfulfilled part misses \(N\) | 42 of 42 | 37 of 38 |
| New inert part misses \(N\) | 19 of 42 | 18 of 38 |
| Combined obstruction misses \(N\) | 42 of 42 | 38 of 38 |
| Cuts with even \(v\) in the triple test | 13, 24 | none |
| Triple cuts triggering the upper branch | 8 | 2 |
| Triple cuts failing the cap | none | 2 |

Numbers in the rows labeled “cuts” are indices. The [half ledger](orbits/half_burn.csv), [power ledger](orbits/power87_burn.csv) and [run summary](orbits/burn.log) record the exact tests. Empty cells mean that test was inapplicable or the requested successor was outside the replay.

### What the pair tests actually exclude

Let \(H\) be the lcm of the prefix roots and \(C(q)=\prod_p p^{\lceil v_p(q)/2\rceil}\), and let \(D=\mathcal D_2(i)\). If \(G=\gcd(N,H)\), then the final pair must have \(Q=N/G=K/\gcd(K,H)\) supported on primes \(1\bmod4\). Set \(b=H/G\) and \(c=H/\gcd(K,H)\). For a solitary inert prime \(p\) whose full power is missed by \(N\), we have \(p\mid b\). Thus \(b^2+c^2\equiv c^2\bmod p\) for **every** \(c\), contradicting [FinalFive.character](proofs/FinalFive.lean) at scale \(HQ\). The column `character_p` gives such a prime. At cut 0 of \(2^{-87}\), \(D=1\) and \(Q\) has inert factors 1151 and 2383, so the split quotient condition excludes this pair too.

In particular the character and upper-range tests add **zero** exclusions beyond the old debt divisibility and split quotient tests at the same cuts. They give extra certificates for some of the same failures. The norm check uses \(Q=N/G\) and tests \(Q^2\mid W^2+1\) when forced. In a surviving candidate \(D\mid G\) implies \(W=H/D\ge b\). At every tested cut \(2N\le b^2+2\), so no candidate that passes \(D\mid G\) there could reach the rigid upper branch. The extra minimum-length steps come from extending the exact prefix and checking the final remainder.

For example, at cut 7 of \(1/2\) one has \(H=5940,\ D=297,\ W=20,\ N=519,\ G=3\). The cap \(519\le801\) holds, but the upper branch would require \(173^2\mid401\). Independently, \(3\mid b=1980\) contradicts the character test at the solitary power \(3^3\). Both failures are already visible from \(297\nmid519\).

### Exactness and endpoint certificates

[burn.py](orbits/burn.py) uses FLINT integers. For \(r=A/H^2\) it takes \(n=\max(n_{\rm prev}+1,1+\lfloor\sqrt{\lfloor H^2/A\rfloor}\rfloor)\). With \(g=\gcd(n,H)\), \(u=H/g,\ v=n/g\), it updates to \(B=Av^2-u^2,\ H'=Hv\). In the strict range it checks
\[
                  0<Bg^2<A(2n-1)
\]
at every step, exactly the two strict rounding inequalities. It checks the old ledgers on the common rows.

The factorization is complete through cuts 16 and 5 respectively. Thereafter `D2_known` is a **divisor** of \(D\), with 483 and 422 bits at the endpoints. There are 33 and 34 unresolved root cofactors. Every gcd with the old \(H\) is checked to have all prime factors at most 20,000. The larger unresolved factors therefore never recur within the replay, and the paired ledger is exact, ending at 7037 and 47. The cap comparisons use \(H/D_{\rm known}\), an upper bound for \(W\). The displayed triggers of the pair norm occur with fully known \(D\). Triple comparisons use the explicit certified divisor \(R\) below.

The Lean route in [OrbitCheck](proofs/OrbitCheck.lean) is independent of the factorization and Python output. Candidate roots are computed by precision doubling with bit-length hints. The kernel checks \(n>n_{\rm prev}\), \(b<an^2\) and either \(n=n_{\rm prev}+1\) or \(a(n-1)^2<b\) on the actual unreduced remainder \(a/b\). The exact next fraction is \((an^2-b)/(bn^2)\). `OrbitCheck.chosen` identifies the selected square, and `sound` and `nonzero` transfer the certificate to the upstream recursion via [GreedyDebt](proofs/GreedyDebt.lean). An inaccurate hint cannot make an incorrect root pass.

* At cut 49 of \(1/2\) the kernel checks \(a\equiv7\cdot2^{81}\bmod 2^{84}\) and \(b\equiv2^{93}\bmod2^{96}\), so \(ab=u(2^{87})^2\) with \(u\equiv7\bmod8\). A suffix with root lcm \(L\) would give \(abL^2=\sum (bL/n_j)^2\). A sum of at most three squares cannot be \(u\) times a nonzero square, by descent modulo 4 and then reduction modulo 8. This leaves at least four more terms.
* At cut 39 of \(2^{-87}\) the kernel checks \(v_2(a)=84,\ v_2(b)=171\). A single reciprocal square has even valuation, so at least two more terms are necessary.

[OrbitTail](proofs/OrbitTail.lean) proves both arguments. The upstream time index \(t=0\) denotes the first subtraction. The conclusions for any zero at time \(t\) are \(53\le t+1\) and \(41\le t+1\), respectively. The certificates concern the actual square-greedy recursion, including its availability condition.

## A three-root obstruction from the cut before \(X,N,K\)

Use any positive clearing root \(H\) divisible by the prefix lcm with \(q\mid H^2\). Let \(D=\mathcal D_2(m-3)\) and \(E=\mathcal D_1(m-3)\). Assume the rational sum identity with positive roots, \(X,N>1\), and both ordinary greedy gaps, namely \(A^{-2}+B^{-2}<(A-1)^{-2}\) for \((A,B)=(X,N),(N,K)\). The gaps hold on \(I=[1/20,1/12]\) and in the tested strict ranges. Elsewhere the preceding candidate must be available to infer the gap from greediness.

Put
\[
 X=gv,\qquad H=gu,\qquad (u,v)=1,\qquad L=Hv=Xu,\quad
 G=\gcd(N,L),\quad J=\gcd(K,L).
\]
Let \(T\mid v\) have only prime factors \(3\bmod4\) outside \(q\). It may be any known part of this excess. Define
\[
                       R=\frac{D}{\gcd(D,X)}T .
\]
[TripleDebt.combined](proofs/TripleDebt.lean) puts \(R\) in the next solitary ledger. The old missed powers persist, and at each \(p\mid T\) the exponent at \(X\) is at least \(v_p(H)+v_p(T)\), strictly higher than all earlier ones. The new record forces its full power into both remaining roots. [Triple.rigid](proofs/Triple.lean) gives
\[
 \boxed{\quad 2\nmid v,\qquad R\mid\gcd(G,J),\qquad
                        D^2 E T^3\mid X G J.\quad}                  \tag{1}
\]
The cubic factor is additional even when \(T\) and the old ledger share primes. At those primes all three roots contain the raised exponent, enough to pay the old powers plus three copies of the increase. Away from them the old product law suffices. The common split quotient is coprime to the inert debts, so the divisibility survives stripping it off \(N,K\).

There are positive \(Q,b,c,W'\) with
\[
\begin{gathered}
 N=GQ,\quad K=JQ,\quad L=Gb=Jc=RW',\qquad
 p\mid Q\ \Longrightarrow\ p\equiv1\bmod4\quad(p\text{ prime}),\\
 Q^2\mid b^2+c^2,\qquad (vQ)^2\mid (uQ)^2+b^2+c^2,\\
 (2X-3)b^2<4(uQ)^2,\qquad (2N-3)c^2<4b^2,\\
 N\le 2(W')^2+1,\qquad
 2N>(W')^2+2\ \Longrightarrow\
             N=RQ,\quad K=LQ,\quad Q^2\mid (W')^2+1.
\end{gathered}
\]
For the second norm, clear by \((LQ)^2\). The input and every earlier term contribute multiples of \((vQ)^2\). If \(v\) were even then \(uQ\) would be odd, impossible in a sum of three squares divisible by 4. In particular none of the last three roots can raise the exponent of 2 above that of \(H\). The inequalities follow from the two greedy gaps with the exact ratios \(N/X=uQ/b,\ K/N=b/c\).

The triple test at cut 0 of \(2^{-87}\) illustrates the distinction. There is no old debt, while \(T=365869236703\) from \(X\) already fails to divide \(G=1\) at \(N\). On these finite orbits the combined test recovers exclusions visible at the next pair cut. No inference about all later cuts follows.

## Distinct inputs and the exponent

[The fiber proof](BURN_FIBER.md) gives an upper bound \(\exp(O(\log H/\log\log H))\) on each \((H,N,K)\) fiber for inputs in \(I\). A five-term family attains the matching lower order infinitely often, even keeping \(q\) and \(D=3\) fixed within each example. The check with a 1168-bit denominator has 128 distinct numerators. These lower examples use composite denominators.

For the **pair** cut with minimal \(H\), use \(W=H/\mathcal D_2(m-2)\). For \(W\le Y\), the number of distinct reduced inputs in \(I\) terminating with at least two roots is \(\le Y^{2+o(1)}\). At fixed \(q\) it is at most \(\lfloor Y/C(q)\rfloor Y^{1+o(1)}\). This uses separate congruences at the primes occurring to the first power in the solitary debt, grouped by their unique earlier root. [Fiber](proofs/Fiber.lean) verifies the congruences and the choice of groups. [FiberFamily](proofs/FiberFamily.lean) verifies the weighted divisor estimate and the arithmetic of the lower examples.

The direct count leaves \(W\) unbounded. The improvement from \(4.285538\ldots\) to \(4.295892857\ldots\) instead comes from [choosing a large mark in the third group](BURN_COUNT.md) in the four-root argument. For each fixed \(0<x<24057/5600\), all but \(O_x(Q^{1-\delta_x})\) inert primes \(q\in[Q,2Q]\) have at least \(c_x q\) numerators in \(I\) with final root \(>q^x\) or infinite length, for some \(c_x,\delta_x>0\). [BurnRoute](proofs/BurnRoute.lean) verifies the phase, margins and six sufficient orders for all limiting profiles. [The finite checks](experiments/burn.py) exercise 4,000 exact weight profiles and 511 group decompositions. The asymptotic estimates, including transfer to rational grids, remain paper proofs.

## Verification

Run `./verify.sh >verify_burn.log 2>&1` to rebuild the current 24-module set and replay every test. For just the new work and its dependency, use `./verify.sh --sharing`. The script exports the elan path, sets `LEAN_NAT_MAX_SIZE=2000000000` for the large reductions and uses `flock /tmp/math-sprint-lean-build.lock lake env lean -s 65536` with a fresh output directory. The upstream commit is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.

The saved [verification log](verify_burn.log) contains two clean passes on 19 December 2026. The full pass covered 143 theorems in 23 modules and reproduced all seven orbit files byte for byte. After adding `FirstCut`, a supplemental pass rebuilt the five modules in the sharing target, including their common dependency, and checked all 43 theorems in those modules. Their union covers **148 distinct theorems in 24 modules**, including 33 new theorems. The audit compared the current proof hashes and theorem names to the two passes. The only dependencies were `propext`, `Classical.choice` and `Quot.sound` or no axioms. The source scan excludes `sorry` and `native_decide`. Both large orbit certificates use `decide +kernel`.

The new exact tests cover 1,429 greedy triples, 4,502 weighted graphs, 250 systems of triples, 11,075 first-cut decompositions and 29,520 choices of small group weights. The graph ordering, analytic counts and asymptotics are outside the Lean audit. The earlier orbit length implications remain kernel proofs.

No upstream files were changed. No push or pull request was made.
