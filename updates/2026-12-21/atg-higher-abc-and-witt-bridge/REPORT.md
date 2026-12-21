# Can a forward orbit meet the terminal exceptional sets?

**Status.** The results below reduce the problem to explicit arithmetic hypotheses and prove unconditional restrictions. Three-term ABC leaves a missing radical saving. Fixed-length higher ABC leaves an exceptional set. The two restrictions can be combined so that the saving is required only for exceptional tuples passing a divisibility test. I have no proof of that saving or of an unconditional counterexample.

All logarithms are natural. Every disproof conclusion in Lean has type
`¬ (type_of% @Erdos282.erdos_282.variants.sq)`. The upstream statement is used for its type. The algorithm is the actual `Erdos282.greedyUnitFractionRem`, including removal of used squares and zero-based time.

## 1. Which exponent would suffice?

Write \(r_i=A_i/M_i^2\). The strict orbit always uses \(n_i=1+\lfloor M_i/\sqrt{A_i}\rfloor\), including at equality, and sets
\[
 A_{i+1}=A_i n_i^2-M_i^2,\qquad M_{i+1}=M_i n_i.
\]
We start with \(A_0,M_0>0\) and \(n_0\ge6\). A boundary at \(t\) means \(r_t=1/(n_t-1)^2\). If there are only finitely many boundaries, restarting beyond them gives a genuine nonterminating input in the lower admissible interval. This shift is essential. It need not prove nontermination of the original seed. The transfer uses [InertStrictOrbit](ref-lane5-inert/proofs/InertStrictOrbit.lean), extending the [single-seed calculation](ref-synthesis-sq/refs/lab-B/proofs/StrictOrbit.lean).

For \(t=j+k\), use the forward tuple
\[
 v=(n_j,\ldots,n_{t-1},n_t-1),\qquad L=\operatorname{lcm}(v),\quad
 S=\sum_i(L/v_i)^2,\quad R=\operatorname{rad}(LS).
\]
This tuple is defined for **every** endpoint without a termination test. At a boundary, telescoping and clearing give
\[
 M_j^2S=A_jL^2,\qquad RL\le M_j^2S,\qquad Sn_j^2\le4L^2,
 \qquad n_t\le2L.
\]
For the second inequality, \(LS\mid(A_j L)^3\), so \(R\mid A_jL\). Counting a prime shared by \(L\) and \(S\) twice would worsen the result.

Set \(X_j=\log n_j\). The growth \(n_i^3<4n_{i+1}^2\) gives
\[
 \log M_j\le2 X_j+\log M_0+j\log4,\qquad
 X_{j+w}-\log4\ge(3/2)^w(X_j-\log4).
\]
If \(1\le\theta<2\) and \(\log S\le\theta\log R+C\), the boundary inequalities yield
\[
 (2-\theta)\log L\le(2+2\theta)X_j+2\theta(\log M_0+j\log4)
 +(\theta-1)\log4+C.
\]
For **every** \(k\ge w\), the right side is at most its value at \(j=t-w\). The lower bound for \(\log L\) uses \(X_t-\log2\). Taking the same \(t-w\) in the growth estimate and absorbing linear terms proves a simultaneous contradiction whenever
\[
 \boxed{\quad \theta < \frac{2((3/2)^w-1)}{(3/2)^w+2}. \quad}
\]
The upper endpoint is excluded. This is the threshold for this comparison, with no assertion of global optimality. Four roots give \(38/43<1\), five give \(130/113\), and the threshold tends to 2. The proof keeps the \(-2X_j\) in the upper bound on \(\log S\).

[Window.lean](proofs/Window.lean) proves `simultaneous_failure` and `disproof_of_radical`. The hypothesis `RadicalBound a m w θ` asks for **one** qualifying tuple per sufficiently late endpoint, with a common additive constant. The starting index can remain bounded. `five_dyadic` uses \((2,2^{44})\) and `five_inert` uses \((p,p)\). The latter works for every prime \(p\ge31\). The inert restriction yields additional multiple-root requirements in the imported proofs.

## 2. What the three-term bound actually gives

At a boundary at \(i+1\) put \(n=n_i, k=n_{i+1}-1, g=(n,k), x=n/g, y=k/g\), and \(F=x^2+y^2\). In this section \(A=A_i, M=M_i\). The equations reduce to
\[
 A n^2 k^2=M^2(n^2+k^2),\qquad M^2 F=A(gxy)^2,\qquad xy\mid M.
\]
The last divisibility follows from \((xy,F)=1\). It gives both \(k\mid Mn\) and \(n\mid(n,M)g\). Together with the growth estimate at equality it recovers the familiar large-gcd condition, including \(n<4\cdot16^i g^4\) for the dyadic seed with the sharper initial height in [StrictOrbit](ref-synthesis-sq/refs/lab-B/proofs/StrictOrbit.lean).

Apply ABC to the *primitive* triple \(x^2+y^2=F\). The radical is \(R_3=\operatorname{rad}(xyF)\). For \(D=xyF/R_3\), [SqPair.exact_excess](proofs/Pair.lean) proves
\[
                  \log R_3-\log F=\log(xy)-\log D.
\]
Thus the excess in the ABC upper bound over \(\log F\) is exactly
\[
 \epsilon\log F+(1+\epsilon)(\log(xy)-\log D)+K(\epsilon).
\]
One can read the precise exponent gap on the scale of \(n\). Put \(\beta=\log k/\log n\), \(\gamma=\log g/\log n\), and \(\Delta=\log D/\log n\). Then
\[
  \frac{\log(R_3/F)}{\log n}=1+\beta-2\gamma-\Delta.
\]
The exponent of \(F\) is \(2(\beta-\gamma)+O(1/\log n)\) since \(k\ge n\). At the illustrative limiting scales \(\beta=3/2,\gamma=1/4\), the unreduced radical *upper bound* \(xyF\) has exponent \(9/2\), compared with \(5/2\) for \(F\). A fixed power margin in the ABC contradiction would require \(\Delta>2\) with slack. The overlap bound only controls \(xy\). These scales are a comparison of inequalities, with no assertion that an orbit realizes them.

A sharper test uses any \(A=u^2 b\), preferably with \(b\) squarefree. Since \(M^2 Fb=(ubgxy)^2\), the integer \(Fb\) is a square and \(\operatorname{rad}(F)^2\mid Fb\). Hence
\[
 R_3^2\mid \operatorname{rad}(xy)^2 F b,\qquad
 (1-\epsilon)\log F\le
 (1+\epsilon)\big(2\log\operatorname{rad}(xy)+\log b\big)+2K(\epsilon).
\]
Replacing \(\operatorname{rad}(xy)\) by \(xy\) cannot give a uniform power saving, since \(F\le2(xy)^2 b\) even for \(b=1\). This is a limitation of this deduction. It establishes no logical independence from ABC.

In [Pair.lean](proofs/Pair.lean), `EffectiveABC K` is the ordinary coprime log inequality with the constant function supplied as data. No computation of \(K\) is required. `PairSaving` asks, only when \(xy\mid M\), for a decomposition as above with
\[
        2\log\operatorname{rad}(xy)+\log b\le\sigma\log F+B,
        \qquad \sigma<1
\]
eventually, for fixed \(\sigma,B\). This is a separate, unproved orbit estimate. Since \(n_i\le16F\), choosing \(\epsilon=(1-\sigma)/4\) in ABC suffices. This proves `disproof_of_abc_saving`.

### The exceptional locus

The [Gauss argument](ref-synthesis-sq/refs/main-sq/repo-latest/docs/r2/polynomial/gauss.md) and its [audit](ref-synthesis-sq/refs/main-sq/repo-latest/docs/r3/audit/gauss_audit.md) use logarithmic differentials on a fixed irreducible component. The final independent column would yield \(2\log N\le\log\gcd(q_{\rm tail},N^2)+\log L+o(\log N)\). This can force dependence. A bounded number of final roots for each list of predecessors leaves the number and reachability of those lists uncontrolled.

The explicit hypothesis `HigherABC w θ` is a fixed-length, positive reciprocal-square specialization with one nonzero polynomial in the roots. The primitive vector is \(((L/v_i)^2)_i,-S\), since the complementary ratios have gcd one. Its height is \(\log S\) and its radical is bounded above by \(R\). A homogeneous exceptional equation in those complementary squares gives an equation in the roots by clearing the inverse squares. This explains the formulation. The external geometric implication is not formalized here.

* With `GenericBlocks`, every fixed nonzero polynomial has only finitely many zeros on the shifted forward tuples of one seed. Then `disproof_of_generic` applies.
* [SqPair.disproof_of_exceptional_saving](proofs/Pair.lean) needs only the saving on polynomial zeros passing \(xy\mid M\). Given **each** nonzero polynomial, one may select **a different seed**. Higher ABC supplies the polynomial first. The late boundary inequalities force its vanishing, then the three-term argument applies on that subset.

Neither bridge uses a varying-length Vojta constant. The specialized higher inequality and the exceptional saving are separate Lean hypotheses. Neither the full truncated Vojta statement nor a proof of it is imported.

## 3. Sparse prefixes and the Pell pair

For \(A^2+1=2g^2\), take the input \(2/A^2\). Its first strict digit is \(g\), the next state is \((1,gA)\), and the shifted next digit is \(gA\). [PellWitness.lean](proofs/PellWitness.lean) proves unbounded examples satisfying the hit equation, the overlap and divisibility tests, and the size bound \(A\le g^2\). In the primitive triple \(x=1,y=A,F=2g^2\). The crude square-class upper bound uses \(2A^2\), already comparable to \(F\). Each parameter produces its own initial state. This supplies no recurrent boundary on a fixed orbit.

For the forward construction we use [Departure.seed](ref-core-sq/proofs/Departure.lean), with \(b\ge3\), \(m\) odd, \(T=2^bm\), and \(z\) obtained by \(b\) iterations of \(t\mapsto2t^2-1\) on \(T\). This is the integer-multiplier family in the Lean reference. Its normalization differs from the particular \(9/4\) multiplier in [Round 3 §4](ref-synthesis-sq/refs/main-sq/repo-latest/docs/THEORY_REPORT_R3.md). After the forced block ending with \(e=z^3-(z-1)/2\), the remainder is
\[
 r=\frac{P}{Q}=\frac{4z^2-3z+1}{4z^4(z-1)e^2}.
\]
Reduction is unnecessary. A finite stop forces a nonempty spaced tail \(s\) with four roots satisfying \(2^{2b}\mid 2i\) and all [simultaneous inert-prime requirements](ref-core-sq/proofs/Inert.lean). The same \(s\) satisfies the two-layer tests. The last of four suitably chosen even roots \(w\) obeys
\[
 e^{81}<4^{65}w^{16},\qquad z^{243}<2^{211}w^{16}.
\]
Write \(L=\operatorname{lcm}(s)\). If the terminal pair is \((g,gA)\) with \(A^2+1=2g^2\), both roots are odd by reduction modulo 4. Thus \(w<g\) and \(w^3<4g^2\le4gA\le4L\). This proves the stronger inequality on the Pell locus
\[
                      z^{729}<2^{665}L^{16}.
\]
In particular all four compulsory roots must precede that pair. The argument also applies when the Pell pair is preceded by the particular third root in [Round 3 §2](ref-synthesis-sq/refs/main-sq/repo-latest/docs/THEORY_REPORT_R3.md). The [nested-ratio obstruction](ref-core-sq/proofs/Pell.lean) concerns an infinite chain of consecutive square ratios. It does not exclude a single terminal pair.

Write \(S=\sum_{i\in s}(L/i)^2\), \(R=\operatorname{rad}(LS)\). The bounds \(z^2\le P\le4z^2\), \(Q\le4z^{11}\), and \(QS=PL^2\) yield
\[
 2\log L-9\log z-\log4\le\log S,\qquad
 \log R\le\log L+2\log z+\log4.
\]
Consequently an estimate \(\log S\le\theta\log R+C\) forces bounded \(z\) when \((2-\theta)K>144+32\theta\), using \(K=243\) or \(729\).

| Tail | Sufficient exponent |
|---|---|
| General | \(\theta<342/275\) |
| Pell pair at the end | \(\theta<1314/761\) |

[SqSparse.SparseRadical](proofs/Sparse.lean) asks for these estimates on an unbounded family of parameters, uniformly across tail lengths, only for sets satisfying spacing, dyadic and inert requirements and \(Q\mid PL^2\). The relaxed sets need not sum to the prescribed rational. The second exponent is allowed on the Pell locus. `disproof_of_sparse` proves the implication. The extra uniformity is unproved. The obligatory earlier roots raise the height threshold without excluding arbitrarily late arrivals. Fixed-length effective exceptional sets or a first-cut count by itself would not supply that uniformity.

## 4. Two local digits and a height bound

The rational specialization uses the unramified calculation and the isolated score of [Absolute spectral height inequalities, §§1–2](ref-atg-pdfs/spec-height.pdf) ([text](ref-atg-texts/spec-height.txt)). Theorem 1.1 there concerns nonrational marks. The proofs here use integer divisibility, the characteristic of \(W_2(\mathbf F_p)\), and the real formula for \(b_T\). No global spectral comparison or identification of the Witt digit with a Fontaine derivative is assumed.

### The exact carry

For a finite indexed sum \(a/q=\sum_i 1/n_i^2\), take positive data, any positive common multiple \(L\), \(f_i=L/n_i\), and \(S=\sum f_i^2\). Then \(qS=aL^2\). Put
\[
 T=\{i:p\nmid f_i\},\quad \tau_i=f_i^p,\quad
 \delta_i=(f_i-\tau_i)/p,\quad B=\sum_T\tau_i^2,\quad
 J=2\sum_T\tau_i\delta_i.
\]
The representative \(\tau_i\) is fixed by the \(p\)-th power modulo \(p^2\). The terms outside \(T\) drop out modulo \(p^2\). [Witt.lean](proofs/Witt.lean) proves the expansion in the actual truncated Witt ring, and
\[
 \boxed{p\mid B\quad\text{and}\quad p\mid B/p+J}
 \quad\Longleftrightarrow\quad
 v_p(q)+2\le v_p(a)+2v_p(L).
\]
The division of \(B\) is exact when the first condition holds. There is a genuine second test. For \(p=5\), the two greedy pairs \((5,10)\) and \((5,35)\) have complementary vectors \((2,1)\) and \((7,1)\). Their first residues agree, but their square sums are 5 and 50. The second digit is 1 and 0 respectively.

### Unramified derivative and the isolated score

For \(m=k+1>0\), unit \(u\) and any integral correction \(z'\), the derivative expression
\[
                  m p^{m-1}u+p^m z'
\]
is divisible by \(p^{m-1}\), and is divisible by \(p^m\) exactly when \(p\mid m\). The two depths in log units are \(c=m\log p\), \(d=(m-\mathbf 1_{p\nmid m})\log p\). We use
\[
 b_T(c,d)=d-\frac{(\sqrt{T\max(d,0)}-\sqrt{2c-d})_+^2}{T-1}.
\]
[SqSpectral.spectral](proofs/Spectral.lean) proves, for \(S>0\) and \(m_p=v_p(S)\),
\[
 \frac12\sum_{m_p\ge2} m_p\log p
 \le \sum_{p\mid S} b_3(c_p,d_p)
 \le \log S-\sum_{p\mid S}\min(1,p/4)\log p.
\]
A simple factor contributes zero and a double factor at an odd prime contributes \(\log p\). When \(p\mid m_p\), the upper bound uses \(b_3(c,c)\le3c/4\) and \(m_p\ge p\). For a cleared sum, replace \(\log S\) by \(\log a+2\log L-\log q\).

### Logarithmic derivatives and Wronskians

For the affine forms \(x+uT,y+vT\), put \(W=xv-yu\). At zero their logarithmic derivative difference is \(v/y-u/x=W/(xy)\). Suppose an isolated pair of roots is \(Mx,My\), the outside roots divide \(V\), the denominator is \(dq\), and \(M=dt\) is coprime to \(qV\). [FirstCut.pair](ref-synthesis-sq/proofs/FirstCut.lean) gives \(Mt\mid x^2+y^2\). Assume \(Mt\mid u^2+v^2\), \((M,2yu)=1\) and \(xv\equiv yu\pmod M\). The squares of \(xv\) and \(yu\) agree modulo \(Mt\), and \(xv+yu\) is a unit there. Hence \(Mt\mid W\), so
\[
           W=0\quad\text{or}\quad |v/y-u/x|\ge Mt/(xy).
\]
This retains the full \(M^2\) when \(d=1\).

There is also a one-vector obstruction with no auxiliary comparison pair. Write \(f_i=r_i+P b_i\). If \(P^2\mid S\), \((P,r_i)=1\), and \(0<\sum r_j^2<P^2\), some \(r_i b_j-r_j b_i\) is nonzero modulo \(P\). Otherwise all \((r_i+Pb_i)r_j\) and \(r_i(r_j+Pb_j)\) agree modulo \(P^2\). Squaring, summing and cancelling the unit gives an impossibility. See [Wronskian.lean](proofs/Wronskian.lean).

[Upstream.lean](proofs/Upstream.lean) bundles the height, two-digit and one-vector tests. `finite_sum` works with arbitrary finite index sets. `upstream` works with the positive rational already subtracted by time \(t\), even while the remainder is positive. `stop` gives the constraints on the original rational, with the first greedy square and cardinality bound. `upstream_pair` proves the isolated-pair estimate for a genuine stopping trace. Extraction uses [InertUpstream](ref-lane5-inert/proofs/InertUpstream.lean).

## 5. Exact bounded checks

[experiments/check.py](experiments/check.py) uses integer square roots and exact rational arithmetic. It counts transitions of the strict recurrence and separately checks constructed examples. It does not estimate an asymptotic frequency.

| Test | Result |
|---|---|
| \(2^{-87}\), 19 successive transitions | No \(xy\mid M\), no boundary. The last shifted digit had 99,199 bits. |
| All 24 primes \(31\le p\le251\) with \(p\equiv3\pmod4\), 18 transitions each | No \(xy\mid M\) or boundary in 432 transitions. |
| First shifted five-root tuple on each prime seed | All 24 satisfy \(S^7\le R^8\) by full factorization and integer comparison. |
| 36 separate Pell inputs | All pass the divisibility test and hit exactly. |
| \(3\le b\le7\), \(m\in\{1,3,5\}\) | All 15 forced prefixes and the departure fractions agree. No Pell pair or boundary in six further transitions per seed. |
| All triples in \(\{2,\ldots,24\}\), primes 2, 3, 5, 7, 11, 13 | 10,626 two-digit comparisons, including 1,071 single cancellations, 249 double or deeper cancellations, and 291 nonvanishing-row checks. |

The five-term factorization test covers just the initial window of the prime inputs. The much larger strict-orbit checks use gcd and exact division, without inferring radicals from partial factorizations. A tested prefix can always leave the question of a later boundary unresolved.

## 6. Verification scope

[verify.sh](verify.sh) uses the pinned upstream problem and the eight read-only supporting modules from the supplied reference directories. It rebuilds all eight new Lean modules with warnings treated as errors, prints the axiom dependencies of named top-level declarations, and checks the exact allowed set. The source hashes, dependency report and bounded results are in [verify.log](verify.log). The geometric comparisons in the supplied literature serve as motivation. The checked conditional results have the indicated explicit hypotheses.
