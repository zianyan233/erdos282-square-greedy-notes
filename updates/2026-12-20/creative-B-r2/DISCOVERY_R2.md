# Round 2 · What a strict return would have to satisfy

**The square problem remains open in this workspace.** I have neither an unconditional disproof nor a disproof conditional only on the family 383 statements. This note separates the exact local obstruction, the constructed examples, and the limits of the height argument.

## 1. Two adjacent roots give an exact integer test

Use the [Round 1 orbit](proofs/StrictOrbit.lean). Start from \(A_0=2,\ M_0=2^{44}\), so \(x=2^{-87}\). Use
\[
 r_i=A_i/M_i^2,\quad n_i=1+\lfloor1/\sqrt{r_i}\rfloor,\quad
 A_{i+1}=A_i n_i^2-M_i^2,\qquad M_{i+1}=M_i n_i.
\]
At one index abbreviate \(A=A_i,\ M=M_i,\ n=n_i,\ k=n_{i+1}-1,\ g=(n,k),\ h=(n,M)\), with parentheses denoting a gcd. A **hit** at index \(i\) means \(r_{i+1}=1/k^2\). If the hits are bounded in index, a rational tail past the final hit is in the lower admissible interval and never terminates under the ordinary rule. Thus universal termination would force hits arbitrarily far out on this single orbit. This uses [the formal restart lemma](proofs/StrictOrbit.lean#L277).

Define
\[
  T_i=M^2(1/n^2+1/k^2),\qquad D_i=\operatorname{den}(T_i).
\]
The verified [paired test](proofs/PairTest.lean) is
\[
 \boxed{\ \mathrm{Hit}(i)\ \Longleftrightarrow\ D_i=1\
           \Longleftrightarrow\ (nk)^2\mid M^2(n^2+k^2).\ }
\]
This removes \(A_i\) from the final test. The nontrivial direction uses size. We have
\[
 0\le T_i-A_i=M^2(1/k^2-r_{i+1})<2M^2/k^3 .
\]
At a miss the left side is at least \(1/D_i\), so \(k^3<2M^2D_i\). Combining \(n^3<5k^2\) with \(M\le4^i n^2\) gives
\[
                      n<500\cdot256^i D_i^2.                       \tag{1}
\]
Round 1 gives \(n\ge(4\cdot16^i)^5\), ruling out \(D_i=1\) at a miss. In particular, the exact integer test has a large separation from all its failures. The Lean theorem [disproof_of_no_norm](proofs/PairTest.lean) still needs eventual failure of that divisibility.

## 2. What the simultaneous triple leaves undecided

The two divisibilities \(k\mid Mn,\ n\mid h g\) are equivalent to \(bc\mid M\), where \(n=g b,\ k=g c,\ (b,c)=1\). Indeed they give \(c\mid M\) and \(b\mid h\), respectively, and conversely \(b\mid M\) also gives \(b\mid h\). Split off \(t=(g,M/(bc))\). Then
\[
   g=t q,\quad M=t d b c,\quad (q,d)=1,\qquad h=t b(q,c).
\]
The local symbol \(q\) in this section denotes a factor of \(g\). The fixed denominator of the starting rational is written \(Q\) below.

**[Lean, OMA.OverlapGap.simultaneous](proofs/OverlapGap.lean)** gives a nonnegative integer \(R\) satisfying
\[
 \begin{split}
 A q^2+R &=d^2(b^2+c^2),\\
 A n^2-M^2 &= t^2 b^2 (b^2 d^2-R),\\
 R k&< 2b^2d^2,\\
 R=0 &\ \Longleftrightarrow\ \mathrm{Hit}(i)
       \ \Longleftrightarrow\ q^2\mid b^2+c^2.
 \end{split}                                                       \tag{2}
\]
Moreover \(D_i\mid q^2\), so a miss satisfying the divisibilities needs \(n<500\cdot256^i q^4\). If \(k\ge2b^2d^2\) the gap is forced to vanish. These assertions include the case of an unreduced \(A/M^2\).

At a hit, \((q,bc)=1\) and every prime divisor of \(q\) is \(1\bmod4\). In fact \(-1\) is square modulo \(q^2\) by the primitive norm, which also rules out an even \(q\). Consequently the following two quotients must **coincide exactly**,
\[
                 \frac{n}{(n,M)}=\frac{k}{(k,M)}=q .
\]
[OMA.OverlapGap.forced_shared](proofs/OverlapGap.lean) forces this requirement, the prime restriction, all three Round 1 conditions, and \(D_i=1\) at arbitrarily late common indices if the upstream statement holds. [disproof_of_missing](proofs/OverlapGap.lean) uses just eventual absence of the shared quotient with the prime restriction. No such absence is proved.

For any particular rational tail with reduced denominator \(B\), there is also a representation-independent necessary test
\[
 \frac{n^2}{(n^2,B)}=\frac{k^2}{(k^2,B)}=(b^2+c^2,g^2).
\]
Indeed the sum of the two reciprocal squares is \((b^2+c^2)/(g b c)^2\), and \(b^2+c^2\) is coprime to \(bc\). This last observation is on paper.

## 3. Sharp examples for the local tests

I constructed infinitely many pairs of inputs with the same \(n,g,h\). Both pass the triple **and** the shared quotient and prime tests. One member hits and the other has the smallest positive gap \(R=1\). The parameter varies the input. This construction says nothing about recurrence on one fixed orbit.

Let \(w\) tend to infinity through the arithmetic progression specified below. Put
\[
 \begin{split}
 s&=(w^2+1)/2,\qquad \rho=w(s+1),\qquad
 b=(5s^3+27s^2+3)/5,\\
 c_0&=(5s^5+86s^2-3\rho)/5,\qquad
 c_1=(5s^5+86s^2+4)/5,\\
 A_R&=(b^2+c_R^2-R)/s^2,\quad M_R=b c_R,\quad
 n=s b,\quad k_R=s c_R,\qquad R\in\{0,1\}.
 \end{split}
\]
Take \(w\equiv1\bmod L\) with \(L\) the lcm of 1000 and the six nonzero absolute resultants in the [certificate](r2/paired/instances.log). The [replay](r2/paired/instances.py) computes them over the integers after clearing powers of 2. Here is why the progression works.

* We have \(s\equiv1\bmod5\) and \(\rho^2+1=s^2(2s+3)\). These give integrality of \(b,c_R\), then of \(A_R\) by reducing \(25(b^2+c_R^2-R)\) modulo \(s^2\).
* The polynomial pairs for the resultants are \((5b,5c_R),(25A_R,25b c_R),(s,25b c_R)\). Any common prime divisor of the unscaled integral values divides the corresponding resultant after clearing the powers of 2. Thus it divides \(L\). Modulo any such prime the unscaled values agree with their values at \(w=1\). For 2 and 5 the factor 1000 accounts for the divisions by 2 and 5, and \(s\) is a unit at both. At \(w=1\) the values are \(s=1,\ b=7,\ c_0=17,\ c_1=19,\ A_0=338,\ A_1=409\). Hence \((b,c_R)=(A_R,M_R)=(s,M_R)=1\) throughout the progression.
* The rational \(A_R/M_R^2\) is in lowest terms. After subtracting \(1/n^2\) it leaves \((1-R/b^2)/k_R^2\), which exceeds \(1/(k_R+1)^2\) for large \(s\), since \(k_R/b^2\to1\). Also \(n^3/k_R^2\to1\), while \(n^3((n-1)^{-2}-n^{-2})\to2\). Thus the prescribed choices are the actual strict roots \(n,k_R+1\), and both inputs eventually lie below \(1/9\).
* Here \(g=s,\ h=b,\ h g=n,\ k_R\mid M_R n,\ n<4g^4\). The common quotient is \(s\), which is odd and has only prime factors \(1\bmod4\) by \(2s=w^2+1\). Also \(M_R\le n^2\) eventually since \(s^2b-c_R\sim(27/5)s^4\). The test value is \(A_R+R/s^2\). Thus \(g\sim n^{1/4}\) for both inputs and \(D_i=s^2\sim\sqrt n\) at the miss. The powers \(1/4\) for the gcd at hits and \(1/2\) in the lower bound for the denominator at misses are sharp for general incoming states with \(M\le n^2\).

A smaller separately checked pair has \(w=101\), \(n=677767596928087,\ g=5101,\ h=132869554387\). Here \(k_0=17616999468796272626477,\ k_1=17616999468797849763859\) and \(D_i\) takes the values 1 and 26020201. Both \(M\) and \(k\) change between the examples.

## 4. The Lab D crossover

Set \(S_i=x-r_i,\ Q=\operatorname{den}(x)=2^{87}\), and use
\[
  \delta(S,B)=\operatorname{den}((S+1/B^2)B),\qquad
  \mu_i=\min_{B\ge1}\delta(S_i,B).
\]
At a hit \(\delta(S_{i+1},k)\le Q\). At a miss [OMA.PairTest.defect_gap](proofs/PairTest.lean) gives \(k^2<2Q\delta(S_{i+1},k)\) by rational separation after multiplication by \(k\).

The [reset analysis](r2/recycling/RESULTS.md) proves that immediately after a hit, \(Q^2\mu_{i+2}^2\ge2k+1\). For \(k\ge15\), any \(B\) with \(Q\delta(S_{i+2},B)\le k\) must equal \(k(k+1)\) or satisfy \(B^2=(2k+1)(k(k+1))^2\). Independently of termination, [OMA.TwoCuts.every_three](r2/recycling/Pair.lean) proves that for every \(H\in\mathbb N\) and \(i\ge(Q(H+1)^2)^{17}\), some \(j\in[i,i+2]\) has \(\mu_j>H\).

The [Lab D equivalence](../wsl-creative-D-unified-new-math/proofs/Recycling.lean#L1037) requires a bound on all **ordinary positive cuts of one input** using the prescribed lcm root. At equality the ordinary process takes \(k\) and stops. The strict process takes \(k+1\). Its later prefixes cannot be used in that equivalence for this input. Restarting at a tail changes the input and permits a new bound. Large values in every late triple allow sporadically small values. This is the precise quantifier obstruction.

## 5. Comparators at returns to a reciprocal square

Measure a return from \(1/K^2\) by counting the terms in its expansion starting at \(K+1\) and ending with the ordinary closing root. A two-term return is impossible since the next remainder is \((2K+1)/(K(K+1))^2\) in lowest terms with numerator \(>1\). For three terms write
\[
         1/K^2=1/(K+1)^2+1/a^2+1/N^2.
\]
Put \(S=2K+1,\ M=K(K+1),\ u/v=a/N\) in lowest terms. Then \(M=tuv,\ a=tuz,\ N=tvz,\ u^2+v^2=S z^2\). The [Pell reduction](proofs/ReturnABC.lean) gives integers
\[
 p=Sv-4tu z^2,\qquad T=p z^2+2u^2v,\qquad W=p^2+4u^2,\qquad
 T^2+4u^6=W z^4,\qquad (T,u)=1.
\]
For every \(\epsilon>0\) the Lean theorem **compare_return** gives, under precisely the [explicit abc bound](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/EffectiveABC.lean#L59-L69),
\[
 W z^4\le4\,\mathrm{cutoff}(\epsilon)(2TuWz)^{1+\epsilon}.
\]
This uses an ordinary proposition parameter. The audit extracts the comparator type and verifies definitional equality. No comparator proof is imported.

The following conclusions are **paper arguments**.

* [Pell comparison and exponent saving](r2/comparator/power.md) gives \(N\le K^{5/2+o(1)}\) from effective abc. Under [sharp higher abc](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/SharpHigherABC.lean#L50-L63) and [truncated Vojta](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L292), one obtains \(N\ll K^{5/2-\delta}\) for some fixed \(\delta>0\). At the borderline a logarithmic derivative must be constant on a real Laurent parametrization, yet its product with a nonvanishing real function has opposite signs at the two ends.
* [Further height estimates](r2/comparator/RESULTS.md) give \(z\gg K^{3/10}\) unconditionally, and a power saving below exponent 3 for the third strict root even at a miss under truncated Vojta. [The integer analysis](r2/triple/RESULTS.md) gives \(u\ge K^{1/30-o(1)}\) under effective abc and classifies the \(a\mid N\) branch for \(K\ge4\). The only starting roots in this branch are 8, 14, and 18, using [Chen and Voutier, Theorem D](https://arxiv.org/pdf/1401.5450#page=3) together with the separate cases in the note.
* The [integer scan](r2/comparator/returns.log) found six three-term returns through \(K=20{,}000{,}000\), at \(8,14,18,36,168,53618\). Odd \(K\) are impossible by the primitive sum of two squares modulo 4. The last three examples have \(u>1\).

The [polynomial analysis](r2/triple/RESULTS.md#8-complete-exclusion-of-linear-u-in-polynomial-families) also rules out constant or linear \(u\) in its real polynomial model. Its reduction at 3 requires good reduction conditions. The [finite-field examples](r2/triple/search3.log) illustrate why a degree argument in characteristic 3 alone is insufficient.

The greedy lower bound is only \(N\gg K^{9/4}\). Even three-term returns have a remaining range, and the comparator argument does not give a uniform bound on the length to the next hit. The exact open task is to rule out arbitrarily late hits on one orbit, or to find another obstruction that does not require this.

## 6. Finite and formal audit

[The fixed-seed replay](r2/paired/strict_check.log) checks the two denominator bounds for 25 successive pairs. [The other seed tests](r2/paired/seeds.log) include powers of 2, 3 and 5, a mixed denominator, a nonunit numerator, and reciprocal squares with known returns. Each row tests 18 consecutive pairs with both product and lcm histories. No row proves an infinite assertion. The [paired examples](r2/paired/instances.log) keep the full triple and prime condition in both outcomes.

Run ./verify_r2.sh from this directory to reproduce [the verification log](verify_r2.log). It uses a temporary build directory and the shared Lean lock. Its scope is the compiled Lean declarations, their axiom reports, the comparator type check and the listed finite replays. An [exact symbolic calculation](r2/comparator/power_identity.py) separately checks the Pell and differential identities. The analytic estimates and the other arguments on paper are outside the Lean check.
