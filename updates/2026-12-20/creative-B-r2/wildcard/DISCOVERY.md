# A denominator obstruction for Pell-type inverse constructions

Let \(r_i>0\) satisfy
\[
 r_{i+1}=r_i-1/n_i^2,\qquad 1/n_i^2<r_i<1/(n_i-1)^2,
 \qquad 2\le n_i\in\mathbb Z,\qquad n_i\longrightarrow\infty .
\]
These are the strict cuts in the question. Define the gap root and the scaled quotient
\[
 u_i=\sqrt{n_i^2-1/r_i},\qquad d_i=2n_i/u_i=2\sqrt{r_i/r_{i+1}}.
\]
The last equality is exact. Thus a rational \(u_i\) is equivalent to a rational \(d_i\).

**Paper theorem.** If all sufficiently late \(d_i\) are rational, then
\[
 \operatorname{den}d_i > n_i^{1/10000}\quad\text{for infinitely many }i.
\]
Even a freely chosen sequence of rational square ratios \(r_i/r_{i+1}\) cannot have uniformly bounded denominators, or denominators \(n_i^{o(1)}\). No autonomous recurrence for the parameters is assumed. This excludes, for example, a rational square-ratio construction in which the successive tails divide each other by integer squares. It leaves a general rational orbit open. The elementary argument in §2 first proves the positive limsup. Section 3 keeps explicit exponents throughout. Neither argument uses input counting.

**Lean theorem.** [HalfIntegral.lean](HalfIntegral.lean) independently proves the obstruction in the integral subcase \(u_i,d_i\in\mathbb Z\), including the exact transfer from rational tails. The theorem `OMA.HalfIntegral.escape` says that an infinite strict chain with positive integer gap roots has some \(u_i\nmid 2n_i\). It applies again to every suffix. The argument for growing denominators is on paper only. The six Lean declarations have standard axiom audits in [lean.log](lean.log).

## 1. The exact integral transition, verified in Lean

Write \((n,u,d)\) and \((m,v,e)\) for adjacent triples. The equation for the next reciprocal remainder is
\[
 m^2-v^2=\frac{n^2(n^2-u^2)}{u^2},
 \qquad 4v^2(e^2-4)=u^2d^2(d^2-4).
\]
In the integral case \(u,d,v,e\) are positive integers, \(u<d, v<e\), \(d,e>2\), and both \(ud,ve\) are even. Put \(X=u(d^2-2)\). Then
\[
 (2ve)^2-16v^2=X^2-4u^2.
\]
The inequalities \(X>u^2+1\) and \(ve>v^2+1\) imply \(X-2<2ve<X+4\). Both \(X\) and \(2ve\) are even. The two possibilities are as follows.

* If \(2ve=X\), then \(2v=u\) and \(e=d^2-2\).
* If \(2ve=X+2\), then
  \[
  4v^2=ud^2+(u-1)^2,\qquad 2v k=u^2-1,\qquad k=2v-e.
  \]
  Here \(k\ge0\), \(4v^2>u^3\), and \(k^2<u\). Also \(4v^2\equiv1\pmod u\), hence \(k^2\equiv1\pmod u\). Therefore \(k=0\) or \(1\). In the first case \(u=1, 2v=d, e=d\). In the second case \(d\) is even by the displayed equation for \(4v^2\) and the parity of \(ud\), while \(e=2v-1\) is odd.

An odd \(d\) forces the first transition, preserving oddness of the next parameter and halving the positive integer gap root indefinitely. Thus all \(d\) are even. Then \(u>1\) forces halving, and \(u=1\) forces the reset to \(v=d/2\). The reset requires \(4\mid d\), since \(d/2>1\) must be even. After any halving we have \(e\equiv2\pmod4\), which persists under further halvings and forbids the reset. Hence the chain cannot be infinite.

The exceptional branch \(k=1\) is real. It takes \((63,7,18)\) to \((564,24,47)\). A proof allowing only halving and resetting would miss it. See [check.py](check.py) and [check.log](check.log).

## 2. Paper extension to rational parameters with subpower denominators

Assume for contradiction that the positive rational \(d_i\) have reduced denominators \(n_i^{o(1)}\). Ignore an initial finite part of the chain. For any fixed transition put
\[
 x=\frac{n^2}{u}-\frac u2,\quad
 c=2(m-x),\quad k=2v-ce .
\]
The next reciprocal remainder is \(x^2-u^2/4\), and \(m\) is the strictly next integer above its square root. Since \(u^2<2n-1\),
\[
 0<x-\sqrt{x^2-u^2/4}=O(u^3/n^2)=O(n^{-1/2}).
\]
In particular \(-O(n^{-1/2})<c<2\) and \(m\sim n^2/u\). The identity
\[
 4v^2=4m^2-n^2(d^2-4)
\]
shows that \(2\operatorname{den}(d)\,v\) is an integer, since its square is integral. Applying this at the previous step gives \(\operatorname{den}(u)=n^{o(1)}\). Consequently
\[
 n^{-o(1)}\le u\le\sqrt{2n},\qquad n^{3/2-o(1)}\le m\le n^{2+o(1)}.
\]
At any fixed offset the logarithms of the roots are comparable. All subsequent subpower estimates at a single transition can be measured relative to \(n\).

Use the ordinary rational height \(H(a/b)=\max(|a|,|b|)\) in lowest terms. Sums and products of finitely many rational numbers with subpower denominators have subpower denominators. Inverting a nonzero number of subpower *height* also preserves subpower height. We have \(c=2m-u(d^2-2)/2\), so \(\operatorname{den}(c)=n^{o(1)}\). The lower bound above forces \(c\ge0\) eventually and \(H(c)=n^{o(1)}\).

Direct expansion gives
\[
 4v^2=u^2+cu(d^2-2)+c^2,\qquad 2vk=u^2-c^2. \tag{1}
\]

### Classification of all sufficiently late steps

When \(c=0\) equation (1) gives the halving step **H** with \(v=u/2, e=d^2-2\). When \(c>0\),
\[
 v=m^{1/2+o(1)},\qquad e=m^{1/2+o(1)}. \tag{2}
\]
Indeed \(4v^2=4cm+(u^2-c^2)\), \(H(c)=n^{o(1)}\), and \(u^2\ll n\ll m^{2/3+o(1)}\). The case \(k=0\) gives the reset **R** with \(u=c<2,v=n,e=d\).

For \(c>0\) and \(k\ne0\), its denominator is subpower by definition. Thus \(|k|\ge n^{-o(1)}\), and (1), (2) force \(u\ge n^{2/5-o(1)}\) and \(k>0\). Put \(\lambda=(k^2-c^2)/u\). The identity
\[
 c^2\lambda=u^3-2c^2u-(u+c(d^2-2))k^2
\]
shows that the denominator of \(\lambda\) is subpower. Furthermore \(k^2/u\ll n^{o(1)}u^4/n^2\ll n^{o(1)}\) by (1), (2). Hence \(H(\lambda)=n^{o(1)}\). Since \(\lambda\ge-c^2/u\), necessarily \(\lambda\ge0\) eventually.

Define \(t=dk/(u-c)>0\). Multiplying the first equation of (1) by \(k^2\) gives
\[
 c t^2=u+2c-\lambda,\qquad
 k^2=c\lambda t^2+(c-\lambda)^2. \tag{3}
\]
The first equation gives \(\operatorname{den}(t)=n^{o(1)}\), since the denominator of a rational square is the square of its denominator.

If \(\lambda>0\), then \(k^2\ge\lambda u\ge n^{2/5-o(1)}\). In this case \(\lambda=c\) is forced. Otherwise the identities
\[
 \frac{t}{k}=\frac{kt-\lambda d}{c(c+\lambda)},\qquad
 \frac1{k^2}=\frac{1-c\lambda (t/k)^2}{(c-\lambda)^2}
\]
would imply \(\operatorname{den}(1/k^2)=n^{o(1)}\), impossible. Here the first identity follows from \(k^2-\lambda(u-c)=c(c+\lambda)\), and both quotients on the right have denominators of subpower height where inversions occur.

The two possibilities from (3) are therefore exactly the following for all sufficiently late steps with \(c>0,k\ne0\).

| Label | Condition | \(u\) | \(d\) | \(v\) | \(e\) |
|---|---|---|---|---|---|
| **A** | \(\lambda=c\) | \(c(t^2-1)\) | \(t^2-2\) | \(ct(t^2-2)/2\) | \(t(t^2-3)\) |
| **B** | \(\lambda=0\) | \(c(t^2-2)\) | \(t(t^2-3)\) | \(c(t^2-1)(t^2-3)/2\) | \(t^4-4t^2+2\) |

Since \(n=ud/2\) and \(H(c)=n^{o(1)}\), type **A** has \(u=n^{1/2+o(1)}\), type **B** has \(u=n^{2/5+o(1)}\), and in either case \(t\) grows as a positive power of \(n\). All estimates here apply along the indicated subsequences. If a prohibited case were to recur infinitely, its subsequence would contradict the displayed inequalities.

### Runs of positive steps

Call the steps with \(c>0\) positive. Equation (2) allows only **A** immediately after any positive step if the successor is also positive. Such a successor has parameter \(c'=v/(e+1)\) by the formula for **A**, and \(H(c')=n^{o(1)}\).

* After **R** this would give \((c-2c')d=2c'\), impossible since \(d=2n/c\) is large.
* After **A** it would give \((2c'-c)t^3+(2c-6c')t+2c'=0\). This is a nonzero polynomial of bounded degree with subpower-height coefficients. Clearing denominators and applying the rational root theorem shows \(H(t)=n^{o(1)}\), impossible.

Thus at most two consecutive steps are positive. The argument does not need to exclude **B** followed by **A**.

### An entire halving run

An infinite run of **H** is impossible. Starting at \((m,v,e)\), after \(j\) halvings the parameters are \(v/2^j,e_j\) with \(e_0=e\) and \(e_{j+1}=e_j^2-2\). If \(e\) has reduced denominator \(b>1\), then \(e_j\) has reduced denominator exactly \(b^{2^j}\). Integrality of the root \(v e_j/2^{j+1}\) would require \(b^{2^j}\mid\operatorname{num}(v)\) for every \(j\). If \(e\) is integral, the power of 2 in \(e_j\) is at most one for every \(j\ge1\), again impossible.

Take a sufficiently late positive step followed by a nonempty run of \(h\) halvings. Such steps occur infinitely often by the preceding two paragraphs. At the start of the run (2) holds. After the first halving the gap root is \(v/2\) and the new root is \(m^{3/2+o(1)}\). Throughout the rest of the run the gap root decreases while the root increases. Thus at the end the gap root is at most the current root to power \(1/3+o(1)\), uniformly in \(h\). The next positive step can only be **R**, so \(v/2^h<2\).

If \(b>1\) then \(b^{2^h}\mid\operatorname{num}(v)\) contradicts \(2^h>v/2=m^{1/2+o(1)}\) and \(\operatorname{num}(v)=m^{1/2+o(1)}\). Hence \(e\) is integral. Integrality of \(ve/2\) and \(v(e^2-2)/4\) implies \(\operatorname{den}(v)\mid\gcd(e,e^2-2)\mid2\).

If \(e\) is odd then \(e_h\) is odd, so the dyadic rational \(v/2^h\) must be an even integer for its root to be integral. This contradicts \(0<v/2^h<2\). If \(e\) is even then \(e_h\equiv2\pmod4\), so the dyadic rational \(v/2^h\) must be the integer 1. The reset now sends the gap root to the odd integer \(e_h/2\) while keeping \(e_h\) fixed. The next step must be **H**, since **R** cannot be followed by a positive step. Its root \((e_h/2)(e_h^2-2)/4\) is not integral. This final contradiction proves the paper theorem.

## 3. A uniform exponent

Here are the numerical details for replacing the subpower assumption in §2 by
\(\operatorname{den}(d_i)\le n_i^\theta\) eventually, with \(\theta=1/10000\).
Write \(D(z)=\operatorname{den}(z)\). All estimates are for sufficiently large \(n\). The bounds \(D(x+y),D(xy)\le D(x)D(y)\) and \(H(x+y)\le2H(x)H(y)\) suffice. Fixed constants can always be absorbed by a spare factor \(n^\theta\).

The preliminary reciprocal identity gives \(D(u),D(v)\le n^{2\theta}\). For \(u\) this uses eventual increase of the roots, which already follows from \(m\sim n^2/u\) and \(u^2<2n\). Thus \(n^{1.49}\le m\le n^{2.01}\). We obtain
\[
 D(e)\le n^{3\theta},\quad D(c)\le n^{5\theta},\quad H(c)\le n^{6\theta},\quad D(k)\le n^{10\theta}.
\]
In particular \(c\ge0\). At every positive step, (1) gives
\[
 n^{-8\theta}n^2/u \le v^2 \le n^{8\theta}n^2/u,\qquad m^{0.49}\le v\le m^{0.51}.
\]
Indeed \(v^2=cm+(u^2-c^2)/4\), \(c\ge n^{-6\theta}\) and \(u^2\le2n\). If \(k\ne0\), then \(u^2\ge2vn^{-10\theta}-4\ge n^{1-15\theta}/\sqrt{u}\), so \(u\ge n^{0.39}\) and \(k>0\).

For \(\lambda\), the bound \(k^2/u\le n^{8\theta}u^4/(4n^2)\le n^{8\theta}\) yields \(|\lambda|\le n^{9\theta}\). In the expression for \(c^2\lambda\) the three terms have denominators bounded by \(n^{6\theta}, n^{14\theta}, n^{30\theta}\), respectively. Division by \(c^2\) costs at most \(n^{12\theta}\). Thus \(H(\lambda)\le n^{80\theta}\), excluding \(-c^2/u\le\lambda<0\). Formula (3) gives \(D(t)\le n^{100\theta}\). If \(\lambda>0\), then \(k^2\ge n^{0.39-80\theta}>n^{0.38}\). If also \(\lambda\ne c\), use the two identities for \(t/k\) and \(1/k^2\) to obtain
\[
 D(t/k)\le n^{300\theta},\qquad D(1/k^2)\le n^{1000\theta}.
\]
For the first, the numerator costs at most \((10+100+80+1)\theta\) in the exponent, and the denominator costs \((6+87)\theta\). For the second the corresponding bounds are \((6+80+600)\theta\) and \(174\theta\). This contradicts \(D(1/k^2)\ge k^2>n^{0.38}\).

In the classification table, \(t\ge n^{0.19}\) by (3). Since \(n=ud/2\) and \(n^{-6\theta}\le c<2\), the explicit powers of \(t\) give
\[
 n^{0.49}\le u\le n^{0.51}\quad\text{in A},\qquad n^{0.39}\le u\le n^{0.41}\quad\text{in B}.
\]
For instance \(n\asymp ct^4\) in A and \(n\asymp ct^5\) in B, with \(u\asymp ct^2\) in both cases. Hence only A could be positive immediately after a positive step. For the equations excluding R followed by A and A followed by A, we have \(H(c')\le m^{6\theta}\le n^{18\theta}\). Clearing \(D(c)D(c')\) leaves integral polynomial coefficients of absolute value at most \(n^{25\theta}\), inconsistent with the size of \(d\) or \(t\) by the rational root theorem.

After the first halving from the state \((m,v,e)\) in (2), its root is at least \(m^{1.48}\) and its gap root is at most \(m^{0.51}\), hence at most the new root to power \(0.35\). The final step after the halving run must therefore be R. Now \(2^h>v/2\ge m^{0.49}/2\) while \(\operatorname{num}(v)\le m^{0.52}\). This again forces \(b=1\). The identical parity contradiction finishes the quantitative proof.

## Scope and reproduction

The obstruction is compatible with the nearby terminating inputs of `OMA.terminating_approximants`. It controls exact height growth along an entire proposed infinite series and makes no assertion about a fixed finite prefix. The surviving possibilities include infinitely many nonsquare ratios or rational square ratios with large reduced denominators. Neither alternative provides a rational input or a proof that every rational terminates.

From the workspace run `wildcard/run.sh` and `python3 wildcard/check.py`. The shell script uses the requested build lock in the supplied upstream checkout. The exact finite checks are independent of the Lean proofs and include both exceptional parameter families.
