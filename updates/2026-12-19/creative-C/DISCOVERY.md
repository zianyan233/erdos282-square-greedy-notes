# Greedy reciprocal squares across all depths

**Outcome.** The search did not establish `OMA.disproof`. The strongest
structural result is a uniform bound on the number of times a rational
square gap can depart from exact halving while its denominator stays
small. A separate all-depth count isolates the prime data that a
hypothetical universal termination theorem would have to produce.

## What would settle the target

In the [upstream definition](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/282.lean)
the remainder at index 0 is the result of the **first** subtraction.
There is no odd-denominator condition on the square variant. Zero
persists. It suffices to find a single rational with positive remainders
forever in the lower window. In fact any counterexample in the upper
window first loses the term 1, which is unaffordable thereafter.

One concrete counting goal, for a prime \(\ell>25\), is
\[
  \#\{1\le a\le\lfloor\ell/25\rfloor:
           a/\ell\text{ terminates}\}<\lfloor\ell/25\rfloor.
\]
This interval ensures that the first selected root is at least 5.
For roots this large the difference between consecutive reciprocal
squares \((n-1)^{-2}-n^{-2}\) is less than both \(4/n^3\) and
\((n+1)^{-2}\). Thus every later choice is the ordinary ceiling
\(n=\lceil1/\sqrt r\rceil\) on the incoming remainder \(r\), until
termination. No final-root cutoff occurs in this goal.

The [earlier approximation theorem](sq-repo/lean/LocalObstructions.lean#L691)
allows the denominator to vary. It reproduces any positive finite
prefix with a nearby terminating input, preserving specified congruences
and multiplying the relevant denominators by a common square. The
fixed-denominator quantifier in the displayed count matters.

## 1. The all-depth count

For a fixed input denominator \(b\), erase every selected root coprime
to \(b\). Even the **sum** of the remaining reciprocal squares separates
all starting numerators in \([0,b)\). Indeed a difference coming from
erased terms has denominator coprime to \(b\). If it is also of the
form \((a-a')/b\), it is an integer of absolute value less than one.
[Visible.lean](proofs/analytic/Visible.lean) proves this with arbitrary
stopping times for the upstream algorithm.

Two ways to exploit the projection give different restrictions.

* In the [Dirichlet argument](proofs/analytic/moment.md), fix a prime
  power \(\ell^f\parallel b\). Keep the local cofactor residues, grouping
  repetitions, and reserve one root with maximal valuation \(E\).
  Its cofactor modulo \(\ell^{2E-f}\) has at most four possibilities
  from the other terms. The remaining digits have a separate cost.
  With the precise product cost \(H_S\) in the proof, and
  \(D=\prod_{\ell\in S}\ell^f\), the global moment satisfies
  \[
     \sum_{0<a<b,\ (a,b)=1} H_S(a/b)^{-s}
       \le (b/D)K_s^{|S|}\qquad(s>1).
  \]
  Using every denominator prime, the count at cost at most
  \(b^\theta\) is \(b^{\theta+o(1)}\) for fixed \(\theta\ge0\).
  The same bound holds even if nongreedy finite words are allowed.
  A family of genuine greedy endings realizes all nonzero local target
  digits when the prime is 1 modulo 4 and the rest of the denominator
  varies.
* In the [generating-function argument](proofs/analytic/entropy.md),
  let \(P=\lceil\log b\rceil\) and
  \(V=\exp((\log\log b)^{1/3})\). Count inputs in \((0,1/25]\)
  for which every retained root is at most \(\exp(VP)\) and the
  product of their parts supported on primes above \(P\) outside
  \(b\) is at most \(b^\theta\). The count is again
  \(b^{\theta+o(1)}\). All erased roots, including the last root if
  erased, have unrestricted size. In the smooth case a matching
  logarithmic order is attained along a family of denominators.

For any fixed \(0<\epsilon<1\), taking \(\theta=1-\epsilon\)
gives a density-zero class at a large prime. Universal termination
would force almost all these inputs to have high cost. There is no
contradiction without control of that remaining class.

### Why a direct sum over inverse edges fails for common weights

A terminating word goes from \(x\) to \(y=x-1/n^2\) and eventually
to a one-term value \(1/M^2\). One might hope to sum weights of
all inverse images relative to the weight of \(y\) and then sum over
\(M\). The [inverse-edge argument](proofs/analytic/transfer.md)
rules out even a uniform single-edge bound \(W(x)\le C W(y)\)
together with summability on one-term values for two broad families.
One allows arbitrary positive local factors on additive prime classes.
The other allows an arbitrary positive function of the entire denominator
times a real power of the input.

The latter obstruction uses finite Fourier inversion to build strict
greedy words with denominators \(B^2\) and \((Bn)^2\) across one step,
where \(B\) is a product of powers of consecutive primes and \(n\)
is a power of the next prime. Many denominator changes can branch from
the same \(B\). The remainders on two incident edges need not agree.
This distinction prevents the branching construction from producing an
infinite orbit.

For \(W(x)=f(\operatorname{num}x)/\operatorname{den}(x)^s\),
\(s>0,f(2)>0\), [PellWeight.lean](proofs/analytic/PellWeight.lean)
checks the failure of a uniform ratio on two-term words alone.
If \(u^2+1=2n^2\), the word from \(2/u^2\) has roots \(n,nu\).
For positive \(f(1)\) the ratio grows as \(n^{2s}f(2)/f(1)\).

## 2. A uniform restriction on square gaps

Let \(r_i\) be the remainder just before subtracting \(1/n_i^2\)
and \(s_i=n_i^2-1/r_i\). For any positive transition,
\[
                   s_i=n_i^2 r_{i+1}/r_i .
\]
So \(s_i\) is a rational square precisely when the two remainders
are in the same rational square class.

**Paper theorem.** There are absolute \(\delta>0,L<\infty\).
In a consecutive block of ordinary positive steps with
\(s_i=(p_i/q_i)^2\) in lowest terms and \(q_i\le n_i^\delta\),
at most \(L\) transitions fail to halve the positive gap root
\(p_i/q_i\). A halving must start with an even integer. Hence in an
infinite trajectory eventually in one square class, the reduced
numerator of \(r_i\) exceeds \(n_i^{2\delta}\) infinitely often.
No explicit values of the constants are claimed.

The [integral proof](proofs/OddGapPolynomial.md) first removes a
truncated Vojta assumption from the [two-surface approach](proofs/contrarian/odd-resets.md).
The [rational proof](proofs/RationalGapPolynomial.md) allows the
coefficients and denominators in the recurrence to vary with the
input. Three features explain how the argument avoids a height cutoff.

1. At a nonhalving, the next gap root grows substantially. A
   divisibility also bounds it in terms of the current gap root, apart
   from an exceptional case handled separately. Far inside a hypothetical
   long block there is at most one halving between nonhalvings. After
   retaining just the nonhalvings, successive log ratios tend to
   \(3/2\) or \(5/2\).
2. A fixed algebraic dependence of the first two retained coordinates
   would put them in a finite extension of a one-variable function
   field. Moving backwards uses only square roots, whereas the normalized
   growth rates have unbounded odd denominators. This proves independence.
   Moving forwards, a second degree function shows that each additional
   coordinate doubles the field degree.
3. On 32 forward transitions a list of monomials is too large to remain
   independent after imposing the recurrence and two final congruences.
   A nonzero combination evaluates to a multiple of the twentieth
   power of the last numerator. If that numerator grows like
   \(V^{G+o(1)}\), the combination is at most \(V^{19G+o(1)}\)
   in absolute value. Independence prevents zero. The number 32 is
   used inside the contradiction and gives no numerical bound on a real
   trajectory.

[UnitRuns.lean](proofs/UnitRuns.lean) proves an explicit related
statement directly about the upstream recursion. Start at
\(1/(n^2-u^2)\), where \(4\mid u>0\) and \(u^2+1<2n\), with every
square from \(n^2\) upward available and no nonsquares available.
Some reduced numerator exceeds one among the first \(v_2(u)+3\)
outputs. The later gaps need not be squares. This is a departure from
unit fractions. It says nothing about later returns to unit fractions.

## 3. Direct construction, geometry and ATG

* A proposed infinite expansion repeats one to three Laurent polynomial
  outputs on \(t\mapsto a t^{\pm D}\). Each output has equal pole orders
  at zero and infinity, the first order is one, and the orders satisfy
  the greedy growth inequalities. [The pole argument](proofs/LaurentBlocks.md)
  precludes a rational telescoping function in that class. Nonreal
  preimages of the real poles force inversion symmetry of the last
  output. In the final three-output case an exact identity already
  spends the entire candidate remainder on the first two outputs.
* [The geometric audit](proofs/atg/Geometry.md) gives the positive sum
  graph in a torus defect one. Its proper optimal loci miss positive
  words. A compactification marking just the poles has no positive
  log pluricanonical sections. The note also examines effective Vojta,
  Schanuel, the period comparison and restrictions on monomial covers.
  These results concern the particular encodings tested. They do not
  exclude other embeddings.
* [The spectral calculation](proofs/atg/Spectral.md) places the
  normalized terms \(t_i=1/(r n_i^2)\) on disjoint frequency intervals
  with variable orders. Greedy separation gives determinant bounds for
  the marks. The full tested inequality follows elementarily on
  \([1,1.01]\) for the two flags, and for the specified three-flag
  profiles with \(B\le1/4\). The proof still works after removing the
  sum identity. It therefore cannot identify an impossible terminating
  word in that range. A wider three-flag test is a different question.

## 4. Verification boundary

[The replay log](verify.log) reports individual axiom dependencies.
[The audit script](audit/lean.py) appends inspection commands to an
isolated copy of each Lean source. Only the pinned upstream module is
imported. The following files complement the direct recursion results.

| Lean file | What Lean checks | Additional paper input |
| --- | --- | --- |
| [RationalGap](proofs/RationalGap.lean) | Local reciprocal identity, divisibility, halving | Asymptotic bounds and subsequences |
| [ValueGroup](proofs/ValueGroup.lean) | Independence from distinct degree classes, quadratic descent and the odd denominator contradiction | Construction of the limiting degree and the tower |
| [PolynomialGap](proofs/PolynomialGap.lean) | Dimensions for all 33 counts of intervening halvings, size budget, integer kernel and contradiction for a fixed reduction matrix | Quotient division, the actual monomials, forward independence and varying coefficients |
| [DegreeEscape](proofs/contrarian/DegreeEscape.lean) | Degree arithmetic and the two surface equations | Geometry in the conditional proof |

The exact replays include 104,288 rational starting gaps, 3,074 positive
rational-square triples, 8,471 local residue records, 14 prescribed
denominator changes and 256,340 stable spectral mass lists. There were
60 negative rounding coefficients in the small rational pairs. This is
why the sign in the rational proof is asserted only in the asymptotic
small-denominator regime. The replays do not establish the paper theorems.

**Remaining gap.** Arbitrarily late termination of an input outside the
controlled prime data and square-gap classes is still possible under all
the results here. The fixed-denominator projection is injective, but
its image may still be as large as the full input set. No argument in
this lab rules out that possibility for even one required denominator.
