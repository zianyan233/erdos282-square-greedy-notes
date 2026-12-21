# Reciprocal squares, cubic blocks and rational self-maps

This is a partial classification of possible constructions for
`Erdos282.erdos_282.variants.sq`. The results concern the block and orbit models
below. The general Erdős problem remains open here.

## Two polynomial outputs

Write \(a=\deg N,\ b=\deg U,\ D=\deg G,\ f=\deg P\), with \(R/P\) reduced,
\(P,N,U\ne0\) over \(\mathbb Q\). The identity in Lean is
`SqBlock.Telescope [N,U] R P G 1`, the cleared form of
\[
  R/P-(R/P)\circ G=N^{-2}+U^{-2}.
\]

* [SqOdd.noOddTop](proofs/Odd.lean) excludes **every odd \(f\) with
  \(a+b\le f+2\) when \(D=3\)**. This includes the full odd case one below
  maximality and the next odd case two below maximality.
* [SqOdd.topSquare](proofs/Odd.lean) proves \(P=cS^2\) whenever \(a+b\le f+1\),
  using the reference results for even \(f\).
* [SqMaximalReal.maximalEven](proofs/MaximalReal.lean) forces both output
  degrees even at \(D=3,\ f=a+b\). Neither output has a real zero and the
  real transition is injective.
* [SqExceptional.maximalMod](proofs/Exceptional.lean) further forces
  \(f\equiv 2\pmod4\) at maximality.

These results do not need the degree spacing inequalities. Under the greedy
spacing tests \(a>0,\ 3a\le 2b,\ 3b\le 2Da\), the reference theorem
`SqBlock.two` forces \(D=3, b\le 2a, 2a\le f\le a+b\), with strict lower
bound when \(b=2a\). [SqCross.noThreeFive](proofs/Cross.lean) excludes the
entire output pair \((3,5)\) by combining the reference minimum-degree result
with the new exclusions. [SqSmall.small](proofs/Small.lean) gives the
following list of necessary possibilities for \(a\le4\).

| \(a\) | \(b\) | Remaining \(f\) |
|---:|---:|:---|
| 1 | — | none |
| 2 | 4 | 6 |
| 3 | 6 | 8 |
| 4 | 6 | 8, 10 |
| 4 | 7 | 8, 10 |
| 4 | 8 | 9, 10 |

No existence is asserted for any row. In particular the remaining even
maximal degrees and the submaximal case \((3,6,3,8)\) need further work.

### Odd poles and cancellation

Write \(P=QS^2\) with \(Q\) squarefree. The reference cancellation
identities have a common multiplier \(V\) of degree \(2(a+b-f)\) and
\(VP(G)=P(NU)^2\). For the odd range above, the reference odd-part budget
forces \(\deg Q=1\). Writing \(Q(G)=JL^2\), the triple divisibility estimate
forces \(\deg J=1\). [Fixed.lean](proofs/Fixed.lean) and
[Positive.lean](proofs/Positive.lean) identify the two linear roots.
This step also covers the possible degree-four cancellation with distinct
simple and triple roots.

Indeed \(F=R/P\) is strictly greater than \(F\circ G\) away from poles and
output zeros. The poles positive on both sides form a finite set closed
under real preimages. A real cubic is surjective, so this set is forward
invariant as well. The odd preimage of the unique odd pole is approached
from one side with \(F\circ G\) positive and unbounded. If distinct from
the odd pole, it would be a pole positive on both sides mapping out of
that set. The proof uses inequalities on punctured neighborhoods, retaining
the sign information even at a common zero.

The remaining case has \(Q(G)=a_0 QL^2\) and \(a_0 V=W^2\).
[Contact.lean](proofs/Contact.lean) strips common powers of the outputs
and compares local orders and leading terms. The odd pole has multiplier
one, giving \(g(t)=t(t+1)^2\) in rational affine coordinates. The second
fixed point has multiplier five and order two or four. It uses at least
one zero of the square root of \(V\), leaving at most a further rational
zero. The only rational preimage of the second fixed point is itself.

[Residue.lean](proofs/Residue.lean) proves that the value of \(-QR\) there
is a nonsquare over \(\mathbb Q(i)\). A square would express 24 or 624
as a sum of two rational squares, impossible by descent modulo three.
[Backward.lean](proofs/Backward.lean) starts from a nonreal Gaussian
preimage, takes one odd-degree factor of a deep iterate, and uses the
field norm to preserve the nonsquare. The cleared equations propagate
both the pole and its nonsquare along that branch. Distinct first hitting
times give more roots than the denominator degree.

### Real dynamics at maximality

[RealCubic.lean](proofs/RealCubic.lean) uses the neutral real fixed and
period-two multipliers. After centering, either the transition is
\(t+ct^3\) with \(c>0\), or a rescaling gives
\(-t+rt^2-t^3\), \(0\le r\le1\). For \(r>1\) an explicit real two-cycle
has multiplier greater than one. The transition is injective, so it
permutes the finite set of real poles. The numerator equation then
precludes real output zeros.

[Dynamics.lean](proofs/Dynamics.lean) factors the second iterate minus
the identity. Its sign away from the center forces the center to be the
only real pole. [Local.lean](proofs/Local.lean) compares the leading
terms of the second-iterate equation. For \(4\mid f\), the square root
of the denominator has even degree and hence even order at the center.
The pole must have order four and the rescaled flip must have \(r=1\).
The inflection point and its image recover the center over \(\mathbb Q\).
The leading term and descent modulo three give a nonsquare over
\(\mathbb Q(\sqrt{-3})\), so the same finite backward argument excludes
this exceptional flip.

## Rational self-maps and arbitrarily many outputs

The entry point is [SqReduction.classification](proofs/Reduction.lean).
The orbit has rational parameters \(x_i\), transition \(G/H\) of projective
degree \(D=\max(\deg G,\deg H)\), and \(h>0\) output functions evaluated at
each parameter. [SqMulti.Emits](proofs/Multi.lean) requires a reduced
rational function for each phase \(n_{hi+j}\).
[SqHeights.Greedy](proofs/Heights.lean) assumes strictly increasing natural
roots \(n_k\ge2\), positive rational remainders \(r_k\),
\(r_k(n_k-1)^2<1\), and \(r_{k+1}=r_k-n_k^{-2}\).
The tail \(F=R/P\) satisfies
\[
 F(x_i)-F(x_{i+1})=\sum_{0\le j<h}n_{hi+j}^{-2}.
\]
The tail may differ from \(r_{hi}\) by a constant. All representations
use the reference `SqHeight.Represents`, with coprimality and pointwise
cleared equalities. No orbit injectivity assumption is needed here.

**Strict degree bounds.** One has
\[
  3^h\le 2^hD,\qquad D<2^h.
\]
This rules out a single output, forces \(D=3\) for two outputs and
\(4\le D\le7\) for three. [SqBudget.block](proofs/Budget.lean) also gives
\(2a_0\le f\) and \((D-1)f\le2\sum_{j<h} a_j\), where \(a_j\) are phase
degrees, \(f=\max(\deg R,\deg P)\). Its hypotheses use the growth bounds
`Rate`, supplied by [SqRates.ofRep](proofs/Rates.lean) for each output.
[SqBudget.two](proofs/Budget.lean) gives \(3a\le2b, b\le2a,
2a\le f\le a+b\) in both rational cases.

For the strict upper bound, equality or excess would force uniform
quadratic growth from below at every remainder step, since the upper
bound is quadratic and the block length is fixed. The positive gaps
\(n_i^2-1/r_i\) would have bounded height. A recurring adjacent pair
\(0<k\le l\) in a single phase yields the rational function identity
\(kY^2=X^4-kX^2+kl\), including across the end of a block.
[Quartic.lean](proofs/Quartic.lean) excludes this by a polynomial
Wronskian degree argument.

**Accumulation.** [SqAccumulation.existsCluster](proofs/Accumulation.lean)
gives a real convergent subsequence or one tending to infinity in absolute
value. `SqAccumulation.common` makes every such limit a pole of every phase.
At a finite limit the proof takes the limit of the numerator divided by
the output, which tends to zero. At infinity it first reverses both
polynomials at the common projective degree. `SqAccumulation.rational`
gives a polynomial block whenever even one cluster point is rational
or infinity.

**Pole classification.** The following two alternatives account for
all the orbits in the theorem.

1. One chart \(z=x\) or \(z=1/(x-c)\) with rational \(c\) makes the
   transition and all integral outputs polynomial. The theorem includes
   a genuine cleared polynomial telescope of length \(h\), preserving the
   degrees of the transition, reduced tail and each output.
2. All nonconstant integral outputs have even projective degree \(2m\)
   and denominator a nonzero scalar times \(Q^m\) for the same irreducible
   rational quadratic \(Q\). The roots \(a,b\) of \(Q\) are real and distinct.
   In the coordinate \(z=(x-a)/(x-b)\) the transition is \(c z^D\) or
   \(c z^{-D}\). [SqSplit.PowerPair](proofs/Split.lean) gives polynomial
   identities before taking quotients. This case is restricted, and its
   impossibility for greedy orbits is still open here.

[Projective.lean](proofs/Projective.lean) homogenizes every denominator
to its projective degree at primitive inputs. The resulting nonzero
values range over a finite set. Equal-weight forms are proportional by
an infinite fiber argument. [Pull.lean](proofs/Pull.lean) pulls these
forms back through the transition. Each irreducible factor \(Q\) must
satisfy \(Q^{D-1}\mid\operatorname{Wr}(H,G)\), forcing degree at most two.
[Charts.lean](proofs/Charts.lean) proves the simultaneous reduction if
even one output has a pole at infinity or a finite rational pole. At a
finite pole it proves \(G-cH=\lambda(X-c)^D\). These statements apply
to arbitrary injective rational orbits with integral outputs. The real
splitting uses boundedness of the quadratic form and the impossibility
of bounded input denominators in the quadratic case.

[Transfer.lean](proofs/Transfer.lean) applies the cubic exclusions to
two-output orbits with at least one odd projective output degree.
[SqSmall.rational](proofs/Small.lean) shows \(a\ge2\), \(a=2\Rightarrow
b=4\), \(a=3\Rightarrow(b,f)=(6,8)\) and \((a,b)=(4,7)\Rightarrow
f\in\{8,10\}\) without a pole-location assumption.

## Reproduction

Run `./verify.sh > verify.log 2>&1` from this directory. The script uses the
provided reference objects in `.olean_cache/` for `Adjacent`, `Orbit`,
`ThreeFive` and their dependencies, and records source and object hashes.
It assembles every local Lean source in dependency order for one locked
Lean invocation with warnings treated as errors. It checks the complete
list of local theorem and lemma names against the axiom output, allowing
only `propext`, `Classical.choice`, and `Quot.sound`. See [verify.log](verify.log).

The recorded run passed all 142 local theorem audits in 25 Lean files
with zero warnings. The axiom union was exactly the three standard
axioms above. The audit uses the supplied reference objects and checks
the new sources together, with no cached local proof modules.
