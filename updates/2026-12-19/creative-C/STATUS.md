# Lab C status

**OPEN_PARTIAL. No proof of `OMA.disproof` was obtained.**

The [pinned target](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/282.lean)
is `Erdos282.erdos_282.variants.sq`. A disproof needs one rational in
\([0,\pi^2/6-1)\cup[1,\pi^2/6)\) whose least-unused-square remainders
are not eventually zero. This work gives neither such an input nor a
count proving that one must exist. It also gives no proof of universal
termination.

## Main results

* [Square gaps](proofs/OddGapPolynomial.md) have an unconditional paper
  bound on the number of odd gap roots in any consecutive integral
  square-gap run. [The rational extension](proofs/RationalGapPolynomial.md)
  counts departures from halving when the gap roots have small reduced
  denominators. The bound is independent of the starting rational.
  An orbit can leave this class and still terminate.
* [The Dirichlet moment](proofs/analytic/moment.md) and
  [the generating function](proofs/analytic/entropy.md) bound restricted
  counts over all depths. The number of inputs with large residue costs
  remains uncontrolled. [Inverse steps](proofs/analytic/transfer.md)
  give counterexamples to several proposed weight inequalities.
* [The spectral test](proofs/atg/Spectral.md) allows intervals and orders
  varying across a whole word. The tested inequality is automatic in the
  specified ranges. [The geometric audit](proofs/atg/Geometry.md) and
  [the Laurent construction](proofs/LaurentBlocks.md) identify further
  restrictions on those approaches.

[DISCOVERY.md](DISCOVERY.md) explains the arguments, their logical scope
and the remaining obstruction.

## Verification

Run `./verify.sh > verify.log 2>&1` in this directory.
The [log](verify.log) covers 47 Lean theorems in seven files and six
exact Python replays. The audit uses the requested lock and Lean 4.33.1,
checks the project commit and target file, and inspects the target type.
No local Lean proof uses a placeholder, a new axiom or native evaluation.
The reported dependencies are subsets of `propext`, `Classical.choice`
and `Quot.sound`.

The upstream open declaration is inspected only for its type. In
particular the audit does not certify a disproof. The limiting argument,
polynomial quotient construction, full analytic estimates, geometry and
spectral comparisons remain on paper. No upstream edits, push or pull
request were made.
