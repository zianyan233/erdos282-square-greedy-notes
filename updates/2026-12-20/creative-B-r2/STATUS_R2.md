# Round 2 status · Erdos 282, squares

**OPEN_PARTIAL.** No unconditional proof, counterexample, or complete disproof from the external comparators was found. The two final proof filenames were reserved for complete results and have not been created. Nothing was pushed or submitted.

## Main results

* [PairTest.lean](proofs/PairTest.lean) detects exact returns on the strict orbit from `2^-87` by a single divisibility in the two adjacent roots and the earlier product. It bounds the denominator of the paired sum at every miss.
* [OverlapGap.lean](proofs/OverlapGap.lean) derives the integer gap from the two simultaneous divisibilities. At every hit, removing the gcd with the earlier product from each of the two roots must give identical quotients with all prime factors congruent to 1 modulo 4. Eventual failure of this necessary condition would disprove the upstream assertion.
* [The constructed inputs](DISCOVERY_R2.md#3-sharp-examples-for-the-local-tests) realize both gap zero and gap one with the same current root and both gcds. Both pass all three Round 1 conditions and the stronger shared quotient test. The construction varies the input.
* [Reset.lean](r2/recycling/Reset.lean) and [Pair.lean](r2/recycling/Pair.lean) force a large Lab D denominator for every possible completion root at some cut in each sufficiently late triple of **strict** cuts. Lab D's equivalence requires ordinary cuts of the same input. They end at the first hit.
* [ReturnABC.lean](proofs/ReturnABC.lean) proves a Pell reduction for three-term returns and an explicit inequality assuming exactly the integer abc bound in the [pinned comparator](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/EffectiveABC.lean#L59-L69). [Further paper results](r2/comparator/power.md) give an upper exponent of 5/2 plus a vanishing error for the closing root under effective abc, and a strict saving below 5/2 under sharp higher abc and truncated Vojta. [The Diophantine analysis](r2/triple/RESULTS.md) treats the dividing branch and excludes constant and linear u in the stated real polynomial model.

## What remains

The missing implication is eventual avoidance on one trajectory. A bounded number of hits would already suffice by restarting at a rational tail. The exact test reformulates that task. Neither the local congruences nor unbounded strict defects exclude sporadic hits. Even at length three the lower exponent 9/4 leaves a range, and return lengths could grow without bound.

## Audit

The target is `Erdos282.erdos_282.variants.sq` at upstream commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. [verify_r2.sh](verify_r2.sh) rebuilds the reference and Round 1 dependency, compiles all five new modules with the shared Lean lock, and audits all 58 new theorem declarations. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`. No proof placeholders, native evaluation, or added axioms are used. The script checks the type of the abc assumption by definitional equality and replays the finite experiments and the [symbolic identity check](r2/comparator/power_identity.log). The paper arguments are outside the Lean audit.

See [the full discovery note](DISCOVERY_R2.md) and [verification output](verify_r2.log).
