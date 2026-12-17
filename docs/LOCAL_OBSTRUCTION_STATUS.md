# OPEN_PARTIAL

The exact target `Erdos282.erdos_282.variants.sq` remains unresolved. There is no declaration of `OMA.solution` or `OMA.disproof` and no reduction file. [The Lean development](proofs/partial_progress.lean) imports the specified upstream module and uses its recursion. In this report, index 0 denotes the remainder after the first subtraction.

## Main finding

[OMA.terminating_approximants](proofs/partial_progress.lean#L691) applies to every admissible rational `x` whose remainder at index `N` is positive. For any positive rational tolerance and positive integer modulus, there is a **strictly smaller terminating rational** `y` in the same window, within that tolerance, with all of the following properties.

- The choices through index `N` agree. Lean expresses this by equality of all cumulative sums through that index. The remainder for `y` at `N` is still positive.
- The reduced numerators and denominators of the inputs and of every remainder through `N` agree modulo the chosen modulus.
- The reduced denominators for `y` are those for `x` multiplied by a single positive square, the same for the input and all those remainders.

Thus a positive finite prefix, these residue data, and the primes occurring to odd exponent in those denominators cannot by themselves certify nontermination. This leaves open an invariant that uses additional information or controls the entire infinite trajectory.

The proof uses [convergence to zero](proofs/partial_progress.lean#L227), [stability under a small decrease of the input](proofs/partial_progress.lean#L354), and [a terminating replacement tail](proofs/partial_progress.lean#L524). For a tail written as `c/B²`, the construction picks `c` sufficiently separated roots `B u` with `u` congruent to 1 modulo a growing multiple of `B²`. It maintains coprimality so the desired congruences survive reduction.

## Further verified results

- [OMA.fast_departure](proofs/partial_progress.lean#L1212) treats the admissible input `1/(4^L−1)` for every `L ≥ 2`. The first `L+3` remainders are positive unit fractions. The next reduced numerator exceeds `2^(2 L 2^L)`. That remainder cannot be a sum of three rational squares, so the first `L+7` subtractions all leave nonzero remainders.
- [OMA.two_square_departure](proofs/partial_progress.lean#L1107) gives, for every `L ≥ 0`, an input `1/(20m²) = 1/(5m)² + 1/(10m)²` with `20m² < 81·16^L`. Its first `L+2` remainders are positive unit fractions, followed at index `L+2` by a remainder with exact reduced numerator `(4n²−3n+1)/2` for an integer `n ≥ 9`. This extends the finite-prefix construction in [aiXiv 2612.01050](https://aixiv.online/abs/2612.01050).
- [OMA.greedy_terminal_overlap](proofs/partial_progress.lean#L1390) gives a necessary condition when the positive remainder `a/M²` is strictly between `1/H²` and `1/(H−1)²`, `H ≥ 4`, all roots from `H` on are available, and two more steps finish. The final root `K > H` satisfies `2K⁴ ≤ gcd(K,M)⁴ (K²+H²)`. With minimal square denominator, `a` can replace 2. [Unbounded Pell examples](proofs/partial_progress.lean#L1461) attain equality for the coefficient 2. This sharpens an overlap observation in the [prior problem notes](https://lefttosolve.com/p/Erdos282.erdos_282.variants.sq/agent.txt).

## Exact barrier

At positive input the reciprocal test excludes the square 0. The tail estimate proves that the remainders tend to zero throughout the two intervals. No positive limiting remainder can serve as a counterexample. A disproof still needs **one fixed admissible rational** with nonzero remainders at every index. The explicit lower bounds above use different inputs as the length grows. The terminal inequality supplies no proof that a fixed orbit avoids every possible last pair. A proof in the other direction would have to establish finite termination for every admissible rational.

## Verification

Both Lean runs exited successfully without warnings. All 51 theorem audits use only `propext`, `Classical.choice`, and `Quot.sound` or a subset.

The upstream source matches commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. [verify.log](verify.log) records the Lean version, source hash, compiler output and axiom audit. The audit uses a temporary copy with `#check type_of% @Erdos282.erdos_282.variants.sq` and `#print axioms` for each theorem. No upstream open statement is used as a proof.

```bash
cd $FORMAL_CONJECTURES_DIR
src=./proofs/partial_progress.lean
flock /tmp/math-sprint-lean-build.lock lake env lean "$src"

audit=$(mktemp /tmp/erdos282sq-audit-XXXXXXXX.lean)
cat "$src" > "$audit"
echo '#check type_of% @Erdos282.erdos_282.variants.sq' >> "$audit"
awk '/^theorem / {print "#print axioms OMA." $2} /^private theorem / {print "#print axioms OMA." $3}' "$src" >> "$audit"
flock /tmp/math-sprint-lean-build.lock lake env lean "$audit"
rm -f "$audit"
```
