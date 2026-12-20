# Erdős 282, reciprocal squares · Lab B

**Open. Conditional disproof verified in Lean 4.** I found neither an unconditional `OMA.disproof` nor an `OMA.solution`. No rational here has been proved to run forever.

## Main result

[DISCOVERY.md](DISCOVERY.md) gives the proof and the remaining gap. Starting at \(r_0=2^{-87}\), set
\[
 n_i=1+\lfloor r_i^{-1/2}\rfloor,\qquad r_{i+1}=r_i-n_i^{-2},
 \qquad g_i=\gcd(n_i,n_{i+1}-1).
\]
Strict rounding keeps this auxiliary sequence positive even at an ordinary stopping point.

* If \(g_i^5\le n_i\) **eventually**, [disproof_of_eventual_gcd](proofs/StrictOrbit.lean#L296) refutes the exact upstream statement using a rational tail.
* If it holds **at every index**, [seed_positive](proofs/StrictOrbit.lean#L327) proves the original input has positive upstream remainders at all times.
* With \(M_i=2^{44}\prod_{j<i}n_j\) and \(h_i=\gcd(n_i,M_i)\), [disproof_of_overlap](proofs/StrictOrbit.lean#L401) gives another sufficient hypothesis, \(h_i g_i<n_i\) eventually.
* [frequent_overlap](proofs/StrictOrbit.lean#L411) shows that universal termination forces \(n_i<4\cdot16^i g_i^4\), \(n_{i+1}-1\mid M_{i+1}\) and \(n_i\mid h_i g_i\) together at infinitely many indices.

**Both eventual bounds remain unproved.** The [exact computation](experiments/strict.log) checks 30 adjacent pairs and finds \(\max g_i=22\) and \(\max h_i g_i=15{,}821\). [METRIC.md](METRIC.md) explains why a real-variable argument about exceptional sets cannot by itself certify this rational.

## Other findings

| Scope | Result |
|---|---|
| Lean | [Pell extensions](quadratic/FINDINGS.md) preserve one specified shift's entire squareclass along with the earlier terminating-approximation guarantees. |
| Lean | [Integral gap roots](wildcard/HalfIntegral.lean) cannot satisfy the additional divisibility condition forever. [The variable-denominator extension](wildcard/DISCOVERY.md) is on paper. |
| Paper | [Three positive remainders](THREE_STATES.md) isolate \(19/36\) by a product squareclass test. The next triple fails it. |
| Paper | [Periodic cluster exchanges](inverse/CLUSTER.md) and [cubic substitutions](inverse/FROBENIUS.md) exclude several infinite series constructions by transcendence or failure of telescoping. |
| Exact finite checks | [GMP transfers and controls](quadratic/orbits.csv), [formal extraction](inverse/FORMAL.md), [cluster roots](inverse/cluster.log) and [endpoint certificates](experiments/endpoint.log) are reproducible. The longest certificate exceeds \(10^{128}\) positive steps. |

## Verification

Run `./verify.sh > verify.log 2>&1` from this directory. [The verification log](verify.log) records a successful run with Lean 4.33.1, Python 3.12.3, python-flint 0.9.0 and gmpy2 2.3.2. [The script](verify.sh) uses `flock /tmp/math-sprint-lean-build.lock lake env lean` in the pinned checkout. It compiles two reference modules and four new modules in a temporary directory, then replays all eight Python checks.

All **55** new Lean theorem audits passed. The allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`. There are zero `sorry` and zero `native_decide` in the checked proof sources. The upstream open statement supplies only its type. The verification does not certify the paper arguments or discharge the infinite gcd hypothesis.

* The upstream commit is `9097e2f90e66d2f6244209cb1c07f7120d17ec53` in `$FORMAL_CONJECTURES_DIR`.
* The square reference is `3bf1b7de32fa44d5716ebda65326b113a971d9bf` via `./sq-repo`.
* Work stayed local. No push or pull request was made.
