# Erdős 282 · Greedy reciprocal squares

**Latest results** · [First-cut denominator bounds, all-height count, and verified lengths 53 and 41](STATUS_BURN.md) · [Current verification log](verify_burn.log)

## Earlier synthesis

**OPEN_PARTIAL · 19 December 2026.** Neither `OMA.disproof` nor a conditional disproof was obtained. The three-copy law is proved. Repayment need not introduce any fresh inert prime, even when many old records are paid together after an arbitrary delay.

[Full synthesis and audit](SYNTHESIS_REPORT.md) · [Lean guide](LEAN.md) · [Rebuild script](verify.sh) · [Verification log](verify.log)

| Result | Evidence |
|---|---|
| All-cut product law, higher-power reset, last two cuts and transfer to the upstream greedy recursion | [InertDebt](proofs/InertDebt.lean), [GreedyDebt](proofs/GreedyDebt.lean) |
| Shared split quotient, stronger terminal gate and remainder-dependent multiplicities | [DebtOverlap](proofs/DebtOverlap.lean), [DebtGate](proofs/DebtGate.lean), [ResidueDebt](proofs/ResidueDebt.lean), [DebtBridge](proofs/DebtBridge.lean), [Dyadic](proofs/Dyadic.lean) |
| For every fixed \(x<177147/41336\) with \(x>0\), a positive fraction in \([1/20,1/12]\) have last root \(>q^x\) or never stop, for almost all inert primes \(q\) | [Paper count](DISCLOSURE.md) with [Lean inequalities](proofs/Disclosure.lean) |
| For those inputs, if a finite word's last \(q\)-multiple is \(\le q^x\), a marked debt product \(>q^{1.227}\) divides the later roots' product | [Paper consequence](DISCLOSURE.md#6-what-survives-the-last-multiple-of-the-input-prime) and [Lean divisibility](proofs/Passage.lean) |
| Restricted all-height count \(q^{c/3+o(1)}\) for outside product \(\le q^c\), endpoint coefficient \(1/2\), and genuine examples with delayed simultaneous repayment | [Counting arguments and hypotheses](COUNTING.md), [checks](counting/check.log) |
| Exact positive replays of 41 and 30 steps for \(1/2\) and \(2^{-87}\). Any finite lengths are at least 45 and 33 respectively | [Orbit report](ORBITS.md), [half ledger](orbits/half.csv), [power ledger](orbits/power87.csv) |

The paired ledger is exact throughout. The solitary ledger is completely factored through cuts 16 and 5, with certified divisors and bit-length bounds thereafter. The counting estimates do not cover unrestricted prime growth at unbounded terminal height. The strict-orbit tests do not exclude all later hits.

**Verified locally.** All 73 theorems in 10 Lean modules passed the standard-axiom audit on commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, with zero `sorry` and zero `native_decide` in the local proofs. The finite Python checks and exact orbit replays passed. Asymptotics and nontermination are outside the Lean audit. No push or pull request was made.
