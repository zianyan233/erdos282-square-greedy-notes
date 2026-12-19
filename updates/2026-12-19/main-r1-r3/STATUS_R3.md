# Erdős 282 · Greedy reciprocal squares · Round 3

**OPEN_PARTIAL** · 19 December 2026

No nonterminating rational or complete conditional disproof was established. The strongest advances concern **which late words can be reached**.

* **Unconditional, on paper.** The [prime recurrence argument](R3_CASCADE.md) iterates at every sufficiently late positive step. It reaches back at most ten steps, with prime powers of log weight at least \(0.23\) times the earlier root's log forced to recur later if the word terminates. No bounded set of primes can support all these recurrences on arbitrarily long intervals.
* **Under truncated Vojta, on paper.** [Frequent short returns force linear codimension](R3_LOCAL.md). For any fixed \(D\), if a positive fraction of positions have substantial prime mass returning within \(D\) steps, the admissible lists of roots lose a positive fraction of their algebraic dimension. The alternative allows most prime mass to wait arbitrarily long.
* **Under the same hypothesis.** [Separation over the past](R3_SEPARATION.md) and [the fourth-root argument](R3_FOUR.md) give finite triangular algebraic constraints on **all four final roots** of sufficiently late stops, conditional on the earlier roots and the incoming fraction at a fixed cut. A jump above exponent \(5/3\) forces two nearby dependencies even without a terminal identity.
* [Unit-fraction orbits](R3_EXPLICIT.md) and [the period endpoint](R3_CONDITIONAL.md) give further restrictions. The comparator hypotheses are specified separately.

[Full report](REPORT_20261219_R3.md) · [Rebuild script](verify_r3.sh) · [Verification log](verify_r3.log)

The pinned Lean build passed **101 theorem audits in 22 modules**, including 12 new theorems. The new modules verify [unit-step arithmetic](proofs/R3Explicit.lean) and [the scaled polynomial obstruction](proofs/R3Scale.lean). All audits use only the allowed standard axioms or none. No external comparator was imported. The geometric reductions and asymptotic counts are outside this Lean verification.

The remaining gap is an upper bound on **distinct starting numerators** at unbounded depth. One starting rational may support many recurrence chains, and the earlier lists in the algebraic constraints are still unrestricted. No disproof file, push or pull request was made.
