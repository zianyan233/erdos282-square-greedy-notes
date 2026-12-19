# OPEN_PARTIAL

**Erdős #282, greedy squares, 19 December 2026.** No counterexample, proof of universal termination, or conditional disproof was obtained. The unresolved step is to bound the number of starting rationals that ever reach a terminal block, with no restriction on its height or on the number of choices.

| Result in this continuation | Scope |
|---|---|
| [Inert-prime cutoff](COUNTING.md) of \(\ell^{127/50}=\ell^{2.54}\), including equality | At most \(\ell^{999/1000+o(1)}\) numerators for denominator \(\ell\equiv3\bmod4\). |
| [Global cutoff](SUPERQUADRATIC.md) of \(Q^{203/100}=Q^{2.03}\), including equality | At most \(Q^{2-1/20000+o(1)}\) reduced inputs of denominator at most \(Q\), across both full windows. |
| [Short stops](COUNTING.md) | \(O_C(b^{33/100})\) numerators for three reciprocal squares on a shifted grid. A uniform bound for \(k\ge3\) has saving exponent \((67/100)(2/3)^{k-3}\). |
| [Growing time windows](GROWING_WINDOW.md) | For all sufficiently large \(k\), \(O_{C,L}(b^{1-(2/3)^{k-1}})\) numerators for a unit by choice \(k\) or a stop by \(k+1\), uniformly in \(k\) and all integer denominators. |
| [Reachability](REACHABILITY.md) and [late bins](LATE_BINS.md) | Under truncated Vojta, a restriction on the growth of very late finite words and a density-zero conclusion for a length-restricted portion of the far tail. |

The first four rows are unconditional paper arguments. [Lean](proofs/) verifies the fixed-time checkpoint, a growing-time bound with an arbitrarily small multiplicative loss in its saving exponent, both finite cutoff certificates, and auxiliary results. The arithmetic reductions for the two cutoffs, the determinant proof, and the sharp growing-time argument still contain paper steps. The external height comparison was not rebuilt.

[Full report](REPORT_20261219.md) · [Verification log](verify.log) · [Reproduction script](verify.sh)

The pinned upstream checkout and the reference repository were left unchanged. No remote publication was made.
