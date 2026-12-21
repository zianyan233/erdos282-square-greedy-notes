# Erdős 282, square denominators

**Conditional disproofs and unconditional local obstructions.** The forward reachability problem remains open. The Lean results do not establish a disproof from ordinary three-term ABC or from truncated Vojta alone.

The shortest entry point is [the window theorem](proofs/Window.lean). For the strict orbit of \(2^{-87}\), a sufficient condition is that at every sufficiently late endpoint **some** shifted window of at least five roots has
\[
                         S^7 \le C R^8.
\]
Here \(L\) is the window lcm, \(S=\sum (L/n)^2\), and \(R=\operatorname{rad}(LS)\). The final root in each window is decreased by one. The constant is uniform. The window can change with the endpoint. The same implication holds for \(1/p\) with prime \(p\ge31\). This growth bound is an open hypothesis.

[The report](REPORT.md) gives the general exponent, a version allowing exceptions, the exact three-term radical loss, the sparse-family calculation, and the scope of the rational Witt-vector results.

| Lean entry point | Result |
|---|---|
| [SqWindow.simultaneous_failure](proofs/Window.lean) | A late boundary forces the radical inequality to fail simultaneously at every sufficiently long window ending there. |
| [SqPair.disproof_of_exceptional_saving](proofs/Pair.lean) | Three-term ABC plus fixed-length higher ABC and an extra arithmetic saving on exceptional points imply the negation of the upstream proposition. |
| [SqPellWitness.passing_gates](proofs/PellWitness.lean) | Arbitrarily large Pell parameters pass the local hit tests on separate seeds. |
| [SqSparse.forced and disproof_of_sparse](proofs/Sparse.lean) | A stronger growth constraint for the Pell pair and an alternative disproof under a uniform radical hypothesis. |
| [SqWitt.local_test](proofs/Witt.lean) | Exact two-digit test with the carry and an equality in the length-two Witt ring. |
| [SqSpectral.spectral](proofs/Spectral.lean) | Upper and lower bounds for the rational isolated score. |
| [SqWronskian.pair_height](proofs/Wronskian.lean) | Divisibility and separation of logarithmic derivatives, with partial denominator cancellation. |
| [SqCertificate.upstream](proofs/Upstream.lean) | Tests on the amount spent by any time in the original recursion. The same file proves stopping and isolated-pair versions. |

## Reproduce

Run from this directory with the supplied reference links, the pinned formal-conjectures checkout, Lean, Python and python-flint available.

```bash
./verify.sh > verify.log 2>&1
```

The script rebuilds in a temporary directory here, serializes Lean under the shared lock, treats warnings as errors, and runs a generated dependency audit on declarations in all checked modules. [The exact arithmetic checks](experiments/check.py) are separate from the proofs. See [verify.log](verify.log) for the output.
