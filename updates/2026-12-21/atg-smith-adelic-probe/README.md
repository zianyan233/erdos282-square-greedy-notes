# Smith factors and square-greedy trajectories

[STATUS.md](STATUS.md) gives the all-prime bounds, the exact cancellation in the whole-word probe, and the remaining gap in the Erdős 282 square variant. [SIEVE.md](SIEVE.md) counts inputs using a common set of primes, allowing arbitrary terminal heights.

The [Lean proofs](proofs/) use Lean 4.33.1 and the upstream Formal Conjectures environment. The [bounded experiments](experiments/probes.py) use Python and python-flint. From this workspace run `./verify.sh > verify.log 2>&1` to rebuild, audit axiom dependencies and replay the checks. The [verification log](verify.log) records the upstream revision, local source hashes and results.
