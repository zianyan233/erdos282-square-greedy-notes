# Verification manifest

**OPEN_PARTIAL.** The accompanying [research update](README.md) contains paper-level proofs for the particular square-greedy scaffold. This package contains no new Lean source or Lean certification. Existing formalizations elsewhere in the repository are unaffected.

All six scripts are standalone JavaScript using exact BigInt arithmetic. From this directory, a modern Node.js installation can run each script separately, for example:

```sh
node verification/weighted-loss.js
sha256sum -c SHA256SUMS
```

The archived copies were re-read and executed in JavaScript with the following assertion counts. Some comparison fixtures are deliberately reused across scripts.

| Script | Exact assertions | Scope |
|---|---:|---|
| [core-block.js](verification/core-block.js) | 1082 | Literal-core carry formulas, signed residue cases and finite native stubs |
| [two-growing-old.js](verification/two-growing-old.js) | 145 | Two calibrated older higher digits, exact prime certificates and a genuine prefix control |
| [weighted-loss.js](verification/weighted-loss.js) | 196 | Weight words, first-information masks and exact literal-grid checks |
| [extremal-pair.js](verification/extremal-pair.js) | 59 | Native inverse-window rejection, prior out-of-band prefix and exact ceiling endpoints |
| [polynomial-norms.js](verification/polynomial-norms.js) | 31 | Modular and rational inverse certificates, polynomial obstruction and local admissibility |
| [nested-old-support.js](verification/nested-old-support.js) | 25 | Degree-blind residues, older-support contradiction, coefficient lifts and fixed units |

The finite controls do not certify that the asymptotic prime tuples meet all moving first norms. The growing-prime population statement is a paper argument using the classical Bombieri–Vinogradov theorem. The certified out-of-band comparison is intentionally not a proper-scale terminal witness. No original Erdős #282 or square-variant solution, formalization of these new notes, or priority claim is made.
