# Verification manifest

**OPEN_PARTIAL.** The [research update](README.md) gives the fixed-grid and two-crossing results at paper level. Nothing here is new Lean verification. The replays check exact finite arithmetic and literal greedy choices, not the asymptotic statements or eventual stopping.

Each file is standalone JavaScript with BigInt and no package dependencies:

```sh
node verification/fixed-denominator.js
node verification/attained-fibers.js
node verification/two-crossings.js
node verification/squarefree-packet.js
sha256sum -c SHA256SUMS
```

| Replay | Exact assertions | Scope |
|---|---:|---|
| [fixed-denominator.js](verification/fixed-denominator.js) | 119553 | Literal cylinders, retained intervals, fixed grids, prime and dyadic controls |
| [attained-fibers.js](verification/attained-fibers.js) | 144554 | Exact reductions, CRT fibers and native renewal counterfamily |
| [two-crossings.js](verification/two-crossings.js) | 13378 | Original-grid two-crossing enumeration, strict ceilings and finite controls |
| [squarefree-packet.js](verification/squarefree-packet.js) | 438651 | Squarefree packet, three-prime and balanced controls, and exact exponent margins |

The fixed-denominator and attained-fiber sources are the verified arithmetic bodies with only a standalone logging wrapper added. The other two replays are unchanged. Some literal fixtures recur across notes. The control data are not a scan to the effective denominator threshold; the proofs, rather than a scan, supply those deterministic cohorts.
