# Verified arithmetic and greedy transfer

These proofs give necessary conditions for every finite stop. The upstream question remains open. The ten local modules below compile against the supplied Formal Conjectures revision `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. An independent `#print axioms` run on the 73 theorem declarations in these modules found only `propext`, `Classical.choice`, and `Quot.sound`.

## Source map

Each namespace is `OMA.` followed by the file stem.

| Source | Direct local imports | Theorems | Main use |
| --- | --- | ---: | --- |
| [TerminalLCM.lean](proofs/TerminalLCM.lean) | none | 10 | Clearing denominators, the final maximum and prime-power products |
| [InertDebt.lean](proofs/InertDebt.lean) | TerminalLCM | 15 | Thresholds, aggregate law, resets and terminal cuts |
| [DebtOverlap.lean](proofs/DebtOverlap.lean) | InertDebt | 6 | Shared quotient, norm divisibility and simultaneous payment |
| [GreedyDebt.lean](proofs/GreedyDebt.lean) | DebtOverlap | 6 | Extraction from `Erdos282.greedyUnitFractionRem` and terminal tests |
| [ResidueDebt.lean](proofs/ResidueDebt.lean) | TerminalLCM | 11 | Multiplicities from the reduced remainder, including the prime 2 |
| [DebtBridge.lean](proofs/DebtBridge.lean) | InertDebt, ResidueDebt | 8 | Exact persistence and the inclusion of the prefix debt in the remainder charge |
| [Dyadic.lean](proofs/Dyadic.lean) | ResidueDebt | 4 | A mod-8 obstruction and extra product weight |
| [DebtGate.lean](proofs/DebtGate.lean) | DebtOverlap | 3 | Stronger residue bound at a terminal pair |
| [Disclosure.lean](proofs/Disclosure.lean) | TerminalLCM | 6 | Noncancellation and exponent bounds for the four-root count |
| [Passage.lean](proofs/Passage.lean) | DebtBridge | 4 | Debt remaining at the last multiple of an inert input prime |

The only upstream import is `FormalConjectures.ErdosProblems.«282»`. The proofs use its definition of the greedy remainder. None invokes an open theorem. [TerminalLCM](refs/main-sq/repo-latest/lean/TerminalLCM.lean) supplies the initial lemmas through `build_exp`. [OverlapGap](refs/lab-B/proofs/OverlapGap.lean) supplies the proof of `prime_one`. The availability argument follows [Recycling](refs/lab-D/proofs/Recycling.lean). The relevant source files record these origins.

## How the results fit together

* `GreedyDebt.extract` recovers at most \(t+1\) genuine choices from an upstream zero at time \(t\). A `Run` ends at zero and records the actual least admissible value and set deletion at each step. `Run.spec` proves strict increase and the exact sum. Indices start at zero. After \(i\) choices the prefix is `range i` and the suffix is `Ico i m`. The case \(x=0\) permits the empty run.
* `InertDebt.level` is the prime valuation of the prefix LCM. `count_eq` identifies the number of maximizing roots. The argument of `debt` counts copies already seen, so `D₂` uses `debt 1` and `D₁` uses `debt 2`.
* `InertDebt.three` works at every attained threshold \(e\) satisfying \(v_p(q)<2e\) for \(p\equiv3\pmod4\). Clear the final sum by the squared LCM. At the final maximum the sum of the unit squares vanishes modulo \(p\). One unit cannot vanish, and two would imply that \(-1\) is a square. Every final maximizer reaches the earlier threshold. This handles a later increase in the maximum without assuming the old maximum survives.
* `future` shows that the prefix count plus the number of subsequent roots reaching the fixed threshold is at least three. `reset`, `reset_debt` and `reset_future` give the new solitary count, new full prime power in D₂ and two subsequent positions after any strict increase. `ledger` proves \(D_2^2D_1\mid\prod_{j\in t}n_j\) for a suffix index set \(t\). `GreedyDebt.all_cuts` proves the statement at every cut of the recovered run.
* `after_erase` allows one arbitrary future index to be deleted while keeping D₂ in the LCM of the remaining suffix. In particular, `last` gives \(D_2=1\) and \(D_1\mid n_{\rm last}\), and `last_two` gives \(D_2\mid\gcd(N,K)\).
* In `DebtOverlap.joint`, take any positive \(H\) divisible by the prefix LCM with \(q\mid H^2\). For the final two roots let \(g_N=\gcd(N,H)\), \(g_K=\gcd(K,H)\), \(b=H/g_N\) and \(c=H/g_K\). Then \(N=g_N Q\), \(K=g_K Q\), \(Q^2\mid b^2+c^2\), and every prime of \(Q\) is 1 modulo 4. Hence \(D_2Q\mid\gcd(N,K)\), \(D_2\mid\gcd(g_N,g_K)\), and \(D_2^2D_1\mid g_Ng_K\). `GreedyDebt.Run.pair` specializes the joint test to a genuine run. The general version also applies at any hit of a strict orbit, using its exact finite sum ending in the shifted root.
* `ResidueDebt.product` uses a reduced current remainder \(a/b\) and suffix LCM \(L\). It charges each old level according to its unit residue, and new levels above \(\lceil v_p(b)/2\rceil\) at rates 4, 3 or 2 for the prime 2, inert odd primes or split odd primes respectively.
* `DebtBridge.preserved` shows that a positive solitary or paired inert record \(e\) at \(p\nmid q\) leaves exactly \(v_p(b)=2e\). With one prefix maximizer the residue \(a(b/p^{2e})\) is a nonsquare modulo \(p\). Consequently `dominates` gives \(D_2^2 D_1\mid\mathrm{debt}(a,b)\), and `with_growth` gives \(D_2^2D_1\,\mathrm{growth}(b,L)\mid\prod_{j\in t}n_j\).
* `Dyadic.four` proves that \(v_2(b)=2e\) and \(a(b/2^{2e})\equiv7\pmod8\) force at least four suffix roots and \(2^{4e-1}\) in their product for \(e\ge1\). With just three maximal terms at level e, a fourth term must contribute 4 modulo 8 at level \(e-1\). At a higher maximum four terms must attain it. The case \(e=6\) gives the exponent 23. The measured orbit residue used to instantiate this arithmetic result is a separate computation.
* `DebtGate.terminal` takes the same pair and clearing root as `DebtOverlap.joint`. Write \(g=g_N\), \(u=H/g\), \(v=Q\), \(T=H/g_K\), \(A=H^2(N^{-2}+K^{-2})\) and \(\delta=v^2-(u^2\bmod v^2)\). Then \((D_2T)^2\mid g^2\gcd(u^2,A)\) and \(D_2^2\delta\le g^2\gcd(u^2,A)\). Indeed \(D_2 T\mid gu=g_KT\) and \(D_2 T\mid gT\). Squaring, adding and canceling the coprime factor \(v^2\) in \(u^2+T^2=Av^2\) gives the improved [gate](refs/lab-D/r2/Gate.lean).
* `Disclosure.restore` cancels a coefficient of two unknown squares modulo \(R^2\) when at each prime of \(R\) the cleared coefficient has one maximal term, or at most two at an inert prime. `phase`, `margins`, `whole`, `partial_room` and `route` give finite inequalities in [the four-root argument](DISCLOSURE.md). They do not construct the real intervals or implement their counting.
* `Passage.passage` applies at a reduced remainder \(a/b\) of an input \(P/q\) with inert prime \(q\nmid b\). For a chosen divisor \(R\) of the prefix lcm supported on inert primes away from \(q\), put \(Z=\gcd(R^2,D_2^2D_1)\) and let \(D\) be the prefix product. The conclusion is \(b q^6 R^4\mid(D Z)^2\). `payment` proves \(Z\) divides the remaining product in any completion. `lower` verifies the numerical margin \(1.227\) from the four-root weight estimates in [§6](DISCLOSURE.md#6-what-survives-the-last-multiple-of-the-input-prime).

## Audit limits

These are divisibility and multiplicity statements. The same two future positions can satisfy arbitrarily many primewise obligations if the products divide their roots. Multiplying the prefix debt by the full reduced-remainder debt would double count. Checking a finite prefix of a strict orbit leaves later hits unresolved. None of these arguments establishes a uniform lower bound for new inert prime weight, an all-depth count for unrestricted terminal words, or eventual avoidance of hits.

## Manual verification

From the workspace root, the following Bash commands compile the modules in dependency order in a temporary directory. The final command displays the axioms of each theorem. The workspace verification log records the integrated replay.

```bash
set -euo pipefail
src="$PWD/proofs"
up=$FORMAL_CONJECTURES_DIR
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
test "$(git -C "$up" rev-parse HEAD)" = 9097e2f90e66d2f6244209cb1c07f7120d17ec53
cd "$up"
export LEAN_PATH="$out"
printf '%s\n' 'import GreedyDebt' 'import DebtBridge' 'import Dyadic' 'import DebtGate' 'import Disclosure' 'import Passage' '/-! # Theorem dependency audit -/' > "$out/Audit.lean"
for unit in TerminalLCM InertDebt DebtOverlap GreedyDebt ResidueDebt DebtBridge Dyadic DebtGate Disclosure Passage
do
  flock /tmp/math-sprint-lean-build.lock lake env lean -s 65536 \
    --root="$src" -o "$out/$unit.olean" "$src/$unit.lean"
  awk -v ns="OMA.$unit" '/^theorem /{print "#print axioms " ns "." $2}' \
    "$src/$unit.lean" >> "$out/Audit.lean"
done
flock /tmp/math-sprint-lean-build.lock lake env lean -s 65536 \
  --root="$out" "$out/Audit.lean"
```
