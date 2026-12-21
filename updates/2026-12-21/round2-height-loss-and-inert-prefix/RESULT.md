STATUS: BREAKTHROUGH_PARTIAL

# Erdős 282, greedy reciprocal squares

**The unconditional disproof remains open here.** I proved a new obstruction for arbitrary switching among finitely many rational descriptions of consecutive roots. I also proved that the actual remainders in a rational block model are forced by its outputs, and used this to reduce an inert-prime test to a finite prefix **when the full root sequence has such a model**. I did not establish a model for a seed, an all-time multiplicity bound, or an indefinitely repeating trap.

[Paper](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean sources](lean/) · [Verification log](verification/verify.log)

## Unconditional results

Let $r_i$ be the incoming positive remainder and $n_i$ the positive integer whose reciprocal square is subtracted. For the strictly increasing roots in [SqFour.Run](lean/Four.lean#L9), assume just the update and

$$r_i n_i^2\le4,\qquad n_i^3\le8n_{i+1}^2.$$

This covers positive increasing greedy runs with strict cuts and the strict continuation of the prior inert-orbit work with initial root at least six, including continuations through hits.

**Four consecutive roots recover the remainder.** At any strictly increasing sample times $j_s$, suppose $n_{j_s+k}=F_k(x_s)$ for $0\le k<4$ with fixed rational functions and arbitrary rational parameters. Then a single $R\in\mathbb Q(X)$ satisfies

$$r_{j_s}=R(x_s)\ \text{eventually},\qquad \deg R<5\deg F_0.$$

There is no transition assumption, no prescribed remainder, and no assumption that the parameters run to infinity in the real chart. A homogeneous Padé relation for the truncated sum gives a linear form small enough that clearing the input remainder's denominator forces exact vanishing. The two estimates that make four terms sufficient are $(i+1)H(r_i)\ll n_i^5$ and $r_{i+4}\ll n_i^{-10}$ for the usual rational height $H$.

**Arbitrary switching has a uniform growth restriction.** Suppose every sufficiently late window of four consecutive roots lies in one of $L$ such rational images. The choice and parameter can change at every start. Let $D>0$ be an integer at least five times the largest first degree, $M=L+3$, $B=2^M D-1$, $T_i=8H(r_i)$. Then

$$\exists i_0\ \forall i\ge i_0\ \forall k\ge0,\qquad T_{i+Mk}^{D^k}\le T_i^{B^k}.$$

In particular, some $K>0$ depending only on $L,D$ gives $n_{i+K}^2<n_i^{2^K}$ eventually. This excludes **every** finite list for runs with arbitrarily late violations at every fixed $K$. A fixed transition or compatibility between parameters is unnecessary. The proof reconstructs the remainder on each recurring description. Failure of a three-step height saving forces two constant consecutive gaps. The previous quartic lemma forces the second gap to be smaller. A strictly decreasing chain of starting gaps from a set of size at most $L$ cannot last $L+1$ steps. Slower growth, including growth near the spacing exponent $3/2$, remains possible under this result.

**A failed four-step return.** For every integer $t\ge10$, the family $1/[324(t^2-1)]$ gives the four roots

$$18t,\quad18t^2-9,\quad36t^4-36t^2+5,\quad216t^6-324t^4+63t^2+23.$$

The exit cannot equal $1/k$ for any positive integer $k$. Lean proves the cuts and updates in the coordinate $u=t-10$. An integer polynomial Bézout identity bounds a possible exit numerator by a fixed divisor, and kernel arithmetic excludes the remaining 500 cases. This excludes a return to **any** reciprocal-integer seed at this step. It does not control later steps.

## Inert-prime route and remaining hypotheses

For the strict continuation of $1/p$ with $p\equiv3\bmod4$ prime and $p\ge31$, the first two roots are strictly below $p$. The actual upstream greedy remainders are positive at indices 0 through 3. This last statement is unconditional.

For any fixed rational transition with $h>0$ rational outputs realizing the entire strict root sequence, reconstruction and shifting forward then summing back give a rational remainder at **every phase from block zero**. Each phase hits the boundary $r_i=1/(n_i-1)^2$ either in every block or only finitely often. A clear initial block therefore implies finitely many hits. Restarting after the last hit would disprove the upstream assertion, possibly with a different seed.

Given this full model, it suffices to have at most one multiple of $p$ at indices $0\le i<h-1$. The earlier inert collision theorem then clears block zero. This prefix test is automatic for $h\le4$. The required model is an infinite hypothesis. None of the disproof implications below has been instantiated.

The exact local obstruction is also verified. For each inert prime there are fixed units $a,b$ such that for any integer $z$ divisible by $p$ and any $s\ge1$, some $c\equiv1\bmod p$ satisfies $a^2+b^2+c^2\equiv z\bmod p^s$. Thus the three maximal terms allowed by the valuation argument can satisfy the isolated local equation at every precision. The actual floor recurrence would have to constrain these units further. No argument here forbids a second multiple at a late time.

## Formal proof map

| Claim | Main declarations and files |
|---|---|
| Homogeneous relation and exactness | [SqPade.relation](lean/Pade.lean#L27), [SqRecover.recover](lean/Recovery.lean#L107) |
| Arbitrary samples | [SqFour.recoverFour](lean/Four.lean#L155) |
| Automatic remainder at every phase | [SqBlocks.automatic](lean/Blocks.lean#L89), [classifyOutputs](lean/Blocks.lean#L115) |
| Height and gap alternatives | [SqLoss.compareEnd](lean/HeightLoss.lean#L25), [SqMenu.alternatives](lean/Menu.lean#L41), [boundedWait](lean/Menu.lean#L93) |
| Uniform height and root bounds | [SqUniform.iterate](lean/Uniform.lean#L64), [SqNoFast.Templates](lean/NoFast.lean#L12), [uniformLength](lean/NoFast.lean#L77), [noFast](lean/NoFast.lean#L104) |
| Boundary recurrence and conditional disproof | [SqBoundaryLaw.recurrent](lean/BoundaryLaw.lean#L66), [disproof_of_inert_block](lean/BoundaryLaw.lean#L98) |
| Inert prefix and local lift | [SqInertPrefix.firstTwo](lean/Inert.lean#L8), [positiveFour](lean/Inert.lean#L63), [shortModel](lean/Inert.lean#L70), [SqLocal.threeUnits](lean/Lift.lean#L26) |
| Explicit family | [SqTrial.trial](lean/Trial.lean#L129), [noUnit](lean/Trial.lean#L252) |

The read-only core, rational-cubic and inert-orbit files provide the prior height estimates, quartic gap lemma, fixed-block classification, collision law and restart implication. The old degree bounds in `classifyOutputs` are invoked from their source. The new step supplies their missing remainder data. The switching theorem works without a fixed block map. No conjectural radical comparison from the Vojta/Witt approach is used.

## Independent exact computations

[check.py](verification/check.py) runs outside Lean. It uses integer square roots and exact polynomial or modular arithmetic.

- Among 174,314 inert primes $31\le p<5\,000\,000$ through strict index 8, there were zero hits. The only pairs with $p\mid n_i$ were $(1483,6)$ and $(700811,7)$.
- For the 17 such primes below 180 through index 34, there were zero hits and at most one multiple per seed.
- For each of these 17 seeds, nonsingular evaluation matrices modulo $1\,000\,000\,007$ exclude all models starting at block zero in three ranges $(h,\deg F_0,\deg F_1)=(2,\le2,\le4),(3,\le2,\le3),(4,\le1,\le3)$. These are 51 seed and degree-range combinations. The resultant argument and determinant convention are in the paper.
- The four-cut family was independently checked, including the Bézout multiplier and reconstruction in both $t$ and $1/t$.

## Reproduction

Run from this workspace with the prior directories and pinned Lean environment present.

```bash
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"
./verification/verify.sh >verification/verify.log 2>&1
./verification/paper.sh >verification/paper.log 2>&1
```

The clean audit uses Lean 4.33.1 at upstream commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. It checks the pinned problem file and toolchain, assembles 18 read-only dependencies in isolated sections with [refs.py](verification/refs.py), then compiles the local sources together in dependency order using [assemble.py](verification/assemble.py). The builds use `flock /tmp/math-sprint-lean-build.lock`, warnings as errors and a temporary workspace-local output directory. The shared checkout was left untouched, including pre-existing local changes to its Lake configuration. The open assertion is referenced only by its type.

The audit checks **115 local declarations in 12 Lean files, including 74 theorems and lemmas**. The forbidden-source scan passed and all printed axiom sets are subsets of `[propext, Classical.choice, Quot.sound]`. The independent checks used python-flint 0.9.0 and SymPy 1.14.0. The [paper build](verification/paper.log) runs pdfLaTeX twice and rejects overfull boxes and unresolved references.
