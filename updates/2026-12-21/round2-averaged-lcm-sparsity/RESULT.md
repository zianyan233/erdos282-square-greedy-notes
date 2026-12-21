STATUS: BREAKTHROUGH_PARTIAL

# Erdős 282, squares variant

**The unconditional disproof remains open.** The milestone is a Lean-verified global counting reduction in one fixed square class, together with a second reduction using a squarefree sieve at several scales. Both reductions are unconditional. Neither required upper bound on the exceptional denominators has been proved. No divergent rational has been identified.

[Paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Lean sources](lean/) · [Build and dependency audit](verification/lean.log)

## Main count

Use the upstream deletion rule and say that a denominator $q$ has a hit when $1/q$ reaches zero. For a finite set $s$ of positive roots write

$$
 L=\operatorname{lcm}_{a\in s}a,\qquad S=\sum_{a\in s}(L/a)^2,\qquad R=\operatorname{rad}(LS).
$$

Fix $b\ge3$ and odd $m>0$. Compatibility is the existing sparse shape with its divisibility condition $D\mid PL^2$. Paper §2 specifies the constants, gaps and prime conditions. An allowed $A$ is a positive nonsquare multiple of $D$ with odd valuation at each indicated inert prime. The choice $A=(1+D)^2-1$ always works.

Let $\mathcal E_{b,m}$ consist of the positive $q$ for which some compatible $s$ and positive integers $w,u$ satisfy

$$
 qS=L^2,\qquad w^2\mid L,\qquad (w,q)=1,\qquad
 u\ge4,\qquad q<u^6,\qquad q^u<w^4 .
$$

This integer test, `SqAmplify.spike`, allows any number of roots and arbitrarily large $L$. It contains no greedy recursion or radical hypothesis.

**[Rectangle.lean](lean/Rectangle.lean), `rectangle`.** For every such $b,m,A$ there is a fixed integer $C\ge2$ such that for every $n\ge2b+4$ there are $n^2$ distinct $q=Ah^2$ in $[4^n,C^n]$. All the $1/q$ are admissible, and each hit in this family forces $q\in\mathcal E_{b,m}$.

The construction combines $n$ odd powers of a Pell solution with $n$ dyadic shifts per power. The odd parts separate the resulting denominators. For $q=4^j(v^2-1)$ the proof retains the entire finite word through the forced roots $w,w^2$, where $w=G^{\circ j}(v)$ and $G(t)=2t^2-1$. The divisor $w^2$ survives in the lcm regardless of the remaining length.

Write $M_A(n,C)$ for the number of **distinct** members of $\mathcal E_{b,m}$ of the form $Ah^2$ in that interval. For one allowed triple it suffices to prove

$$
 \forall C\ge2\ \exists n\ge 2b+4,\qquad M_A(n,C)<n^2 .
$$

`disproof_of_class` proves that this `ClassDeficit` implies
`¬ (type_of% @Erdos282.erdos_282.variants.sq)`. In particular, counting $o((\log X)^2)$ exceptional denominators up to $X$ in just one class would suffice. [Runs.lean](lean/Runs.lean) also gives a criterion based on a missing member of each sufficiently large run $4^i q$ with $256^i\le q$ on one class.

## Independent count across scales

For $N\ge2592D^2$, $V=D^2N\ge e^3$, take $v_k=1+D(1+Dk)$ for $N\le k<2N$. [Sieve.lean](lean/Sieve.lean) and [Count.lean](lean/Count.lean) give at least $N/18$ distinct squarefree $c_k=(v_k^2-1)/(2D)\le V^2$ coprime to $D$.

Choose any nonempty finite $J$ with $j\ge2b+4$ and $2^j\le V$ throughout. Count squarefree $c\le V^2$ coprime to $D$ such that for **every** $j\in J$ some compatible $s$ satisfies

$$
 (4^j\,2Dc)S=L^2,\qquad S>V^{2^j}R^2 .
$$

Call this set $E_J$. The witnesses may differ across scales. `joint_count` bounds the number of retained indices hitting at all scales by $|E_J|$. Universal termination forces $18|E_J|\ge N$. `disproof_of_joint` needs $18|E_J|<N$ in just one valid box.

## Comparison with earlier work

The proofs reuse the earlier peeling, collection, lcm and inert-prime lemmas. The new implications `prior_implies_class`, `prior_implies_run_gap` and `prior_implies_deficit` compare the arithmetic hypotheses directly. They do not invoke any earlier conditional disproof.

The pointwise `SqSparse.SparseRadical` bounds, including the terminal Pell exponent below $1314/761$, imply $\log S\le2\log R+K$ for every compatible set at one fixed pair. This forces **zero** exceptions above $q=\exp K$ by `spike_large`, and $E_J=\varnothing$ for $V>\exp K$. The new class criterion allows up to $n^2-1$ exceptions in the chosen interval, imposes no bound on other classes and concerns only exact unit sums with the specified square divisor. This is a strict quantitative relaxation. No logical independence claim is made.

## Exact obstruction to closure

[Projection.lean](lean/Projection.lean) replaces the prescribed sum $S$ by a free integer $B$ in $qB=L^2$, retaining the tests on $w,u$. For $q\ge T^6$ and $T\ge2$, `sparse_lcms` bounds the number of possible $L\le Y$ by $\lfloor Y/T^T\rfloor$. But `full_projection` proves that **every** $q>0$ admits arbitrarily large $L$. Take $u>q+3$, $w=1+q^{u+1}$, $L=qw^2r$, $B=qw^4r^2$.

Thus all $n^2$ selected denominators survive this relaxation. The required upper bound is $n^2-1$. On the whole class interval the relaxed count for $C\ge4$ is exactly

$$
 \left\lfloor\sqrt{C^n/A}\right\rfloor-
 \left\lceil\sqrt{4^n/A}\right\rceil+1 .
$$

Paper §6 also constructs compatible spaced roots with $0<1-qS/L^2<2q/w^6$ for every selected input. Even that error tolerance loses the saving. The missing step is an upper bound for the genuine exact sums with unbounded terminal height.

## Verification

Run from this directory with the read-only prior projects in their original locations.

```bash
export PATH="$HOME/.local/bin:$HOME/.elan/bin:$PATH"
bash verification/lean.sh
python3 -B verification/check.py
bash verification/paper.sh
```

- [Lean audit](verification/lean.log) passed on Lean 4.33.1 at upstream commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. All compilations use `flock /tmp/math-sprint-lean-build.lock` and temporary local outputs. The shared checkout was left untouched. The scan and dependency check covered 282 declarations, including 93 local declarations and 61 local proofs. The only reported dependencies were `propext`, `Classical.choice` and `Quot.sound`.
- [Exact arithmetic checks](verification/check.log) passed with Python 3.12.3 and python-flint 0.9.0. They include a 12-root replay before sieving and rectangles of 100 and 400 distinct denominators. Finite replay establishes no termination verdict.
- [Two-pass PDF build](verification/paper.log) passed. The asymptotic interpretations, the padded-root construction and numerical checks are outside the Lean proof audit.
