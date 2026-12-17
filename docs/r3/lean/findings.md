# Arithmetic endpoints and Lean verification

[TerminalLCM.lean](../../proofs/TerminalLCM.lean), [TerminalPell.lean](../../proofs/TerminalPell.lean) and [OffsetDescent.lean](../../proofs/OffsetDescent.lean) are standalone Lean files importing the [upstream square problem]($FORMAL_CONJECTURES_DIR/FormalConjectures/ErdosProblems/282.lean). The [compiler and axiom check](verify.sh) ran under the shared build lock and [passed](lean.log) for all 46 named theorems with only standard axioms. No declaration assumes a geometric height conjecture. None of these files contains a disproof. The [finite checks](checks.py) and [output](checks.out) are independent of this formalization.

## Combinatorial consequences of offset descent

In [the backward degree argument](../height/degree.md), put \(m=-i\). The Lean structure `OMA.OffsetDescent.Data` abstracts the statements \(D(m)\) that an offset is dependent and \(P(m,d)\) that an approximation of degree \(d\) exists. Its hypotheses are \(D(0)\), positivity of degrees, existence of an approximation at each dependent offset, and a transition from \(P(m,d)\) to some \(P(m+1,e)\) with \(2e\le d\) whenever \(D(m+1)\) fails.

From these hypotheses `transport` and `gap` give \(2^a e\le d\) and \(2^a\le d\) across \(a\) independent offsets. The results `later`, `block` and `infinitely_many` give infinitely many dependent offsets and, for every \(s\), a finite block \([0,t]\) with at least \(s+1\) of them. If a rank \(r\) grows by at most one per offset and does not grow at dependent offsets, `rank_budget` counts the lost increments and `rank_deficit` yields \(r(t+1)+s+1\le r(0)+t+1\) for some such \(t\). These are implications. The application of the transition to arithmetic approximations and the dimension argument on finite windows remain on paper.

## Exact gain from every canceled inert prime

Let \(a/q=\sum_{i\in I} n_i^{-2}\) with positive integer roots and reduced numerator and denominator. Put \(L=\operatorname{lcm}_{i\in I}n_i\). For each prime \(p\mid L\), write \(e=v_p(L), f=v_p(q)\), and define
\[
 U=\prod_{f=2e}p^e,\qquad
 T=\prod_{p\equiv3\bmod4,\ f<2e}p^e .
\]
The products range over primes of \(L\). Then
\[
      L^2T\mid U\prod_i n_i,\qquad U\mid s(q),\qquad t(q)\mid T,
\]
where \(s(q)=\prod p^{\lfloor f/2\rfloor}\) and \(t(q)=\prod_{p\equiv3\bmod4,\ f\ {\rm odd}}p\). In particular the [Round 2 Gauss divisibility](../../r2/polynomial/gauss.md) follows. Even a prime absent from \(q\) contributes its full power to \(T\) when inert. For instance, when \(q\) is squarefree one has \(U=1\) and \(T\) equals the entire inert part of \(L\).

Indeed \(q\mid L^2\). In the cleared sum \(q\sum_i (L/n_i)^2=aL^2\), the unit weights at \(p\) correspond exactly to roots of maximal order. At least one exists by minimality of the lcm. For \(f<2e\) the sum of their squares vanishes modulo \(p\), hence there are at least two maximizers, and at least three when \(-1\) is a nonsquare. Charging \(e\) at each maximizer proves the assertion. It also gives two deletion statements. If \(L_{-J}\) is the lcm after deleting terms indexed by \(J\), then
\[
   |J|\le 2\Longrightarrow T\mid L_{-J},\qquad
   L\mid\operatorname{lcm}(U,L_{-\{i\}}),\qquad
   \frac{n_i}{\gcd(n_i,L_{-\{i\}})}\mid s(q).
\]
These are proved as `terminal_charge`, `gauss_divisibility`, `erase_two`, `erase_one`, `root_excess`. The auxiliary inductive predicate `Word` records the actual denominator minimum at each step. `OMA.TerminalLCM.upstream_charge` takes a zero value of the upstream recursion at arbitrary time and produces such a finite word with all of the stated accounting except the intermediate one-deletion lcm statement, which is separately available. There is no assumption on the size of the last root.

## Exact finite step after a height comparison

In `OMA.TerminalLCM.gauss_budget` let \(u/q\) be the entire input, \(L_0\) its full lcm, and \(a/b\) a positive incoming suffix with lcm \(L\mid L_0\). Let \(N\) be the last root. Set \(g=\gcd(b,N^2)\), \(J=aL/\operatorname{rad}(aL)\), and take \(K\) a natural number. The theorem has an **explicit inequality hypothesis**
\[
              \operatorname{num}(aN^2/b)\le K\operatorname{rad}(aL).
\]
If the projective height estimate in the [Gauss argument](../../r2/polynomial/gauss.md) holds, one may take \(K\) by rounding up the multiplicative error, absorbing the fixed factor 2. Indeed \(aN^2/b\ge1\). The coprimality of \(a,b\) gives the reduced numerator \(aN^2/g\). The Lean theorems `gauss_gcd` and `gauss_budget` prove the consequences
\[
          N^2 J\le K g L,\qquad
          N^4 J^2 T\le K^2g^2 U\prod_i n_i,
\]
where \(T,U\) refer to \(L_0,q\). Thus the radical defect and the extra prime powers can be retained in the finite inequality. There is no formal derivation of the inequality hypothesis from a Vojta statement. The formalized arithmetic implication has no additional axiom.

## An unbounded one-dimensional three-root family

The conic \(a^2+1=2b^2\) has arbitrarily large positive integer solutions with \(a\equiv1\bmod7\). Start with \((1,1)\) and repeatedly use
\[
                 (a,b)\longmapsto(99a+140b,70a+99b).
\]
For sufficiently large solutions write
\[
       n=(4a^2+3)/7,\qquad A=a(4a^2+3)=7an,\qquad g=b(4a^2+1).
\]
Cubing the negative Pell unit gives \(A^2+1=2g^2\). Therefore
\[
          r=\frac1{n^2}+\frac1{g^2}+\frac1{(gA)^2}
           =\frac1{n^2}+\frac2{A^2}=\frac{49a^2+2}{A^2}.
\]
The roots \(n,g,gA\) are strictly increasing and satisfy \(n^3\le g^2,\ g^3\le(gA)^2\). The tail after each of the first two is at most the inverse cube of its chosen root. Thus all three choices obey the strict upper greedy bound. The reduced denominator is at most \(A^2<(343/4)n^3<2n^4\) for the parameters in the theorem. [`OMA.TerminalPell.triples`](../../proofs/TerminalPell.lean) proves these inequalities and the exact three remainders using the upstream recursion. Since the root triples arise from the conic by polynomial maps with nonconstant first coordinate, their Zariski closure is one-dimensional. This last dimension statement is a paper argument.

In fact the denominator equals \(A^2\). For this extra paper observation, \(A\) is odd, and a common prime with \(49a^2+2\) cannot divide \(a\). A prime dividing \(4a^2+3\) and \(49a^2+2\) divides \(49(4a^2+3)-4(49a^2+2)=139\). But \(139\) is prime and \(2\) is a nonsquare modulo \(139\) since \(2^{69}\equiv-1\pmod{139}\), whereas \(A^2+1=2g^2\) would make \(2\) a square there. This excludes every common prime.

These are valid greedy inputs in the lower admissible window for large \(n\). They illustrate that the relaxed inequalities for a terminal suffix at \(k=2\) admit a genuine curve. Their **input** denominators vary. There is no construction realizing these suffixes after a prefix with any prescribed fixed denominator.

## External signature probe

The optional [probe script](probe.sh) downloads just the two hash-pinned comparator files, 2,481 and 18,864 bytes. It replaces the first theorem declaration with a definition of its proposition, truncates before the proof and checks the resulting definition alongside the upstream import. Both [checks passed](probe.log). The [sharp higher abc signature](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/SharpHigherABC.lean#L50-L63) needs no expression change. For [truncated Vojta](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/TruncatedVojta.lean#L282-L292) the local library names the derivation type `PresheafOfModules.Derivation`. Category composition uses a fresh local notation because the upstream problem import overloads `≫`. This is a compatibility check for the indicated definitions in Lean 4.33.1. It does not establish equivalence across library versions, prove either external result or bridge the geometric inequalities to `gauss_budget`.
