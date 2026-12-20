# Pell extensions preserve one exact squareclass

The following obstruction concerns a *single* global squareclass, in addition to the entire finite collection of local data in the existing theorem. Write \(r_{-1}(x)=x\) and \(r_i(x)\) for the remainder after subtraction \(i\), starting at \(i=0\). A squareclass here is a positive rational modulo squares of nonzero rationals.

## Theorem

Fix an admissible rational \(x\), an index \(N\) with \(r_N(x)>0\), a positive rational tolerance \(\epsilon\), an integer modulus \(m\ge1\), and any one \(h\in\{-1,0,\ldots,N\}\). There is a terminating admissible rational \(y\) such that

* \(0<y<x\), \(x-y<\epsilon\), \(r_N(y)>0\), and all choices through index \(N\) agree.
* For each \(-1\le i\le N\), the reduced numerator and denominator of \(r_i(y)\) agree modulo \(m\) with those of \(r_i(x)\). The reduced denominators all acquire the same positive square multiplier.
* **The ratio \(r_h(y)/r_h(x)\) is an exact rational square.** Consequently the reduced numerator at this index also acquires a positive integer square multiplier. Indeed its ratio to the old numerator is a rational square by the denominator assertion, and the construction below makes it an integer square.

The same proof works for any **one rational shift** \(P<x\), with \(P<y\) and \((y-P)/(x-P)\) square. Taking \(P=x-r_h(x)\) gives the stated result. For the integer numerator conclusion one may enlarge the modulus before starting to include \(\operatorname{num}(r_h(x))\). This forces that numerator to divide the new numerator. An integer which is a rational square is an integer square.

## Proof

Fix \(P=x-r_h(x)\), or any other rational \(P<x\). Pick a terminating approximant \(s\) by [OMA.terminating_approximants](../sq-repo/lean/LocalObstructions.lean#L691), using the enlarged modulus and a tolerance smaller than \(\epsilon\), \(r_N(x)\) and \(x-P\). Keep it in the same component of the window as \(x\) by further shrinking the tolerance if necessary. This is possible since \(x=0,1\) cannot have a positive remainder. For a selected remainder, \(P=s-r_h(s)\) by the shared prefix.

Choose a positive integer \(B\) divisible by the reduced denominator of \(P\) and by every reduced denominator of \(r_i(x),r_i(s)\) for \(-1\le i\le N\). Set
\[
 A=B^2(s-P),\qquad c=B^2(x-P),\qquad D=c-A=B^2(x-s)>0.
\]
These are positive integers. If \(cA\) is square, \(s\) already has the desired squareclass since \((s-P)/(x-P)=cA/c^2\).

In the remaining case, start with \(W=1\), \(L=B\), \(j=D\) and current partial sum \(s\). We maintain
\[
 cW^2=A+j,\qquad \text{current partial sum}=P+A/L^2,
 \qquad cA\text{ nonsquare if }j>0.
\]
Here \(c\) stays fixed. For \(j>0\), choose a positive Pell unit
\[
 X^2-c A Y^2=1,\qquad (X,Y)\equiv(1,0)\pmod H,
\]
where \(H\) may be any positive integer. Such units are unbounded. For instance solve Pell for \(cA H^2\), and square the resulting unit, viewing it in \(\mathbb{Z}[\sqrt{cA}]\). Its coordinates are \(1+2cA H^2v^2,2Huv\) for the starting unit \(u+v\sqrt{cA H^2}\). Taking a larger multiple of \(H\) gives arbitrarily large coordinates. Existence of a positive fundamental solution is the only Pell input.

Set \(T=X+cWY\), \(W'=WX+AY\). Direct multiplication gives
\[
 c(W')^2-A T^2=(cW^2-A)(X^2-cA Y^2)=j.
\]
Append the root \(LT\), then replace
\[
 (A,L,W,j)\longmapsto (A T^2+1,LT,W',j-1).
\]
For \(j>1\), take the unit large enough that
\(0<c(j-1)<2cW'-1\). The new product \(c A'=(cW')^2-c(j-1)\) then lies strictly between consecutive squares. This proves the recursion can run exactly \(D\) steps.

**Greediness.** The terminating expansion of \(s\) has a positive margin above it for every one of its choices. At each step only finitely many smaller positive unused roots were rejected, all by strict inequalities. Choose the total appended mass smaller than all those margins and smaller than \(x-s\). This is possible by assigning a positive mass budget and spending less than half of it at each step. After choosing root \(n=LT>1\), restrict the entire remaining budget to less than \(1/(n-1)^2-1/n^2\) as well. Every new root can exceed every earlier root since \(T\) is unbounded. These constraints ensure the concatenation is the greedy expansion and \(s<y<x\). They also cover the initial steps that use consecutive roots. At the final stage \(A=cW^2\), so \(y-P=cW^2/L^2=(x-P)(BW/L)^2\).

**Reduction and congruences.** Write \(T_1,\ldots,T_D\) for the successive factors, \(U=\prod T_k\), and
\[
 R=\sum_{k=1}^D\left(\prod_{l>k}T_l\right)^2.
\]
Thus \(y-s=R/(B^2U^2)\) and \(x-y=(DU^2-R)/(B^2U^2)\). At step \(k\) choose \(H=m B^2 D!\prod_{l<k}T_l\). Then \(U\equiv1\pmod{m B^2}\), \(R\equiv D\pmod{m B^2}\). For each \(T_k\), the terms before \(k\) vanish modulo \(T_k\), and all \(D-k+1\) remaining terms are 1 modulo \(T_k\). Hence \(R\) is coprime to \(U\), since each \(T_k\) is coprime to \(D!\). We obtain
\[
 x-y=mZ/U^2,\qquad Z\in\mathbb Z_{>0},\qquad \gcd(mBZ,U)=1.
\]
If \(r_i(x)=p/q\) is reduced, then \(r_i(y)=(pU^2-mZq)/(qU^2)\) is already reduced, since \(q\mid B\). The coordinates and denominators have exactly the asserted properties. For a designated remainder the numerator is \(pW^2\) by the final square identity. This proves the theorem.

## What the theorem rules out

No obstruction can depend solely on a chosen positive state's entire rational squareclass, fixed finite local data of the prefix states, the exact finite root word, all denominator squareclasses and an open real neighborhood. This includes every local Hilbert symbol of the chosen state against **all** fixed rational constants, even if the set of places is unbounded. For any finite set of primes, the local squareclasses at every other state are preserved as well by choosing the original modulus divisible by sufficiently high powers of those primes. The same holds for any prescribed finite collection of continued-fraction digits away from boundaries.

Even the transfer factors \(g_i,e_i,d_i\) on the common prefix can all be fixed exactly. Take the modulus divisible by \(\operatorname{den}(x)n_i\) for every chosen root \(n_i\). Cancelling \(\operatorname{den}(x)\) in the input denominator congruence gives \(U^2\equiv1\pmod{n_i}\). The square denominator multiplier \(U^2\) is then coprime to these roots. For a reduced denominator \(q_i\), its least square-denominator root \(M_i\) is multiplied by \(U\) because \(\lceil (v_p(q_i)+2v_p(U))/2\rceil=\lceil v_p(q_i)/2\rceil+v_p(U)\). Hence \(g_i=\gcd(n_i,M_i)\), \(e_i=n_i/g_i\) and \(d_i=M_i e_i/M_{i+1}\) are unchanged. At the selected state the normalized numerator acquires the same integer square multiplier as the reduced numerator.

There is an important limit. The construction does not preserve the exact classes of several positive states simultaneously. It does not protect the full odd-prime support of a numerator, a binary form class of a changing discriminant, or a bound on the size of the new denominators. These data might still distinguish the orbits.

## Why the transfer Hilbert symbols cannot trap an orbit

Use the [minimal transfer](../sq-repo/lean/GreedyTransfer.lean) \(ae^2=m_0^2+d^2 b\) with \(a,b>0\). The Hilbert symbol \((a,-b)_p\) is +1 at **every** place, since \(a=(m_0/e)^2+b(d/e)^2\) is a rational norm from the split or quadratic algebra for \(-b\). More concretely the conic \(a e^2-b d^2=m_0^2\) already has a rational point. By bilinearity this also gives \((a,b)_p=(a,-1)_p\). Choosing the incoming state for the squareclass theorem therefore preserves the entire family \(((a,b)_p)_p\) of adjacent symbols, even though the outgoing squareclass may change. For an odd prime dividing \(b\) and coprime to \(a\) the Legendre symbol of \(a\) is +1, as \(e\) is coprime to \(b\). For an odd prime dividing \(a\) and coprime to \(b\) the symbol of \(-b\) is +1 by coprimality of \(m_0,d\).

For odd \(e\), take \(k\equiv m_0/d\pmod{e^2}\). The primitive positive definite form
\[
 (e^2,2k,(k^2+b)/e^2)
\]
has discriminant \(-4b\) and represents \(a\) at \(((m_0-kd)/e^2,d)\). Its class is the square of \((e,2k,(k^2+b)/e)\) by direct Gauss composition, since \(\gcd(e,2k)=1\). Thus it is in the principal genus even when it is nonprincipal. The next discriminant depends on the next numerator, so these observations provide no preserved individual form class. If \(b=1\), then \(a e^2\) is a **primitive** sum of two squares. In particular no prime \(3\bmod 4\) divides \(a e\), \(e\) is odd, and \(4\nmid a\). These are useful tests for the last pair only.

## Lean verification

[OMA.PellExtension.squareclass_approximants](PellTail.lean#L254) formalizes the result for **any one shift** \(P<x\), including all the original positive-prefix, coordinate and denominator requirements. The last conjunct gives \(P<y\) and a rational \(q\) with \(y-P=(x-P)q^2\). [PellStep.lean](PellStep.lean) supplies the arbitrarily large congruent unit and the induction invariant. The proof of [spread](PellTail.lean#L67) composes the modular corrections recursively. It uses a different sufficient choice of modulus from the paper proof. The integer numerator and fixed-transfer-factor consequences above are elementary paper corollaries.

The [audit](lean.log) reports only `propext`, `Classical.choice` and `Quot.sound` for the four named results. The verification script compiles the existing `LocalObstructions.lean` directly from `sq-repo` at commit `3bf1b7de32fa44d5716ebda65326b113a971d9bf`, with the specified upstream checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The proof has no computational oracle. No theorem here asserts termination or nontermination of any new individual infinite trajectory.

## Exact checks

The commands below run from the workspace root. The first writes [orbits.csv](orbits.csv) and reproduces [probe.log](probe.log).

```bash
uv run --no-project --with gmpy2==2.3.2 python quadratic/probe.py
bash quadratic/compile.sh
```

The sample contains 16 seeds with at most 26 subtractions each, including the requested small inputs and both upper endpoints approached from below to within \(10^{-80}\), certified by rational alternating arctangent bounds. The row for \(2/3\) is an out-of-window control. The seed \(1+10^{-80}\) stops after the second subtraction. The other 15 have positive remainders at the sample cutoff. No prediction about later indices follows.

| Test | Sample orbits | 51 terminating four-term controls |
|---|---:|---:|
| Positive subtractions | 391 | 153 |
| Local Hilbert symbols +1 | 4,301 | 1,683 |
| Relevant nonzero Legendre symbols +1 | 323 | 199 |
| Principal forms | 80 | 152 |
| Nonprincipal forms | 182 | 1 |
| Even \(e\), excluded from form test | 41 | 0 |
| Odd \(e\) over 2048 bits, unreduced | 88 | 0 |

One strict terminating word \((9,84,7779,60512853)\) has a nonprincipal form at its second subtraction. Here \(e=3,d=28,k=7,b=406867270968050\), and reduction gives \((9,-4,45207474552006)\). This directly tests a possible obstruction by a nonprincipal square class in a form class group. The continued-fraction test for \(m_0/e\) as an approximant to \(\sqrt a\) uses exact arithmetic. If \(\Delta=ae^2-m_0^2\ge2\sqrt a\), then \(e^2(\sqrt a-m_0/e)>1\), excluding convergents for irrational \(\sqrt a\). Other irrational cases use the continued-fraction recurrence directly. The initial Newton approximation \((ae^2+m_0^2)/(2em_0)\) satisfies the exact Pell residual \(\Delta^2\). Neither property gives an invariant.

The single-step example uses \(x=1/2\), selected input state, \(s=1/4\) and modulus 2. The terminating approximant \(970225/3880898\) has greedy roots \((2,2786)\) and ratio to \(x\) equal to \((985/1393)^2\). This small example illustrates the extension algebra. Closer approximants require a closer starting \(s\). The two-step example for \(3/8\) directly checks the final coprimality instead of using the much larger sufficient modulus in the last Pell step.
