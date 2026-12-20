# Denominators before and after a strict hit

## Two conventions matter

Lab D's [defect](../../../wsl-creative-D-unified-new-math/proofs/Recycling.lean#L275) is
\[
 \delta(S,B)=\operatorname{den}\big((S+B^{-2})B\big),\qquad B\ge1.
\]
Their [positive cuts](../../../wsl-creative-D-unified-new-math/proofs/Recycling.lean#L513) require the ordinary least unused square, with \(B\) equal to the lcm of the roots already taken. Their [boundedness equivalence](../../../wsl-creative-D-unified-new-math/proofs/Recycling.lean#L1067) quantifies only over such cuts of a **fixed input**.

Write \(x=r_0,\ S_i=x-r_i\) for the [strict orbit](../../proofs/StrictOrbit.lean), \(q=\operatorname{den}x\). At \(r_i=1/k^2\), the ordinary rule applied from that state takes \(k\) and stops. Strict rounding takes \(k+1\), and from this point the prefix lies outside the ordinary trajectory. At later cuts the choice of the actual lcm need not minimize the denominator. To allow every possible attempt to recover cancellation, put
\[
                     \mu_i=\min_{B\ge1}\delta(S_i,B).
\]
The minimum exists by well ordering. The following results quantify what happens even with this freedom.

## Exact behavior immediately after an equality

Suppose \(r_j=1/k^2\). Then \(\mu_j\le q\) by \(B=k\). At the next cut let
\[
        l=k(k+1),\qquad H=2k+1,\qquad x-S_{j+1}=\frac H{l^2}.
\]
For **every** \(B\ge1\) write \(Q=q\delta(S_{j+1},B)\). The following claims are [proved in Lean](Reset.lean).

* [after_hit](Reset.lean#L136) gives either \(2Q>k\) or \(B^2=Hl^2\) and \(Q^2\ge H\). In particular \(Q^2\ge H\) always if \(k\ge9\).
* [sharp](Reset.lean#L328) gives the stronger classification for \(k\ge15\). If \(Q\le k\) then \(B=l\) or \(B^2=Hl^2\).
* [frequent_prices](Reset.lean#L195) combines this with the exact upstream type. Under universal termination there are infinitely many \(i\) satisfying the three conditions of `frequent_overlap` **at the same time as**
\[
  \delta(S_{i+1},n_{i+1}-1)\le q,
  \qquad q^2\mu_{i+2}^2\ge 2(n_{i+1}-1)+1 .
\]
Here the universal quantifier over the second completion root represents the minimum in Lean. The index shift is due to the test at \(r_{i+1}\).

### Proof of rigidity

The integer \(F=Q(Bx-BS_{j+1}-1/B)\) satisfies
\[
               QHB^2=Ql^2+Fl^2B .
\]
Since \(H^2=4l+1\), we have \((H,l)=1\). Thus \(l^2\mid QB^2\) and \(l\mid QB\). Write
\[
               U=QB/l,\qquad V=Ql/B=HU-Fl.
\]
Both are positive integers. They satisfy
\[
  UV=Q^2,\quad Ul^2=VB^2,\quad HU\equiv V,\quad HV\equiv U\pmod l .
\]
The second congruence follows from \(H^2\equiv1\bmod l\). If \(2Q\le k\), the smaller coordinate \(m\le Q\) has \(Hm<l\) and the larger \(z\le Q^2<l\). Thus \(Hm=z\). The possibility \(HU=V\) would imply \(HB^2=l^2\), impossible by coprimality. The remaining possibility \(HV=U\) gives \(B^2=Hl^2\) and \(Q^2=HV^2\).

For sharpness let \(Q\le k\), \(k\ge15\). If \(U=V\) then \(B=l\). Otherwise \(m<z\), \(m\le k\), \(z<l\), and \(Hm<2l\). The only extra possibility is
\[
                              Hm=z+l.
\]
This requires \(2m>k+1\). If \(2m\ge k+3\), then \(2z\ge5k+3\), contradicting \(mz\le k^2\). Hence \(2m=k+2,\ 2z=3k+2\). Now \(V\mid Ul^2\) by the equation for \(B^2\), and \(V\mid Vl^2\) trivially. Multiplying the shifted equation by \(l^2\) shows \(V\mid l^3\). But \(2V=k+2\) would give \(l\equiv2\bmod V\), while \(2V=3k+2\) gives \(9l\equiv-2\bmod V\). In either case \(V\mid 8\), impossible at \(k\ge15\).

### Exact minimum for the translated remainder

The following corollary is on paper. Let \(D_B=\operatorname{den}(BH/l^2-1/B)\). Then \(D_B\mid Q\). The same classification applies with \(Q=D_B\), either by repeating the proof or by taking \(x=0,\ S=-H/l^2\) in `sharp`. At \(B=l\) one has \(D_B=(k+1)/\gcd(2,k+1)\). The other possibility only occurs for \(H=s^2,\ B=sl\), when the quantity is \(4/s\), and \(s\) is odd. Consequently for \(k\ge15\)
\[
 \min_B D_B=
 \begin{cases}
 (k+1)/2 & k\text{ odd},\\
 k+1 & k\text{ even},\ H\text{ nonsquare},\\
 \sqrt H & H\text{ square}.
 \end{cases}
\]
For odd \(k\), \(H\equiv3\bmod4\) rules out the last case. This is an exact minimum for \(D_B\), a lower bound for \(q\mu_{j+1}\). The distinction accounts for the input denominator.

## Uniform growth over every three cuts

The second result works with arbitrary proposed completion roots \(B,C>0\), even when neither is the actual lcm. Let \(m=M_i,\ n=n_i,\ R=4^i,\ A=A_i\). Round 1 gives
\[
       r_i=A/m^2,\qquad m\le R n^2,\qquad
       0<r_{i+1}=r_i-1/n^2<4/n^3.
\]
Take any common positive multiple \(D\) of \(q\delta(S_i,B)\) and \(q\delta(S_{i+1},C)\).

**[Lean theorem](Pair.lean#L234).** Unless \(r_{i+1}=1/(n_{i+1}-1)^2\), one has
\[
                     n\le 2(4R)^4 D^{17}.                 \tag{1}
\]
There is no extra condition at \(r_i\). In particular, at a non-hit second cut one may take \(D=q\mu_i\mu_{i+1}\) by [arbitrary](Pair.lean#L254).

To prove (1), write
\[
       F B+D=D r_i B^2,\qquad G C+D=D r_{i+1} C^2
\]
with \(F,G\in\mathbb Z\). The [divisibility lemma](Pair.lean#L30) says that \(B^2\mid(FB+D)m^2\) implies \(B\mid Dm\). Indeed multiply by \(D-FB\) to see that \(B^2\mid D^2 m^2\). The same argument after the subtraction gives \(C\mid DBn\), using
\[
       (GC+D)(Bn)^2=((FB+D)n^2-DB^2)C^2.
\]
Define the positive integer \(t=DBn/C\). Then
\[
       D^2((FB+D)n^2-DB^2)=(GC+D)t^2.                      \tag{2}
\]
Since \(r_{i+1}\) lies strictly between reciprocal squares, \(G\ne0\). If \(G<0\) then \(C<D\) and \(1\le GC+D<4DC^2/n^3\), giving \(n\le2D\). Otherwise \(G\ge1\) implies \(n^3<4DC\). Combining \(C\le DBn,\ B\le Dm\le DRn^2\) gives
\[
                     n^2<4D^2 B,\qquad t\le 4R D^3.
\]
If \(t>Dn\) the required estimate follows at once. Otherwise reduce (2) modulo \(B\) and \(n\) using \(Ct=DBn\). This gives
\[
       Bw=D^3n^2-Dt^2,\qquad n\mid D(D^2 B^2+t^2)
\]
for a nonnegative integer \(w\le4D^5\). Multiply the second divisibility by \(w^2\) and use the first to eliminate the completion root,
\[
                  n\mid D t^2\big(D^4t^2+w^2\big).
\]
This is the key [elimination](Pair.lean#L125). The positive integer on the right is at most \(2(4R)^4D^{17}\), as required.

**[Lean theorem every_three](Pair.lean#L270).** For each \(N\ge0\) and every \(i\ge(q(N+1)^2)^{17}\), some \(j\in\{i,i+1,i+2\}\) has \(\mu_j>N\). Indeed if the second cut is a hit, the uniform post-hit bound from the previous section applies to the third. Otherwise use (1) and the [growth bound](../../proofs/StrictOrbit.lean#L130). This proves unboundedness of the entire sequence of strict lcm defects, even after minimizing separately over every positive completion root at each cut, with **no assumption on universal termination**.

## Why the combination does not yield a disproof

If all ordinary inputs terminate, the first section forces a repeated jump from \(\mu_{i+1}\le q\) to large \(\mu_{i+2}\) along the strict auxiliary process. The second section proves repeated large values in any case. In Lab D's terms, a hit can be a positive cut, but its strict successor uses \(k+1\) when \(k\) was affordable. It fails the ordinary least-square condition. Even restarting the next tail as a new input changes the denominator and permits a different bound. Consequently these results are compatible with Lab D's boundedness theorem, and neither excludes infinitely many returns to the small value.

## Verification

[Reset.lean](Reset.lean) imports `StrictOrbit` and repeats the exact [Lab D formula](../../../wsl-creative-D-unified-new-math/proofs/Recycling.lean#L275) as `OMA.Reset.defect`, avoiding a dependency on an evolving checkout. [Pair.lean](Pair.lean) imports `Reset`. The [audit script](run.sh) compiles the dependencies and both new modules using the requested lock, followed by a check of each theorem's axiom set. The [log](lean.log) records these Lean checks. The exact-minimum corollary uses the paper calculations above.

[check.py](check.py) checks 3,950,807 pairs, 520 translated rational examples and 22 lcm defects along the original strict seed. The [log](check.log) records a 669,410-bit defect after the first 22 terms. Reproduction from the workspace root uses `r2/recycling/run.sh` and `python3 r2/recycling/check.py`. No finite check establishes any infinite bound.
