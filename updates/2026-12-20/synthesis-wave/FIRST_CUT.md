# A large denominator at the first remainder below \(1/q\)

Here the continuation after the cut is completely unrestricted. The proof uses only the prefix, ordinary greedy growth and divisibility at the primes shared with its last root.

Let \(I=[1/20,1/12]\) and \(p/q\in I\) be reduced. Write \(r_j\) for the remainder after \(j\) subtractions. Stop the inspection at
\[
                  i=\min\{j:r_j<1/q\}.
\]
This includes \(r_i=0\), with denominator 1. The cut exists even on an infinite run, since the greedy roots grow and the incoming remainders tend to zero. Let \(b_i\) be the reduced denominator of \(r_i\). Fix a prime set \(S\) containing 2 and all primes of \(q\), with \(|S|=o(\log q)\). Denote by \(b_{i,\perp S}\) the part of \(b_i\) outside \(S\).

**Paper theorem.** Uniformly for \(1\le Y\le q^2\),
\[
 \boxed{\displaystyle
 \#\{p:(p,q)=1,\ p/q\in I,\ b_{i,\perp S}\le Y\}
               \le q^{1/2+o(1)} Y^{1/4}.}                         \tag{1}
\]
One can take a union over \(q^{o(1)}\) prescribed sets satisfying the size bound uniformly. In particular, for each fixed \(0<\delta\le2\), at most \(q^{1-\delta/4+o(1)}\) numerators have \(b_{i,\perp S}\le q^{2-\delta}\). For \(q=2^k\) the **full** denominator satisfies
\[
 \boxed{\displaystyle
       \#\{p:(p,q)=1,\ p/q\in I,\ b_i\le q^{3-\delta}\}
                 \le q^{1-\delta/5+o(1)}\qquad(0<\delta\le1).}      \tag{2}
\]
The exponent 2 in (1) is obtained by including the unknown cofactor of the last root in the congruence count. [FirstCut.lean](proofs/FirstCut.lean) checks the two-root congruence with partial cancellation, the finite selection of groups and the balancing of the costs. The grid and divisor estimates remain on paper.

## 1. The scale of this prefix

Write \(X=n_i\) and \(P=\prod_{j<i}n_j\), taking the empty product as 1. Since \(r_{i-1}\ge1/q\),
\[
              X\le\lceil\sqrt q\rceil,\qquad P\le q^{1+o(1)}.     \tag{3}
\]
Indeed on \(I\) the first root is 4 or 5 and the second root, when present, is at least 7. The ordinary greedy upper gap holds at every step by [the growth argument](BURN_FIBER.md#counting-earlier-roots-for-a-fixed-record). In particular \(n_j/4\le(n_{j+1}/4)^{2/3}\). There are \(O(\log\log q)\) roots in the prefix and summing this bound backwards gives \(P\le4^{i-1}X^2\). The upper bound for \(X\) uses the ordinary least admissible square, with equality at the lower endpoint of a step allowed.

If the whole inspected word through \(X\) is known, **at most one** numerator is possible. The starting value lies in the half-open interval from the known reciprocal-square sum up to that sum plus \(1/q\). The strict inequality in the definition of the cut handles its upper endpoint.

We use natural logarithms for the costs of specifying integers, and put \(Q=\log q\). Bin all sizes dyadically. The choices of length, bins and index subsets cost \(\exp(o(Q))\) overall. Splitting a fixed integer of size \(q^{O(1)}\) into \(O(\log\log q)\) ordered parts costs \(\exp(o(Q))\) choices. Primes up to \(\sqrt Q\) can use exponent lists, and the larger primes have \(O(Q/\log Q)\) occurrences each assignable to a position. The number of integers of that size supported in \(S\) is subpower as well, since distributing \(O(Q)\) exponents among \(o(Q)\) slots costs \(\exp(o(Q))\) by stars and bars.

## 2. Grid bound for the earlier powerful part

Let \(J_0\) be the product of all full prime powers in \(P\) outside \(S\) of exponent at least 2, and write \(J=\log J_0\). For a fixed box of \(J_0\), we first bound the log count by
\[
                               Q-J/2+o(Q).                         \tag{4}
\]
For an earlier word ending at \(m=n_{i-1}\), the possible initial inputs lie in a translated interval of length at most \((m-1)^{-2}-m^{-2}\ll m^{-3}\). Its grid count is at most \(1+O(q/m^3)\). Reverse growth gives \(P\le 4^{i-1}m^3\), so by (3) this count is \(\le q^{1+o(1)}/P\). For an empty earlier word the same bound holds directly.

For each \(P\) use the subpower assignment bound. Sum \(1/P\) by writing \(P=J_0 L\) and summing the harmonic series in \(L\) through \(q^{1+o(1)}\), allowing all \(L\). The powerful \(J_0\)'s in a box \([H,2H)\) number \(O(\sqrt H)\), by writing them as squares times cubes. Hence the sum of their reciprocals is \(O(H^{-1/2})\), proving (4).

## 3. A second count using the shared primes

Specify the \(S\)-parts of all roots, \(J_0\) and its assignments among the earlier roots. Also specify the part of \(X\) on primes dividing \(J_0\). This last choice costs only a subpower since \(\omega(J_0)=O(Q/\log Q)\). The log cost so far is \(J/2+o(Q)\).

Each remaining prime in \(P\) occurs at exactly one earlier index, with exponent 1. For such a prime \(r\), write \(e=v_r(X)\), \(d=v_r(b_i)\). Since \(r\nmid q\), if \(e\ne1\) there is a unique maximal root valuation, giving \(d=2\max(1,e)\) by clearing at \(r\). If \(e=1\), then \(d\) is 0, 1 or 2.

* For \(e=1,\ d\le1\), assign the prime to a label \(M_j\) at its earlier index \(j\). Let \(D_j\mid M_j\) be the product of just those primes with \(d=1\).
* Put all other remaining earlier primes into a product \(F\), and let \(R=\gcd(F,X)\). Give \(F\), its assignments and the divisor \(R\). This costs \(U+o(Q)\) where \(U=\log F\).
* Strip the \(S\)-part, the part on primes of \(J_0\), and the factor \(R\) from \(X\). Denote the resulting unknown integer by \(Z_0\). It contains each \(M_j\) once. A prime shared with \(F\) at exponent \(e>1\) retains its excess exponent \(e-1\) in \(Z_0\).

Write \(k_j=\log M_j,\ b_j'=\log D_j,\ K=\sum_j k_j,\ B=\sum_j b_j',\ Z=\log Z_0,\ D=\log b_{i,\perp S}\). Then
\[
 \boxed{\quad J+U+K\le Q+o(Q),\qquad
      0\le B\le K\le Z,\qquad 2U+2(Z-K)+B\le D.\quad}             \tag{5}
\]
The first estimate follows from \(J_0 F\prod M_j\mid P\). In the last estimate a prime of \(F\) contributes at least 2 plus twice any excess exponent, a new prime in \(X\) contributes twice its exponent, and the labels contribute \(B\). No contribution at the ignored primes is used.

At label \(M_j\), the prefix sum \(p/q-r_i\) in reduced form has denominator with exactly the \(M_j\)-supported part \(D_j\). Multiplying by a common denominator of the squares and cancelling all exterior units gives
\[
      \frac{M_j^2}{D_j}\ \Big|\ (n_j/M_j)^2+(X/M_j)^2 .            \tag{6}
\]
This is [FirstCut.pair](proofs/FirstCut.lean), with the two displayed roots and all other inspected roots as the exterior. The possibility \(D_j>1\) matters. At each prime of \(D_j\) the modulus retains exactly one power.

### How much can be saved?

Starting from cost \(Z\) to give \(Z_0\) and assign its factors, either of the following is feasible.

1. Save \(k_j\) by giving \(Z_0/M_j\) and its assignments. The right side in (6) is now known and positive, so a divisor choice recovers \(M_j\) since \(M_j\mid M_j^2/D_j\). In particular \(n_j/M_j\) is already known from the earlier assignments.
2. For a set \(A\) of earlier indices, give all \(M_j\) and \(D_j\) there. Put \(k_A=\sum_{j\in A} k_j,\ b_A'=\sum_{j\in A}b_j'\). The remaining product \(Z_0/\prod_{j\in A}M_j\) has a prescribed squared residue modulo the product of the moduli (6) for \(j\in A\). Each coefficient is a unit because \(X\) contains these primes only once. Each square root is a unit, and at each odd prime power there are at most two choices. The Chinese remainder theorem gives subpower many classes. The total cost is \(k_A+[Z-k_A-(2k_A-b_A')]_+\), up to \(o(Q)\), for a saving of
   \[
                          \min(2k_A-b_A',\,Z-k_A).
   \]
   The remaining cofactor of \(X\) is part of the unknown in this congruence.

Set \(H=\min(Z/2-B/4,2K-B)\). We can save at least \(H\). If \(H=0\) use the empty set. If some \(k_j\ge H\), use option 1. Otherwise a single group with \(2k_j-b_j'\ge H\) works in option 2 since \(k_j<H\le Z/2\). If all are smaller, accumulate groups until \(2k_A-b_A'\) first reaches \(H\), which it must since \(2K-B\ge H\). It is at most \(2H\), so \(k_A\le H+B/2\le Z-H\). This is `FirstCut.select`.

The resulting log count is at most
\[
 \begin{aligned}
 J/2+U+Z-H+o(Q)
    &\le J/2+\max\{(U+K)/2+D/4,\ D/2\}+o(Q)\\
    &\le \max\{Q/2+D/4,\ (J+D)/2\}+o(Q).                          \tag{7}
 \end{aligned}
\]
For the first branch use (5). For the second use \(U+Z-2K+B\le U+Z-K+B/2\le D/2\). Equations (4) and (7) apply to the same box. The lesser of \(Q-J/2\) and \((J+D)/2\) is at most their average \(Q/2+D/4\). Thus (7) combined with (4) gives \(Q/2+D/4+o(Q)\) in every box. This is the inequality in `FirstCut.combine` after absorbing the \(o(Q)\) in the bound on \(P\). Summing boxes proves (1).

## 4. Full denominators and consequences for any finite continuation

For a prime input denominator \(q\), every root inspected is below \(q\) for large \(q\), so \(q\mid b_i\). Consequently (1) with \(S=\{2,q\}\) gives at most \(q^{1-\delta/4+o(1)}\) numerators with \(b_i\le q^{3-\delta}\) for \(0<\delta\le2\).

Now take \(q=2^k\), \(S=\{2\}\). Every earlier root satisfies \(n_j\ll q^{1/3}\) by reverse growth from \(X\). Thus the earlier terms \(q/n_j^2\) have valuation at least \(k/3-O(1)\) at 2. For large \(k\), the last inspected term \(q/X^2\) also has positive valuation unless \(k\) is even and \(X=2^{k/2}\). This follows from \(X\le\lceil\sqrt q\rceil\). Except in that case \(q r_i\) has odd unit value at 2 because \(p\) is odd, hence \(v_2(b_i)=k\). In the exceptional case \(q/X^2=1\).

For \(0<\theta\le1/5\), if \(v_2(b_i)<(1-\theta)k\), then necessarily \(p\equiv1\bmod 2^{\lceil\theta k\rceil}\), since
\[
             q r_i=p-1-\sum_{j<i}q/n_j^2 .
\]
This includes the possibility \(r_i=0\). The congruence costs at most \(O(q^{1-\theta})\) choices. Otherwise \(b_i\le q^{3-\delta}\) requires \(b_{i,\perp S}\le q^{2-\delta+\theta}\). Apply (1) and take \(\theta=\delta/5\) to obtain (2).

For any terminating expansion, if the lcm of all later roots is \(L\), then \(b_i\mid L^2\) by clearing the later squares. In particular (1) forces \(L_{\perp S}>q^{1-\delta/2}\) outside the indicated exceptional set. For dyadic \(q\), (2) forces \(L>q^{(3-\delta)/2}\) with its own exceptional set. These are requirements on the later roots collectively. A finite completion of sufficiently large height remains possible under these estimates.

[The exact checks](experiments/first_cut.py) test 11,075 reduced inputs, including both types of shared modulus and drops in the dyadic exponent, and exhaust 29,520 small weight profiles for the choice of groups. Rebuild the finite lemmas and rerun the checks with `./verify.sh --sharing`.
