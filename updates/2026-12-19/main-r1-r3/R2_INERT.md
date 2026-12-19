# Inert slices in Round 2

Let \(\ell\equiv3\bmod4\) be prime, \(q=\ell m\le\ell^C\) and \(\ell\nmid m\). Take reduced inputs \(p/q\), and put \(N=+\infty\) for an infinite word. Both statements below are unconditional paper theorems. Write \(I=[1/20,1/12]\).

1. **Power saving in both full admissible windows.** For \(X=641/250=2.564\),
   \[
   \#\{p:N(p/q)\le\ell^X\}\ll_C q\ell^{-\delta+o(1)}
   \tag{1}
   \]
   for an absolute \(\delta>0\). This improves the \(127/50\) in [COUNTING.md](COUNTING.md).
2. **Positive proportion in \(I\).** For \(x=301/100=3.01\), a proportion bounded below by a positive constant of the reduced inputs in \(I\) have \(N>\ell^x\). More precisely, a union of intervals inside \(I\), of total length bounded below independently of \(\ell,m\), contains \(\gg_{x,C}\varphi(q)\) reduced inputs, of which at most \(q\ell^{-\delta(x)+o(1)}\) have \(N\le\ell^x\).

The constant in the second statement may be very small. It gives no upper bound on what fraction of *all* reduced inputs stop below that larger height beyond a strict saving from 1. Neither theorem rules out arbitrarily high finite stops.

## 1. Disclosing roots

We use [COUNTING.md §1](COUNTING.md) for the endpoint reduction and the prime-power argument. Remove the initial 1 if present and the consecutive prefix, retaining roots \(n_0=N,n_1,\ldots\) in reverse order. The removed roots are \(O_C(\log\ell)\). The elementary greedy bound gives \(n_{i+k}\le 4n_i^{(2/3)^k}\) and the remaining word has \(O(\log\log\ell)\) terms at the heights considered here. Write \(x\) for the proposed upper exponent, with \(x=X\) in (1). We can assume \(5/2\le x\le3.01\).

The three largest roots are exactly the \(\ell\)-multiples, all of valuation 1. Indeed \(n_3<\ell\), \(n_2<\ell^2\), and there must be at least three roots of maximum positive valuation. A unique maximum could not give denominator valuation 1 and a double maximum would make \(-1\) a square modulo \(\ell\). For \(i=0,1,2\), write \(n_i=\ell a_i\). We have
\[
 \sum_{i=0}^2 a_i^{-2}\equiv\ell p/m\pmod{\ell^2}.
 \tag{2}
\]
The triple costs only \(O(m)\) additional choices of numerator. If 0 and one other special root are known, the missing one has at most two residue classes modulo \(\ell\). For \(x<3\), \(a_1,a_2<\ell\), hence there are at most two choices. At \(x=3.01\) we charge the extra exponent \(2x/3-2=1/150\) when needed, as explained in §4.

For (1) remove from each \(n_i\) all primes dividing \(2q\) or at most the largest removed prefix root, giving \(b_i\). The removed parts, the prefix and all bookkeeping have \(\ell^{o(1)}\) possibilities. This uses the divisor and prime-support bounds in [COUNTING.md §1](COUNTING.md), first for any bounded number of leading indices and then the geometric product bound for the tail. Write \(w_M\) for the total weight of the prime valuation layers of support \(M\), in units of \(\log_\ell\). At each prime \(r\) and integer \(e\ge1\), a layer marks all \(i\) with \(r^e\mid b_i\) and has weight \(\log_\ell r\). Every occupied layer has at least two marks, since a unique maximal exponent cannot cancel. When indices are grouped, the support records a group if it contains a mark. Set
\[
 L(J)=\sum_{M\cap J\ne\varnothing}w_M,\qquad
 H_i(J)=\sum_{i\in M\subseteq J\cup\{i\}}w_M,\qquad
 D_i(J)=L(J\cup\{i\})-L(J)-2H_i(J).
\]
Here \(L\) is the log lcm. Specifying all roots in \(J\) costs \(L(J)+o(1)\) in exponent by divisors. Once these are known, adding a singleton \(i\notin J\) costs
\[
     [D_i(J)-d]_++o(1),\qquad
     d=\mathbf1_{\{i=0,\ \{1,2\}\subseteq J\}} .
     \tag{3}
\]
Indeed, put \(g=\gcd(b_i,\operatorname{lcm}_{j\in J}b_j)\) and \(H=\ell^{H_i(J)}\). Both \(g,H\) may be specified as divisors of the known lcm. For \(r\mid H\), \(v_r(g)=v_r(b_i)=v\) by repetition and the largest other exponent outside \(J\cup\{i\}\) is \(v-v_r(H)\), using zero for an empty set. Compare two candidates for the whole word with the same disclosures. The known terms cancel, so after multiplying by \(r^{2v}\), the stripped units give equal squares of \(b_i/g\) modulo \(r^{2v_r(H)}\). This gives subpower many classes modulo \(H^2\). Equation (2) adds at most two classes modulo \(\ell\) in the digit case, with \(\gcd(\ell,H)=1\). The range exponent for \(b_i/g\) is \(L(J\cup\{i\})-L(J)\), proving (3).

All these costs can be counted in dyadic boxes for the finitely many quantities used in the winning order. One may also record the products of primes with multiplicity in each of the finitely many mask classes by their dyadic sizes. This costs \(\ell^{o(1)}\), and changes each exponent inequality by \(o(1)\). The order can depend on the candidate word.

## 2. The early prefix and the finite certificate for (1)

Group indices \(j\ge7\) into three symbols \(7,8,9\), each of total geometric capacity \((2/3)^7\), using the balancing in [COUNTING.md §1](COUNTING.md). Keep \(0,\ldots,6\) as singletons. The ten capacity inequalities are
\[
 L(\{i\})\le X(2/3)^{\min(i,7)}-\mathbf1_{i<3}+o(1).
 \tag{4}
\]

**No repeated early mark except on layers of small total weight.**
Let \(E\) be the original indices \(j\ge6\), and define
\[
 \Delta=\sum_{j\in E}\log_\ell b_j-L(E).
\]
Here \(L(E)\) uses all the groups comprising \(E\). For every fixed \(\varepsilon>0\), candidates with \(\Delta>\varepsilon\) cost at most \(q\ell^{-\varepsilon+o(1)}\). In fact, if \(E\ne\varnothing\), put \(v=\log_\ell n_5\). The geometric bound gives \(\sum_{j\in E}\log_\ell b_j\le 2v+o(1)\), and \(v\le X(2/3)^5+o(1)<1/2\). Disclosing \(E\) costs at most \(2v-\varepsilon+o(1)\) if \(\Delta>\varepsilon\). These roots and the initial prefix fix the sum up to just before \(n_5\), leaving \(p/q\) in an interval of length \(O(n_5^{-2})\). Even for \(m>1\) this gives \(O(m\ell^{1-2v})\) choices after dyadic subdivision by \(n_5\). This proves the claim. If \(E\) is empty there is nothing to discard.

Thus we can delete all layers with at least two *original* marks in \(E\), of total weight at most \(\varepsilon\). The remaining masks have at least two bits set and at most one bit among \(6,7,8,9\). This leaves 309 possible masks. Each cost consisting of an initial \(L\) and at most two steps (3) changes by at most \(5\varepsilon\), since the single-step coefficients before taking positive parts lie between \(-2\) and \(1\). This deletion only bounds the exponents, and all arithmetic recoveries use the original integers.

**Orders and certificate.** Permute the three groups so that
\[
  S_i=\sum_{M\supseteq\{0,i\}} w_M+2w_{\{0,i\}},\qquad i=7,8,9
\]
are nonincreasing. Use the weights after deletion here. Write \(T=9999/10000\). For a starting set \(J\subseteq\{1,\ldots,9\}\), allow the following orders.

* Add 0 if \(J\) contains 1 or 2.
* If \(J\) contains neither, add 0 and then either 1 or 2.
* Add \(i\in\{1,\ldots,6\}\setminus J\) and then 0 whenever \(J\cup\{i\}\) contains 1 or 2.

After any such order the triple is known up to bounded choices. In particular the second type allows disclosure of the largest root before learning either other special root. A missing root is a dummy with \(b_i=1\) and zero incremental cost.

For each order, failure to have cost \(<T\) means that at least one of the linear expressions obtained by replacing every positive part in (3) independently by either its argument or zero, and adding \(L(J)\), is \(\ge T\). For a one-step order with \(\sum_{j\in J}\operatorname{cap}_j<T\), the zero alternative is impossible. There are 47 such direct constraints. The other constraints used in the certificate are the ten capacities and the two group comparisons, with the remaining order failures represented by disjunctions.

[check.py](experiments/r2_inert/check.py) checks [certificate.json](experiments/r2_inert/certificate.json) with exact rational arithmetic. Each internal node selects an order and branches over every alternative. At a leaf, the recorded positive integer combination of available rows \(a\cdot w\le b\) has nonnegative variable coefficients and strictly negative right side. The 124 leaves have maximum depth 10. The verification uses no numerical optimizer. The kernel version is [R2Inert.lean](proofs/R2Inert.lean), generated by [export.py](experiments/r2_inert/export.py) with the [linear certificate lemma](proofs/LinearCertificate.lean).

The certificate rules out simultaneous failure under (4) without the \(o(1)\) terms. Those terms cause no problem, since the finitely many inequalities are continuous and the variables bounded. Equivalently, a violating subsequence would have a convergent subsequence of weights and an exactly violating limit. With \(\varepsilon=10^{-6}\), a successful cost on the deleted vector implies an actual cost at most \(T+5\varepsilon+o(1)<1\) with fixed margin. Combining this with the discarded set and (2) proves (1).

## 3. A first positive-proportion bound up to any fixed \(x<729/256\)

The idea is to choose a positive-measure family of initial greedy words ending around \(\ell^{1/4}\). Most of the product of the selected roots is accounted for by large inert primes. This allows the remaining five roots to carry the whole repeated-maximum constraint. A spacing estimate on the grid then gives sharper sizes for the first two of those five roots.

Take \(5/2\le x<729/256\). Fix \(0<\theta<1/1000\) sufficiently small that
\[
 32x/243<3/8-2\theta,\qquad
 4(2x/3-1)+2(4x/9-1)+2(9/16+3\theta)+2(3/8+\theta)<6.
 \tag{5}
\]
Both are possible precisely with the displayed upper endpoint. Use a small fixed \(\varepsilon>0\) to pay for the exceptional part of the prefix, chosen after \(\theta\) as specified below.

### 3.1 Constructing many prefixes

Set \(D(s)=(s-1)^{-2}-s^{-2}\). At a sufficiently large new root \(s\), the full greedy cylinder has residual before this term in \([s^{-2},(s-1)^{-2})\) and after it in \([0,D(s))\). We only use child cylinders wholly contained in the parent. All new choices are strictly larger than the previous root. In particular they respect distinctness, and the width of a full cylinder for terminal prefix root \(s\) is \(D(s)\).

Start with 4, then a root \(s_0\) chosen below. For \(s_0\) sufficiently large this full cylinder lies inside \(I\), since \(1/16\) is interior to \(I\). Choose a large constant \(B\) depending on \(\theta\), and the integer \(J\ge0\) so that
\[
 A=\tfrac14\log\ell\,(2/3)^J\in[B,3B/2).
\]
Put \(s_0=\lceil e^A\rceil\). In particular \(s_0\) is bounded independently of \(\ell\), and its full cylinder has length bounded below by a positive constant depending on \(B\). For each \(i=0,\ldots,J-1\), at \(s=s_i\) use child roots \(t=s_{i+1}\) in
\[
 1+\lceil D(s)^{-1/2}\rceil \ \le\ t\ \le\
 \lfloor e^{i+5}s^{3/2}\rfloor .
 \tag{6}
\]
There is one further restriction at the last \(h\) transitions, where \(h\) is a large constant depending on \(\varepsilon\). We take \(\ell\) large enough that \(J>h\).

The lower cutoff in (6) ensures that the complete child intervals fit. At all sufficiently large \(s\) one has \(2s^{-3}\le D(s)\le3s^{-3}\). In particular each admissible choice satisfies
\[
  |\log s_{i+1}-(3/2)\log s_i|\le i+5,\qquad
  |(2/3)^j\log s_j-A|\le 1+\sum_{i\ge0}(2/3)^{i+1}(i+5)=15.
\]
By choosing \(B\) large, all branches satisfy
\[
  |\log_\ell s_J-1/4|\le\theta/4,\qquad
  \log_\ell s_j\le 0.26(2/3)^{J-j}\quad(0\le j\le J).
 \tag{7}
\]
The integer choice of \(J\) is harmless because \(s_0\) adjusts within its bounded range.

Before the final \(h\) transitions the retained fraction of each parent length is at least
\[
 (1+\sqrt{D(s)})^{-2}-2e^{-2(i+5)}
 \ \ge\ 1-2\sqrt{D(s)}-2e^{-2(i+5)}.
\]
Indeed the sum of \(D(t)\) telescopes and the floor in the upper cutoff costs at most a factor 4 in the omitted inverse square. The losses have uniformly summable upper bounds by \(\log s_i\ge (B-15)(3/2)^i\). Taking \(B\) large, their total is below \(1/2\).

In each of the last \(h\) transitions put \(Y=s^{3/2}\) and require
\[
 Y\le t\le2Y,\quad
 r\mid t,\qquad Y^{1-\eta}\le r\le Y^{1-\eta/2},\qquad
 r\equiv3\pmod4,\quad r\text{ prime},
 \tag{8}
\]
where \(0<\eta<1/10\) is fixed and small. These intervals are inside (6) for large \(s\), and all these \(Y\) tend uniformly to infinity as \(\ell\) grows. By the prime number theorem in the fixed progression \(3\bmod4\) and partial summation,
\[
 \sum_{\substack{Y^{1-\eta}\le r\le Y^{1-\eta/2}\\ r\equiv3\bmod4,\ r\ {\rm prime}}}
 \frac1r\ \longrightarrow\ \frac12\log\frac{1-\eta/2}{1-\eta}>0 .
\]
Each such \(r\) has at least \(Y/(2r)\) multiples in \([Y,2Y]\) for large \(Y\). Since \(Y^{2(1-\eta)}>2Y\), two such primes cannot share a multiple there and no square of one divides \(t\). This proves \(\gg_\eta Y\) admissible children, a fraction \(\gg_\eta1\) of parent length by \(D(t)\gg Y^{-3}\). Requiring this a fixed \(h\) times still retains positive total length. Each distinguished prime exceeds the preceding root, so these primes are distinct.

For each complete prefix put
\[
 F=4\prod_{j=0}^{J-h}s_j
        \prod_{j=J-h+1}^J (s_j/r_j),
\]
where \(r_j\) is the distinguished prime in (8). From (7) and \(t/r\le 2Y^\eta\) we have
\[
 \log_\ell F\le 0.78(2/3)^h+0.78\eta+o(1)\le\varepsilon
 \tag{9}
\]
for \(h\) sufficiently large and \(\eta\) sufficiently small.

### 3.2 The grid and the next two roots

In each final cylinder with prefix sum \(S\), retain only
\[
 D(s_J)/4 \ \le\ p/q-S\ <D(s_J)/2 .
 \tag{10}
\]
The union still has length bounded below, and the cylinders are disjoint. Their individual retained lengths are \(\gg\ell^{-3/4-3\theta/4}\). The count of reduced inputs in an interval of length \(\lambda\) is \(\varphi(q)\lambda+O(2^{\omega(q)})\) by inclusion-exclusion. Since \(q\ge\ell\), \(q\le\ell^C\), the error is negligible relative to the main term even on each of these individual intervals. Thus (10) contains \(\gg_{x,C}\varphi(q)\) reduced grid points.

Put \(T=\ell D(s_J)/4\), \(t=p/m-\ell S\) and \(f(t)=\sqrt{\ell/t}\). Within this interval \(T\le t<2T\). Set \(v=\frac12(1-\log_\ell T)\), so that \(|v-3/8|<\theta\) by (7). The next greedy root is \(\lceil f(t)\rceil\), of exponent \(v+o(1)\).

For each residue class of \(p\bmod m\), \(t\) lies on a translate of the unit grid. Uniformly in that translate, only \(O(T\ell^{-\theta})\) points satisfy
\[
                 \|f(t)\|\le \ell^{-2\theta}.
\]
To prove this, put \(U=\lfloor\ell^\theta\rfloor\) and consider such points in increasing order. At most \(1+T/U\) lack a successor within \(U\). For gap \(1\le d\le U\), put \(g_d(t)=f(t)-f(t+d)\) on the indicated interval where both arguments lie in it. The derivative has constant sign and absolute value comparable to \(d\Lambda\), with
\[
 \Lambda=\ell^{1/2}T^{-5/2}=\ell^{5v-2}.
\]
Both endpoint conditions force \(g_d(t)\) within \(2\ell^{-2\theta}\) of an integer. There are \(O(1+dT\Lambda)\) eligible integers, each giving \(O(1+\ell^{-2\theta}/(d\Lambda))\) grid points by the mean value theorem. Since \(T\Lambda=\ell^{3v-1}\gg1\), summing over \(d\) gives
\[
 O(T\Lambda U^2+TU\ell^{-2\theta})=O(T\ell^{-\theta}),
\]
using \(\theta<1/1000\). This proves the asserted bound. Summing over the \(m\) translates and all disjoint intervals costs \(O(q\ell^{-\theta})\) points, even without coprimality.

On the remaining grid points, the residual after \(\lceil f(t)\rceil\) is
\[
 f(t)^{-2}-\lceil f(t)\rceil^{-2}\gg\ell^{-2\theta} f(t)^{-3}>0.
\]
Consequently the next root has exponent at most \(3v/2+\theta+o(1)\le9/16+3\theta\). Both these roots are below \(\ell\). If \(N\le\ell^x\), there are at most five terms after the prefix by (5), since a sixth would force the first root after it to be \(\le4\ell^{32x/243}\). There must be at least five, as the final three are multiples of \(\ell\). Using reverse indices we therefore have exactly \(n_4,n_3,n_2,n_1,n_0\) after the prefix in chronological order, with
\[
             \log_\ell n_4\le3/8+\theta,\qquad
             \log_\ell n_3\le9/16+3\theta .
 \tag{11}
\]

### 3.3 The five-root inequality

Pay \(F\) from (9), of cost at most \(\varepsilon\). Specify the \(h\) exceptional cofactors \(s_j/r_j\) as divisors of \(F\) at subpower cost. Strip the primes of \(2qF\) from the five roots, obtaining \(b_i\). The five removed parts have only subpower many choices by the prime-support bound. Every remaining layer has at least two marks **among the five**. For a prime absent from the prefix this is the usual unique-maximum obstruction. Any remaining prime in the prefix is one of the inert \(r_j\), occurs just once there and has prefix valuation 1. Its overall maximum must occur at least three times, by integrality at that prime and nonsquareness of \(-1\), so at least two occurrences of the maximum remain.

For (3) there is a detail concerning the earlier terms. The maximum defining \(H_i(J)\) now only runs over the five roots. At every disclosure step, after the integer \(H\) is known, indicate for each of the \(h\) distinguished prefix primes whether it divides \(H\) and, if so, disclose it as a divisor of \(H\). This costs only a subpower and fixes the entire corresponding prefix term because its cofactor is known. For any \(r\mid H\) all other unknown prefix terms are \(r\)-integral. Thus the comparison proving (3) is still valid. This step is needed even if the stripped prefix primes themselves cost a positive power to specify in full.

For brevity concatenate indices of a set in subscripts. Let \(u_i=L(\{i\})\). Define
\[
 K_J=L(J\cup\{0\})-2H_0(J),\qquad
 C_{12}=L(12)-2w_{\{1,2\}}.
\]
There are four alternatives.

* Start with \(J=1,\ 23\) or \(24\), then add 0, at cost \(\max(L(J),K_J)\).
* Start with 2, then disclose 1 by (3), at cost \(\max(u_2,C_{12})\). Now every layer meeting 0 outside 1 and 2 must also meet 3 or 4. The log range for the remaining part of \(b_0\) is at most \(u_3+u_4<1\), so (2) finishes at subpower cost.

The initial costs \(u_1,u_2+u_3,u_2+u_4,u_2\) are all below 1 by fixed margins by (11) and \(u_i\le x(2/3)^i-1+o(1)\) for \(i<3\). The key layer inequality is
\[
 2K_{1}+K_{23}+K_{24}+2C_{12}
       \ \le\ 4u_1+2u_2+2u_3+2u_4.                   \tag{12}
\]
It can be verified separately for the 26 subsets of size at least two in the five-element set, using \(K_J\) coefficient
\(\mathbf1_{M\cap(J\cup\{0\})\ne\varnothing}-2\mathbf1_{0\in M\subseteq J\cup\{0\}}\)
and \(C_{12}\) coefficient
\(\mathbf1_{M\cap\{1,2\}\ne\varnothing}-2\mathbf1_{M=\{1,2\}}\).
[R2InertPrefix.lean](proofs/R2InertPrefix.lean) proves this finite assertion by kernel reduction and the sum over arbitrary real nonnegative layer weights. See also the elementary verification in [phase.py](experiments/r2_inert/phase.py).

By (5) the right side in (12) is below 6 by a fixed margin. At least one of the four alternatives therefore has total cost, before paying for \(F\), below 1 by a fixed margin \(\rho(x,\theta)>0\). We may take \(\varepsilon<\rho/2\) in (9). Equation (2) gives a count \(\ll q\ell^{-\rho/2+o(1)}\) outside the spacing exceptions, proving this first bound. All interval constructions and estimates are uniform in \(m\) as stated.

## 4. A joint disclosure and a positive proportion through \(3.01\)

Change the phase in §3 and use a second way of spending the prime digit. The same set of grid points will work at \(3.01\) as for the hand estimate below 3.

### 4.1 Adjusting the sizes

Take the following exact values
\[
 x=3.01,\qquad v_*=0.3965,\qquad \theta=0.00003,\qquad a_*=\tfrac23v_*.
\]
In §3.1 replace \(1/4\) in the definition of \(A\) and the target in (7) by \(a_*\). Replace \(0.26\) in (7) by \(0.27\) and \(0.78\) in (9) by \(0.81\). The bound on normalized log errors remains 15, so choosing \(B\) sufficiently large gives \(|\log_\ell s_J-a_*|\le\theta/4\) and the new geometric upper bounds. The cylinders in (10) have lengths \(\gg\ell^{-3a_*-3\theta/4}\), still much longer than \(1/q\). Thus the same argument gives \(\gg_C\varphi(q)\) reduced inputs.

The spacing proof of §3.2 now uses \(|v-v_*|<\theta\). Its two necessary estimates hold because
\[
  3(v_*-\theta)-1>0,\qquad 5(v_*+\theta)-2+3\theta<0 .
\]
We again discard \(O(q\ell^{-\theta})\) points. Since \(32x/243<v_*-2\theta\), a finite stop with \(N\le\ell^x\) again has exactly five terms after the prefix. Their stripped exponents satisfy
\[
 (u_0,u_1,u_2,u_3,u_4)
 \ \le\ (x-1,\ 2x/3-1,\ 4x/9-1,\ 0.595,\ 0.3966)+o(1)
 \tag{13}
\]
componentwise. Here \(3v_*/2+3\theta<0.595\) and \(v_*+\theta<0.3966\). The repeated-maximum argument and the disclosure of prefix terms at prime divisors of a CRT modulus in §3.3 apply without change. In particular all valuation layers now have at least two marks among the five late roots. We can still choose \(\varepsilon\) in (9) arbitrarily small before constructing the cylinders.

### 4.2 Revealing a common factor of two special roots

Write \(A_0=\{0,1,2\}\). Let \(B_0\) be any nonempty proper subset of \(A_0\) meeting \(\{1,2\}\), and let \(Y\) be the product of the prime layers whose intersection with \(A_0\) is exactly \(B_0\), counted with multiplicity. Write \(y_{B_0}=\log_\ell Y\). Every \(a_i\) with \(i\in B_0\) is a multiple of \(Y\). Disclose the product of the *other* layers meeting \(A_0\), costing
\[
                       L(012)-y_{B_0} .
 \tag{14}
\]
This product is \(\operatorname{lcm}(b_0,b_1,b_2)/Y\), and each \(b_i/Y^{\mathbf1_{i\in B_0}}\) divides it. Hence divisors, together with the known stripped parts, specify \(c_i=a_i/Y^{\mathbf1_{i\in B_0}}\) at subpower cost. No coprimality between different layers at the same prime is needed. The integers \(c_i,Y\) are all units modulo \(\ell\).

Multiply (2) by \(Y^2\) and reduce modulo \(\ell\). This gives
\[
        \sum_{i\in B_0}c_i^{-2}
        +Y^2\sum_{i\in A_0\setminus B_0}c_i^{-2}=0
        \qquad\text{in }\mathbb F_\ell .
\]
Each sum contains one or two nonzero squares, so both sums are nonzero by inertness. This gives at most two residue classes for \(Y\), hence at most \(O(1+\ell^{2x/3-2})\) values because \(Y\) divides one of \(b_1,b_2\). Disclosing this one integer supplies the entire triple. For \(B_0=\{0,1\}\), the saving in (14) uses every layer meeting these two special roots and missing 2, whether or not it also meets 3 or 4. For \(B_0=\{0\}\) the upper bound on \(Y\) would fail, and we never use that case.

### 4.3 A short proof for every fixed \(x<3\)

Retain the same choice of phase and now impose \(N\le\ell^x\) for \(5/2\le x<3\). Only the first three entries in (13) change. Write \(C'=L(012)-y_{\{0,1\}}\). Then
\[
 K_1+K_{23}+K_{24}+C'
       \ \le\ u_1+3u_2+2u_3+2u_4 <4
 \tag{15}
\]
with fixed margin, since \(u_1\le1+o(1)\), \(u_2\le1/3+o(1)\) and \(u_3+u_4\le0.9916+o(1)\). The first inequality follows by checking the 26 masks as in (12), now with coefficient
\(\mathbf1_{M\cap A_0\ne\varnothing}-\mathbf1_{M\cap A_0=\{0,1\}}\)
for \(C'\). The finite and summed versions are proved in [R2InertPrefix.lean](proofs/R2InertPrefix.lean). The three \(K\) alternatives have initial costs \(u_1,\ L(23),\ L(24)\), each strictly below 1 by a fixed margin when \(x<3\). The fourth alternative uses (14) with bounded final recovery. Thus at least one order saves a fixed power. As in §3.3 take the defect budget \(\varepsilon\) smaller than this saving. The upper bound \(u_1<1\) for the first alternative is the reason this short proof stops at 3.

### 4.4 The finite inequality at \(301/100\)

Return to (13) with \(x=301/100\) and put \(T'=993/1000\). The following costs *before* the final digit recovery cannot all be \(\ge T'\).

* The five expressions (14) for the allowed \(B_0\).
* The direct costs from (3) of starting with \(J\subseteq\{1,2,3,4\}\) meeting \(\{1,2\}\), then adding 0, whenever the sum of the upper capacities of \(J\) in (13) is \(<T'\).
* The costs of starting with the indicated set in the first column, then adding the next two roots by (3).

| Initial set | First pivot | Second pivot |
|---|---:|---:|
| \(2\) | 3 | 0 |
| \(24\) | 3 | 0 |
| \(2\) | 1 | 0 |
| \(34\) | 0 | 1 |
| \(2\) | 4 | 0 |
| \(3\) | 1 | 0 |
| \(3\) | 0 | 1 |

In the last group the quantities in (3) use the updated disclosed set at each step. The digit in (3), if taken, applies only for root 0 with both 1 and 2 already known. The exact verification is [joint.py](experiments/r2_inert/joint.py) with [joint.json](experiments/r2_inert/joint.json). It uses 26 weights and 13 fixed rows. The seven two-pivot orders give four-way splits as in §2. There are 28 leaves and maximum depth six. The kernel verification, generated by [export_joint.py](experiments/r2_inert/export_joint.py), is [R2InertJoint.lean](proofs/R2InertJoint.lean). The \(o(1)\) in the capacities is absorbed by compactness as in §2.

After any of these orders the remaining expenditure is at most \(1/150+o(1)\). For the first group this is the charge for \(Y\) in §4.2. For the other groups we have 0 and at least one other special root. If a special root is still missing, (2) modulo \(\ell\) determines it up to two classes, each giving \(O(1+\ell^{2x/3-2})\) values. Thus the additional charge occurs at most once. The bound on the total cost for the triple, excluding \(F\), is
\[
                       0.993+1/150+o(1)=1-1/3000+o(1).
\]
Take \(\varepsilon=1/10000\) in (9), and use (2) modulo \(\ell^2\) to recover the numerator up to \(O(m)\) choices. Adding the \(O(q\ell^{-\theta})\) spacing exceptions proves the second theorem with \(\delta(x)=0.00003\). The conclusion is uniform for the individual prime slice \(q=\ell\) and for every stated cofactor \(m\).

## 5. A version with arbitrarily late roots after the last inert multiple

For a finite stop write \(B_\ell\) for the largest root divisible by \(\ell\). Define
\[
 R=\prod_{\substack{r\ {\rm prime},\ r\nmid 2q\\
      r\mid n\ {\rm for\ some\ root}\ n\le B_\ell\\
      r\mid n'\ {\rm for\ some\ root}\ n'>B_\ell}}r .
\]
Only distinct shared primes are charged here. The following bounds are for the **whole union** of qualifying terminal heights, with no factor from summing bins.

* In (1) one can replace \(N\le\ell^{2.564}\) by \(B_\ell\le\ell^{2.564},\ R\le\ell^{10^{-6}}\), with a possibly smaller fixed power saving.
* In the selected intervals of §4, the exceptional upper bound also holds for \(B_\ell\le\ell^{3.01},\ R\le\ell^{1/10000}\). Here one may even charge only primes shared between the last five roots through \(B_\ell\) and the roots after \(B_\ell\).

For the first claim apply the endpoint reduction to the word cut at \(B_\ell\). To justify the bound on the consecutive prefix, let \(K\) be its greatest root and \(W\) the product of the remaining suffix roots through the cut. Then \(W\le\ell^{O(1)}\) by reverse growth. For large \(K\) every prime \(r\in(K/2,K]\) occurs once to exponent 1 in the consecutive prefix. Either \(r\mid W\), or \(r\) occurs after the cut, or \(r^2\mid q\). The product of these primes is at most \(2qRW\), allowing even the primes dividing \(2q\) to be charged in full. The elementary lower bound in [ENDPOINTS.md](repo-latest/docs/ENDPOINTS.md) gives \(K=O_C(\log\ell)\). For the second claim the selected cylinders already have a large skip, and the first two roots after the prescribed prefix are below \(\ell\) outside the same spacing exceptions. They precede \(B_\ell\), and the argument from (5) bounds the count of roots from that prefix through \(B_\ell\) by five.

In both cases specify \(R\) first at the stated exponent cost, and remove the primes of \(R\) as well in forming each \(b_i\). This still leaves subpower many choices of the stripped parts, since \(R\le\ell^{O(1)}\). Every later term is integral at each remaining prime of a disclosed root. For the second claim only the five roots matter for this assertion. In addition the later terms are integral at \(\ell\) by definition of the cut. Consequently all the layer rules, congruences and numerator recovery steps remain valid without specifying the later roots, and the grid estimates use only actual initial segments. In §2 use \(\varepsilon=10^{-5}\) for the deleted layers. The discarded words then cost at most \(q\ell^{-10^{-5}+10^{-6}+o(1)}\), and the ordinary orders have cost at most \(0.9999+5\cdot10^{-5}+10^{-6}+o(1)\) before the \(O(m)\) numerator recovery. In §4 the extra \(1/10000\) together with (9) costs \(2/10000<1/3000\), also leaving a larger margin than the spacing loss. These estimates give no control of words above the indicated cutoffs or with substantial shared prime support.

## 6. Scope of the Lean results

The Lean files prove the finite linear incompatibilities in §§2 and 4.4, the individual layer and weighted inequalities in §§3.3 and 4.3, the field lemmas for the common-factor digit and the phase budget calculations. They also prove the weaker five-root budget at \(27/10\) used in the other prefix argument. The analytic counting steps, construction of cylinders, asymptotic prime estimates, and passage from the greedy process to the inequalities are paper proofs. No external arithmetic conjecture is used. These results provide lower bounds on terminal heights, and they do not imply nontermination.
