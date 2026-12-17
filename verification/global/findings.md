# Height counting via the largest root and the Chinese remainder theorem

The following is an elementary paper proof, including a route past the baseline lcm count. The accompanying script checks finite instances of the arithmetic and growth assertions. This does not settle nontermination.

## Counting theorem

Write \(a=\pi^2/6-1\). Fix \(\eta>0\) and work in \([0,a-\eta]\cup[1,1+a-\eta]\). For a positive terminating reduced rational \(p/q\), let \(X\) bound its final root. Define
\[
 s(q)=\prod_\ell \ell^{\lfloor v_\ell(q)/2\rfloor},
 \qquad b(q)=\prod_{\substack{\ell\mid q\\\ell=2\text{ or }\ell\equiv1\pmod4}}\ell.
\]
For \(S,B\ge1\), the number of such inputs with \(s(q)\le S\), \(b(q)\le B\) and final root \(\le X\) is at most
\[
                  S B^{1/6} X^{1+o_\eta(1)}.                         \tag{1}
\]
The same proof allows the smaller parameter \(B\) to bound just the primes in \(q\) that occur in a simple pair with the largest root, defined below. The bound is uniform in \(S,B\). In particular no denominator bound is required in (1).

### Growth and describing a tuple

The greedy choices are strictly increasing roots. Indeed, an unused smaller positive root was unaffordable at its first rejection and remains so. A positive input never affords the root 0. Above 1 remove the initial 1, leaving the same choices as for the shifted input. Suppose a chosen root \(n\ge5\) has an unused predecessor. The remainder afterwards is less than \((2n-1)/(n^2(n-1)^2)\), which is both \(<4/n^3\) and \(<1/(n+1)^2\) for \(n\ge5\). Thus the next root, if any, is greater than both \(n+1\) and \(n^{3/2}/2\), perpetuating the skip.

The initial part before the first such skip has bounded roots in terms of \(\eta\). If no root among 2,3,4 was skipped up to that point, this follows because the sum from 2 through \(m\) tends to \(a\). If a root among 2,3,4 was skipped, let \(j\) be the *last* such skipped root before the consecutive portion, so the algorithm cannot spend as much as \(1/j^2\) after rejecting it. But \(\sum_{n>j}1/n^2>1/j^2\) for these three \(j\), giving an absolute bound on the length of that portion. This argument includes termination before any ordinary large skip.

Order the tuple backwards, \(n_0=N>n_1>\cdots>n_k\). On the suffix with the skip property, \(\log(n/4)\) grows by at least a factor \(3/2\) in forward time, so \(k=O_\eta(1+\log\log X)\) and \(n_i\le C_\eta X^{(2/3)^i}\) everywhere. In particular
\[
 \prod_{i\ge1} n_i\le X^{2+o_\eta(1)},\qquad L=\operatorname{lcm}(n_i)\le X^{3+o_\eta(1)}.            \tag{2}
\]
For any given integer \(V\le X^{O(1)}\), specifying divisors \(v_i\mid V\) with \(v_i\le n_i\) at these positions costs \(X^{o_\eta(1)}\) possibilities. To see this, fix \(r\), use the elementary divisor bound \(\tau(V)=V^{o(1)}\) on the first \(r\) positions, and use the size bounds at all later positions. Their product of range lengths is at most \(C_\eta^{k+1} X^{3(2/3)^r}\). Then let \(r\to\infty\). The divisor bound itself follows from \(h+1\le \ell^{\varepsilon h}\) for primes \(\ell\ge 2^{1/\varepsilon}\), with a bounded factor per smaller prime. This avoids erroneously raising a divisor bound to a growing power.

### A decomposition of the lcm

For every prime \(\ell^e\parallel L\), if exactly one root has valuation \(e\), the sum of the reciprocal squares has valuation \(-2e\) at \(\ell\). Multiply by \(\ell^{2e}\) to see the unique unit. Partition the full powers of \(L\) in this order.

* Put the ones with \(v_\ell(q)=2e\) into a product \(U\), so \(U\mid s(q)\).
* Of the rest, put those with \(e\ge2\) into \(W\). This is a powerful number, with at least two roots attaining each maximal exponent.
* Of the remaining simple primes, put those occurring at exactly two roots, one of them \(n_0\), into \(d_i\) if the other one is \(n_i\). Put \(D=\prod_{i\ge1}d_i\).
* Put all leftover simple primes into \(R\). Every one occurs in at least two roots other than \(n_0\).

The products \(U,W,R,d_1,\ldots,d_k\) are pairwise coprime. Write \(n_0=u_0D\) and \(n_i=u_i d_i\) for \(i>0\), where \(u_i\mid UWR\). Then
\[
               D R^2 W\le \prod_{i\ge1}n_i\le X^{2+o_\eta(1)}.       \tag{3}
\]
There are \(O(\sqrt Y)\) possibilities for a powerful number \(\le Y\), since each can be written as \(h^2 j^3\), summed over \(j\) using \(\sum j^{-3/2}<\infty\).

### A simultaneous congruence

For \(\ell\mid d_i\), all other terms besides the two involving \(n_0,n_i\) are integral at \(\ell\). Clearing those two terms gives
\[
 \frac{d_i^2}{c_i}\ \bigg|\ u_0^2(D/d_i)^2+u_i^2,\qquad c_i=\gcd(d_i,q).           \tag{4}
\]
Indeed \(v_\ell(q)\le1\) and both terms inside the squares are units at \(\ell\). Consequently \(-1\) is a square modulo every \(\ell\mid d_i\) and hence \(\ell=2\) or \(\ell\equiv1\pmod4\), by Fermat's little theorem. Thus \(C=\prod_i c_i\le\min(D,B)\).

Fix \(U,W,R\), a dyadic interval for \(D\), and the \(u_i\). In the next bounds \(D\) denotes either the actual value or its dyadic size, which changes the estimates by absolute factors. The number of possible \((d_i)\) is
\[
                     \le D^{1/2} B^{1/6} X^{o_\eta(1)}.                \tag{5}
\]
If some \(d_i\ge\sqrt D\), specify the product of all the others (at most \(\sqrt D\)), then their values as divisors of that product using (2). Equation (4) makes \(d_i\) a divisor of a known nonzero integer of size \(X^{O(1)}\), so it has only \(X^{o(1)}\) possibilities.

Otherwise partition the indices into three bins with products \(A_j\le\sqrt D\). Start with singleton bins and repeatedly merge the two having smallest products while there are at least four. Their product is at most \(\sqrt D\). Empty bins are allowed. Let \(C_j\) be the product of the \(c_i\) in bin \(j\), and select a bin \(I\) maximizing \(A_j^2/C_j\). With \(A=A_I\) and \(M=A^2/C_I\) we have
\[
 \min(D/A,M)\ge \min\left(\sqrt D,(D^2/C)^{1/3}\right)
                     \ge \sqrt D\, B^{-1/6},                          \tag{6}
\]
using \(C\le\sqrt{D B}\).

Specify the bin membership and dyadic sizes of \(A,C_I\), at a cost of at most \(3^{k+1} O((1+\log X)^2)=X^{o_\eta(1)}\), since \(C_I\le A\le D\le X\). Specify \(A\) itself and the \(d_i,c_i\) for \(i\in I\) by divisors, costing \(A X^{o_\eta(1)}\). For the remaining unknown product \(Z=D/A\), the conditions (4) on that bin read
\[
            (u_0 A/d_i)^2 Z^2\equiv-u_i^2\pmod{d_i^2/c_i}.
\]
The coefficient and the right side are units. These coprime moduli give \(X^{o(1)}\) possible residue classes modulo \(M\) by the Chinese remainder theorem, since each prime or prime square has at most two square roots of a unit in this setting (for odd primes lift each simple root, and check mod 2 and 4 directly). There are consequently at most \(X^{o(1)}(1+D/(AM))\) choices for \(Z\), and the remaining \(d_i\) are divisors of \(Z\). The total cost is at most \(X^{o_\eta(1)}(A+D/M)\), giving (5) by (6). The case \(D=1\) is immediate.

Finally sum over \(k\) and the dyadic ranges for \(D,W\), with at most \(O_\eta((1+\log\log X)(1+\log X)^2)\) choices by (2). The factors from \(U,R,W,(u_i),(d_i)\), respectively, are bounded in product by
\[
 S\cdot\frac{X^{1+o_\eta(1)}}{\sqrt{D W}}\cdot O(\sqrt W)\cdot X^{o_\eta(1)}
       \cdot\sqrt D B^{1/6} X^{o_\eta(1)}.
\]
This determines the tuple and hence the sum, proving (1). When only the term 1 occurs, or the original input is zero, the exceptional cases are harmless.

## Consequences

1. In either admissible window, among reduced rational inputs \(p/q\) with \(q\le Q\), the number terminating by largest root \(Q^{11/6-\varepsilon}\) is \(o(Q^2)\) for fixed \(0<\varepsilon<11/6\). Indeed \(s(q)>Q^{\varepsilon/2}\) affects only \(O(Q^{2-\varepsilon/2})\) inputs, by summing multiples of squares. Apply (1) with \(B=Q\) to the others. Remove the fixed endpoint margin by letting \(\eta\to0\) after the large-\(Q\) limit, since a strip of width \(\eta\) contains \(O(\eta Q^2+Q)\) such inputs. The denominator for relative density really is of order \(Q^2\), for example by the elementary coprime lattice count using Möbius inversion.
2. The exponent **11/6 itself** is valid. For any fixed small \(\delta>0\), restrict to denominators divisible by a prime \(\ell\equiv3\pmod4\) in \((Q^\delta,Q^{1/4}]\). Then \(B\le Q^{1-\delta}\), so the preceding proof works with \(S=Q^{\delta/12}\) at \(X=Q^{11/6}\). The fraction of denominators missed tends to zero in the iterated limit \(Q\to\infty\), \(\delta\downarrow0\), by the elementary argument below.
3. A separate fixed-denominator restriction holds for *every* odd prime \(\ell\equiv3\pmod4\) with \(v_\ell(q)\) odd. At least three roots attain the maximum exponent \(e\) of \(\ell\). One would give the even valuation \(2e\), and two also give \(2e\) since \(-1\) is a quadratic nonresidue. Thus \(n_2\ge\ell^e\), forcing \(N\gg_\eta \ell^{9e/4}\) by two growth steps. In particular for such prime denominators \(q\), one has \(N\gg_\eta q^{9/4}\).
4. For a **single fixed denominator** \(q\), the same encoding saves an additional factor from prime labels already prescribed by \(q\). The separate bound is developed below.

### Elementary density at the boundary

For completeness, \(\sum_{\ell\le z,\ \ell\equiv3(4)} 1/\ell=\frac12\log\log z+O(1)\) follows as follows. At \(s=1+t>1\), the Euler products for \(\zeta(s)\) and the alternating odd series \(L(s,\chi_4)=1-3^{-s}+5^{-s}-\cdots\) give respectively \(\sum_\ell\ell^{-s}=\log(1/t)+O(1)\) and \(\sum_\ell\chi_4(\ell)\ell^{-s}=O(1)\), since \(2/3\le L(s,\chi_4)\le1\) and prime-power terms of order two and up have bounded sum. These products follow by absolute convergence. Subtract and halve, handling 2 separately. Set \(t=1/\log z\). The elementary bound \(\#\{\ell\in[2^j,2^{j+1})\}\ll 2^j/j\) follows because primes strictly between \(m\) and \(2m\) divide \(\binom{2m}m\le4^m\), with \(m=2^j\). Below \(z\) replacing \(\ell^{-1-t}\) by \(1/\ell\) costs \(O(t\log z)=O(1)\) by these dyadic counts and \(1-e^{-x}\le x\). Above \(z\) the tail costs \(O(\sum_{j\ge\lfloor\log_2 z\rfloor}2^{-jt}/j)=O(1)\).

For a uniformly selected integer \(q\le Q\), count the primes in the specified range dividing it. Its expectation is \(H+o(1)\), where \(H\) is the sum of their reciprocals, and its variance is at most \(H+o(1)\) by counting multiples of the primes and their pairwise products. The floor errors total \(O(Q^{1/2}/Q)\) in the second moment. As \(H=\frac12\log(1/(4\delta))+O(1)\), Chebyshev's inequality implies the claim. Each missed denominator contributes only \(O(Q)\) numerators.

## What the method leaves open

No bound on a final root when it exists has been shown from above. The density conclusion is compatible with termination for every rational at still larger roots. Nor is the quantifier on an asymptotic density a statement about a fixed infinite orbit. Counting with too many dyadic boxes for the enormous roots, treating prime divisibility at different times as independent, or fixing a long prefix and letting the height of the input grow would each lose the needed control.

One route to strengthen (1) is to use congruences at primes involved in three or more roots simultaneously. For an index set containing index 0, take simple primes outside \(U\) occurring at the largest root and at other roots only within the set. Each such prime \(\ell\) gives a simultaneous constraint modulo \(\ell^2/\gcd(\ell,q)\). This works whenever the only unknown root among those affected by the constraints is the largest one. The excluded variables can then be other labels containing index 0 and no other index of the subset. The tradeoff is between the product of usable moduli and the range remaining for the excluded variables. This remains a concrete combinatorial optimization problem.

## A uniform estimate on one denominator

Define
\[
 H(q)=\prod_{v_\ell(q)\ \mathrm{odd}}
 \ell^{\lceil v_\ell(q)/2\rceil (1+\mathbf 1_{\ell\equiv3\pmod4})}.
\]
The count on a fixed denominator \(q\), in the same windows and with \(N\le X\), is at most
\[
                        \frac{X^{1+o_\eta(1)}}{\sqrt{H(q)}}.             \tag{7}
\]
Indeed, \(q\mid L^2\), so \(q\le X^{6+o_\eta(1)}\) if there is any such input. First encode the part of \(L\) supported on primes of \(q\). There are only \(X^{o_\eta(1)}\) possibilities, since its exponent sum is at most \(O_\eta(\log X)\), spread among \(\omega(q)=o_\eta(\log X)\) primes by the divisor bound. The stars-and-bars count is \(\binom{O_\eta(\log X)+\omega(q)}{\omega(q)}=X^{o_\eta(1)}\), by the usual factorial lower bound. Describe the corresponding parts of the roots by (2).

If \(v_\ell(q)\) is odd, at least two roots attain the maximum valuation \(e\ge\lceil v_\ell(q)/2\rceil\), or at least three for \(\ell\equiv3\pmod4\), as above. Thus the primes just encoded contribute at least \(H(q)\) to the product of roots other than the largest. Apply (3) to the primes *outside* \(q\), with upper bound \(X^{2+o_\eta(1)}/H(q)\). There is no exceptional factor \(U\) among the remaining primes, and all the remaining \(c_i\) equal 1. The derivation of (5) with \(B=1\) still works because the already specified parts are coprime to the remaining labels. This proves (7).

## Exploratory calculations that did not enter (1)

A first lcm argument used only \(L^2\le s(q)\prod n_i\), giving the density exponent \(4/3\). Improvement by independent pair deletions gave \(162/97\). In the four largest roots, any matching of simple pair labels can be reconstructed from all the other labels by (4). At least one of the three perfect matchings accounts for a third of the logarithmic weight of these pairs. More generally one can use the same procedure for pair layers of repeated primes, charging the first \(\lfloor v_\ell(q)/2\rfloor\) levels to \(s(q)\). To see this, the upper levels supported exactly on \(i,j\) give a factor \(d\) dividing the sum of the squares of the two roots after stripping \(d\). If the common top exponent is \(e\) and the layer begins at height \(f+1\), the outside roots have valuation at most \(f\), and \(v_\ell(q)\le2f+1\), so the sum of stripped squares has valuation at least \(2e-(2f+1)\ge e-f\). The other high levels cover at least two roots. Giving the last four roots weight \(1/3\) and all earlier ones \(2/3\) therefore pays for every retained logarithmic level. By growth the resulting exponent is \((1+2/3+4/9+8/27)/3+(2/3)\cdot 3(2/3)^4=97/81\). This explains why deleting one pair at a time was weaker. Pairwise congruences sharing one root cannot simply be treated as independent probabilities. Equation (4) works around that obstruction by solving for a single common unknown via CRT.

An attempted complementary method tracked integral reciprocal remainders \(u=n^2-\delta\). Integrality at the next step is equivalent to \(\delta\mid n^4\), since \(u'=n^4/\delta-n^2\). When \(\delta=b^2\mid n^4\), the next root for sufficiently large \(n\) is \(N=n^2/b-\lfloor b/2\rfloor\). Indeed \(\sqrt{u'}=n^2/b-b/2+O(b^3/n^2)\) with strictly negative error, uniformly small since \(b^2<2n\). Thus the next gap is \(b^2/4\) for even \(b\), or \(N+(b^2-1)/4\) for odd \(b\). If \(b>1\) is odd then another integral step forces \(N\le ((b^2-1)/4)^4\) by reducing \(N^4\) modulo that gap. This alone neither controls unbounded gaps nor excludes nonintegral intermediate reciprocal remainders. A preliminary scan in constant-numerator Pell parametrizations found finite transitions, including \(h^2-2t^2=1\) with \(h=3,17,99\), without an infinite chain. No part of the counting result relies on that scan.

## Reproducibility

Run `python3 global/check_counts.py` from the project root, using Python 3.10+ with no third-party packages. The output is recorded in [check_counts.log](check_counts.log). This verifies the relevant integer constraints on 864 terminating examples among 190,116 reduced rationals up to denominator 1,000 in \((0,5/8]\), searched for eight steps. Three endpoints exercise the nontrivial CRT branch. Eight additional engineered endpoints with roots \(5,13,37,N\) test all eight choices of prime or prime-square modulus at those three primes. The same script checks the gap formula for 165,937 integral square-gap transitions. These are tests of finite identities and examples. The asymptotic estimates and density consequences are paper proofs.
