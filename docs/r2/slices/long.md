# Squarefree composite slices with extremely late first possible prime multiples

The starting point is [the prior Lean development, `OMA.fast_departure`](../../prior-sq-STATUS.md) for \(1/(4^L-1)\). The relevant exact operation halves an even square root of the defect. The extension here puts the input in \(I=[1/20,1/12]\), prescribes an arbitrary large prime divisor of the denominator, removes all small primes from that denominator, and makes it squarefree. The input still varies. No existence of an endpoint is asserted.

**Proposition.** Fix \(\alpha,\gamma>0\) with \(\alpha+\gamma<1/2\). For **every** sufficiently large prime \(\ell\equiv3\bmod4\), put \(Y=\ell^{1/\alpha}\). There are at least \(Y^{1-\alpha-\gamma-o(1)}\) distinct denominators \(q\asymp Y^2\) with the following properties.

* \(q\) is squarefree, \(\ell\mid q\), and every prime divisor of \(q\) exceeds \(\sqrt{\log Y}\).
* There is an explicit reduced \(p/q\in I\) whose greedy expansion reaches a root of size at least \(\exp(c q^{\gamma/2}\log q)\) **before any root has shared any prime with \(q\)**. Here \(c>0\) can be fixed independently of \(\ell\).
* In particular, if the input terminates, its largest \(\ell\)-multiple \(B_\ell\) exceeds this bound, and it still needs at least three \(\ell\)-multiples after the specified root. The analogous assertion holds for every inert prime divisor, with at least two occurrences for every other prime divisor.

For example, \(\alpha=1/5,\gamma=1/4\) gives \(q\asymp\ell^{10}\) and exponent \(q^{1/8}\) in the exponential. In this family a uniform guarantee of termination by any fixed power of \(q\) is false. If one could prove a fixed-power bound even **just for finite** words on this family, this would give a disproof.

**Construction.** Let \(M\) be a large multiple of 36 and put
\[
     q=M^2-1,\qquad u=4M/9,\qquad
     x=\frac{q+81}{16q}=\frac1{16}+\frac1{u^2}+\frac1{qu^2}.
\]
The numerator \((q+81)/16\) is integral, since \(16\mid M^2\). It is coprime to \(q\) because \(3\mid M\). For large \(M\), \(x\in I\) and the first two roots are \(4,u\). For the latter use
\(0<u-u\sqrt q/M=u/(M(M+\sqrt q))<1\).

Write \(T_0=M,S_0=1\) and
\[
 T_{j+1}=2T_j^2-1,\qquad S_{j+1}=2T_jS_j,\qquad T_j^2-q S_j^2=1.
\]
Suppose \(2^s\mid u\). At each \(0\le j\le s\), the incoming remainder is \(1/(q v_j^2)\), where \(v_j=u S_j/2^j\), and the chosen root is \(z_j=u T_j/2^j\). Indeed
\[
   0< z_j-v_j\sqrt q=\frac{u}{2^j(M+\sqrt q)^{2^j}}<1,
   \qquad z_j^2-qv_j^2=(u/2^j)^2 .
\]
The integers \(z_j\) increase strictly and start above \(u\). Subtraction gives the next positive remainder \(1/(q(v_jT_j)^2)\), proving induction. Each \(T_j\) is a unit modulo \(q\) by the norm equation. Also \((4u,q)=1\), so the entire prefix is coprime to \(q\). We have \(z_s\ge M^{2^s}\). The factor \(u/2^j\) must remain integral for this argument. At the last allowed halving, \(T_j\) is odd for \(j\ge1\), so simply continuing the same formula for the roots fails. This calculation uses the same Pell construction as the sparse-input argument.

**Sieve.** Take \(s=\lfloor\gamma\log_2 Y\rfloor\), \(R=\lfloor\sqrt{\log Y}\rfloor\), and
\[
             W=36\cdot 2^s \prod_{p\le R}p=Y^{\gamma+o(1)}.
\]
The last estimate follows even by bounding the product by \(R^R\). Choose \(M\in[Y,2Y]\) with \(W\mid M\) and \(M\equiv1\pmod\ell\). This gives \(H+O(1)\) choices, \(H=Y/(W\ell)=Y^{1-\gamma-\alpha-o(1)}\), and removes primes \(\le R\) from \(q\). Those with \(\ell^2\mid q\) cost at most \(H/\ell+1\). Any other square divisor \(p^2\mid q\) with \(p\) prime requires \(R<p\le\sqrt{2Y+1}\) and \(M\equiv\pm1\pmod{p^2}\), since \(M-1,M+1\) are coprime. For each such prime, CRT excludes at most \(2H/p^2+2\) choices. The sum is \(O(H/R+\sqrt Y)=o(H)\). The remaining \(q\) are distinct and have the stated properties. The size lower bound follows from \(2^s\ge Y^\gamma/2\). The assertions about later multiples follow from the maximal valuation criterion. ∎

These denominators are composite since \(M^2-1\) factors. The sieve gives no prescription that all their prime factors are \(3\bmod4\), and only one numerator per denominator is required. Thus this result supplies no density bound on the prime slices. It illustrates the exact exceptional case of [the height theorem](../height/POWER.md), where adjacent positive defects can equal consecutive squares in ratio \(1/4\) for a number of steps growing with the height.
