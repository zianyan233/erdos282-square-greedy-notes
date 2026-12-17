# Round 2. Terminal prime powers, fractional covers and sequential CRT

Write \(N(x)\) for the final root, taking the value \(+\infty\) on nonterminating inputs and \(N(0)=0\). All counts concern the full admissible windows. The proofs use the [growth and divisor estimates](../../global/findings.md) and [endpoint argument](../../ENDPOINTS.md) of Round 1. They do not depend on any Diophantine conjecture.

## S2. Larger cutoff for primes inert in the Gaussian integers

For fixed \(C>0\), let \(q=\ell m\le\ell^C\), where \(\ell\equiv3\bmod4\) is prime and \((m,\ell)=1\). For fixed \(0<x<159/65\) there exists \(\delta(x)>0\) such that
\[
 \#\{p:(p,q)=1,\ p/q\text{ admissible},\ N(p/q)\le\ell^x\}
 \ \ll_{C,x}\ q\ell^{-\delta(x)+o(1)}.                       \tag{S2}
\]
This is \(o(\varphi(q))\) since \(q/\varphi(q)\le 2^{\omega(q)}\le\tau(q)=q^{o(1)}\). The exponent \(159/65=2.44615\ldots\) improves \(45/19\). It suffices to prove the result for \(45/19\le x<159/65\). The loss in the proof permits, for example, any positive \(\delta\le\min(1/100,(53/2-65x/6)/8)\) on that range.

As in [Round 1's positive-proportion argument](../../PRIME_SLICE.md), for any \(0<\xi<159/65\) the lower proportion of all admissible reduced inputs with \(q\le Q\) and \(N>Q^\xi\) is at least \(\tfrac12\log(1/\gamma)\) whenever \(\max(1/2,65\xi/159)<\gamma<1\). Indeed use denominators with a prime divisor \(\ell\equiv3\bmod4\) above \(Q^\gamma\), then \(Q^\xi\le\ell^{\xi/\gamma}\), and the prime reciprocal sum in this one progression contributes half the full mass. This uses the same [Mertens formula for arithmetic progressions](https://arxiv.org/pdf/0906.2132#page=1) as in Round 1.

### The three special roots

Put \(X=\ell^x\). After removing an initial 1, cut off the consecutive prefix just as in Round 1. Its largest root \(K\) is \(O_C(\log\ell)\), since \(\sqrt q X^{3+o(1)}\) is polynomial in \(\ell\). Number the remaining roots in **reverse** order \(n_0=N,n_1,\ldots\), with \(n_j\le 4\ell^{x(2/3)^j}\) and at most \(O(\log\log\ell)\) indices. For all sufficiently large \(\ell\), no prefix root contains \(\ell\), the fourth largest remaining root is \(<\ell\) if present, and \(n_1<\ell^2\). The maximal valuation of \(\ell\) must be attained at three or more roots, since a unique unit or a sum of two unit squares cannot vanish modulo \(\ell\). Hence exactly the first three roots contain \(\ell\), each once. Write \(n_i=\ell a_i\) for \(i=0,1,2\). Round 1 gives
\[
   \sum_{i=0}^2 a_i^{-2}\equiv \ell p m^{-1}\pmod{\ell^2}.     \tag{1}
\]
The three cofactors determine \(p\bmod\ell\), leaving \(O(m)\) possible numerators. The proof will bound the number of triples, ignoring the number of completions at every other root.

Set aside, for every suffix root, its entire part supported at primes \(\le K\), the prime 2, and primes of \(q\). The possible lists cost \(\ell^{o(1)}\). Indeed the number of these primes is \(o(\log\ell)\) by the elementary prime count and \(\omega(q)=o(\log\ell)\). Their total exponent in the suffix lcm is \(O(\log\ell)\). Stars and bars and the divisor assignment estimate in [Round 1, (2)](../../global/findings.md) apply. Let \(b_i\) be the remaining part of \(n_i\), and let \(u_i=\log_\ell b_i\). Define
\[
 A=u_0+u_1+u_2,\qquad
 S=A-\log_\ell\operatorname{lcm}(b_0,b_1,b_2),\qquad V=\sum_{j\ge3}u_j .
\]
Uniform bounds up to \(o(1)\) are
\[
 u_0\le x-1,\quad u_1\le 2x/3-1,\quad u_2\le4x/9-1,\quad
 A\le19x/9-3,\quad V\le 8x/9.                                \tag{2}
\]
A remaining prime \(r\) is coprime to the original denominator, and the whole prefix is \(r\)-integral.

### First encoding

Specify \(b_1\), then \(b_2\) by its gcd with \(b_1\) and its remaining factor. Specify \(\gcd(b_0,\operatorname{lcm}(b_1,b_2))\) as a divisor. By (1) the remaining factor of \(b_0\) is restricted to at most two classes modulo \(\ell\). The total base-\(\ell\) cost for the triple is at most
\[
                  \max(u_1+u_2,A-S-1)+o(1).                  \tag{3}
\]
The divisor cost here is subpower. Since \(u_1+u_2\le 10x/9-2+o(1)<0.72+o(1)\), this is sufficient unless \(S\le A-2+\delta\).

### A CRT from a subset of the earlier vertices

For \(I\subseteq\{3,4,\ldots\}\), put \(V_I=\sum_{j\in I}u_j\), and define
\[
 D_I=\log_\ell\gcd(b_0,\operatorname{lcm}_{j\in I} b_j),\quad
 H_I=\sum_{r\mid b_0}
 \big(v_r(b_0)-\max_{j\ne0,\ j\notin I} v_r(b_j)\big)_+\log_\ell r.
\]
Empty lcms equal 1. Only actual vertices are included. Specify the whole \(b_j\) for \(j\in I\), and \(b_2\). If \(d=\ell^{D_I}\), then \(d\) is a divisor of a known lcm. For every prime \(r\) occurring in \(H_I\) write \(v=v_r(b_0)\), \(t=\max_{j\ne0,\ j\notin I}v_r(b_j)<v\). The maximum valuation among all suffix vertices must be repeated. Thus some vertex in \(I\) has valuation at least \(v\), and \(v_r(d)=v\). The integer \(h=\ell^{H_I}\) divides \(d\). Both \(d,h\) can therefore be specified at subpower cost. The product \(\ell^{V_I}\) is a bound for the known lcm.

For two candidates \(b_0,b_0'\) with these data, subtract the exact equations for the two inputs. The sum over \(I\) cancels. Every remaining difference outside the zeroth terms has valuation at least \(-2t\) at \(r\). The two inputs themselves are \(r\)-integral. Thus \(1/n_0^2-1/(n_0')^2\) has valuation at least \(-2t\). Since the set-aside part of \(n_0\) is fixed and coprime to \(r\), we get
\[
             (b_0/d)^2\equiv (b_0'/d)^2\pmod{r^{2(v-t)}} .
\]
Here \(v,t\) agree for the candidates because \(v=v_r(d)\), \(v-t=v_r(h)\). This argument allows higher powers of \(r\) inside \(I\). Even when individual summands in \(I\) have very negative valuation, their difference across candidates is zero.

The quotients are units modulo \(h^2\). Each of its prime-power factors is odd, so there are at most \(2^{\omega(h)}=\ell^{o(1)}\) classes for \(b_0/d\bmod h^2\). After \(b_0\) is known, (1) fixes \(a_1\) in at most two classes modulo \(\ell\). As \(a_1<\ell\), this costs \(O(1)\). The complete base-\(\ell\) cost for the triple is therefore
\[
       u_2+V_I+\max(0,u_0-D_I-2H_I)+o(1).                     \tag{4}
\]
The shift in pivot matters. Formula (3) uses the \(\ell\)-digit on \(a_0\). Formula (4) instead applies the small-prime-power constraints to \(a_0\), then uses that digit on \(a_1\).

### A fractional cover

Group the vertices \(j\ge3\) into
\[
 J=\{3,7\},\quad B_1=\{4\},\quad B_2=\{5,8\},\quad B_3=\{6\}\cup\{j\ge9\}.
\]
Use four bins \(I\), namely \(J\) of weight 1 and each union of two distinct \(B_i\) of weight \(1/2\). Every earlier vertex has total coverage exactly one. The weights \(\lambda_I\) sum to \(5/2\). All bins satisfy
\[
 V_I\le x\big((2/3)^4+(2/3)^5+(2/3)^8\big)+o(1),
 \qquad u_2+V_I<0.99+o(1) .                                 \tag{5}
\]
For the first inequality sum the geometric capacities in (2). The maximum is realized by \(B_1\cup B_2\), at the level of capacities.

We claim
\[
     \sum_I\lambda_I(D_I+2H_I)\ge 3u_0-5S-V+A .             \tag{6}
\]
Check this prime by prime, one valuation layer at a time. At layer \(k\ge1\) for prime \(r\), let \(a\) be the number of top three roots with \(v_r(b_i)\ge k\), and \(b\) the number of earlier vertices at that layer. The layer contributes \(s=(a-1)_+\) to \(S\), \(a\) to \(A\), \(b\) to \(V\), in units of \(\log_\ell r\). Whenever present it is shared, so \(a+b\ge2\). Consequently \(e=b-a+2s\ge0\). If vertex 0 is absent, the claimed lower bound \(3\mathbf1_{0\text{ present}}-3s-e\) is nonpositive. It is also nonpositive when \(a\ge2\). Otherwise vertex 0 is present, \(a=1\) and \(b\ge1\). The \(D_I\) layer counts bins touching the \(b\) vertices, and \(H_I\) counts bins containing them all. For \(b=1\) the weighted score equals 3. For \(b=2\) the union weight plus twice the intersection weight is at least 2, by the unit coverage of each vertex. For \(b\ge3\) the union weight alone is at least 1. In every case the score is at least \(3-e=4-b\). Summing gives (6).

The dyadic data needed for (2)–(6) cost \(\ell^{o(1)}\) possibilities. One may record the length, the set-aside divisors, and dyadic boxes for the three \(b_i\), their lcm, the four bin products, and the four pairs \(d,h\). All these integers are polynomially bounded in \(\ell\). The choice of a successful encoding and of the bin can depend on the actual word, with a bounded additional cost. Inside a class the exponents change by \(o(1)\). A full choice of encoded data recovers at most the stated number of triples regardless of how many words yield each triple.

By unit coverage, \(\sum_I\lambda_I V_I=V\). In the outstanding case \(S\le A-2+\delta\), (6) gives
\[
\begin{aligned}
 \sum_I\lambda_I(D_I+2H_I-V_I)-\tfrac52(u_0+u_2-1)
 &\ge \tfrac12 u_0-\tfrac52u_2-4A-2V+\tfrac{25}2-5\delta\\
 &\ge \tfrac{53}2-\tfrac{65}6 x-5\delta-o(1).
\end{aligned}
\]
In the last substitution use \(A=u_0+u_1+u_2\) before inserting (2). With the stated \(\delta\) the last line is at least \(\frac52\delta-o(1)\). Hence one bin has \(D_I+2H_I-V_I\ge u_0+u_2-1+\delta-o(1)\). Inserting this and (5) into (4) gives cost \(\le1-\delta+o(1)\). Multiplying by \(O(m)\) proves (S2). ∎

## G2. Threshold \(15/8\) for general heights

For \(11/6\le\xi<15/8\), set \(\sigma=\tfrac12(15/8-\xi)\). Among all admissible reduced inputs of height \(q\le Q\), the count terminating by \(X=Q^\xi\) is
\[
                \ll Q^{2-\sigma+o(1)} .                         \tag{G2}
\]
The lower exponents follow by monotonicity. At \(X=Q^{15/8}\) the count is \(o(Q^2)\). These are unconditional paper bounds.

### An encoding for a graph of pair labels

Consider a finite simple graph with an unknown positive integer label \(T_{ij}=T_{ji}\) on each edge, with labels pairwise coprime, and known positive integers \(v_i\) coprime to all labels. Write \(n_i=v_i\prod_j T_{ij}\). Suppose
\[
    T_{ij}^2\mid (n_i/T_{ij})^2+(n_j/T_{ij})^2
\]
for every edge, and all labels are squarefree. Allow labels equal to one, with weight zero. Suppose the roots and products are polynomially bounded in \(Q\). For a fixed number of vertices, the base-\(Q\) cost to specify all labels is at most
\[
           \frac34\,T+o(1),\qquad T=\sum_{ij}\log_Q T_{ij}.
                                                                  \tag{7}
\]
The sum counts each edge once. We always work in dyadic size boxes, with \(Q^{o(1)}\) choices for the boxes.

The first encoding omits any matching. Once all other labels are known, each omitted edge is a divisor of a known positive integer, and thus has \(Q^{o(1)}\) possibilities. Its endpoints meet no other omitted edge.

The second encoding chooses an order of the vertices. On reaching \(i\), the labels to all earlier vertices are known. Let \(U_i\) be their product, \(V_i\) the product of the labels to later vertices. For each earlier neighbor \(j\), \(n_j\) is known in full. The congruence
\[
 (v_i U_i/T_{ij})^2 V_i^2\equiv -(n_j/T_{ij})^2 \pmod {T_{ij}^2}
\]
has unit coefficient and right side. Thus the product \(V_i\) is restricted to at most \(Q^{o(1)}\) classes modulo \(U_i^2\). Specify \(V_i\), then all the outgoing labels as divisors of it. If \(u_i=\log_Q U_i,\ w_i=\log_Q V_i\), the cost is \((w_i-2u_i)_++o(1)\). Compared to specifying each edge once, the saving is therefore
\(\sum_i\min(2u_i,w_i)\) up to \(o(1)\).

Here is an elementary weighted ordering estimate. At a vertex of positive total incident weight \(a_i=u_i+w_i\), let \(m_i\) be the largest edge weight there. Decompose its incident weights as an integral of superlevel indicator vectors over \(0<t\le m_i\). The minimum of two linear forms is superadditive, so the expected saving under a uniform random ordering is at least the integral of the expected savings for these unweighted vectors. At level \(t\), if \(k\) incident edges remain, the number of earlier neighbors among them is uniform from 0 through \(k\). Hence the expectation at that level is
\[
       \frac1{k+1}\sum_{j=0}^k\min(2j,k-j)
         =\frac{\lfloor k^2/3\rfloor}{k+1}\ge \frac{k-1}3 .
\]
For the identity, start with \(\sum_{j=0}^k(k-j)\) and subtract \(\sum_{j=0}^{\lfloor k/3\rfloor}(k-3j)\). The last inequality uses \(k^2\bmod3\in\{0,1\}\). Integration gives \(\mathbb E\min(2u_i,w_i)\ge(a_i-m_i)/3\). This avoids estimating the expectation of the product \(u_iw_i\), for which an unordered pair of neighbors contributes only once when it straddles the vertex.

Choose one heaviest edge at each nonisolated vertex. Doubly chosen edges form a matching of weight \(M\), and \(\sum_i m_i\le T+M\). The best order saves at least \((T-M)/3\), and the matching saves \(M\). The larger is at least \(T/4\), proving (7). This is an application of a vertex-ordering problem related to [balanced vertex orderings](https://sysweb.cs.toronto.edu/publication_files/0000/0153/Balanced-Vertex-Ordering---DAM-05.pdf), with the weighted estimate proved here.

### Combining (7) with the pivot

Use the decomposition and inequalities (A)–(C) of [Round 1](../../audit/PairDeletion.md). As in [the endpoint note](../../ENDPOINTS.md), remove the consecutive prefix and set aside the small-prime parts at subpower cost. Exclude \(O(Q^{2-\sigma})\) inputs with \(s(q)=\prod_r r^{\lfloor v_r(q)/2\rfloor}>Q^\sigma\). Put \(d,w,r,c\) equal to the base-\(Q\) logarithms of \(D,W,R,C\) there, and \(b=\log_Q\prod_{p\mid q,\ p=2\text{ or }p\equiv1\bmod4}p\), so \(c\le\min(d,b)\) and \(b\le1\). Write the slack as \(z=2\xi-d-w-2r\ge-o(1)\). The simple pair labels among vertices other than the largest have total weight \(r_2\ge d/2-3z/2-o(1)\), by (A).

For clarity, \(D\) comprises simple primes that occur at exactly the largest vertex and another vertex, after excluding the full denominator powers. Write \(D=\prod d_i\), with \(d_i\) the label between 0 and \(i\), and \(C=\prod (d_i,q)\). The remaining powers of lcm exponent at least 2 outside the full denominator powers have product \(W\). All other simple primes outside the full denominator powers have product \(R\). A full denominator power here is a prime power \(r^e\) in the lcm with \(v_r(q)=2e\). Its product over such primes divides \(s(q)\).

When \(D=1\) or some \(d_i\ge\sqrt D\), the old single-label deletion bound is \(\xi+\sigma+o(1)\). Otherwise use the three bins with products \(A_j\le\sqrt D\) from that argument. Put \(C_j=\prod_{i\in j}(d_i,q)\), \(b_j=\log_Q(A_j^2/C_j)\), so \(\sum b_j=2d-c\).

Use only simple pair primes **outside \(q\)** in the omitted graph. The \(q\)-parts of all pair primes among the smaller vertices have total weight at most \(b-c\), since simple pair cancellation requires \(-1\) to be a quadratic residue and the primes in \(C\) are disjoint from them. Pay for the removed parts in the original encoding of \(R\). No listing of \(q\) is needed. Fix a large integer \(k\). For a bin \(j\), consider the remaining simple pairs with both endpoints among the first \(k\) vertices after 0, and both outside \(j\). Let \(t_j\) be their total weight. A pair avoids at least one bin. The labels omitted by the truncation divide the product of the later vertices, so
\[
     \sum_j t_j\ge r_2-(b-c)-L_k-o(1),\qquad
     L_k=3\xi(2/3)^{k+1}.
\]

Omit **all** these eligible pair labels when specifying \(R\) and the vertex divisors for the chosen bin. Each vertex divisor stripped of every omitted incident label divides the known product. The bin CRT still recovers the \(d_i\) with its original cost, since none of the omitted labels touch the chosen bin or vertex 0. After this recovery each omitted graph has the form (7), with \(v_i\) equal to the product of all already specified factors at \(i\). Each prime of an omitted pair has lcm exponent one and does not divide \(q\), so the requisite divisibility modulo the **square** of the label holds. Apply (7), for a net saving \(\alpha t_j\), \(\alpha=1/4\), in place of the matching saving in (C). Thus
\[
 E_j\le \xi+\sigma-z/2-\alpha t_j+\max(0,d/2-b_j)+o(1).
\]
All metadata costs remain subpower as \(k\) is fixed. If any \(b_j\ge d/2\), use that bin. Otherwise average over the three bins,
\[
\begin{aligned}
 \min_j E_j
 &\le \xi+\sigma-z/2+(2c-d)/6
                 -\frac{\alpha}{3}(d/2-3z/2-b+c-L_k)+o(1)\\
 &\le \xi+\sigma+\frac{1-3\alpha}{6}c+
                  \frac{\alpha}{3}(b+L_k)+o(1)\\
 &\le \xi+\sigma+\frac{1-\alpha}{6}b+\frac{\alpha}{3}L_k+o(1).
\end{aligned}                                                     \tag{8}
\]
The bounds use \(d\ge c\), \(z\ge-o(1)\), \(c\le b\) and \(0\le\alpha\le1/3\). The limsup of the total counting exponent satisfies this for every fixed \(k\), so let \(k\to\infty\). This proves (G2).

At \(\xi=15/8\) restrict to denominators divisible by some prime \(\ell\equiv3\bmod4\) in \((Q^\eta,Q^{1/4}]\), hence \(b\le1-\eta\). Take \(\sigma=\eta/16\) in (8) to obtain a strict power saving for this family. [Round 1's elementary density lemma](../../global/findings.md) shows that the missed denominators have relative upper density tending to zero as \(\eta\downarrow0\). Each missed denominator permits \(O(Q)\) numerators, which proves the boundary assertion. ∎

## G3. A stronger graph saving

The [audit team's stronger ordering argument](../audit/ordering.md) obtains
\(\alpha=(4-\sqrt{10})/3\) for the same graph with square moduli. Since \(\alpha\le1/3\), (8) gives the improved threshold
\[
                \xi_*=(11+\alpha)/6=(37-\sqrt{10})/18 .
\]
Thus for \(11/6\le\xi<\xi_*\), the bound (G2) holds with \(\sigma=(\xi_*-\xi)/2\). At \(\xi=\xi_*\) the bound \(o(Q^2)\) follows by taking \(\sigma=(1-\alpha)\eta/12\) in the same boundary argument.

## S at arbitrary depth

### The largest relevant root

For an odd prime \(\ell\) with \(v_\ell(q)=1\) and \(q\le\ell^C\) for fixed \(C\), put \(B_\ell=\max\{n:\ell\mid n\}\) over roots of a **terminating** expansion. This is defined since \(q\) divides the squared lcm. On any fixed closed subwindow with positive margin from each upper endpoint, [Round 1, S](../../PRIME_SLICE.md) applies with the cutoff on \(B_\ell\), even if the final root has no upper bound. The proof uses the growth ratios up to \(B_\ell\), and every later term drops out of (1). The margin keeps the consecutive prefix bounded independently of the last root. In particular for prime \(\ell\equiv3\bmod4\), the number of numerators in the target interval \([1/20,1/12]\) with **finite** expansion and \(B_\ell\le\ell^{45/19-\epsilon}\) is \(o(\ell)\). This counts the union over all lengths at once.

A quantitative alternative extends S2 under its hypothesis \(\ell\equiv3\bmod4\). On the same subwindow suppose \(B_\ell\le\ell^x\), \(45/19\le x<159/65\). Reverse the roots only through \(B_\ell\), so \(n_0=B_\ell\). Let \(Z\) be the gcd of \(\operatorname{lcm}(b_0,b_1,b_2)\) with the lcm of **all** later roots, and let \(\rho=\log_\ell Z\). If \(4\rho\le 53/2-65x/6-8\delta\) with \(0<\delta\le1/100\), the S2 count \(q\ell^{-\delta+o(1)}\) still holds. In \(H_I\) also include later roots when taking the maximum outside \(I\). The integer \(h\) still divides \(d\), and no later root needs to be specified. At layers missing the later roots, (6) is unchanged. At a layer touching both the first triple and some later root, the right side in the layer calculation is at most 4, since \(e=b-a+2s\ge-1\). Its left side is nonnegative. Thus (6) loses at most \(4\rho\), which gives the assertion. This is a dichotomy for an arbitrarily long terminating suffix. It leaves open the case of substantial overlap with that suffix.

### A joint count for any number of multiples and any powers

Let \(\mathcal P\) be a finite set of odd primes dividing \(q\) exactly once, and \(Q_*=\prod_{\ell\in\mathcal P}\ell\). Fix a pattern of roots divisible by at least one such prime, specifying their nonnegative valuations \(v_{\ell i}\), and upper bounds \(Y_i\) for those roots. Prescribe no data on roots coprime to \(Q_*\). Order the selected roots in **any** processing order. Put
\[
 d_i=\prod_{\ell\in\mathcal P}\ell^{v_{\ell i}},\qquad
 \mathcal P_i=\{\ell:i\text{ is the last processed index with }v_{\ell i}>0\},\qquad
 M_i=\prod_{\ell\in\mathcal P_i}\ell^{2v_{\ell i}-1}.
\]
The number of admissible numerators on this pattern, no matter how many other roots occur, is at most
\[
       2\frac{q}{Q_*}\ 2^{|\mathcal P|}
               \prod_i\left(1+\frac{Y_i}{d_i M_i}\right).         \tag{9}
\]
For a prime \(\ell\in\mathcal P\), let \(E=\max_i v_{\ell i}\). The exact constraint is
\[
 \sum_{i:v_{\ell i}>0}\ell^{2(E-v_{\ell i})}
         (n_i/\ell^{v_{\ell i}})^{-2}
      \equiv \ell^{2E-1}p(q/\ell)^{-1}\pmod{\ell^{2E}}.            \tag{10}
\]
It recovers \(p\bmod\ell\) once those roots are specified. For \(\ell\in\mathcal P_i\), reduce first modulo \(\ell^{2E-1}\). Every other summand is known. Two possible current choices thus have equal squared stripped units modulo \(\ell^{2v_{\ell i}-1}\), even if \(v_{\ell i}<E\). CRT gives at most \(2^{|\mathcal P_i|}\) classes modulo \(M_i\) for \(n_i/d_i\). After all choices, (10) recovers \(p\bmod Q_*\), giving at most \(2q/Q_*\) numerators across the two windows. This proves (9). ∎

For a single inert prime the maximal valuation still has to occur at least three times. For \(q\) a squarefree product of inert primes and a fixed subwindow, \(\prod_i n_i\) is divisible by \(q^3\), so \(N^{3+o(1)}\ge q^3\). The one-denominator version of [Round 1, (7)](../../global/findings.md) also gives \(N^{1+o(1)}/q\) as a counting upper bound up to root \(N\), already \(o(\varphi(q))\) up to \(q^{2-\epsilon}\). S2 improves this when one prime dominates.

**Where (9) fails.** Take a single \(\ell\) and a pattern of \(s\ge3\) simple multiples in the largest \(s\) positions at cutoff \(\ell^x\), with \(x(2/3)^{s-1}\ge1\), \(x\ge2\). Process the largest last. Using the growth capacities, the exponent of the displayed count, for fixed \(s,x\), is
\[
          3x(1-(2/3)^s)-s-1 .
\]
At \(s=3\) it equals \(19x/9-4\). For \(s=4\) at \(x=27/8\) it is already \(25/8\). This is a cost bound, without a claim that any such extremal tuple is realized. In the three-multiple pattern with \(N\) running through unbounded dyadic scales and \(\ell\) fixed, (9) grows as a constant multiple of \(N^{19/9}/\ell^4\) at the level of its right side. Taking the trivial minimum with \(O(\ell)\) still gives no summable tail. S2 instead exploits cross-prime constraints, but the slack in its proof becomes nonpositive at \(x=159/65\). There is no all-depth disproof here.

### Exact checks

Run [checks.py](checks.py) with Python 3. The script tests the weighted layer inequality with and without later roots on 4,083 masks, verifies exact S2 exponents and the equal-weight superlevel identities through 200 neighbors, checks 4,095 nonzero assignments of small integer weights on four vertices under all 24 vertex orders, and constructs a six-root strict greedy endpoint with input denominator divisible exactly once by each of 3, 7 and 11. All 720 processing orders are tested in (10), including 468 nonmaximal pivot instances and 696 simultaneous pivot events across the orders. These are arithmetic checks and finite tests. The general counting proofs are on paper.
