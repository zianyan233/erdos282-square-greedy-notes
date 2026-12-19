# Splitting the inert part of a prefix root

**Unconditional paper result.** For every fixed
\[
                     0<x<729/173=4.2138728\ldots
\]
there are constants \(c_*,\delta_*>0\) such that for all sufficiently large \(Q\), all but \(O_x(Q^{1-\delta_*})\) inert primes \(q\in[Q,2Q]\) satisfy
\[
       \#\{p:p/q\in[1/20,1/12],\ N(p/q)>q^x\}\ge c_* q .            \tag{1}
\]
Here inert means \(q\equiv3\bmod4\), and nontermination counts as \(N=+\infty\). This improves the exponent of [the four-root construction](R2_TILING.md#4-beyond-the-fourth-power-for-almost-all-inert-prime-denominators). The proof is on paper with selected finite statements checked in Lean. It uses no conjectural inputs. It leaves finite stops at larger heights uncontrolled.

The key is to split the large inert part of each selected earlier root into many primes. When only some primes of one root are disclosed, the earlier term at such a prime still depends on the undisclosed factors of the same root. The resulting congruence constrains a quotient of the unknown product. A second, independent modulus constrains the entire product. An elementary Diophantine approximation argument combines the two.

## 1. Cylinders and parameters

Assume \(4\le x<x'<729/173\) by monotonicity. Choose a closed interval of phases \(\alpha\), of positive length, in the open range
\[
   16x'/81<\alpha<5/6,\qquad 23\alpha+9\bar\beta<27,
                   \qquad \bar\beta=4x'/9-1<7/8.                  \tag{2}
\]
At the lower phase boundary the middle strict inequality is equivalent to \(692x'/81<36\), which proves existence. The phase interval can be chosen strictly inside all the stated bounds.

We use the construction and transfer in [R2_TILING.md §§1.1–1.2 and 4.1](R2_TILING.md). Here are the choices and the modification in detail. Letters denoting weights mean logarithms to base \(Q\). Take a small fixed \(\sigma>0\) as in §5, depending only on (2), then a large fixed integer \(k\) with \(2/k<\sigma\), then sufficiently small \(\varepsilon>0\). The full prefix starts with root 4 and ends at a root \(m\) growing as a power of \(Q\), with
\[
       (3m^{3/2})^{-2}<\text{remainder}<(2m^{3/2})^{-2}.
\]
Thus the next root \(d\) has \(\alpha=\log_Q d\) in the chosen interval if the phase of \(m\) is taken in the interior of two thirds of this interval. There is one contiguous residual subinterval per prefix. The construction of §1.2 there chooses a large initial root and retains whole child cylinders for the subsequent roots with summably small relative losses until the last fixed \(J\) transitions. Choose \(J\) so the product of roots before those transitions is at most \(Q^{\varepsilon/2}\). The choices of full children in the last \(J\) transitions change as follows.

For a preceding root \(m_0\), put \(T=m_0^{3/2}\) and take children \(n\in[T,2T]\) of the form
\[
   n=h\,p_1\cdots p_k,\quad
   p_i\equiv3\pmod4\text{ distinct primes},\qquad
   T^{(1-\xi)/k}\le p_i\le T^{(1-\xi/2)/k} .
\]
Here \(\xi>0\) is sufficiently small after \(k,J,\varepsilon\) are fixed. Exclude primes dividing any previous root. The reciprocal prime sum in this band stays bounded below by the same [Mertens estimate in a progression](repo-latest/docs/PRIME_SLICE.md) as before. Excluding the previous divisors loses \(o(1)\), since there are \(O(\log Q)\) such prime divisors and \(T\) grows at least as a fixed power of \(Q\) on these last \(J\) transitions. This lower growth follows from the lower phase for \(m\) and reversing the upper transition bounds over fixed \(J\). Distinctness within the band costs \(o(1)\) in the sum of products of reciprocals for fixed \(k\). For each chosen unordered set, its product \(P\le T^{1-\xi/2}\) has \(\gg T/P\) multiples in the interval. The cofactor \(h\le2T^\xi\) is smaller than every selected prime of the band, so different sets give disjoint families. This retains \(\gg T\) choices, a fixed positive proportion of the length of the parent cylinder.

Choose \(\xi\) so that all the \(h\)'s are below the smallest marked prime across these \(J\) transitions, and their product is at most \(Q^{\varepsilon/2}\). This is possible by the lower phase just noted. Call the selected primes **marked**, and put \(F\) equal to the product of all unmarked full prefix roots and all cofactors \(h\). Then \(F\le Q^\varepsilon\), every marked prime is coprime to \(F\), all marked primes are distinct, and each has weight less than \(\sigma\). The marked primes on the \(i\)-th preceding root in backwards order starting with \(i=1\) have total weight at most \(\alpha(2/3)^i+o(1)\). The whole prefix has product at most \(Q^{2\alpha+o(1)}\).

This union of disjoint intervals has length bounded below by a positive constant and has at most \(Q^{2-\eta}\) components for some \(\eta>0\), since each retained interval has length \(\gg Q^{-2\alpha}\). The reduced-grid transfer of [R2_TILING.md §1.1](R2_TILING.md) therefore gives positive-proportion coverage outside a power-saving exceptional set of denominators. It remains to count stopping pairs in this union.

## 2. The two smaller roots and the two large roots

Suppose that \(q\) is an inert prime in the specified range and the input terminates with \(N\le q^x\le Q^{x'}\). A fifth root after the prefix would force \(d\le4Q^{16x'/81}\), impossible by (2). The entire chosen prefix and \(d\) are below \(q\). There must be at least three roots of maximal positive \(q\)-valuation, since one unit or two unit squares cannot sum to zero modulo \(q\). Thus there are exactly four late roots, in reverse order
\[
                          n_0,\quad n_1,\quad q c,\quad d.
\]
The maximal valuation is 1 since \(qc\le4Q^{4x'/9}<q^2\). Write
\[
         \beta=\log_Q c\le\bar\beta+o(1),\qquad
         w=\log_Q\gcd(c,d)\in[0,\min(\alpha,\beta)] .
\]
Specify \(F\), the earlier unmarked roots and the cofactor assignments at cost \(\varepsilon+o(1)\) in the exponent as in [R2_TILING.md §1.3](R2_TILING.md). Specify \(c,d\) by their lcm at cost \(\alpha+\beta-w+o(1)\). Identify by divisors all marked primes meeting \(cd\) and their earlier locations. Let
\[
   P_d=\prod_{\substack{r\text{ marked}\\r\mid d}} r,\quad
   P_c=\prod_{\substack{r\text{ marked}\\r\mid c,\ r\nmid d}} r,\quad
   Y=\prod_{\substack{r\text{ marked}\\r\nmid cd}}r,\quad
   e=\log_Q P_d,\quad y=\log_Q Y,\quad V=qY .
\]
In particular \(\log_Q P_c\le2\alpha-y-e+o(1)\). Each marked root of the prefix now has the form \(h_i' G_i\), where \(h_i'\) is known and \(G_i\) is the product of its marked primes that divide \(Y\). The groups \(G_i\) are pairwise coprime and squarefree and \(Y=\prod_i G_i\). A group of size 1 as an integer has weight zero.

Each prime in \(Y\) occurs exactly once in each of \(n_0,n_1\), by the same inert valuation argument. We can specify \(u=n_0/V,v=n_1/V\) at subpower cost, before specifying \(q\) or \(Y\). Indeed, away from \(2Fq\), a valuation above the maximum on \(c,d\) must be shared equally by both large roots, with the special case \(r\mid Y\) just handled. Divide out the product of all these excess layers and the common \(q\). The remainders away from \(2F\) are divisors of the known lcm. Their parts on \(2F\) have subpower cost by stars and bars. For any excess prime outside \(Y\), the valuations of the prefix terms are at least minus twice the maximum on \(c,d\), since a marked prime outside \(Y\) divides \(cd\). Thus the square of the excess product outside \(Y\) divides the positive sum of squares of the two remainders after removing their common gcd, as in [R2_TILING.md §4.2](R2_TILING.md). This determines the excess product up to subpower multiplicity.

With \(S\) the prefix sum we have the exact identity
\[
           u^{-2}+v^{-2}+Y^2/c^2+V^2(d^{-2}+S)=p qY^2 .           \tag{3}
\]
Knowing \(V\) suffices for completion at subpower cost by factoring and assigning the primes. Knowing \(Y\) alone suffices as well, since \(q\) divides the numerator of the known positive rational \(u^{-2}+v^{-2}+Y^2/c^2\). Here all denominators in this rational and in \(d^{-2}+S\) are units at \(q\). The full word determines the input.

## 3. Two moduli that allow mixed groups

A marked prime meeting \(d\) can occur on the same root as undisclosed primes of \(Y\). We charge the whole product \(P_d\) against the first modulus, even when the other factors of its earlier root happen to be known. Set
\[
            D=\frac d{\gcd(d,cFP_d)},\qquad
            C=\frac c{\gcd(c,dFP_c)} .
\]
For two candidates with identical disclosed data, subtraction in (3) gives
\[
              V^2\equiv (V')^2\pmod{D^2},\qquad
              Y^2\equiv (Y')^2\pmod{C^2}.                         \tag{4}
\]
For the first congruence, at a prime of \(d\) the only term isolated is \(V^2/d^2\). All other terms after cancelling \(u^{-2}+v^{-2}\) have valuation at least \(-2v_r(cFP_d)\). For the second, at a prime of \(c\) isolate \(Y^2/c^2\). The other terms have valuation at least \(-2v_r(dFP_c)\), because a marked prime also dividing \(d\) occurs only once in the prefix and its exponent is covered by \(d\). This latter fact prevents charging \(P_d\) twice. The respective variables are units in (4), so each has subpower many classes, using at most four square roots at powers of 2.

Write
\[
                     y_*=y+2e\ge y .
\]
Using the modulus \(C^2\) to determine \(Y\), the total cost up to \(O(\varepsilon)+o(1)\) is at most
\[
   \alpha+\beta-w+
       [y-2(\beta-w-2\alpha+y+e)]_+
      =\max(\alpha+\beta-w,\,5\alpha-\beta-y_*+w).              \tag{5}
\]

Alternatively, disclose several whole groups \(G_i\) whose product is \(B\), of weight \(K\). For a prime \(r\mid B\) the term on its earlier root contributes \((V/r)^2\) times a known unit square after multiplication by \(V^2\). All other terms of (3) apart from \(u^{-2}+v^{-2}\) and that earlier term vanish modulo \(r^2\). Thus \(V\) has at most two classes modulo \(r^3\). As \(B\) is squarefree and coprime to \(D\), (4) now restricts \(V\) to subpower many classes modulo \(D^2 B^3\). The total cost with this order, up to \(O(\varepsilon)+o(1)\), is
\[
              \alpha+\beta-w+K+[1+y_*-2(\alpha-w)-3K]_+ .         \tag{6}
\]
Define
\[
  U=2-\alpha-\beta+w,\qquad
  L=(\beta+y_*+w-\alpha-1)/2,\qquad \Delta=U-L .
\]
The two linear costs inside the maximum in (6) are \(2+K-U\) and \(2+2L-2K\).

## 4. One partially disclosed group

In addition to whole groups of product \(B\), choose a different group \(G\) of weight \(g\). Disclose a product \(R\mid G\) of weight \(\rho\) and put \(h=G/R\). Its earlier root is \(h' G\) with \(h'\) known. For each \(r\mid R\), the appropriate congruence is
\[
           u^{-2}+v^{-2}+(V/G)^2/(h')^2\equiv0\pmod{r^2}.         \tag{7}
\]
The quotient \(V/G\) and \(h'\) are units. It is essential here that **all** unknown factors on this earlier root cancel from \(V/G\). We need neither \(h\) nor the residue of \(V\) modulo \(r^3\).

Fix one of the subpower many choices of classes
\[
          V/G\equiv u_0\pmod{R^2},\qquad
          V\equiv v_0\pmod{M},\qquad M=D^2 B^3 .
\]
In particular \((R,M)=1\) and \(\gcd(v_0,M)=B\), since \(V=qY\) is coprime to \(D\) and contains every prime of \(B\) exactly once. With \(0\le u_0<R^2\), write \(V/G=u_0+R^2t\). We get
\[
               (a+t)h\equiv b\pmod M,\qquad
             a\equiv u_0 R^{-2},\quad b\equiv v_0 R^{-3}\pmod M.   \tag{8}
\]
The variables satisfy
\[
    0\le t\le T_1=Q^{[1+y-g-2\rho]_++o(1)},\qquad
    1\le h\le H=Q^{g-\rho+o(1)},\qquad
    \gcd(b,M)=B\le M^{1/3}.
\]
The upper bounds can be rounded upward using dyadic boxes and chosen at least 1.

**Elementary count.** If \(M\ge Q^\nu H^2 T_1\) for fixed \(\nu>0\), (8) has only \(Q^{o(1)}\) solutions. To prove this let \(A=\lfloor\sqrt{M/T_1}\rfloor\). Among the \(A+1\) residues of \(ja\), \(0\le j\le A\), two lie in the same one of \(A\) equal subintervals of \([0,M)\). Thus some \(1\le l\le A\) gives \(s\equiv la\pmod M\) with \(|s|\le M/A\). Then
\[
             (s+lt)h=lb+jM,\qquad |(s+lt)h|\ll H\sqrt{M T_1}=o(M).
\]
There is at most one integer \(j\) in this range, including the possibility \(j=0\). Its right side is nonzero because \(M/\gcd(b,M)\ge M^{2/3}>l\) for large \(Q\). Thus \(h\) divides a fixed nonzero integer of polynomial size, and each choice gives at most one \(t\). This argument also covers \(t=0\), \(B=1\), and \(s=0\).

It follows that when the size condition holds, the complete cost of this order is at most
\[
                        \alpha+\beta-w+K+\rho+\varepsilon+o(1).   \tag{9}
\]
Indeed each pair in (8) determines \(V=Rh(u_0+R^2t)\).

## 5. Uniform choice of disclosure order

All fixed slacks here depend only on (2). In the following computations we ignore \(o(1)\) errors from bounded factors until the last step. We have \(U>0\). The following inequalities have fixed positive margins.
\[
 \Delta_0=(7-6\alpha-2\beta)/2>0,\qquad
 \frac{2\alpha}3<U+2\Delta_0,\qquad
 \frac{4\alpha}9<3\Delta_0.                                      \tag{10}
\]
The first size inequality follows from \(23\alpha+9\beta<27\) and \(w\ge0\). The second is equivalent to \(170\alpha+54\beta<189\), which follows from \(\alpha<5/6\), \(\beta<7/8\). Choose \(\sigma>0\) so that \(100\sigma\) is below the positive lower bounds on \(U,\Delta_0\), both gaps in (10), and \(5/36\).

If \(5\alpha-\beta-y_*+w\le2-\sigma\), use (5). Otherwise
\[
                  y_*<5\alpha-\beta+w-2+\sigma,\qquad
                  \Delta>\Delta_0-\sigma/2 .
\]
If \(L\le-\sigma\), use (6) with \(K=0\). If \(y\le L+\sigma\), specify all of \(Y\) directly at cost \(y\), then recover \(q\) by divisors. This total cost before \(O(\varepsilon)+o(1)\) is \(2+y-U\le2-\Delta+\sigma\). This step handles a potential shortage of available group mass even when \(y_*\) greatly exceeds \(y\).

We are left with \(L>-\sigma\) and \(y>L+\sigma\). In backwards order take groups up to the **first** cumulative weight exceeding \(L+\sigma\). Denote the total before this last group by \(K\), and the last group's weight by \(g\). Thus \(K\le L+\sigma<K+g\). If \(K+g\le U-\sigma\), use (6) with the full weight \(K+g\).

Otherwise \(g>U-K-\sigma\), with \(U-K\ge\Delta-\sigma\). Select individual primes of this last group to form a product of weight
\[
                     U-K-3\sigma\le\rho\le U-K-2\sigma.
\]
This is possible by accumulating their weights to the lower bound, since each is less than \(\sigma\). The size condition of §4 holds with a fixed exponent gap. To see it put
\[
           m_*=2(\alpha-w-e)+3K,\qquad
           h_*=g-\rho,\qquad t_*=1+y-g-2\rho.
\]
The log of \(M\) is at least \(m_*-2\varepsilon\). Temporarily use \(\rho=U-K\) for the algebra. Then
\[
 \begin{aligned}
   m_*-2h_*-t_* &= U+2\Delta-K-g,\\
   m_*-2h_* &=4-2\beta-2e+K-2g .
 \end{aligned}
\]
If the last group is the first in the list, \(K=0\) and \(g\le2\alpha/3\). Otherwise \(g\le4\alpha/9\) and \(K\le L+\sigma\). The first line is therefore greater than \(95\sigma\) by (10). For the second line, since \(y\ge K+g>U-\sigma\),
\[
                  2e=y_*-y\le6\alpha-4+2\sigma\le1+2\sigma .
\]
Consequently the second line is at least \(4-7/4-1-10/9-2\sigma=5/36-2\sigma\). Moving to the selected \(\rho\) loses at most \(12\sigma\) in either line. Hence \(m_*-2h_*-[t_*]_+>80\sigma\), which proves the required bound on \(M/(H^2 T_1)\) for sufficiently small \(\varepsilon\). Formula (9) now saves at least \(2\sigma\) before \(\varepsilon+o(1)\).

In all cases the estimates are uniform in the number of groups and their individual numbers of primes. Take \(\varepsilon<\sigma/20\). The explicit disclosure of \(F\) costs at most \(\varepsilon\) and either modulus in (4) can lose at most \(2\varepsilon\) beyond the weights in the displayed estimates. After \(J,k\) have been fixed, the location lists, divisor choices and dyadic boxes have subpower cost. Thus all pairs in the selected cylinders terminating by \(q^x\) have count \(O(Q^{2-\sigma/2})\) for large \(Q\). Combined with the reduced-grid transfer, this proves (1).

The exponent loss limiting this argument comes from preventing a fifth root after the prefix and being able to disclose the required fraction of one root with the modulus in (8). A bound on still later stops or a proof of nontermination would require further estimates.

## 6. Staggered products with a dominant inert prime

For each fixed \(x<729/173\), the same argument gives a constant \(\lambda>0\) for which all but \(O_x(Q^{1-\delta_*})\) denominators \(q\in[Q,2Q]\) of the form
\[
        q=\ell m',\qquad \ell\equiv3\pmod4\text{ prime},\qquad
              m'\le q^\lambda
\]
satisfy
\[
       \#\{p:(p,q)=1,\ p/q\in I,\ N(p/q)>q^x\}\ge c_*\,\varphi(q).
\]
The constants may change. In particular this applies to almost all products of distinct inert primes in fixed-ratio bands with fixed positive logarithmic weights, one of which exceeds \(1-\lambda\). They form a family of size \(Q^{1-o(1)}\) as in [R2_TILING.md §1](R2_TILING.md). The assertion permits the smaller prime weights to differ from one another.

To check uniformity, first increase \(\bar\beta\) in (2) by a sufficiently small fixed \(\lambda_0<1/40\) preserving all the strict inequalities there. Choose the phase interval, \(\sigma,k,\varepsilon,J,\xi\) for that enlarged bound. The smallest marked prime in §1 is at least \(Q^{\gamma}\) for some fixed \(\gamma>0\), by the lower phase and the fixed number of final restricted transitions. Now choose \(0<\lambda<\min(\gamma/2,\lambda_0/2,\sigma/40)\). No marked prime divides \(m'\).

Pay \(\lambda+o(1)\) to specify \(m'\). The large prime \(\ell\) exceeds all prefix roots and \(d\), and \(\ell^2\) exceeds the third-largest late root. The same argument gives exactly four roots, now \(n_0,n_1,\ell c,d\), with \(\log_Q c\) bounded by the enlarged \(\bar\beta\). Use \(V=\ell Y\), and in the proof that \(u,v\) cost a subpower include factors of \(m'\) among the set-aside primes in \(2F\). The right side of (3) becomes \(p\ell Y^2/m'\). At \(\ell\) it still vanishes modulo \(\ell\), so given \(Y\) we recover \(\ell\) by the same positive divisor argument. At marked primes its valuation bounds are unchanged. In (4) replace \(F\) by \(Fm'\) in both modulus definitions to cover any negative valuations of the input at primes of \(m'\). This reduces the available log squared moduli by at most \(2\lambda+o(1)\). All other arguments, including \(\gcd(b,M)=B\), continue to hold. The additional costs are smaller than the reserved slack in §5. The reduced-grid transfer is already uniform over denominator sets, which proves the corollary.

## 7. Verification boundary

[R2Split.lean](proofs/R2Split.lean) checks the phase range through the strict cutoff, the positive gaps in (10), finite subset selection with bounded overshoot, the full-group cost inequality, and the strict \(80\sigma\) partial-group margin. [R2Residue.lean](proofs/R2Residue.lean) covers the integer congruence and the uniqueness and divisibility of the small product once the approximation bounds and nondivisibility condition are supplied. The reduction from greedy expansions, the Diophantine approximation and divisor estimates in (8), and the analytic arguments remain paper proofs. The counts impose a finite stopping condition only on the pairs being bounded.
