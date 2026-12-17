# Recovering a numerator from the last three roots

Write \(N(x)\) for the last root of a terminating trajectory and \(N(x)=+\infty\) for a nonterminating one. Use the two full admissible windows, with \(N(0)=0\).

**Theorem S.** Fix \(C>0\). Let \(q\le\ell^C\) have an odd prime divisor \(\ell\) with \(v_\ell(q)=1\). For sufficiently large \(\ell\), uniformly for \(\ell^2\le X\le\ell^{5/2}\), the number on this denominator satisfies
\[
 \#\{p:(p,q)=1,\ p/q\text{ admissible},\ N(p/q)\le X\}
 \ll_C \frac q\ell
 \left(\mathbf1_{\ell\equiv1\bmod4}\frac{X^{5/3}}{\ell^3}
                +\frac{X^{19/9}}{\ell^4}\right).
 \tag{S}
\]
For a prime denominator \(q=\ell\), any fixed \(0<\varepsilon<45/19\) gives \(o(\ell)\) such numerators at \(X=\ell^{45/19-\varepsilon}\). At \(\ell\equiv3\bmod4\) even one terminating numerator requires \(N\gg \ell^{9/4}\). The exponent \(45/19\) exceeds \(9/4\) by \(9/76\). Nothing here bounds a last root from above.

**Proof.** Write the roots in reverse order \(n_0=N>n_1>\cdots\). The consecutive prefix argument in [the endpoint note](ENDPOINTS.md) gives prefix maximum \(O_C(\log\ell)\), because \(\sqrt q\,X^{3+o(1)}\) is polynomial in \(\ell\). No prefix root contains \(\ell\) when \(\ell\) is large. In the suffix \(n_j\le4 X^{(2/3)^j}\). Hence \(n_j<\ell\) for \(j\ge3\) in the suffix and \(n_1<\ell^2\) if it exists. Indeed \((5/2)(8/27)<1\) and \((5/2)(2/3)<2\).

The largest valuation at \(\ell\) must be positive and shared. A unique unit term upon clearing the maximal power would give an even denominator valuation. Thus this maximum is exactly one, and the indices of the divisible roots form a subset \(I\subseteq\{0,1,2\}\) of size \(s=2\) or \(3\). Write these roots as \(n_j=\ell a_j\), with \(a_j\) units at \(\ell\). Reducing the exact identity for the sum after multiplication by \(\ell^2\) gives
\[
       W=\sum_{j\in I}a_j^{-2}
             \equiv \ell p (q/\ell)^{-1}\pmod{\ell^2}.
\]
Here inverses are in \(\mathbb Z/\ell^2\mathbb Z\). The value of \(W\) modulo \(\ell\) is zero. For two summands this needs \(-1\) to be a square modulo \(\ell\). Crucially, given the cofactors the second digit determines \(p\bmod\ell\), since \(p\equiv(q/\ell)(W/\ell)\bmod\ell\). Thus for fixed \(q\) there are \(O(q/\ell)\) possible numerators per tuple, **regardless of all earlier roots**.

Put \(j_*=\min I\), so \(n_{j_*}\) is the largest multiple. With all other cofactors specified, \(W\equiv0\bmod\ell\) gives at most two residue classes for \(a_{j_*}\). Rank the \(s\) multiples by decreasing size. The cofactor of rank \(i\) is at most \(4 X^{(2/3)^i}/\ell\), starting at \(i=0\), regardless of the actual positions. For the largest cofactor the two residue classes give \(O(1+X/\ell^2)=O(X/\ell^2)\) choices in the stated range. The remaining factors cost at most \(4X^{2/3}/\ell\) and, if present, \(4X^{4/9}/\ell\). This proves (S) after summing over the finitely many subsets. For the prime-denominator consequence take \(X=\max(\ell^2,\ell^{45/19-\varepsilon})\) and use \(45/19<12/5\). For \(\ell\equiv3\bmod4\) the third largest root is at least \(\ell\), giving the pointwise lower bound by reverse growth within the stated range. Below the range one may use the same argument at \(X=\ell^2\). Above it the lower bound is automatic. ∎

**A positive proportion at height \(Q\).** For every fixed \(0<\xi<45/19\), a positive lower proportion of all reduced admissible inputs of height \(q\le Q\) have \(N>Q^\xi\), counting nontermination as \(+\infty\). More precisely for every \(\max(1/2,19\xi/45)<\alpha<1\), the lower proportion is at least \(\log(1/\alpha)\).

Indeed take denominators divisible by a prime \(\ell>Q^\alpha\). It is unique and has valuation one. Put \(X=\max(\ell^2,Q^\xi)\). There is a fixed \(\delta>0\) with \(X\le\ell^{45/19-\delta}\). By (S) there are \(O_\alpha(q\,\ell^{-\delta'})\) short terminations on each such denominator for some \(\delta'>0\) depending on \(\xi,\alpha\). Summing gives \(o(Q^2)\).

For the proportion of this family, let \(a=\pi^2/6-1\). Each denominator contributes \(2a\varphi(q)+O(\tau(q))\) inputs by Möbius inversion, with total error \(O(Q\log Q)\). The same inversion gives \(\sum_{m\le y}\varphi(m)=y^2/(2\zeta(2))+O(y\log(2y))\) by counting coprime pairs below the diagonal. Write \(q=\ell m\) with \(m<\ell\), so \(\varphi(q)=(\ell-1)\varphi(m)\). Uniformly for primes through \(Q^\gamma\), \(\alpha<\gamma<1\), the main term thus gives a proportion
\[
 (1+o(1))\sum_{Q^\alpha<\ell\le Q^\gamma}\frac{\ell-1}{\ell^2}
        =\log(\gamma/\alpha)+o(1)
\]
by the prime reciprocal sum formula, for example summing the two odd progressions in [Languasco and Zaccagnini, equation (1)](https://arxiv.org/pdf/0906.2132#page=1). Let \(\gamma\uparrow1\) for the claimed lower bound.

**Checks.** [prime_slice.py](experiments/prime_slice.py) constructs strict greedy endpoints with two or three multiples, recomputes the full reduced denominator and checks the recovery of \(p\bmod\ell\). Twelve cases with \(W=0\bmod\ell^2\) explicitly verify why the hypothesis \(v_\ell(q)=1\) matters. These are local arithmetic tests on composite denominators of varying sizes. The asymptotic estimates are paper proofs.
