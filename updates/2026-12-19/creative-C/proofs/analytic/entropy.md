# Counting by the prime factors shared with the input

This elementary paper result gives a second all-length bound, complementary to [the Dirichlet moment](moment.md). The upper bound uses a generating function for prime exponents. The lower bound uses the finite Fourier construction in [the inverse tree argument, §2](transfer.md). No asymptotic estimates here are Lean-certified.

## A count with unrestricted length and unrestricted coprime roots

Fix a large integer denominator \(b\). Call a root **visible** if it shares a prime factor with \(b\). Put \(P=\lceil\log b\rceil\) and take
\[
  S=\{p:p\le P,\ p\ \text{prime}\}\cup\{p:p\mid b,\ p\ \text{prime}\},
  \qquad m_{\rm out}=\prod_{p\notin S}p^{v_p(m)} .
\]
For \(1\le V\le P,\ L\ge1\), count the reduced fractions \(a/b\) in \((0,1/25]\) that terminate and satisfy
\[
   \max_{m\ {\rm visible}}\log m\le VP,\qquad
   \prod_{m\ {\rm visible}}m_{\rm out}\le L .                    \tag{1}
\]
For every \(s>1\) their count is at most
\[
    L^s\exp\!\left(O_s\!\left(\frac P{\log P}
                                (1+\log^2 V)\right)\right).       \tag{2}
\]
There is no bound imposed on any root prime to \(b\), including any such root after the last visible one. This allows superpolynomial sizes even for the visible roots. For example take \(V=\exp((\log\log b)^{1/3})\) and \(L=b^\theta\). The count is then at most \(b^{\theta+o(1)}\), by first fixing \(s>1\) and then letting \(s\downarrow1\). For \(0\le\theta<1\) this is density zero at every large denominator. The coprime numerator count on the interval is \(b^{1-o(1)}\), by inclusion-exclusion with error \(O(2^{\omega(b)})\) and \(\varphi(b)/b\ge 2^{-\omega(b)}\).

Consequently, if all the inputs terminate, then for each fixed \(\epsilon>0\) and almost all of the numerators at each large \(b\), either a visible root exceeds \(\exp(VP)\) or the total product outside \(S\) at visible roots exceeds \(b^{1-\epsilon}\). Neither alternative is excluded.

## Proof

The visible list alone determines \(a\). Indeed, two expansions with the same visible list differ by a rational integral at every prime of \(b\). Their difference \((a-a')/b\) is thus an integer, and both fractions are in the same unit interval.

The projection to the sum of the visible terms is also [verified in Lean](Visible.lean) for the upstream algorithm with arbitrary individual stopping times.

Every root \(a_0\) on these inputs is at least 5. The ordinary greedy bound \(r<(a_0-1)^{-2}\) holds initially. The tail just after subtraction is strictly below both \(4/a_0^3\) and \(1/(a_0+1)^2\), so no used root can interfere with the next ordinary choice. The next root, if present, exceeds \(a_0^{3/2}/2\). List just the visible roots in reverse order, \(m_0>m_1>\cdots>m_{k-1}\). With \(\lambda=2/3\),
\[
       0<\log(5/4)\le \log(m_i/4)\le VP\lambda^i.
\]
Thus \(k=O(\log P)\) and \(\log m_i\ll VP\lambda^i\), including at the final index.

For fixed \(k\), summing the weight \((\prod m_{\rm out})^{-s}\) over all unrestricted tuples of positive cofactor integers gives \(\zeta(s)^k\). Hence the second condition of (1) costs at most \(L^s\zeta(s)^k\) choices. For the \(S\) parts, first specify all exponents of primes at most \(\sqrt P\). Each exponent is at most \(VP/\log2\), so the logarithm of the number of choices is \(O(\sqrt P\log^2 P)=o(P/\log P)\).

There are \(O(P/\log P)\) other primes in \(S\). For primes at most \(P\) use the elementary binomial estimate given in [the divisor argument](transfer.md). For prime divisors of \(b\) above \(P\), sum their logarithms. The sum of the exponents at position \(i\) on these other primes is at most \(K_i=C(P/\log P)V\lambda^i\) for an absolute \(C\). With \(h\) primes, the number of exponent vectors is bounded by \(z^{-K_i}(1-z)^{-h}\) for any \(0<z<1\), by the geometric series. Put \(u=V\lambda^i,\ z=u/(1+u)\). The log cost is
\[
     O\!\left(\frac P{\log P}
     \left[\log(1+u)+u\log(1+1/u)\right]\right).
\]
For \(u\ge1\) the bracket is \(O(1+\log u)\), whose sum is \(O(1+\log^2 V)\). Below 1 it is \(O(u(1+|\log u|))\), with bounded sum by geometric decay. Summing also over \(k\) proves (2).

## The exponential order at \(L=1\) is attained on a family

Take the products \(B=\prod_{p<T}p^{e_p}\) of [the inverse tree argument, §2](transfer.md), with \(T\) a sufficiently large prime and \(2\le e_p\le D\), for fixed \(D\). Put \(b=B^2\) and use \(n=T^2\). Every one of those constructed roots divides \(Bn\). We have \(\log b\asymp_D T\). To ensure \(T\le P\) without a precise prime asymptotic one may take **all** \(e_p=D\) for a fixed sufficiently large \(D\), by the elementary lower bound \(\sum_{p<T}\log p\gg T\). Thus all constructed roots are \(S\)-smooth. Their largest root satisfies \(\log(Bn)\le P\) for large \(T\).

In the proof there, hold \(R_i\) fixed for \(i<r\). For \(R_r\) first choose a divisor \(R_*\) with log \((1/3)\log B+O_D(\log T)\) as in that proof. In the remaining quotient of
\(\prod_{T^\beta<p<T}p^{e_p-1}\) by \(R_*\) the log is at least \((1/6-o(1))\log B\). Since each prime contributes at most \(D\log T\), choose \(J=\lfloor c_D T/\log T\rfloor\) distinct remaining primes for a sufficiently small \(c_D>0\) with \(J\log T\le (\log B)/20\). Multiply \(R_*\) by the product of any subset of the chosen primes to obtain \(R_r\).

For each of these \(2^J\) choices, the uniform Fourier step still supplies all the \(t_i\). The changed root \(b_r\) has normalized log in \([1/3-o(1),1/3+1/20+o(1)]\). Its two adjacent logarithmic ratios remain strictly above \(7/4\), so the greediness check still holds. The \(T^\beta\)-rough part of \(b_r/n\) is precisely \(R_r\), because the other factor is \(S_0/t_r\) with \(S_0=\prod_{p\le T^\beta}p\). Thus these words differ even if the Fourier step changes the \(t_i\). Strict greediness implies that their rational sums are distinct. All the sums have reduced denominator \(b\), by the same congruences. They lie in the required interval for large \(T\).

This gives at least \(\exp(\Omega(P/\log P))\) inputs at \(L=V=1\) along these denominators. It matches the order of the logarithm in (2) in this restricted class.

