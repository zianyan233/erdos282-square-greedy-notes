# Uniformity at both open endpoints

The fixed-margin bound in [the matching proof](audit/PairDeletion.md) extends **with a power saving** to the full windows. In particular, for \(X=Q^{37/20}\), the number of reduced admissible inputs \(p/q\) with \(q\le Q\) terminating with largest root at most \(X\), including zero by convention, is
\[
                      O\big(Q^{2-1/10000+o(1)}\big).
\]
One can use a slightly better exponent by tuning the cutoff. This note avoids requiring a rational approximation estimate for \(\pi^2\).

Remove an initial 1 when present. Split the word **just before** the first chosen root \(n\ge5\) whose predecessor was unused, or after the whole word if there is no such root. Call the first part the prefix and the second the suffix. Let \(K\) be the greatest prefix root, or zero for the empty prefix. The prefix is determined by \(K\) and the choices among 2,3,4. If \(K\ge5\) it contains every integer from 5 through \(K\). The suffix alone satisfies all the growth bounds of [the counting note, (2)](global/findings.md) with absolute constants, since each large skip perpetuates the next one. In particular the product of all suffix roots is \(\le X^{3+o(1)}\).

**Prefix length.** For large \(K\), every prime \(K/2<p\le K\) occurs to exponent one in exactly one prefix root. If no suffix root contains \(p\), then \(p^2\mid q\) by uniqueness of the maximum valuation. Thus
\[
 \prod_{K/2<p\le K}p\le \sqrt q\prod_{n\text{ in suffix}}n.
\]
The product on the left is at least \(\exp(cK)\) for some absolute \(c>0\) and large \(K\). For an elementary verification put \(\vartheta(m)=\sum_{p\le m}\log p\). Primes strictly above \(\lceil m/2\rceil\) through \(m\) divide \(\binom m{\lfloor m/2\rfloor}\le2^m\), so halving gives \(\vartheta(m)\le m\log4+O(\log m)\). For \(h=\lfloor K/2\rfloor\),
\(\binom{2h}h\ge4^h/(2h+1)\).
Each prime \(\le\sqrt{2h}\) contributes at most \(\log(2h)\) to the log by the factorial valuation formula. Larger primes contribute at most once, and none in \((2h/3,h]\) occurs. Thus
\[
 \vartheta(2h)-\vartheta(h)\ge h\log4-\vartheta(\lfloor2h/3\rfloor)-O(\sqrt h\log h)
 \ge (h/3)\log4-o(h).
\]
These primes lie in \((K/2,K]\) also for odd \(K\). Consequently \(K=O(\log Q)\) in the count. The empty-suffix cases contribute only \(O(1+\log Q)\) possibilities.

**Counting the suffix.** First specify the prefix and whether 1 was used. Set aside the parts of the suffix roots supported on primes at most \(K\). There are \(Q^{o(1)}\) possibilities for all of them together. Indeed the number of such primes is \(o(\log Q)\) by the above upper bound on \(\vartheta\), splitting at \(\sqrt K\). The sum of their exponents in the suffix lcm is \(O(\log Q)\). Stars and bars gives at most \(\binom{O(\log Q)+m}{m}=Q^{o(1)}\) possibilities for this part of the lcm, with \(m=o(\log Q)\), and the divisor assignment estimate in (2) applies to the suffix vertices alone.

Now perform the [three-bin count](audit/PairDeletion.md) solely on suffix vertices and primes **above** \(K\). For every such prime the prefix is integral at that prime, so the valuation rules and pair congruences still hold with the **original** \(q\). The set-aside factors simply multiply the known vertex factors \(u_i\) and are units in each of the relevant congruences. All product-capacity bounds still follow by divisibility into the actual suffix roots. In particular (A) needs only the two displayed divisibilities there, which remain true after omitting the small primes. Reverse growth, including its bound on vertices beyond 8, holds on the suffix with no dependence on an endpoint margin. This proves the claim.

The same argument gives the [single-denominator estimate (7)](global/findings.md) uniformly up to the endpoints when \(q\le X^{O(1)}\), **if** the factor \(H(q)\) there retains only primes above a sufficiently large constant times \(\log X\). One cannot use the full factor in this suffix argument without accounting for its contribution in the prefix.
