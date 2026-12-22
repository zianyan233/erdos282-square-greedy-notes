# Fixed-denominator prefixes and two real crossings

**OPEN_PARTIAL.** This note concerns the square-reciprocal variant of [Erdős Problem #282](https://www.erdosproblems.com/282). It gives finite-prefix and finite crossing results, not eventual termination or nontermination. The proofs are paper-level; the standalone JavaScript files in this directory check exact finite arithmetic and trajectories, not the asymptotic statements. No new Lean verification is claimed. The repository baseline is [c4f41bb7c5ad1b1dfa353136aa544101c2cd2bc3](https://github.com/zianyan233/erdos282-square-greedy-notes/commit/c4f41bb7c5ad1b1dfa353136aa544101c2cd2bc3); the repository's existing license applies.

Work in the open shell $I=(1/16,1/9)$ of length $7/144$. All inputs start at root 4. If $x\ge4$ has been chosen, the positive remainder is below $\Delta(x)=(x-1)^{-2}-x^{-2}<x^{-2}$; therefore prior roots are unaffordable and the ordinary ceiling is exactly the distinct-root rule in the [pinned formal statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/282.lean).

## 1. Large finite prefixes on every denominator slice

Put $\alpha=3/2$. If $0<\eta\le1/2$ and $320(1+\log(1/\eta))\alpha^k\le\log q$, at least
$$
(1-\eta/2)|I|\varphi(q)-2q^{1/4}2^{\omega(q)}
$$
reduced inputs of denominator exactly $q$ in $I$ have a positive remainder after $k+1$ choices, with all those roots at most $q^{1/12}$. There is no squareclass restriction. In particular the depth scale is $\log_{3/2}\log q$ up to an explicit loss depending on the desired survival proportion. This varies the numerator with $q$ and is not a statement about a fixed infinite orbit.

To see the count, a retained open cell after root $x$ has residual interval $(0,U)$ with $U\le\Delta(x)$. At step $j$, retain next roots up to $\lceil(4j/\sqrt\eta)U^{-1/2}\rceil$; retain the one possibly truncated top child only if its width is at least $\eta\Delta(m)/(16j^2)$ for its root $m$. The discarded short-remainder tail is at most $\eta U/(16j^2)$, and a discarded top child costs at most $3\eta U/(16j^2)$. Total width after $k$ transitions is at least $(1-\eta/2)|I|$. Each retained root satisfies $x_j\le32j^2\eta^{-1}x_{j-1}^{3/2}$, hence $\log x_j\le(21+2\log(1/\eta))\alpha^j$; the inverse of any retained width has log at most $80(1+\log(1/\eta))\alpha^k$. There are therefore at most $q^{1/4}$ cells. The reduced grid in any open interval $J$ has $|J|\varphi(q)+O(2^{\omega(q)})$ points with absolute error at most $2\cdot2^{\omega(q)}$, by Möbius inclusion-exclusion. Applying this to each cell gives the stated fixed-slice bound.

There are additional conditional minimum-length bounds within retained cells. If $q$ is a large inert prime $3\bmod4$, its odd denominator valuation survives the retained prefix. A sum of at most two reciprocal squares cannot pay it, so a terminal word would need at least $k+4$ total terms. For $q=4^e$, on the reduced $a\equiv7\bmod8$ overlay the normalized remainder $qR$ still has residue 7 modulo 8. At most three reciprocal squares cannot pay it: at the largest negative 2-adic order, one, two or three top unit squares cannot cancel modulo 4; otherwise integral square residues $0,1,4$ cannot make 7 with at most three terms. This gives at least $k+5$ total terms if terminating.

### The crossing phase on a fixed slice

Let $T_q$ be the first index at which a root is at least $q^\theta$, with root 4 at index 0 and $T_q=\infty$ if it stops earlier. On the reduced denominator-$q$ grid in $I$, for fixed $0<\theta<1/3$ we have $\Pr(T_q=\infty)\to0$ and $T_q=\log_\alpha\log q+O_{\Pr}(1)$. At $\theta=1/3$ the same holds if $q\,2^{\omega(q)}/[\varphi(q)\log q]\to0$, including bounded prime support. With $N_q=\lfloor\log_\alpha\log q\rfloor$ and fractional part tending to $\vartheta$, the subsequence limit for integer $j$ is
$$
\Pr(T_q-N_q\le j)\longrightarrow\Pr\bigl(W\ge\theta\alpha^{\vartheta-j}\bigr),
$$
where $W$ is the atom-free real-shell limit of $\alpha^{-i}\log(x_i/4)$. The owner’s [all-depth prefix count](https://github.com/zianyan233/erdos282-square-greedy-notes/blob/c4f41bb7c5ad1b1dfa353136aa544101c2cd2bc3/updates/2026-12-19/main-r1-r3/R2_GLOBAL.md) gives $O(Y^3/\log Y)$ prefixes below $Y$, regardless of depth. For the single rational slice, the error when transferring the summable real large-jump tail below $Y=q^\theta$ is $O(2^{\omega(q)}Y^3/[\varphi(q)\log Y])$. This is the endpoint condition above. The real limit, all-depth counting method, and aggregate crossing results belong to the linked owner work and [CYLINDERS](https://github.com/zianyan233/erdos282-square-greedy-notes/blob/c4f41bb7c5ad1b1dfa353136aa544101c2cd2bc3/docs/CYLINDERS.md); the assertion here concerns every fixed denominator slice in the indicated range. Qualitative long prefixes were already known; no priority claim is made.

## 2. Conditioning on a reached remainder is not renewal

Let the partial sum of a fixed literal prefix be $S=A/B$ in lowest terms, with outgoing interval $(0,U)$. On the original reduced grid $a/q$, define
$$
H=\gcd(q,B),\quad Q=q/H,\quad M=B/H,\quad Z=aM-AQ,\quad g=\gcd(Z,H).
$$
The reduced outgoing state is $b/d=(Z/g)/(qM/g)$. For fixed $g$ the inputs have $a=a_0+gj$, and the outgoing numerator has $b=b_0+Mj$. Both $a$ and $b$ must pass their actual reduction conditions. The physical conditional spacing is $g/q=M/d$, not the spacing $1/d$ of a newly sampled denominator-$d$ grid. In particular a whole first-crossing prefix has width less than $4/q$ and hence at most four original grid points.

For a precise scalar count, at each prime $p\mid q$ write $e=v_p(q),f=v_p(B),c=v_p(g)$. The numbers of forbidden residue classes in $j$ are one for $e\ne f$; for $e=f>0$ they are two when $c=0$, one when $0<c<e$, and zero when $c=e$. Thus on a conditional residual interval $J$ the count is
$$
\frac qg |J|\prod_{p\mid q}(1-\nu_p/p)+O\!\left(2\prod_{p\mid q}(1+\nu_p)\right).
$$
At 2 the two-exclusion case is empty, not an approximation by one excluded class.

An actual counterfamily comes from $u\in40\mathbb Z_{>0}$, $n=4u^2+1$, and $v=u(n+2)$. The input $1/16+(u^2+1)/v^2+1/(4v^2)$ has reduced denominator $4v^2/5$ and the literal word $4,n,2v,nv$. The first threshold is crossed at $n$; the second is crossed terminally at $nv$. At $(4,n)$ its actual attained denominator is $d=4n^2v^2/5$. The fixed-prefix original grid contains exactly one state, whereas the fresh reduced $d$-grid in that same physical interval contains $q^{2/3+o(1)}$ points. Termination within the next two roots has conditional probability one on the actual state and at most $q^{-2/3+o(1)}$ on that fresh grid. The latter follows by factoring a two-square representation into coprime roots and a common factor, which leaves only $d^{o(1)}$ numerators. For $u=40$ the exact original input is $3279874001/52477963520$ and the true state count is 1 versus 5,994,216 on the fresh grid. This concerns renewal of the arithmetic population, not failure of the deterministic greedy rule.

## 3. Two crossings and bounded squarefree support

The first crossing is the first root $n$ with $n^3\ge q$. When its outgoing remainder is positive and reduced to $b/d$, freeze $d$; the second crossing is the first later root whose cube is at least $d$. A terminal root can count as a crossing.

At sufficiently large $q$, the second crossing, if attained after a positive first, occurs within three subsequent choices. A potential miss after a positive first is exactly a terminal two-root suffix $u<v$ with $v^3<d$. The reason is the strict geometric growth $x_{i+1}>4(x_i/4)^{3/2}$: a prefix through $x$ has root product at most $4^k x^3$ with $k=O(1+\log\log x)$; thus the post-first $d$ is at most $n^{9+o(1)}$, while the third later root has cube above that size. A one-root suffix cannot fail because $d=v^2$ in that case. These statements do not assert that every large denominator has a positive first crossing.

For a genuine missed pair, let $B_0$ be the reduced partial-sum denominator before the first root, $D_0$ the actual reduced remainder denominator just before it, $L=D_0/\gcd(D_0,n^2)$ and $\Gamma=u^2v^2/d$. The exact necessary inequalities are
$$
n^{19}<4^{15} L^4,\quad v^{19}<4^{10} L^9,\quad \Gamma^{19}<2^{32}L^3.
$$
Now take squarefree $q$ and split $q=SCT$ with $S=\gcd(q,B_0)$, $C=\gcd(q/S,n)$ and $T=q/(SC)$. Thus $S$ consists of old-support primes, $C$ of newly captured primes and $T$ of newly surviving primes. One has $L\mid T B_0$, $C\mid n$ and $T^3\mid\Gamma$: a newly surviving denominator exponent one in a two-root sum requires equal maximal root valuations, yielding at least three powers of that prime in the cancellation ratio. The resulting packet is
$$
T<2^{16/27}B_0^{1/18},\quad n<2^{46/27}B_0^{2/9},\quad
v<2^{4/3}\sqrt{B_0},\quad S>2^{-62/27}q/B_0^{5/18}.
$$
Such bounds refer to an actual terminal suffix, not a synthetic rational sum.

The following are deterministic finite-crossing cohorts on the shell:

- **Odd-exponent prime powers and squarefree semiprimes**: for all sufficiently large members, every reduced numerator reaches both crossings.
- **Squarefree $q=p r s\ge2^{9000}$ with three distinct primes**: all reduced inputs have both crossings. The largest prime $p>q^{1/3}$ is absent from the pre-first word, forcing a positive first. A missed second with $B_0\le q^{33/16}$ forces $S>q^{1/3}$, hence $S=rs$ because no single old prime is that large. Then $T=1$, $p\mid n$, and the exact bound gives $p<q^{7/16}$. Since $r<q^{1/3}$, we have $s>q^{11/48}$ and $rs>q^{1/3}$. Distinct earlier roots must support $r$ and $s$. Once the earlier of those roots is at least $s$, the next root exceeds $s^{3/2}/2>q^{1/3}$, a contradiction.
- **Balanced squarefree support**: for $q\ge2^{9000}$ with at least two primes, if every prime factor is at least $q^{11/48}$, at most one can appear in the pre-first word by the same real growth argument. An unpaid denominator prime forces a positive first, and the packet would require at least two old-support primes for a miss.
- **A large largest prime**: for fixed $\epsilon>0$, on sufficiently large squarefree $q$ with largest prime at least $q^{4/9+\epsilon}$, the largest prime is absent from the pre-first word and cannot fit either $C$ or $T$ of a missed second, by the packet.

For squarefree $q$ any genuine exception has terminal height $q^{1+o(1)}$: before the first the height is small, at a terminal first all original source primes must already occur in $B_0$, and a missed second obeys the bound on $v$. Combining this with the owner's [fixed-denominator terminal-height bound, equation (7)](https://github.com/zianyan233/erdos282-square-greedy-notes/blob/c4f41bb7c5ad1b1dfa353136aa544101c2cd2bc3/verification/global/findings.md) gives at most $q^{1/2+o(1)}$ reduced inputs with fewer than two crossings on each squarefree slice. This quantitative count uses that owner theorem; the stated deterministic cohorts do not. No unrestricted deterministic squarefree claim or inference about eventual stopping is made in this note.

See [VERIFICATION.md](VERIFICATION.md) for the replay scope and checksums.
