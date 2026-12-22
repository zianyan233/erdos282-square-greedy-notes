# Square-greedy first-threshold norms and lift obstructions

**OPEN_PARTIAL.** These results concern the square-reciprocal variant of [Erdős Problem #282](https://www.erdosproblems.com/282), not the original odd-denominator problem. They do not establish eventual termination or nontermination. The proofs below are at the paper level. The [verification manifest](VERIFICATION.md) records separate finite exact replays; no new Lean verification is claimed.

Repository baseline: [c4f41bb7c5ad1b1dfa353136aa544101c2cd2bc3](https://github.com/zianyan233/erdos282-square-greedy-notes/commit/c4f41bb7c5ad1b1dfa353136aa544101c2cd2bc3). The repository's existing license applies.

## Setup and exact digit conditions

At positive remainder $R$, the greedy root is $x=\lceil R^{-1/2}\rceil$ and the algorithm subtracts $1/x^2$. The ceiling cell for $x$ is $[x^{-2},(x-1)^{-2})$. For a reduced starting fraction $a/q$, the first threshold crossing is the first root with $x^3\ge q$.

We study a prescribed allocation: $q$ is odd and squarefree with all source primes $1\bmod 4$, $5\nmid q$, the product of the proposed old roots is $640q$, and the proposed terminal root is $n=20q$. The largest proposed old root $p\equiv5\bmod8$ is in $p^3<q<8p^3$. The written scaffold starts with $4,20,68,482$; all later old roots are distinct literal source primes. Appended primes except $p$ are neutral, in class $1\bmod M_0$ with $M_0=1000\cdot17\cdot241$. Choose the charged class for $p$ so that $q\equiv7\bmod125$, $5(q/17)\equiv1\bmod17$, and $10(q/241)\equiv1\bmod241$. For the formal reverse sum $S^*=\sum_{\rm old}1/w^2+1/n^2$, put

$$H=(20q)^2 S^*=1+\sum_{\rm old}(20q/w)^2,\qquad D=400qa-H.$$

The fixed tests yield $400\mid H$ and $H\equiv2$ at both 17 and 241. Thus the formal reverse sum is not an original input with reduced denominator $q$. The first and higher digits at a source prime $\ell$ pass when $\ell\mid D$ and $\ell^2\mid D$, respectively. The first is independent of $a$; the higher must match the same actual numerator throughout.

For a literal prefix through $x_c$ let $U_c$ be its open remainder cap, with $U_c\le\Delta(x_c)=(x_c-1)^{-2}-x_c^{-2}$. Explicitly, it is the minimum over prefix roots $x_i$ of $\Delta(x_i)-\sum_{i<j\le c}x_j^{-2}$. Two positive continuations of the prefix differ in remainder by less than $U_c$.

## 1. Literal-prefix loss bounds

Write $q=A\prod_{j=1}^d x_j$ after a base root $h$, with $A\asymp h^3$, $x_j\asymp h^{e_j}$ and $e_j=(3/2)^j$. Give a growing source prime weight 2 if its higher digit matches, 1 if only its first matches, or 0 otherwise. Let these weights be $w_j$. Divisibility of $D$ on the same original input gives

$$a/q-S^*\in\frac{1}{R_0}\mathbb Z,\qquad R_0=A^2\prod_j x_j^{\,2-w_j}.$$

The difference is nonzero. Therefore $R_0U_c>1$ is necessary on a shared literal prefix. For fixed $d$ and large $h$, the strict exponent inequality $6+\sum_j(2-w_j)e_j<3e_c$ excludes a weight pattern. The first-failure product in the untested older block need not be known.

Let $d=k+5$, $k\ge8$, and suppose the first $k$ growing higher digits pass. The final five deficit weights are $(16,24,36,54,81)$, each multiplied by the corresponding $2-w_j$. Their total must be at least 160 through $m=x_{d-1}$, or 241 if $p=x_d$ is already literal. For example:

| Additional information | Higher matches among the last five through $m$ | If $p$ is already literal |
|---|---|---|
| None | At most 4; only extremal word: 22220 | At most 3; only extremal word: 22200 |
| Both $m,p$ first digits pass | At most 2 | At most 1 |
| All five first digits pass | At most 2; only extremal word: 22111 | Impossible |

The bounds do not assert realizability. A replay checks all 243 weight words and all 32 first-information masks.

**The extremal prefix, conditional on exact arithmetic.** Let $P=\prod_{j\le d-3}x_j$, $V=tmp$ with $t=x_{d-2}$, and $q=APV$. Suppose $v_\ell(H)=1$ for each $\ell\mid P$ and $V\mid H$. Put $F=H/(400PV)$, $z=(Aa-F)/P$, and $G=A^2V$. Matching the earlier higher digits is precisely the unit class $a\equiv F/A\bmod P$, and $a/q-S^*=z/G$. The original interval through $m$ has width $\asymp p$, whereas $P\asymp p^{8/9}/A$. Inclusion-exclusion supplies reduced original inputs in this class at sufficiently large scale. On those inputs $0<|z|<G U_m=O(A^2p^{1/9})<t$: all three remaining higher digits miss, so the actual prefix does realize word 22111 if the stated source norms hold. No properly scaled tuple with all of those premises is supplied.

The first next-root test for an actual root $u$ is
$$G(u^{-2}-R^*)\le z<G((u-1)^{-2}-R^*),\qquad R^*=p^{-2}+(20q)^{-2}.$$
At $u=p$ it permits only $z=0$ for large $p$. The two fixed source failures instead give $z\equiv3578\equiv-519\bmod4097$. This yields a signed gap from the proposed literal $p$, but it is not a chronological obstruction through $m$.

## 2. Populating the earlier higher digits

The earlier-higher premise above is realized on unbounded genuine original prefixes, without assuming the last three moving norms. Continue the fixed stub with neutral primes, using small fixed relative multipliers above and below each next $x^{3/2}$ to keep the older radical divided by $x^3$ in $[3,4]$ after it enters that range. Append the $d$ roots in the independent bands $[h^{e_j},(1+1/(100d))h^{e_j}]$. The roots at least double and the future reverse sum after a large root is at most $(400/243)x^{-3}<\Delta(x)$. The initial jump fits inside the positive stub reserve. Thus the formal word is literal and $p^3<q<8p^3$.

For any fixed subset $J$ of the nonfinal growing primes, require one root of $-1$ for each first norm in the final $p$ class. The moduli are $M_0\prod_{j\in J}x_j$, distinct as the selected primes vary. If $\sum_{j\in J}e_j/e_d<1/2$, they lie polynomially below the half-level. The classical [Bombieri–Vinogradov theorem](https://doi.org/10.1112/S0025579300005313), in its [prime-counting maximum-over-classes form](https://doi.org/10.1112/S0010437X2500747X), applies at both band endpoints. The main term summed over tuples is of order $X/(\log X)^{|J|+1}$ at scale $X=h^{e_d}$. For each selected source prime an exceptional second lift lies in one progression modulo a further copy of that prime; even its integer count is negligible. Hence the first valuations can all be made exactly one. The prescribed unit numerator residues then populate the true original prefix through $m$, by inclusion-exclusion, because its width is $\asymp X$ and the combined residue step is $o(X)$.

For $J=\{1,\ldots,k\}$ the modulus exponent is less than $32/81$. This establishes actual simultaneous matches in the earlier block for every fixed $k$, not full admission of $p$ or a theorem about the moving first at $p$.

## 3. Norm-only obstructions

For a fixed triple $t,m,p$, put $V=tmp$, $S_2=t^2m^2+t^2p^2+m^2p^2$, and $B=q/V$. The three moving first norms are exactly $V\mid1+400B^2S_2$. In the proper threshold window, if $V^3>64p^6$, there is at most one candidate older radical: the least residue $-(400S_2)^{-1}\bmod V$ must equal the integer square $B^2$, and $B$ must lie in the exact threshold interval.

For $(t,m,p)=(10601,1091521,1140376213)$, that least residue is $7168745858261430922$, but the entire interval for $B$ is $[112387335,899098672]$ and its upper squared endpoint is only $808378421992163584$. A separate certified original input chooses those same three roots and matches their higher digits outside the threshold window. The inverse excludes moving that same triple into the proper window, regardless of the older support.

**Polynomial recipes.** Let $t=T(u),m=M(u),p=P(u)$ be monic integer-polynomial recipes of degrees $4g,6g,9g$. There is no polynomial hypothesis on the older integer $B$. Set $W=TMP$, $S=400[(TM)^2+(TP)^2+(MP)^2]$ and let $\rho=-S^{-1}\bmod W$ over the rationals, when that inverse exists. Clearing a fixed denominator, the three first norms force a multiple of $W(u)$ equal to the cleared difference $B^2-\rho(u)$. This difference is $o(W(u))$, so $B^2=\rho(u)$ for all sufficiently large solutions. The proper scale then requires $\deg\rho=16g$ for arbitrarily large solutions.

- If $T,M,P$ reduce modulo 7 to $X^{4g}+2,X^{6g}+3,X^{9g}+5$, a short exact inverse certificate has leading term $3X^{18g}$. Invertibility modulo 7 implies this coefficient survives in the rational inverse, excluding that family. The certificate includes an even-degree, irreducible recipe compatible with the fixed unit classes.
- A distinct example uses $T=Y^4+wY^3+vY^2+zY+a_0$, $M=Y^2T+b$, $P=Y^3M+c$. With coefficients $(a_0,z,v,w,b,c)=(12,11,14,2,2,12)\bmod17$, the native values $T=M=1,P=8\bmod17$ force $Y=4$. The inverse has degree 16 modulo 17 and evaluates to the square 1 there. But the actual older $B$ contains 17, contradicting $B^2=\rho(Y)$. Compatible coefficients also give degree 16 and a square value at the chosen parameter modulo 7. The replays verify both local inverse certificates, lifts of the top-coefficient cancellations, and an even-degree coefficient lift with the fixed unit classes and no fixed prime divisor. They do not assert simultaneous prime values or a degree-16 identity over the rationals for that lift.

These examples do not exclude arbitrary moving prime triples. An outstanding arithmetic task is to find a proper-scale triple satisfying all moving first norms and the required older unit lifts, or to obstruct every such triple. Neither outcome by itself resolves eventual termination.
