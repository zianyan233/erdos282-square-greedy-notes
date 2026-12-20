# Strict square-greedy orbits, prime debts and the two-root test

**The fixed-orbit disproof remains open.** The new results here are a strengthening of the last-pair test, an exact description of the step bounds available from local congruences, and an infinite family of actual dyadic stops paying arbitrarily many inert primes without introducing another one. Proofs in this note are on paper. The reported finite calculations are exact integer checks in Python with FLINT/GMP.

| Input | Positive roots replayed | Bits of last root | Complete \(\mathcal D_2\) through cut | Bits of known divisor of final \(\mathcal D_2\) | Lower bound on its full bit length | Final \(\mathcal D_1\) | Minimum total length if finite |
|---|---:|---:|---:|---:|---:|---:|---:|
| \(1/2\) | 41 | 7,264,582 | 16 | 459 | 631 | 7037 | 45 |
| \(2^{-87}\) | 30 | 5,720,276 | 5 | 374 | 560 | 47 | 33 |

The length counts subtractions, including the final one. Upstream index zero reports the result of the first subtraction. The bounds 45 and 33 use congruences at the last computed cut. The two ledgers by themselves would give 43 and 32 there.

## 1. What the ledger forces at a hit

At the cut after \(i\) roots put
\[
 r=x-\sum_{j\le i}n_j^{-2}=a/L^2,\qquad
 L=\operatorname{lcm}(2^{\lceil b/2\rceil},n_1,\ldots,n_i),\qquad x=2^{-b}.
\]
The extra power of two does not affect the odd-prime ledger. With an arbitrary dyadic numerator one uses the same \(L\) and adjusts \(a\). For \(1/2\) take the actual initial choices \(2,3,4,5,6,11\), arriving at \(151/660^2\). In particular, \(r_1=1/4\) has a reciprocal threshold whose root 2 is already deleted. After the six choices, and from the outset for \(2^{-87}\), use the strict rule and write
\[
 n=1+\lfloor L/\sqrt a\rfloor,\quad
 g=(n,L),\quad u=L/g,\quad v=n/g,\quad
 a'=av^2-u^2,\quad L'=Lv.
\]
Here \((\ ,\ )\) denotes gcd. Let \(k=\lfloor L'/\sqrt{a'}\rfloor\). A hit means \(r'=1/k^2\) after this step. It amounts to a two-term completion \(r=1/n^2+1/k^2\) with the ordinary last root \(k\). At equality the continuing strict orbit takes \(k+1\) instead.

For each odd \(p\equiv3\pmod4\) with positive maximum \(e\), let \(c_p\) count the roots attaining it. Use \(\mathcal D_2=\prod_{c_p=1}p^e\) and \(\mathcal D_1=\prod_{c_p=2}p^e\). At a solitary maximum,
\[
 a\equiv -(L/n_j)^2\pmod p,
\]
a nonsquare unit. At a paired maximum \(a\) is still a unit, by anisotropy of the sum of two squares. Its character can have either sign for suitable primes.

Here is an enlargement using only the remainder. Form \(D_*\) by including \(p^{\lceil d/2\rceil}\) for each \(v_p(r)=-d<0\) satisfying either of these tests.

* \(d\) is odd, allowing \(p=2\).
* \(p\) is odd, \(d\) is even, and \(p^d r\) is a nonsquare modulo \(p\).

Then \(\mathcal D_2\mid D_*\), since at a solitary inert maximum \(d=2e\) and the factor from \(L/p^e\) is a square. In any two-term completion, **both roots have the same valuation at every prime of \(D_*\)**, at least \(\lceil d/2\rceil\). Indeed unequal valuations would leave only one unit square at the larger exponent and would give a negative even valuation with square leading residue. If an inert prime has odd negative valuation in \(r\), even the equal-valuation case is impossible for a pair.

Use the notation of [Gate](refs/lab-D/r2/Gate.lean),
\[
 G=(u^2,a),\quad H=g^2G,\quad \delta=v^2-(u^2\bmod v^2).
\]
At a hit \(T=L'/k\) is integral with \(T^2=a'\). Also \((T,v)=1\) since \((u,v)=1\), hence \(T\mid L\). Write \(h=(u,T),\ U=u/h,\ t=T/h\). From \(av^2=u^2+T^2\) we obtain
\[
 G=h^2,\quad (U,t)=1,\quad t\mid g,\quad
 U^2+t^2=(a/h^2)v^2,\quad \frac{k}{n}=\frac U t.
\]
At every prime of \(D_*\), the last ratio has valuation zero, so neither \(U\) nor \(t\) has that prime. Also \(D_*\mid g\), because \(p^{\lceil d/2\rceil}\mid L\). Consequently
\[
 \boxed{\quad D_*\mid g,\qquad t\mid g/D_*,\qquad
              T^2\mid H/D_*^2,\qquad \delta\le H/D_*^2.\quad}
\]
The residue \(\delta\) is the smallest positive representative of \(-u^2\) modulo \(v^2\). Any known divisor of \(D_*\), in particular \(\mathcal D_2\), can replace it in the box. For the original \(\mathcal D_2\) we also have \((T,\mathcal D_2)=1\) because at an inert solitary maximum the two roots must have exponent exactly \(e\).

The [OverlapGap](refs/lab-B/proofs/OverlapGap.lean) condition appears directly. We have \(n=gv\) and \(k=(L/T)v\), so
\[
 n/(n,L)=k/(k,L)=v.
\]
Indeed \((k,L)=L/T\) by \((T,v)=1\). All primes of \(v\) are \(1\bmod4\) because \(v^2\mid U^2+t^2\), the pair is primitive, and a primitive sum of two squares is never divisible by 4. If one uses the product history \(M=Lm\), both quotients become \(v/(v,m)\).

**A strict improvement on the necessary tests.** Take \(x=1939857/2^{24}\). The first root is 3. After it \(L=12288,\ a=681497\) and \(\mathcal D_2=3\). The next root is \(n=15\), and the following lower threshold is \(k=120\). Both are divisible by 3 and their quotients by the gcd with \(L\) equal 5. Here
\[
 g=3,\quad u=4096,\quad G=1,\quad H=\delta=9.
\]
Both the preexisting Candidate and Sieve tests pass with the putative \(T=t=3\). But \(H/\mathcal D_2^2=1<\delta\), excluding a hit. The actual updated numerator is 260209. This example concerns the weaker necessary tests. The complete paired norm criterion already decides the hit exactly.

## 2. Sharpness of the number of remaining terms

**Using only copy counts.** At a positive cut the lower bound is 2 if \(\mathcal D_2>1\) and 1 otherwise. It is sharp as a constraint on which powers divide which future roots. A single root can contain all the one-copy factors, and two roots can both contain all the two-copy factors. Multiplication by powers of 2 allows arbitrary growth in this incidence model. The model ignores the exact sum.

Knowing the next root improves the bound to 3 whenever \(\mathcal D_2\nmid n\). More generally, for a fixed \(p^e\mid\mathcal D_2(i)\), if none of the next \(j\) verified positive roots is divisible by \(p^e\), then \(m-i\ge j+2\) in any finite word. This includes the possibility of a later record increase. It never counts two different primes as demanding different roots.

**Using every local congruence.** There is a sharp local bound \(k_{\rm loc}(r)\). Minimize \(s\ge1\) subject to the existence, for each prime \(p\), of a representation of \(r\) by \(s\) inverse squares of nonzero \(p\)-adic integers. These integers can vary with \(p\). Equivalently, one can meet any finite collection of local conditions to arbitrary finite precision with common integer roots. This is a necessary condition for the greedy expansion. Its value is always at most **five**.

For \(s=1\), the condition is exactly \(r=1/N^2\) for a positive integer \(N\), since all valuations must be nonpositive even and \(r>0\). A deleted \(N\) is of course unavailable in the actual process. For \(s\ge2\), use the following tests.

1. For \(s=2\), every inert prime must have \(v_p(r)\) even and nonpositive. At 3 there is the additional exclusion \(v_3(r)=0\) and \(r\equiv1\bmod3\). For \(s\ge3\) there are no odd-prime exclusions.
2. At 2 write \(r=2^\sigma z\) with \(z\) a unit. Choose \(E\ge0\) with \(\sigma+2E\ge0\). Seek integers \(c\ge1,\ b\ge0,\ c+b\le s\) satisfying
   \[
       2^{\sigma+2E}z\equiv c+4b\pmod8.
   \]
   Require \(c=s\) when \(E=0\), and \(c+b=s\) when \(E=1\). For \(s\le4\) the left side cannot be zero modulo 8, so only \(0\le\sigma+2E\le2\) need be tried. For \(s\ge5\) take \(E\) large, \(c=4,\ b=1\).

To prove the tests, put \(E=\max v_p(n_j)\) and multiply by \(p^{2E}\). The terms become squares of \(x_j=p^E/n_j\) with \(0\le v_p(x_j)\le E\), at least one unit. At 2 the counts \(c,b\) correspond to the roots with exponents \(E,E-1\). The remaining terms contribute zero modulo 8. Conversely, after choosing every term except one unit, the required remaining square is \(1\bmod8\), which has an odd square root in \(\mathbb Z_2\).

At an odd prime, a solution modulo \(p\) with a unit coordinate lifts by adjusting that coordinate, since its square has nonzero derivative. Terms prescribed zero modulo \(p\) can first be set to \(p^E\) when \(E\ge1\). At a split prime and \(s\ge2\) take \(E\) sufficiently large and two units summing in squares to zero modulo \(p\). At an inert prime two terms cannot cancel. A nonzero target modulo \(p\) has \(p+1\) representations as a sum of two squares, by the norm on \(\mathbb F_{p^2}\). At most four use a zero coordinate, so two units always suffice for \(p\ge7\). For \(p=3\), two units give only 2. The residue 1 can use one unit and one zero if \(E\ge1\), giving the stated exception for \(E=0\). Finally at an inert prime and \(s\ge3\) take \(E\) large. Use two units representing \(-1\), another representing 1, and prescribe all other terms zero modulo \(p\).

Inverting the coordinates recovers nonzero integral local roots. For finitely many primes and prescribed precisions, impose sufficiently precise congruences on each root and use the Chinese remainder theorem. One can increase the representatives successively to make them distinct and arbitrarily fast growing. This proves sharpness for local tests, without asserting the exact rational sum or the real greedy inequalities. For a verified positive prefix to cut \(j\), any earlier cut \(i\le j\) therefore has
\[
                   m-i\ge j-i+k_{\rm loc}(r_j).
\]
This bound allows a fresh test at every new cut. It provides no uniform upper bound on how long an old obligation can wait.

The cap of five is attained even by a genuine greedy expansion. Take the sum with roots \(34,\ 514,\ 131074,\ 2(2^{32}+3),\ 2^{64}+1\). The square of each next root exceeds the preceding cube, which ensures greedy selection by the geometric estimate in Section 4. The sum has dyadic valuation 3, verified in [checks.py](orbits/checks.py). Thus every \(E\ge0\) gives a zero target modulo 8, forbidding one through four terms.

## 3. Exact replay and endpoint obligations

Run from this directory with Python 3 and python-flint 0.9.0.

```sh
python3 -B orbits/replay.py
python3 -B orbits/checks.py
```

[replay.py](orbits/replay.py) regenerates [half.csv](orbits/half.csv) and [power87.csv](orbits/power87.csv). Its console summary is in [replay.log](orbits/replay.log). [checks.py](orbits/checks.py) independently tests the local arithmetic and examples, with [checks.log](orbits/checks.log). All square roots use integer division and integer square root. The script checks the exact endpoint inequalities at each step.

Each row records the cut \(i\) and, where available, the tests and factor data for the next choice. The row uses \(C=(a,L^2)\), \(G=(u^2,C)\). A pair is never declared impossible on an unproved primality assumption. A value of `unresolved` in `pair_local` gives only a lower bound of 2 for the local minimum, with 3 an upper bound there. At both final cuts the local minimum is exact.

After the fully factored prefixes all primes up to 20,000 are removed using the gcd with their primorial. The remaining cofactor \(R_j\) of each root is specified by the recurrence and the factors in the preceding row. The code verifies that **every** \(g=(L,n)\) in the replay has no prime above 20,000. Thus all the \(R_j\) are pairwise coprime and contain only first occurrences, even relative to the fully factored prefix. In particular \(\mathcal D_1\) is exact everywhere and
\[
 \mathcal D_2(i)=\mathtt{D2\_known}(i)\prod_{j\le i}(R_j)_{3\bmod4},
\]
where the subscript extracts the full part on inert primes. The unknown parts are not factored. Among 25 nontrivial residual cofactors on each seed, 12 and 13 respectively are \(3\bmod4\). Each of those contributes at least one distinct inert prime larger than 20,000, giving the bit bounds in the table. The column `extra_known` multiplies \(p^e\) for inert peaks of multiplicity at least two with \((a/p)=-1\). These are all detected because such a prime repeats.

* At \(1/2\), cuts 6 through 40 fail all three tests \(\delta\le H\), \(\mathcal D_2\mid g\), and equality of the two quotients. Both LCM and product histories were checked. The prime 67 of root 9 remains solitary through cut 41. At the final cut \(\mathcal D_1=31\cdot227\), and 31 has nonsquare residue. Also \(v_3(r)=-5\), so three roots must be divisible by 27. The dyadic valuation is \(-12\) with odd unit 7 modulo 8. For \(E=6\) at least three roots have exponent 6 and either at least one has exponent 5 or at least seven have exponent 6. For \(E\ge7\) at least four roots attain that maximum. Hence at least four terms remain, and
  \[
         2^{23}\cdot27^3\cdot227\cdot(31\mathcal D_2)^2
              \ \Big|\ \prod_{j>41} n_j.
  \]
* At \(2^{-87}\), cuts 0 through 29 all fail \(\delta\le H\) and quotient equality for both histories. Cuts 1 through 29 fail \(\mathcal D_2\mid g\), with 1151 solitary from root 1 onward. At all 30 pair cuts \(v_2(r)=-87\) and \(2^{44}\nmid g\), so even the empty initial ledger is strengthened by the dyadic test. At cut 30 the paired 47 and the more frequently occurring 7 both have nonsquare residue, and \(v_3(r)=-1\). Any completion needs at least three roots divisible by 3. The dyadic test requires at least two multiples of \(2^{44}\). Thus
  \[
           2^{88}\cdot3^3\cdot(329\mathcal D_2)^2
             \ \Big|\ \prod_{j>30}n_j.
  \]

The odd-valuation assertions at 3 follow because clearing the largest suffix power leaves unit squares summing to zero modulo 3, which needs at least three of them. Likewise the nonsquare leading residue forces two multiples even with a longer suffix, since a unique maximal root would give a square.

## 4. Genuine dyadic hits paying every old inert prime at once

There is no deterministic rule requiring an inert prime to appear in the cofactor of a paying root. The following construction permits arbitrarily many distinct inert primes in the initial debt and an arbitrarily large shared split quotient.

Take \(P>1\) any product of powers \(p^a\) with \(p\equiv3\bmod8\). Such primes are infinite. For an odd product \(M\) of any finite list, an odd prime divisor of \(M^2+2\) has \(-2\) a square, hence belongs to 1 or 3 modulo 8 by the supplementary laws of quadratic reciprocity. Some divisor is 3 modulo 8 since the whole number is, and it is a new prime. Set
\[
 H_0=\prod_{p^a\parallel P}\frac{p^{2a-1}(p-1)}2.
\]
This is odd and \(2^{H_0}\equiv-1\bmod P^2\). Indeed each factor is half the local totient, and 2 is a nonsquare modulo each \(p\). The local power squares to 1 modulo \(p^{2a}\) and reduces to \(-1\) modulo \(p\). The other factors are odd.

Choose \(h\) a positive multiple of \(\varphi(P^2)\), \(Q=5^h\), and \(d\) a sufficiently large odd multiple of \(H_0 5^{2h-1}\). Define
\[
 b=2d+(H_0+1)/2,\qquad 0\le u\le\lfloor d/2\rfloor,\quad w=u+b,\quad v=w-d.
\]
In this section \(u,v,w\) are exponents. Use the three roots
\[
          n_1=P2^u,\qquad n_2=PQ2^v,\qquad n_3=PQ2^w.
\]
Their sum of reciprocal squares is
\[
   x=\frac{Q^2 4^b+4^d+1}{P^2Q^2}\cdot 2^{-2w}.
\]
Modulo \(P^2\) the three quantities \(Q,4^d,4^b\) are \(1,1,-2\) respectively. Also \(Q^2\mid4^d+1\), since \(v_5(4^d+1)=1+v_5(d)\) for odd \(d\). Thus the coefficient is an odd integer and \(x\) is reduced dyadic. For fixed \(P,Q\), both \(n_2^2/n_1^3\) and \(n_3^2/n_2^3\) tend to infinity as \(d\to\infty\). The greedy gap \((n-1)^{-2}-n^{-2}>2/n^3\) then guarantees the stated choices. These inputs lie in the lower admissible interval for large \(d\).

After the first root \(L=P2^w\), \(\mathcal D_2=P\). The two remaining roots have common quotient \(Q\), the updated numerator after the second root is 1, and \(T=t=\delta=1\). Both pay every required inert power. Their cofactor after removing \(P\) has prime support \(\{2,5\}\).

**Arbitrary delay in the interval \([1/20,1/12]\).** Set \(u=0\), so the entire root \(P\) is inert debt. Prepend any positive number of roots \(4,16,256,\ldots\), each the square of the preceding one. Choose \(P\) large enough that its square exceeds the cube of the last prefix root. Insert any fixed number of powers of 2 strictly between \(P\) and \(n_2\), again with each square greater than the preceding cube. Now take \(d\) sufficiently large for that inequality to hold at the last two transitions as well. The sum is still reduced dyadic with denominator \(2^{2w}\), since all inserted denominators divide \(2^{2w-1}\). The inequality for adjacent roots gives a geometric bound on any tail after a root \(n\ge4\), at most \(4/(3n^3)\). Hence the chosen roots are greedy. With first root 4 this also puts the input between \(1/16\) and \(1/16+4/(3\cdot4^3)=1/12\). All inserted roots have no odd factor. The entire ledger survives the inserted delay and is paid at the last pair exactly as above.

This even allows any fixed number of successive such episodes. Choose new disjoint inert supports and take the first root of each new triple sufficiently large relative to the preceding closing root. The finite sum stays dyadic and the same growth proof applies. Each of the three roots in a completed triple has the same valuation at every prime in its own inert support. Thus that support drops out of both ledgers after the triple. Only the last pair closes the full word. The input varies between words and the ratio \(\log n/\log q\) at the closing pair stays bounded. It gives no example of arbitrarily late hits on a fixed orbit.

For the smaller explicit replays one may take \(P=3^e,\ Q=5^h\) with arbitrary positive \(e,h\). Choose \(d\) a sufficiently large odd multiple of \(5^{2h-1}\). Instead of the above \(b\), choose \(2d\le b<2d+3^{2e-1}\) with \(4^b\equiv-(1+4^d)/Q^2\bmod P^2\). The target is 1 modulo 3, and 4 generates all principal units modulo \(3^{2e}\) by \(v_3(4^m-1)=1+v_3(m)\). The same argument applies.

The exact 13-root test in [checks.py](orbits/checks.py) uses \(4,16,81\), eight powers \(2^{20\cdot2^j}\) for \(0\le j<8\), then \(405\cdot2^{28297}\) and \(405\cdot2^{54542}\). Its reduced denominator is \(2^{109084}\).

## 5. What the comparators add

Assume the EffectiveABC inequality used in [ReturnABC](refs/lab-B/proofs/ReturnABC.lean). At a putative hit let \(A=a/h^2\) and \(F(z)=z/\operatorname{rad}(z)\). The coprime equation \(U^2+t^2=Av^2\) gives
\[
 U^{2/(1+\epsilon)}\ll_\epsilon
              \operatorname{rad}(A)\operatorname{rad}(U)
              \operatorname{rad}(t)\operatorname{rad}(v).
\]
For the fixed seeds, \(U\le L\le n^{2+o(1)}\) by summing the reverse greedy growth bound \(\log n_j\le(2/3)\log n_{j+1}+O(1)\). Also \(U/t=k/n\gg\sqrt n\) at a late hit. Divide by \(Ut\), use \(v=n/g\), then let \(\epsilon\) decrease to get the necessary condition
\[
 D_* t\, F(U)F(t)F(v)
   \ \le\ g F(U)F(t)F(v)
   \ \le\ n^{1/2+o(1)}\operatorname{rad}(A).
\]
No reverse estimate forcing its eventual failure was obtained. In particular the radical of the varying incoming numerator can be large. The [truncated Vojta local relations](refs/main-sq/R3_LOCAL.md) concern fixed windows and the [last four roots](refs/main-sq/R3_FOUR.md) can be dependent on their past. Those conclusions allow sparse hit indices and payments of old debts after unbounded delays. The [existing return comparison](refs/lab-B/r2/comparator/power.md) treats the special three-term return from a reciprocal square, without a general bound on return length.

As established by [StrictOrbit](refs/lab-B/proofs/StrictOrbit.lean) and [Gate](refs/lab-D/r2/Gate.lean), universal termination forces arbitrarily late hits on each strict orbit. Proving eventual failure of the strengthened tests on either orbit would therefore suffice. The finite checks and the conditional inequality above leave that assertion open.
