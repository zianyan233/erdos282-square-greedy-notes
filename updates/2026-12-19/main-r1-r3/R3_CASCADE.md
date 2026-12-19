# Prime recurrences throughout a late greedy word

**Status.** Unconditional paper results. The first three sections are elementary. Section 4 uses Evertse's published quantitative Subspace Theorem. None of these results assumes a conjecture from the external comparator library. There is no proof here that any input fails to terminate. The [integer and rational checks](experiments/r3_cascade/checks.py) test local identities and numerical margins, with no claim of formal verification.

Suppose the reduced input is \(p/q\in[1/20,1/12]\). Use incoming positive remainders \(r_i=a_i/b_i\) in lowest terms, ordinary roots \(n_i=\lceil r_i^{-1/2}\rceil\), and \(r_{i+1}=r_i-n_i^{-2}\). A **positive step** leaves \(r_{i+1}>0\). If the word terminates, \(m\) is the index of the last root. Put \(w_i=\log n_i,\ h_i=\tfrac12\log b_i\), with natural logarithms. A step is **late** when \(w_i\ge C(1+\log q)\), for a sufficiently large absolute constant \(C\). All later steps are then late. The statements are uniform over input denominators, including products of primes and prime powers.

The [Round 2 result](R2_LAST_MULTIPLE.md) follows specified inert primes past the last multiple of \(q\). The following conclusions describe the recurrences after an arbitrary cut.

* Every late positive step has an earlier step at distance at most ten which added prime powers of total log weight at least \(0.23\) times that earlier root's log. These powers stay in the true denominator across the chosen step and must return strictly later in a finite word. One can iterate with the **same fraction** at every step. With two positive steps available, a fraction \(0.04\) can be made to return strictly after both.
* Every long late interval admits exponentially many chains of these recurrences if the individual fractions and distances are allowed to vary. A separate count shows that either substantial prime powers return at distance at least four or the weight concentrates on split primes occurring exactly twice at distance three.
* For any set \(S\) of primes, even chosen after seeing the word, all but at most \(36\cdot 2^{10686(|S|+1)}\) late positive windows of length twelve in **one word** acquire prime powers outside \(S\) of log weight at least \(0.09\log n_{\rm last}\). In a terminating word every such power must occur again. Thus every sufficiently long late interval of length \(L\) requires \(\gg\log L\) distinct primes with recurrences. For any **fixed** finite \(S\), every sufficiently late such window, uniformly across words, has the stated weight outside \(S\). The bounds on exceptions are large.

## 1. Iteration with bounded gaps and fixed relative weight

For \(n\ge4\) the skip gap is less than \(4/n^3\). In particular, with \(d=\log4\),
\[
  h_{i+1}\ge\tfrac32 w_i-\log2,\qquad
  w_{i+1}-d\ge \tfrac32(w_i-d),\qquad
  h_i\ge w_i+\tfrac12\log a_i-\log(n_i/(n_i-1)).
  \tag{1}
\]
The first two inequalities concern positive steps. Since \(n_1\ge4,\ n_2\ge7\) when the latter exists, \(i=O(1+\log w_i)\). The common denominator of the prefix gives
\[
 h_i\le\tfrac12\log q+\sum_{j<i}w_j
       \le\tfrac12\log q+2w_i+O(i).
 \tag{2}
\]
In particular \(h_i\le 2.01w_i\) at late steps upon enlarging \(C\).

Use a slot \((p,k)\) for every prime \(p\) and integer \(k\ge1\), of weight \(\tfrac12\log p\). Write \(\mu\) for total weight and put
\[
 B_i=\{(p,k):k\le v_p(b_i)\},\qquad
 T_i=\{(p,k):k\le 2v_p(n_i)\}.
\]
Then \(\mu(B_i)=h_i,\ \mu(T_i)=w_i\). Whenever the denominator exponents of two rationals differ at a prime, the larger positive exponent survives subtraction. When they agree, the resulting exponent can only decrease. Consequently
\[
 B_i\mathbin{\triangle} T_i\subseteq B_{i+1}\subseteq B_i\cup T_i.
 \tag{3}
\]
Set \(B_{m+1}=\varnothing\) in the terminating case. Every slot in \(B_i\) must occur on a root at some index \(\ge i\) in that case.

Let \(P_i=B_i\setminus T_i\), and put
\[
  \ell_i=\mu(P_i),\qquad f_i=\mu(T_i\setminus B_i),\qquad
  d_i=\mu(B_i\setminus B_{i+1}).
\]
Identity (3) gives \(h_{i+1}=h_i+f_i-d_i=w_i+\ell_i-d_i\). Hence
\[
             \ell_i\ge \tfrac12 w_i+d_i-\log 2.                 \tag{4}
\]
Every slot counted by \(\ell_i\) persists unchanged through \(i\), even if the base prime itself occurs in \(n_i\) to a lower power.

There is also a two-step version. When \(i,i+1\) are positive, let \(V_i=\mu(P_i\cap B_{i+2})\). Every slot of \(P_i\) missing from \(B_{i+2}\) was both present on the root at \(i+1\) and removed there. Thus \(d_{i+1}\ge\ell_i-V_i\) and \(f_{i+1}\le w_{i+1}-\ell_i+V_i\). Substitution gives
\[
 h_{i+2}\le w_i+w_{i+1}-\ell_i-d_i+2V_i,\qquad
 V_i\ge \tfrac18w_i+d_i-O(1).                                    \tag{5}
\]
This follows by (1) at \(i,i+1\) and (4). It is unnecessary that the retained slots skip the root at \(i+1\). Independently,
\[
 \tfrac12\log\gcd(b_i,b_{i+2})
       \ge \tfrac12(h_i+h_{i+2}-w_i-w_{i+1})
       \ge \tfrac38 h_i-O(1).                                    \tag{6}
\]
Indeed the symmetric difference of the endpoint supports is contained in \(T_i\cup T_{i+1}\), and \(w_i\le h_i+\log2\).

For each slot in \(P_i\), trace back to the beginning of its current uninterrupted presence in the reduced denominator. This is either the input or the unique step \(s<i\) that added it via \(T_s\setminus B_s\) and after which it was never removed through \(i\). Slots of \(P_i\) already present before the last ten steps and continuously present since then weigh at most
\[
 h_{i-10}\le \tfrac12\log q+2(2/3)^{10}w_i+O(i).
\]
We may assume \(i>10\) at all late steps. For any fixed index, (1), \(w_i\le h_i+\log 2\), and \(h_{i+1}\le h_i+w_i\) bound \(w_i\) by a fixed multiple of \(1+\log q\). Also
\[
              \sum_{k=1}^{10} w_{i-k}
              \le 2(1-(2/3)^{10})w_i+O(1).
\]
Writing \(\delta=(2/3)^{10}\), the strict inequalities
\[
       2\delta+0.23\cdot2(1-\delta)<1/2,\qquad
       2\delta+0.04\cdot2(1-\delta)<1/8
\]
and (4), (5) prove the two assertions by averaging over the ten possible \(s\). The errors are absorbed by taking \(C\) large. Each slot has weight half a prime log, so the product of the corresponding root prime powers, counted without doubling the same exponent, has log at least the asserted weight.

In a finite word these slots must recur after \(i\), or after \(i+1\) for (5). Apply the assertion again with \(s\) in place of \(i\). In a late interval of \(L\) positive steps, starting from its right end gives at least \(\lfloor(L-1)/10\rfloor\) successive links inside the interval. The two-step assertion starts one step earlier. The prime powers on successive links can differ. A slot on one link need not have returned by the time another link is selected.

## 2. Counting the possible chains inside one word

Take a late interval \([a,b]\) of \(L\) positive steps. For \(a\le s<i\le b\) let \(\pi_{i,s}\in[0,1]\) be the fraction by weight of \(T_s\setminus B_s\) that lasts continuously into \(P_i\), or zero if \(f_s=0\). From \(f_i=w_i-h_i+\ell_i\) and (1),
\[
             f_i\le h_a+\log 2+\sum_{a\le s<i}\pi_{i,s} f_s .
\]
An increasing list of indices in \([a,b]\) has weight the product of \(\pi_{i,s}\) over consecutive pairs \(s<i\), with empty product 1. Repeated substitution in \(h_{b+1}\le h_a+\sum_{a\le i\le b} f_i\) gives
\[
 \sum_{\rm lists}\operatorname{weight}
     \ \ge\ \frac{h_{b+1}}{h_a+\log 2}
     \ \ge\ 0.4(3/2)^L .                                         \tag{7}
\]
The last inequality follows from (1), (2) at a late start. This includes the empty list. A list of positive weight certifies a recurrence at each edge in a finite word.

There are at most \(((10/9)9^{1/10})^L<(1.39)^L\) lists of length at most \(L/10\), by evaluating the binomial expansion of \((1+1/9)^L\). All lists of weight below \(0.7^L\) contribute at most \(1.4^L\). Hence for large \(L\) at least \(0.3(3/2)^L\) lists have length greater than \(L/10\) and weight at least \(0.7^L\). These are different lists of **times in a single orbit**. No independence across lists or input multiplicity estimate follows from (7).

## 3. A constraint on short recurrences

For this section assume termination. Use whole prime powers \(p^k\) of weight \(\log p\) for \(k=1,2,\ldots\), counting each successive layer once. Inherit the powers dividing \(H_a=\prod_p p^{\lceil v_p(b_a)/2\rceil}\) at the left end of \([a,b]\). Its log is at most \(2h_a\). Call a layer new at \(s\in[a,b]\) if it divides \(n_s\) and divides neither \(H_a\) nor any of \(n_a,\ldots,n_{s-1}\). Let \(t\) be the last index in the entire word with \(p^k\mid n_t\). Then \(t>s\), by subtraction at \(s\) and (3).

Weight these new layers by \(\log p/w_s\), and denote their total by \(A\). Write \(A_3\) for the weight with \(t=s+3\) and no intermediate occurrence, \(A_4\) for the weight with \(t\ge s+4\), and \(A_-\) for the rest. Then
\[
            A\ge L/2-O(1),\qquad
            A_3+3A_4\ge 3A/4-O(1).                              \tag{8}
\]
All layers counted by \(A_3\) are on primes \(p\equiv1\bmod4\). Indeed only two roots in the suffix starting at \(a\) can attain the maximal valuation \(e\ge k\). It must be attained twice, and \(v_p(b_a)\le 2k-2\). Clearing \(p^{2e}\) leaves two unit squares summing to zero modulo \(p^2\), which excludes 2 and all inert primes.

For the proof put \(H_i=\prod_p p^{\lceil v_p(b_i)/2\rceil}\). We have \(w_i\le\log H_i+O(1/n_i)\). Each layer in \(H_i\) must have occurred earlier or been inherited, and must occur at or after \(i\). In \(\sum_{i=a}^b\log H_i/w_i\) the inherited layers contribute \(O(1)\), by (1), (2). A layer first occurring at \(s\) contributes at most
\[
       \frac{\log p}{w_s}\sum_{j\ge1}(2/3)^j(1+O(1/w_s)).
\]
This uses \(w_s/w_{s+j}\le(2/3)^j w_s/(w_s-d)\). The errors sum to \(O(1)\), since the normalized weight born at any step is at most one and \(\sum_{s\ge a}1/w_s=O(1)\). This proves \(L\le 2A+O(1)\).

Now sum \((\log H_i-w_i)/w_i\), which is at least \(-O(1)\). A layer new at \(s\) contributes negatively at \(s\). It can contribute positively only at indices \(s<i<t\) where \(p^k\nmid n_i\). Its upper bound in units of \(\log p/w_s\), with the same summable errors, is
\[
                 -1+\sum_{\substack{s<i<t\\p^k\nmid n_i}}(2/3)^{i-s}.
\]
Extending the sum past \(b\) only enlarges the bound. This is at most \(-1/3\) in \(A_-\), \(1/9\) in \(A_3\), and 1 in \(A_4\). Consequently \(-A_-/3+A_3/9+A_4\ge-O(1)\), which gives (8). In particular, if the weight of layers with span at least four is \(o(L)\), at least \(3/4-o(1)\) of the new weight lies on those split-prime pairs at distance three. This argument permits arbitrarily many longer spans.

## 4. Uniform departure from a moving set of primes

This is a separate Diophantine input. It applies even to words whose eventual termination is unknown. If \(S\) is a finite set of rational primes, use \(u_S\) and \(u_\perp\) for the factors of an integer \(u\) supported in \(S\) and outside it.

For twelve consecutive positive steps from \(s\) through \(s+11\), define
\[
 \begin{split}
    W&=w_{s+11},\qquad
    D=\operatorname{lcm}(b_s,n_s^2,\ldots,n_{s+11}^2),\\
    F_S&=\tfrac12\log (D/b_s)_\perp .
 \end{split}
\]
Thus \(F_S\) counts, outside \(S\), the total log weight of new slots above the **incoming reduced denominator**. In particular it is at most the log of the outside-\(S\) part of the lcm of the twelve roots. Each new slot must occur on a second root in a finite word, possibly still inside this window. It starts absent from \(B_s\) and becomes present on its first occurrence, by (3). The second occurrence may be to a higher power.

For each word and each \(S\), the number of late starting indices of such windows for which
\[
                           F_S<0.09 W                               \tag{9}
\]
is at most \(36\cdot 2^{10686(|S|+1)}\), independent of the sizes of the primes. If \(S\) is fixed once and for all, (9) is impossible as \(n_s\to\infty\) through late windows in arbitrary words.

### Subspace estimate

Use the theorem on p. 228, part (i), of J.-H. Evertse, [*An improvement of the quantitative subspace theorem*](https://www.numdam.org/article/CM_1996__101_3_225_0.pdf#page=5) (1996). Here is the specialization used. For primitive integer vectors \(z\) in dimension \(n=13\), use Euclidean height \(H(z)=\|z\|_2\). Use the coordinate forms at all \(p\in S\). At infinity replace the first coordinate by itself minus the sum of the others. All determinants have absolute value 1, the coefficient fields have degree 1 and the form heights are at most \(\sqrt{13}\). For \(H(z)\ge\sqrt{13}\) and \(\epsilon=1/64\), the inequality
\[
 \mathcal P(z):=
  \left|z_0-\sum_{j=1}^{12}z_j\right|\prod_{j=1}^{12}|z_j|
  \prod_{p\in S}\prod_{j=0}^{12}|z_j|_p < H(z)^{-\epsilon}           \tag{10}
\]
places \(z\) in a union of at most \(2^{10686(|S|+1)}\) proper linear subspaces of \(\mathbb Q^{13}\). Indeed the finite vector norms are all 1, the infinite normalization supplies \(H(z)^{-13}\) on both sides of the cited inequality (1.3), and
\(60\cdot13^2+6\cdot7\cdot13=10686\), with \(\log4\log\log4<1\).

Apply this to
\[
                  z=(D r_s,D/n_s^2,\ldots,D/n_{s+11}^2).
\]
It is integral and primitive. At each prime attaining the exponent in \(D\), at least one corresponding coordinate is a unit. Since all coordinates are positive, \(H(z)\ge\sqrt{13}\). By (1), (2) and lateness, after enlarging \(C\) if necessary,
\[
 \log b_s\le 4.02 w_s\le 0.05 W,\qquad
 \log H(z)\le\log(\sqrt{13}D)\le7W .
\]
Here \(4.02(2/3)^{11}<0.05\) and \(\sum_{j=s}^{s+11}w_j\le3W+O(1)\). At infinity the replaced form equals \(D r_{s+12}\), strictly positive and less than \(4D e^{-3W}\). Direct multiplication, including the finite factors, gives
\[
 \begin{aligned}
 \mathcal P(z)
 &=r_{s+12}\,D_\perp^{13}\frac{(b_s)_S}{(a_s)_S}
                        \prod_{j=s}^{s+11}(n_j)_\perp^{-2}\\
 &\le 4\exp\big(-3W+13\log b_s+24F_S\big).
 \end{aligned}
\]
For the inequality use \(\prod(n_j)_\perp^2\ge(D/b_s)_\perp\). Under (9) the log on the right is at most \(\log4-0.19W\), strictly below \(-7W/64\) for \(W\) large. This proves (10).

For fixed \(S\) the exceptional spaces are fixed. An invertible rational linear transformation and division by \(D\) turn each vector into the row
\[
             v_s=(n_s^{-2},\ldots,n_{s+11}^{-2},r_{s+12}).          \tag{11}
\]
As \(n_s\to\infty\), each coordinate after the first is little-oh of its predecessor by the greedy bound. No fixed nonzero linear form can vanish infinitely often along such a sequence, by its first nonzero coefficient. This proves the fixed-\(S\) assertion.

### Moving primes and many windows

A proper linear subspace contains at most 36 rows (11) from a single word, once the absolute lateness constant is sufficiently large. To see this, consider thirteen starts spaced at least three apart. At every adjacent column pair, the ratio of the left entry to the right entry in row \(s\) has logarithm
\[
                   2(w_{j+1}-w_j)+O(1),\qquad s\le j\le s+11.
\]
For the final pair use \(n_{s+12}^{-2}\le r_{s+12}<(n_{s+12}-1)^{-2}\). The entry \(n_{s+12}\) exists since the last step in the window was positive. If the next start is \(s+g,\ g\ge3\), (1) yields
\[
  2(w_{j+g+1}-w_{j+g})
       \ge w_{j+g}-2\log2
       \ge (3/2)^{g-1}(w_{j+1}-d).
\]
This exceeds \(2(w_{j+1}-w_j)\) by at least \(w_{j+1}/4-O(1)\), uniformly by using \(g=3\) in the lower bound. All these ratios therefore increase by a factor greater than \(13!\) from row to row.

In the determinant of these rows, the anti-diagonal product is larger than every other term by a factor greater than \(13!\). Indeed exchanging any two columns assigned in increasing order to two increasing row indices raises the product by this factor or more, by the ratio inequality. Repeated exchanges reach the reverse permutation. Thus the determinant is nonzero. Among 37 distinct starts some residue class modulo three contains at least thirteen. This proves the assertion and the uniform bound on (9).

For instance, among \(L-11\) windows inside \(L\) late positive steps, **simultaneously for every** \(S\) with \(|S|\le(\log_2 L)/21372\), at most \(36\cdot2^{10686}\sqrt L\) windows violate the weight bound. The exceptional windows may depend on \(S\). In a finite word let \(S\) be all the primes with some newly introduced slot in those windows. For this \(S\), every one of the \(L-11\) windows would satisfy (9). It follows that the number of those distinct primes is at least
\[
               \frac{\log_2((L-11)/36)}{10686}-1                  \tag{12}
\]
when \(L>11\). Each must recur, although its second occurrence is allowed to lie beyond the interval. The exceptional-space estimate depends on the number of primes, so (12) does not assert a large radical in each moving window.

## 5. Implications for the proposed denominator choices

For \(q=\ell^k\) with an inert prime \(\ell\), take \(S=\{\ell\}\) in Section 4. This choice is uniform even if \(\ell\) varies. The same argument for \(q\) supported on \(r\) primes, balanced or staggered, allows \(S\) to contain all the input primes with an exceptional-window bound depending only on \(r\). For fixed \(r\) the total log weight of recurrent layers outside the input support is then macroscopic in all but a bounded number of late windows. If \(r\) grows one can still use (12) or the simultaneous small-set estimate. No inference is made when the explicit exceptional count exceeds the number of windows.

There is a local distinction between prime powers and squarefree inert inputs. For \(p\equiv3\bmod4\) with \(v_p(q)=2e-1\), at least three roots have the maximal \(p\)-valuation \(k\ge e\) in any finite word. Clearing \(p^{2k}\) would otherwise leave one or two nonzero squares summing to zero modulo \(p\). If \(v_p(q)=2e\), a maximal exponent \(k>e\) has the same property. When \(k=e\), one maximal root is possible only if the residue of \(p^{2e}r_1\) is a square modulo \(p\). Two roots need not be excluded. In a positive cut after the last multiple, the odd-exponent case spends at least \(3e\log p\) in the log of the prefix product, compared with a contribution \(v_p(q)\log p=(2e-1)\log p\) to the input denominator log. The ratio \(3e/(2e-1)\) is maximal when the input exponent is 1. Thus passing to large powers does not improve this local charge per unit of input height.

In the selected Round 2 family, if the last \(q\)-multiple \(B\) is below its stated bound, the distinguished primes of product \(>q^{0.97}\) still must return after \(B\). The chain theorem applies at every subsequent late positive step, whether or not \(B\) is small. The argument also permits \(B\) itself to be large. It does not force a distinguished prime to support the next link, or force the last occurrences of the supporting primes to occur in increasing order. A single very late root may discharge many prior obligations. The alternative with long spans in (8) and the distinct time lists in (7) both allow that possibility.

One can check this limitation directly in an abstract system of log weights. Start a late interval with \(h_1=2w_1\), take \(w_{i+1}=(3/2)w_i\) through its positive steps, and let each root introduce a distinct split-prime label of weight \(w_i\) with no removal. Then \(h_{i+1}=3w_i=2w_{i+1}\). Give the terminal root every live label, including the initial ones, so its log is \(3w_L\) after \(L\) positive steps. In this model all \(\pi_{i,s}\) are 1, all \(2^L\) lists occur, and all the labels from early steps have long spans. The outside-set weight bound holds in every window whose last label lies outside \(S\), with at most \(|S|\) other windows. This illustrates the compatibility of the weight and incidence conclusions with a common final discharge. It is only a model of those inequalities. It imposes neither the arithmetic congruences for split pairs nor the greedy ceiling identities, and gives no example of a rational word.

Consequently the iteration proves restrictions on **each word**, including an obstruction to keeping the recurrences on any bounded collection of primes. It supplies no upper bound on how many initial numerators enter such words. A summable bound for the unrestricted late bins and a nonterminating rational remain open.
