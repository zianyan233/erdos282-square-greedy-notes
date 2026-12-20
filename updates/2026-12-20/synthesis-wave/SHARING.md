# Counting terminating inputs by primes shared among roots

Take \(I=[1/20,1/12]\), \(Q=\log q\), and the same families \(\mathscr S_q\) as in [COUNTING §2](COUNTING.md#2-counting-over-unbounded-height-with-restricted-prime-support). There are at most \(q^{o(1)}\) prescribed sets \(S\), each containing 2 and all primes dividing \(q\), with \(\max_S |S|=o(\log\log Q)\). The primes themselves may depend on \(q\). For the finite greedy word of \(p/q\) put
\[
 W(S)=\sum_i \log (n_i)_{\perp S},\qquad
 (n_i)_{\perp S}=\prod_{r\notin S}r^{v_r(n_i)} .
\]
The product runs over primes \(r\). Here \(W(S)\) is a log product, distinct from \(H/D\) in the terminal pair test.

**Paper theorem.** For every fixed \(c\ge0\), as \(q\) tends to infinity,
\[
 \boxed{\displaystyle
 \#\{p:(p,q)=1,\ p/q\in I,\ m<\infty,\
              W(S)\le cQ\text{ for some }S\in\mathscr S_q\}
    \ \le\ q^{833c/2500+o(1)}.}                                   \tag{1}
\]
This improves the previous coefficient \(1/3\) to \(833/2500=0.3332\). In particular the count is \(o(q)\) throughout \(c<2500/833=3.00120048\ldots\), including at \(c=3\) where it is at most \(q^{0.9996+o(1)}\). This includes \(S=\{2\}\) for dyadic denominators and \(S=\{2,q\}\) for odd prime denominators. There is no imposed upper bound on the last root. The restriction on the product outside \(S\) remains essential to the proof.

The main new finite result is [BlockNorm.count](proofs/BlockNorm.lean), proved in Lean with [SlopePacking](proofs/SlopePacking.lean). It bounds two unknown factors at once, even when the entire rest of the word can vary. The ordering argument below obtains a saving of \(7/20\) on the log weight of the primes occurring exactly twice and a separate saving of \(7/820\) on those occurring exactly three times. [ShareCosts](proofs/ShareCosts.lean) checks the numerical inequalities. The graph arguments, asymptotic estimates and use of the moving-set lemma are on paper.

## 1. An exact bound for two groups of roots

Consider two nonempty disjoint groups of roots of the form
\[
           M y a_i\quad(i\in s),\qquad M x b_j\quad(j\in t).
\]
Fix \(M,U>0\), with \(M\) odd, and the positive lists \(a_i,b_j\) dividing \(U\). The remaining roots may vary and may be arbitrarily numerous. Require that they divide \(UV\) for some positive \(V\) coprime to \(M\), and that the whole sum is a rational of denominator coprime to \(M\). The choice of \(V\) and the rational are allowed to vary. Write
\[
                   A=\sum_{i\in s}(U/a_i)^2,\qquad
                   B=\sum_{j\in t}(U/b_j)^2 .
\]
Clearing by \((MUVxy)^2\) gives
\[
                          M^2\mid Ax^2+By^2 .                     \tag{2}
\]
Indeed the exterior terms and the input vanish modulo \(M^2\) after clearing the input denominator, and \(V^2\) cancels. The known scale \(U\) can share primes with \(M\), so smaller powers of the shared primes are allowed on exterior roots.

Assume \((M,A)=1\), \((xy,M)=1\), \((x,y)=1\), \(0<x\le X\) and \(Y\le y\le 2Y\) for an integer \(Y\ge1\). The number of possible **distinct pairs** \((x,y)\) is at most
\[
             \boxed{2^{\omega(M)}
                 \left(1+\left\lfloor\frac{4XY}{M^2}\right\rfloor\right).}       \tag{3}
\]
There is no bound on the heights of \(A,B\). Here \(\omega\) counts distinct prime divisors. No squarefreeness assumption on \(M\) is required.

For a proof, two solutions \((x,y),(u,v)\) have \((xv)^2\equiv(uy)^2\bmod M^2\). Fix a reference solution if the set is nonempty. For each prime dividing \(M\), record which sign relates the slope to the reference slope modulo that prime. If two solutions have the same signs, \(xv\equiv uy\) at every such prime. Since \(M\) is odd, \(xv+uy\) is a unit at every one of them. Factoring the difference of squares gives \(xv\equiv uy\bmod M^2\). In each sign class record
\[
                     \left\lfloor (2Y)^2 x/(M^2 y)\right\rfloor .
\]
It lies between 0 and \(\lfloor4XY/M^2\rfloor\). Equal indices imply \(|xv-uy|<M^2\), hence \(xv=uy\). Primitivity makes the two pairs identical. This is the injection in `SlopePacking.count`.

When \(Y=1\) and \(y=1\) the same argument bounds one unknown factor \(x\). Several constraints \(x^2\equiv h_j\bmod M_j^2\) with coprime \(M_j\) combine at the product modulus. One may compare to a single feasible \(x_0\) and take \(A=1,\ B\equiv-x_0^2\) modulo that squared product. No reference solution is charged to the count.

## 2. Counting primes occurring exactly twice

Weights are natural logarithms. A cost \(b\) will mean at most \(\exp(b+o(Q))\) choices, with the cumulative error justified in §5. A saving subtracts from the cost of specifying each label once.

Use a finite simple weighted graph. Each positive edge \(uv\) has a label \(M_{uv}\) of weight \(\log M_{uv}\), a product of simple primes occurring on exactly those two roots. All labels are odd, pairwise coprime and coprime to the input denominator. The other factors of every root have been specified. The graph argument also allows a vertex to represent several roots whose unknown label product is identical. Require at least one endpoint of each edge to represent a single root. This condition suffices in §4.

More explicitly, a vertex \(v\) represents roots \(h_{vi}\prod_{e\ni v}M_e\), with all \(h_{vi}\) known and coprime to all labels. For any edge, every root outside its endpoints is coprime to its label. Thus (2) applies, taking \(U\) to be a common multiple of the known factors of the two blocks coprime to the label, for instance their product. The coefficient associated with the singleton endpoint is a unit. The other coefficient must then also be a unit for any feasible choice, by (2). This permits either endpoint to be used first.

### Available operations

* **One vertex.** Process vertices consecutively. When a vertex is processed, specify all its as yet unknown edges. Let \(i\) be the weight of edges to previously processed vertices and \(j\) that of the new edges. At each earlier edge, the complete opposite vertex is known. The product of new labels here has a prescribed square modulo the square of the earlier edge label, by (2). These moduli are coprime. The cost of this product is at most \([j-2i]_+\), by (3) with the other multiplier fixed at 1. The saving is \(\min(2i,j)\).
* **Two vertices.** Suppose \(uv\) has weight \(w\) in the remaining graph. The other unknown edges at its two endpoints have total weight \(z\). One option is to specify those other edges and recover the common label as a divisor of a known positive integer by (2), saving \(w\). Alternatively specify \(M_{uv}\) first. The remaining products at \(u,v\) are coprime because the graph is simple and distinct edge labels are coprime. By (3) they cost at most \([z-2w]_+\) together, saving \(\min(2w,z)\). Thus the joint saving is at least
  \[
                             \max(w,\min(2w,z)).                    \tag{4}
  \]
  Known factors at either endpoint, including previously revealed edges, go into the fixed lists \(a_i,b_j\). Unknown edges at other vertices do not enter these coefficients.

After processing any vertices, delete them and their edges. Factors they disclosed at remaining vertices are known. We may ignore the extra congruences from these factors when proving a lower bound for the remaining saving.

### Ordering lemma

**For every such graph of total edge weight \(T\), the two operations save at least \(7T/20\)** up to the counting errors in §5. The earlier [first-power ordering theorem](refs/main-sq/GLOBAL.md#1-encoding-a-weighted-graph) saved \(T/3\). On an equal triangle (4) alone now saves two of the three edge weights.

Write \(d_v\) for the incident weight at \(v\). Discard isolated vertices. We induct on the number of vertices. If some edge has \(7z\le33w\), (4) saves at least \(7(w+z)/20\) on precisely the edges removed (`ShareCosts.block`). Apply induction to the remaining graph. Otherwise every edge satisfies
\[
                       d_u+d_v>(47/7)w .                           \tag{5}
\]
In particular an edge can exceed one third of the incident weight at only one end.

At vertex \(v\) consider its neighbors \(u\) with \(w=w_{uv}>d_u/2\). Let \(t\) be the total weight to those neighbors, and \(r\) the subtotal with \(w>3d_u/4\). By (5) each summand of \(t\) is \(<7d_v/33\), and each summand of \(r\) is \(<21d_v/113\).

If \(t\ge7d_v/33\), take those neighbors one at a time until the selected sum \(s\) first reaches this threshold. Then \(s\le14d_v/33\). Process the selected neighbors before \(v\), then \(v\). The weight removed outside the edges at \(v\) is at most \(\sum(d_u-w)\le s\). The saving at \(v\) alone is
\[
                    \min(2s,d_v-s)\ge (7/20)(d_v+s).
\]
If \(r\ge21d_v/113\), the same operation using the smaller collection gives \(21d_v/113\le s\le42d_v/113\) and at most \(s/3\) extra removed weight, with \(\min(2s,d_v-s)\ge (7/20)(d_v+s/3)\). These are `star` and `smallStar`. In either case induction completes the estimate.

In the remaining graph, at **every** vertex,
\[
               t\le 7d_v/33,\quad r\le 21d_v/113,\qquad
                        t/10+r/20\le d_v/30 .                     \tag{6}
\]
Take a uniformly random order of the remaining vertices. Split a total charge \(7w/20\) between the two ends of each edge according to the following table. The ratios in the first column are the larger of \(w/d_u,w/d_v\). By (5) there is no ambiguity in the last three rows. Ties in the first row are harmless.

| Larger ratio | Charge at the end with larger ratio, per unit weight | Charge at the other end |
|---|---:|---:|
| \(\le1/3\) | \(7/40\) | \(7/40\) |
| \(>1/3,\ \le1/2\) | \(3/20\) | \(1/5\) |
| \(>1/2,\ \le3/4\) | \(1/20\) | \(3/10\) |
| \(>3/4\) | \(0\) | \(7/20\) |

We show the expected saving at each vertex pays its charges. Normalize \(d_v=1\). The charge for any subcollection of incident edges of total weight \(b\) is at most \(7b/20\), and also at most \(b/5+1/30\) by (6). Indeed the extra charge above \(1/5\) is at most \(t/10+r/20\).

If the earlier weight is \(a\), the saving is \(f(a)=\min(2a,1-a)\). Its expectation is a symmetric concave function of the incident weights. Concentrating two weights while keeping their sum fixed can only lower this expectation. To see it directly, pair the orders interchanging those two neighbors. Only orders with the vertex between them change. The two terms are then \(f(A)+f(B)\) with \(A\le B\), and change to \(f(A-h)+f(B+h)\) when mass \(h\) moves from the smaller to the larger (`spread`). Zero weights may be dropped. Under an upper bound on the weights this operation packs all but at most one nonzero weight up to that bound.

With two remaining neighbors of weights \(u,1-u\), the expectation is \((f(u)+f(1-u))/6\). With three of weights \(a,b,c\), it is \(\sum_{\lambda=a,b,c}(f(\lambda)+f(1-\lambda))/12\), including multiplicities. These follow by placing the vertex among the neighbors, counting each subset of a fixed size equally.

* If every weight is at most \(1/3\), concentrate to three equal weights. The expected saving is at least \(1/4\), covering \(1/5+1/30\).
* If exactly one weight \(x\) exceeds \(1/3\) and \(x\le1/2\), concentrate the others to \(1/3,2/3-x\). The saving is at least \(1/3-x/4\), covering \(3x/20+(1-x)/5+1/30\).
* If two weights exceed \(1/3\) and neither exceeds \(1/2\), merge the rest to weight \(u\le1/3\). The saving is at least \(1/6+u/4\), covering \(3(1-u)/20+7u/20\).
* If one weight is \(1-u>1/2\), merge the others. The saving is at least \(\min(1/6,u/2)\). For \(u<1/4\) the large edge has charge zero here, and the others cost at most \(7u/20\). For \(u\ge1/4\) the cost is at most \((1-u)/20+\min(7u/20,u/5+1/30)\), also covered.

These local comparisons are `balanced`, `oneLarge`, `twoLarge`, and `dominant` in [ShareCosts](proofs/ShareCosts.lean). Summing expectations pays every edge charge. Some order achieves this lower bound. This finishes the induction.

## 3. A second estimate for primes occurring exactly three times

First specify all factors outside this class. For each three-element set of roots \(e\), group the primes occurring precisely there into one label of weight \(w_e\). Write \(V=\sum_e w_e\), \(d_v=\sum_{e\ni v}w_e\) and \(d_{uv}=\sum_{e\ni u,v}w_e\). For each triple choose an endpoint \(v\) of largest \(d_v\), breaking ties arbitrarily. Write \(g\) for the weight of triples where one of the other endpoints \(u\) has \(3d_{uv}\ge d_v\). Write \(b=V-g\).

**Order of individual roots.** In any order, record each label at its first endpoint. At vertex \(v\) let \(i\) be the weight of triples whose other endpoints are both earlier, and \(j\) that of triples whose other endpoints are both later. All labels having an earlier endpoint are already known. Just the product of the \(j\)-labels is unknown at \(v\). Each \(i\)-label gives its squared residue as in §2. Indeed group the two earlier roots as one fully known side in (2), with \(v\) the singleton. Thus the saving is at least \(\min(2i,j)\).

Take a uniform order and pair it with the reverse. Since \(i+j\le d_v\),
\[
                 \min(2i,j)+\min(2j,i)\ge 3ij/d_v                 \tag{7}
\]
at vertices of positive degree (`ShareCosts.reverse`). For a triple counted in \(b\), assigned to \(v\) with other endpoints \(u,u'\), the triples through \(v\) avoiding both have weight at least \(d_v-d_{vu}-d_{vu'}\ge d_v/3\). For each such ordered pair of triples the probability that the first has both other endpoints before \(v\) and the second has both after is \(2!2!/5!=1/30\). They contribute their weight product on that event to \(ij\). Each ordered pair is counted at most once for a fixed \(v\). By (7) the expected saving is at least
\[
                     \frac32\cdot\frac1{30}\cdot\frac13 b=b/60 .
\]

## 4. Reducing the other triples to the two-root estimate

Take a maximal matching of pairs with \(3d_{uv}\ge\max(d_u,d_v)\). All degrees here are the original ones. Each triple counted in \(g\) contains such a pair, so it touches a matched vertex. For a matched pair \(uv\) the total weight of triples touching at least one endpoint is
\[
                       d_u+d_v-d_{uv}\le5d_{uv}.
\]
Consequently \(\sum_{uv\ {\rm matched}}d_{uv}\ge g/5\).

Activate each matched pair independently with probability \(1/2\). Keep a triple if it contains a whole active pair and its third vertex is outside all active pairs. A triple containing a matched pair contains at most one. Its probability of retention is at least \(1/4\), since the third vertex belongs to at most one other matched pair. Some activation retains weight at least \(g/20\). Give all discarded labels in full. Merge each active pair into one vertex, leaving all other roots single. The retained labels now form exactly the graph of §2. In particular the unknown product at the two merged roots is identical. There is a singleton at the other end of every edge. The saving is at least \(7g/400\).

Choose the better of the two triple arguments. The saving is
\[
                 \max(b/60,7g/400)\ \ge\ 7V/820 .                 \tag{8}
\]
This and the matching inequality are `ShareCosts.triples` and `matching`. No independence between the two encodings is required.

## 5. From local savings to distinct numerators

For a finite word and \(S\), classify each outside prime \(r\) by the **maximum** \(f_r\) of its root valuations. Define
\[
\begin{array}{c|l}
 w & \text{log of the product of }r^{f_r}\text{ for }f_r\ge2\\
 T & \text{log of the product of simple primes on exactly two roots}\\
 V & \text{log of the product of simple primes on exactly three roots}\\
 R & \text{log of the product of simple primes on at least four roots}.
\end{array}
\]
Here “simple” means \(f_r=1\). At least two roots have the maximal exponent at each outside prime in the word. Otherwise clearing the sum at that prime leaves a single nonzero square modulo the prime, whereas the input is integral there. Hence
\[
             2w+2T+3V+4R\le W(S).
\]
The powerful product of weight \(w\) costs \(w/2\) up to lower-order terms, by writing any powerful integer as a square times a cube and summing \(\sum_{a\ge1}a^{-3/2}\). The class of weight \(R\) can be specified as one product. For \(T,V\) we can specify either class in full and use the more efficient encoding for the other. Thus the log cost is at most
\[
 \begin{split}
 C(S)&=w/2+T+V+R-\max(7T/20,\,7V/820)\\
     &\le (833/2500)\,W(S).                                      \tag{9}
 \end{split}
\]
The bound is tight for this last comparison at \(V=41T,\ w=R=0,\ W(S)=2T+3V\) (`ShareCosts.price`). This says nothing about realizability of that profile. The savings in (9) are alternatives. Adding them would require an additional compatibility argument.

In fact for every fixed \(u\ge0\) the number of distinct numerators in the setting of (1) with **\(C(S)\le u Q\)** for some allowed \(S\) is at most \(q^{u+o(1)}\). To prove this more general version, first note that
\[
                w+T+V+R\le 2C(S)\le2uQ .                          \tag{10}
\]
The left side is the log of the outside-\(S\) part of the root lcm. This handles repetitions in \(R\) of arbitrary multiplicity.

### Length, height and the accounting errors

We use the [moving-set estimate from R3_CASCADE §4](refs/main-sq/R3_CASCADE.md#4-uniform-departure-from-a-moving-set-of-primes) in exactly the setting of [COUNTING §2](COUNTING.md#2-counting-over-unbounded-height-with-restricted-prime-support). This is the Diophantine input to the all-height statement. The ordering estimates above are elementary. For clarity the needed uniformity is as follows.

1. Every twelve-step gain outside \(S\) is at most the left side of (10). Thus once a root has log exceeding \(A_u(1+Q)\), for a sufficiently large fixed \(A_u\), each subsequent twelve-step positive window has gain \(<0.09\log n_{\rm last}\). The moving-set estimate bounds the number of such late windows in one word by \(\exp(O(|S|+1))=(\log Q)^{o(1)}\), independently of the primes in \(S\). The initial roots through this threshold number \(O_u(1+\log Q)\) by the greedy growth \(n_{i+1}/4\ge(n_i/4)^{3/2}\) on \(I\), with \(n_2\ge7\) when present. Allowing the last twelve positions gives \(m=O_u(1+\log Q)\).
2. The denominator of the remainder before \(n_i\) divides \(q\prod_{j<i}n_j^2\), so \(\log n_i\le Q/2+\log 2+\sum_{j<i}\log n_j\). By reverse growth the total log through the threshold is \(O_u(1+Q)\). The first root above the threshold also has log \(O_u(1+Q)\). Doubling for the remaining \(o(\log Q)\) roots gives \(\sum_i\log n_i\le Q^{1+o(1)}\). Recording all \(S\)-exponents costs \(o(Q)\) bits since there are \(m|S|\) of them with \(O(\log Q)\) bits each.
3. All assignment costs can be taken subpower in \(q\). For the powerful product and the product of weight \(R\), roots with log at most \(Q/\log Q\) have total log \(o(Q)\) by reverse growth, so give their parts directly. Only \(o(\log Q)\) other roots occur, by the growth bound and the preceding estimate for the largest log. Each known product of log \(O(Q)\) has \(\exp(O(Q/\log Q))\) divisors. This follows by separating primes at \(\sqrt Q\) and counting exponents below and occurrences above. Thus all parts at these later roots take \(o(Q)\) bits altogether. Primes in \(T,V\) are simple with at most \(O(Q/\log Q)\) distinct occurrences counted once, and at most \(m^3\) possible locations per label prime. Splitting any recovered products into incident labels costs \(O((Q/\log Q)\log(2+m))=o(Q)\) bits in total.
4. Dyadic boxes for the labels and intermediate products, incidence sets, an order, deletions, and the choice between arguments cost \(O((1+m)^3\log(2+Q))=o(Q)\) bits. One can select an encoding on actual weights, then record it with the boxes. The log cost for any single product changes by at most \(O(1)\) per edge used in its weight. All such errors over the run are \(o(Q)\). In particular (3) for a pair of products of total weight \(z\) and label of weight \(w'\) costs \([z-2w']_++O(1+\omega(M))\) beyond specifying the common label. For single vertices, replace \(M\) by the incoming product. No label is charged more than once for signs. The total log overhead for signs is \(O(Q/\log Q)\).
5. The divisor option in (4) requires care because the positive integer being factored need not be polynomial in \(q\). Give the other incident labels first. Then \(M^2\) divides a known sum of complementary squares, with \(U\) the product of the stripped block factors and \(x=y=1\) in (2). The integer has log \(O(\sum\log n_i+\log(2+m))\le Q^{1+o(1)}\). Thus the number of distinct prime factors is at most \(B=Q^{1+o(1)}\), taking \(B\ge Q\). Across all such recoveries the chosen squarefree divisors have \(O(Q/\log Q)\) distinct primes in total. For \(a_j\) primes chosen at each recovery, the cost is bounded by the log of
   \[
            \prod_j\binom{B}{a_j}\le
                    \binom{mB}{\sum_j a_j}=\exp(o(Q)).
   \]
   The last estimate uses \(\binom Nk\le(eN/k)^k\) and \(mB=Q^{1+o(1)}\). Record the counts \(a_j\) in advance at \(o(Q)\) bits. At each stage the integer being factored is known from the earlier choices, so the same bound applies when those integers vary along the decision tree.

The full word determines the starting rational by summation. Taking the union over \(q^{o(1)}\) permitted sets proves the count in terms of \(C(S)\), and (9) proves (1). The same encoding applies to a suffix when the omitted prefix is prescribed, the suffix sum is integral outside \(S\), the \(S\)-parts can be given at subpower cost, and the stated length, growth and total-log bounds hold.

## 6. Consequence near the upper endpoint

With \(J_K,H(K)\) as in [COUNTING §3](COUNTING.md#3-extra-charge-at-a-consecutive-prefix), let \(\ell\equiv3\bmod4\) be prime, \(Q=\log\ell\) and \(5\le K\le Q\sqrt{\log Q}\). For fixed \(1\le y<1+2500/2499\) one obtains uniformly
\[
 \#\{p:p/\ell\in J_K,\ N_{\rm last}\le e^{H(K)/3}\ell^y\}
                 \le \ell^{(2499/2500)(y-1)+o(1)} .               \tag{11}
\]
In particular at \(y=2\) the bound is \(\ell^{0.9996+o(1)}\), a power saving throughout these intervals.

Indeed the prefix \(2,\ldots,K\) is fixed, and the suffix has total log at most \(H(K)+3yQ+o(Q)=O(Q\sqrt{\log Q})\). The prefix residue charges consume at least \(H(K)\) at primes through \(K\). Since \(\ell>K\), the denominator prime costs at least \(3Q\) separately by inert noncancellation. Thus the outside product for \(S=\{\text{primes through }K\}\cup\{\ell\}\) has log at most \(3(y-1)Q+o(Q)\). This \(S\) can be larger than allowed in (1), but here no moving-set estimate is needed. The imposed height bound gives \(m'=O(\log Q)\) suffix roots. The small primes through \(\sqrt Q\) cost \(o(Q)\) bits by exponent lists. For larger primes of \(S\) there are \(O(Q/\sqrt{\log Q})\) occurrences and \(O(m'Q/\sqrt{\log Q})\) slots, so stars and bars costs \(o(Q)\) bits. The suffix version of (9) now gives (11).

The original interval \(I\) and the endpoint intervals are different applications. The count does not cover arbitrarily large \(W(S)\) or \(C(S)\) at fixed \(q\), and no nontermination conclusion follows.

## Reproduction and scope

[The exact tests](experiments/sharing.py) enumerate primitive pairs for \(M=5,25,65\), check the sign and slope injection, and replay the greedy words among them with roots \(4,My,Mx\) and \((My)^3<(Mx)^2\). They also exercise the recursive operations on 4,502 weighted graphs and both triple estimates on 250 weighted systems. These finite tests supplement the general proof.

Use `./verify.sh --sharing` to rebuild the three new modules and their dependency under the Lean lock, audit their axioms and run the finite checks. The full `./verify.sh` run additionally checks the earlier results and replays both large orbits. The Lean theorems establish the finite two-block count and real inequalities. Graph selection, permutation averaging, the moving-set argument and asymptotic bounds (1) and (11) remain paper results.
