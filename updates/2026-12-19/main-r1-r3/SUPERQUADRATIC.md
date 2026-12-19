# A global count beyond the quadratic cutoff

**Unconditional paper result with a finite exact certificate.** Among reduced inputs in the two full admissible windows, write \(N\) for the last selected root, \(N(0)=0\) and \(N=+\infty\) on nontermination. Then
\[
 \boxed{\quad \#\{p/q:q\le Q,\ N(p/q)\le Q^{203/100}\}
           \ll Q^{2-1/20000+o(1)}.\quad}                         \tag{1}
\]
Both the exponent \(203/100\) and the power saving in (1) are included. This extends the [one-third graph saving](GLOBAL.md) by keeping the prime labels that occur at exactly three vertices. Two consecutive vertices in a chosen encoding order can each use congruences from labels whose other occurrences have already been specified.

The [standalone verifier](experiments/counting/superquadratic.py) and [certificate](experiments/counting/superquadratic.json) check the finite inequalities over the rationals. The [Lean proof](proofs/Superquadratic.lean) verifies the incompatible real inequalities for the subset of rows and splits used by the tree. The [exporter](experiments/counting/export_lean.py) writes out those rows with the weights scaled by 10,000. The arithmetic reduction to those inequalities and the asymptotic count below are paper arguments. Run `python3 experiments/counting/superquadratic.py` with assertions enabled.

## 1. Capacities and costs

Put
\[
           x=203/100,\qquad \sigma=1/20000,\qquad
           B=2-2\sigma=19999/10000.
\]
Use the prefix removal and prime-power decomposition from [the global proof](GLOBAL.md) and the [full-window endpoint estimate](repo-latest/docs/ENDPOINTS.md). As there, discard inputs with \(s(q)=\prod_p p^{\lfloor v_p(q)/2\rfloor}>Q^\sigma\) at cost \(O(Q^{2-\sigma})\). Strip the initial consecutive part and primes up to its largest root, also stripping 2. All this information costs \(Q^{o(1)}\) possibilities. Number the remaining roots in reverse order starting with vertex 0. In logarithms to base \(Q\), the capacity of vertex \(i\) is at most \(x(2/3)^i+o(1)\) and the total capacity is at most \(3x+o(1)\). Missing vertices have no factors.

A full denominator power \(p^e\) in the lcm, meaning \(v_p(q)=2e\), is specified in a product of size at most \(Q^\sigma\). For every remaining prime the maximum exponent is attained at least twice. Its full power in the squared lcm cannot be lost from the denominator at a unique maximizing root. Separate the following remaining factors.

* Let \(v\) be the sum of **half** the log weight of the lcm powers with \(e\ge2\) and the log weight of the simple primes occurring at least four times. Their encoding cost is \(v+o(1)\), since the former product is powerful. The elementary bound for powerful numbers up to \(M\) is \(O(M^{1/2})\), by writing them as \(a^2 b^3\) and summing \(M^{1/2}b^{-3/2}\). Their contribution to total vertex capacity, together with the simple primes occurring at least four times, is at least \(4v\).
* Each other prime occurs at exactly two or three distinct vertices, always to exponent one. For a fixed large \(K\ge5\), disclose at full cost all of these primes meeting an index greater than \(K\). Their total weight is at most \(L_K+o(1)\), with \(L_K=3x(2/3)^{K+1}\), by the product bound on those roots. For each support \(e\) among vertices \(0,\ldots,K\), the product of all still undisclosed primes of that support is a label \(T_e\). These labels are squarefree and pairwise coprime. All remaining vertex factors outside these labels are now known, by specifying the corresponding divisors of the products already disclosed.

For fixed \(K\) there are finitely many labels, and dyadic boxes for all products and divisors of interest cost \(Q^{o_K(1)}\) choices. As usual, the assignments of divisors to the entire growing list of vertices cost \(Q^{o(1)}\). Use divisor bounds on any fixed number of leading vertices, then the geometric capacity bound on all later ones, and take this fixed number to infinity.

For the inequalities only, group vertices \(5,\ldots,K\) under the single symbol 5. A label support becomes a sorted tuple \(e\) of length 2 or 3 in \(\{0,1,2,3,4,5\}\), with repetitions allowed only for symbol 5. Write \(w_e\) for the **sum** of log weights of the labels with this tuple. For \(0\in e\), also record \(c_e\), the weight of their primes dividing \(q\). Such primes occur to exponent one in \(q\) because full denominator powers were removed. The symbols do not merge actual vertices in the encoding. The list of individual labels, their divisors and the processing order still refer to the actual vertices.

Let \(m_i(e)\) denote multiplicity and \(|e|\) the tuple length. Use \(e\subseteq S\) for containment of the support in \(S\) regardless of multiplicity. Set
\[
 P(S)=\sum_{|e|=2,\ e\subseteq S}w_e,\qquad
 C=v+\sum_e w_e,\qquad V=\{0,1,2,3,4,5\}.
\]
The encoding before any savings has exponent \(C+\sigma+L_K+o_K(1)\). The following inequalities hold in any limit of the weights, with \(K\) fixed.
\[
\begin{split}
 &w_e,v\ge0,\quad 0\le c_e\le w_e,\qquad \sum_{0\in e}c_e\le1,\\
 &\sum_e |e|w_e+4v\le 3x,\\
 &\sum_e m_i(e)w_e\le x(2/3)^i\quad(0\le i\le4),\qquad
   \sum_e m_5(e)w_e\le 3x(2/3)^5.                                  \tag{2}
\end{split}
\]
There are 42 support tuples, of which 16 contain 0. Together with \(v\) this gives 59 nonnegative variables.

## 2. The available savings

For a prime \(p\) of a label \(T_e\), the original sum is \(p\)-integral if \(p\nmid q\), and becomes integral after multiplication by \(p\) otherwise. Outside the actual support of \(T_e\) all summands are \(p\)-integral. Thus for the actual support \(e\)
\[
       \sum_{i\in e}(n_i/T_e)^{-2}\equiv0
                  \pmod{T_e^2/\gcd(T_e,q)}.                         \tag{3}
\]
All denominators in this congruence are units. Here multiplying by the square of the whole label gives the desired congruence at each of its primes. Whenever a label is specified, its part dividing \(q\) can be specified as a divisor with subpower cost. Knowledge of \(q\) itself is unnecessary.

The following savings are in addition to the initial accounting, with subpower costs suppressed.

1. Disclose all triple labels and use [the graph theorem](GLOBAL.md) on the pair labels. This saves \(P(V)/3\).
2. For any tuple \(e\) avoiding 5, leave its single actual label and all pair labels with both endpoints outside \(e\) undisclosed. Specify all others. Now every \(n_i/T_e\) in (3) is known. Clearing denominators modulo \(T_e\) makes it a divisor of a known positive integer of polynomial size. Recover the label at subpower cost and apply the graph theorem to the remaining pairs. This saves
\[
                        w_e+P(V\setminus e)/3.                     \tag{4}
\]
In particular one can simply save \(w_{(0,i)}\) for each \(1\le i\le4\).
3. Use two pivots \(u,h\) equal in either order to 0 and one member of \(\{1,2,3,4\}\). Split the four other symbols into two nonempty sets \(I,J\). Process first the vertices represented by \(I\), then \(u\), then \(h\), then all of \(J\). A label is normally disclosed at the first vertex of its support encountered in the order.

For a pivot \(i\), define
\[
\begin{split}
 U(i,S)&=\sum_{i\in e,\ e\setminus\{i\}\subseteq S}
       \begin{cases}2w_e-c_e&0\in e,\\ w_e&0\notin e,\end{cases}\\
 W(i,S)&=\sum_{i\in e,\ e\setminus\{i\}\subseteq S} w_e.
\end{split}
\]
If \(S\) precedes the pivot, all the other vertices on a label contributing to \(U(i,S)\) are known in full. Its congruence (3) restricts the square of the product of **all** still unknown labels at this pivot, with unit coefficient. The right side must be a unit for any feasible data, since the pivot's own stripped term is a unit. For supports missing vertex 0 we use only the first power of the label. The product of the resulting pairwise coprime moduli has weight \(U(i,S)\). The number of classes for the unknown product is subpower by the square-root bound for units and CRT. The range of this product has weight \(W(i,V\setminus(S\cup\{i\}))\). Thus the minimum of the two weights is saved, and the product can be split into individual labels by divisors. This justifies the simultaneous use of pair and triple labels. In particular a label touching both pivots and an earlier vertex is fully known when the second pivot uses it.

Both outer groups can also save a third of their internal pair weight. In the first group, specify all labels touching it except for internal pairs, then use the graph theorem. No pivot saving uses an undisclosed label in this group. The last group is treated after both pivots. The total guaranteed saving is therefore
\[
 \frac{P(I)+P(J)}3+
  \min\{U(u,I),W(u,J\cup\{h\})\}+
  \min\{U(h,I\cup\{u\}),W(h,J)\}.                                  \tag{5}
\]
The groups here are sets of actual vertices, so an edge with tuple \((5,5)\) is an ordinary internal pair in the group containing 5. The same convention applies to triple supports.

## 3. Exact certificate

**Finite lemma.** For any weights satisfying (2), at least one of the above savings \(S\) satisfies \(C-S<B\).

We give the complete numerical certificate as a [tree of integer multipliers](experiments/counting/superquadratic.json). Its [replay](experiments/counting/superquadratic.py) uses integer coefficients and rational right sides throughout. Here is the precise logical test. If the lemma were false, each saving would give \(S-C\le -B\). For (5), the sum of minima is the minimum of the four sums formed by choosing one term of each minimum. Thus **at least one** of the four resulting linear inequalities must hold for each order. A branch node chooses an order and checks all four possibilities. At a leaf only unconditional inequalities and the inequalities on that path are available. The stated positive integer multipliers give a sum with nonnegative coefficients for all 59 variables and strictly negative right side, a contradiction.

The indexing convention is as follows. Within a type take tuples in lexicographic order. The types are pairs containing 0, triples containing 0, remaining pairs, remaining triples.

* Rows 0 through 3 are the charge sum, total capacity, \(P(V)-3C\le -3B\), and vertex 0 capacity. Then come the five other capacities multiplied by the denominator of the reduced geometric coefficient. The next 16 rows are \(c_e-w_e\le0\). The next four use \(w_{(0,i)}-C\le-B\). The remaining fixed rows use (4), multiplied by three after subtracting \(C\). This gives 49 fixed rows numbered from 0.
* To order the splits, choose the nonzero pivot in increasing order. List subsets \(I\) by masks 1 through 14 on the four remaining symbols in increasing order, least significant bit first. Take \(u=0\) then \(h=0\). At each of these 112 splits, list the four choices in (5) in displayed order with the second pivot's choice changing faster. Again multiply by three after subtracting \(C\). For split number \(j\) starting at 1 the four rows start at \(49+4(j-1)\).
* In the certificate an array is the split number followed by its four child certificates. A leaf is a list of row-number and multiplier pairs under the key `cert`. The replay checks all 103 leaves with maximum depth 11. The smallest magnitude of the negative right sides with these unnormalized multipliers is \(20761118333/5000\).

The tree was found by floating-point linear optimization, with the multipliers rounded and adjusted. The replay needs only Python's standard library and checks the corrected integer combinations directly. It uses no optimization result as a premise.

## 4. Passing to the count

For fixed \(K\), all weights lie in a compact box. If the best available encoding cost after removing \(\sigma+L_K\) exceeded \(B\) along an unbounded sequence, a convergent subsequence would give limiting weights satisfying (2) and violating the finite lemma. The savings are continuous and involve only finitely many choices. Dyadic rounding and the divisor assignments cost \(o_K(1)\) in the exponent, and the order choice may depend on the word. A complete encoding determines all the roots, hence the input. The retained count therefore has exponent at most \(B+\sigma+L_K+o_K(1)\). Take the limsup as \(Q\to\infty\) and then let \(K\to\infty\). Since \(B+\sigma=2-\sigma\), adjoining the discarded inputs proves (1).

In particular finite stops of height at most \(Q^{203/100}\) have density zero as \(Q\to\infty\). This is an aggregate bound across denominators. It leaves unrestricted the union over still larger final roots and gives no individual nontermination certificate.
