# Sequential CRT with a stronger ordering bound

The graph consists of a fixed number of vertices and unknown pairwise coprime positive squarefree integer labels \(T_{ij}\) on its edges. Write \(n_i=v_i\prod_j T_{ij}\) where \(v_i\) are known and coprime to all the labels. Fix \(s\in\{1,2\}\), and suppose
\[
 T_{ij}^s\mid (n_i/T_{ij})^2+(n_j/T_{ij})^2.
\]
The [slice note](../slices/findings.md) explains why \(s=2\) is available on all simple pairs outside the input denominator, and \(s=1\) on all pairs under consideration. All roots and label products are polynomially bounded in \(Q\). Give edge \(ij\) weight \(z_{ij}=\log_Q T_{ij}\), counted once in the total \(T\). A saving \(S\) means that an encoding costs at most \(Q^{T-S+o(1)}\) possibilities. The dyadic size boxes for a fixed graph, permutations, matchings and other choices of encoding cost \(Q^{o(1)}\).

**Ordering lemma.** One can always save at least \(\alpha_s T\), where
\[
 \alpha_1=(5-\sqrt{17})/4,\qquad
 \alpha_2=(4-\sqrt{10})/3.
\]

**Proof.** Induct on the number of vertices, ignoring edges of weight zero. The case \(T=0\) is immediate. Put \(\alpha=\alpha_s\). If an edge of weight \(w\) has \(w\ge\alpha J\), where \(J\) is the total weight of the union of edges incident with its two endpoints, specify all the other edges in that union at cost exponent \(J-w\). The omitted edge divides a known positive integer bounded polynomially in \(Q\). Its remaining cost is \(Q^{o(1)}\). Apply induction to the graph on the other vertices, absorbing the now-known labels in their vertex factors. This saves \(w+\alpha(T-J)\ge\alpha T\).

Consequently assume every edge satisfies \(w<\alpha J\). Write \(c=(1-\alpha)/\alpha\). Each nonisolated vertex marks one of its heaviest incident edges, breaking ties arbitrarily. The doubly marked edges form a matching. Let \(M\) be its total weight and \(U\) the total weight of edges with no mark. For each nonisolated vertex let \(a_i\) be its incident weight and \(m_i\) its marked weight. Counting marks gives
\[
 \sum_i a_i=2T,\qquad \sum_i m_i=T+M-U.
\]

For a vertex order, let \(u_i,w_i\) denote incoming and outgoing weights. At vertex \(i\), earlier vertices are fully known. Each incoming label \(d\) gives at most two residue classes per prime power for the product of the outgoing labels, modulo \(d^s\). Indeed, the leading coefficient and the right-hand side in its quadratic congruence are units, and each odd prime lifts simple roots uniquely to its square. For 2 the only needed moduli are 2 and 4. By CRT the product costs at most \(Q^{(w_i-su_i)_++o(1)}\) choices, and the outgoing label assignments are divisors. Thus the saving at the vertex is \(\min(su_i,w_i)\).

### First order by superlevel sets

For a uniform random order the expected saving at this vertex is at least
\[
 \frac{a_i-m_i}{b_s},\qquad b_1=4,\quad b_2=3.
\]
Indeed first suppose exactly \(k\) incident edges have unit weight and the rest zero. The relative rank among those neighbors is uniform from 0 to \(k\). Summing up to \(\lfloor k/(s+1)\rfloor\) and then above that index gives
\[
 \mathbb E\min(su_i,w_i)=
 \frac{1}{k+1}\sum_{j=0}^k\min(sj,k-j)
 =\frac{\lfloor k^2/b_s\rfloor}{k+1}\ \ge\ \frac{k-1}{b_s},
\]
since squares mod 3 or 4 are 0 or 1. General weights are a positive linear combination of the indicator vectors of their nonempty superlevel sets, with coefficients given by successive weight differences. The coefficients sum to \(m_i\), and their weighted edge counts sum to \(a_i\). The minimum of two linear functions is positively homogeneous and superadditive, so this decomposition gives the desired lower bound for the same random order. Thus some order saves at least \((T-M+U)/b_s\).

### Second order by pairs of centers and their leaves

The other incidences at the matched vertices have total weight at least \(cM\), because each matched edge satisfies \(J-w>cw\). Discarding unmarked incidences loses at most \(2U\), counting both endpoints. Every remaining incidence apart from the matching itself is an edge from a matched vertex to an unmatched vertex that marked it. Such an unmatched vertex is a leaf of the retained subgraph because it marks just one edge. In particular two matched vertices can share a marked edge only when paired. Thus the retained components consist of pairs of centers joined by a matching edge, with leaves attached. The discarded edges are ignored only when estimating savings. Restoring those edges under any fixed order cannot decrease \(\min(su_i,w_i)\).

Order the two centers in each component either way. For each center let \(w\) be the weight of its matching edge and \(L\) the total weight of its leaves. Each leaf edge weighs at most \(w\) since the matching edge was marked. The other center contributes a fixed incoming weight \(h=0\) or \(w\). Choose the incoming leaves, of total weight \(y\), to maximize
\[
 \min\{s(h+y),\ L+w-h-y\}.
\]
The ideal balance occurs at \(y_*=(L+w)/(s+1)-h\). If this is outside \([0,L]\), choosing the nearest endpoint gives saving \(L\) for \(y_*<0\) or \(sL\) for \(y_*>L\). Otherwise use two consecutive partial sums of any list of leaf weights bracketing \(y_*\). Their gap is at most \(w\). Either the lower sum is within \(w/(s+1)\) of the target or the upper one is within \(sw/(s+1)\). Thus the loss from the balanced value \(s(L+w)/(s+1)\) is at most \(sw/(s+1)\). The case of no leaves has zero required saving. Assignments are compatible since each leaf has just one retained center. The total saving is therefore at least \(s(cM-2U)/(s+1)\).

If the first bound is below \(\alpha T\), then \(M>(1-b_s\alpha)T+U\). Hence the second bound exceeds
\[
 \frac{s}{s+1}c(1-b_s\alpha)T+\frac{s}{s+1}(c-2)U
 \ \ge\ \alpha T.
\]
Here \(\alpha<1/3\) ensures \(c>2\), and the equality \(s(1-\alpha)(1-b_s\alpha)=(s+1)\alpha^2\) holds by direct substitution for both choices of \(s\). ∎

### Full-window exponent from the squared labels

In the three-bin encoding take only secondary pair primes not dividing \(q\), so \(s=2\). Put \(\alpha=\alpha_2\) and \(x_*=(11+\alpha)/6=(37-\sqrt{10})/18\). In the notation of [the slice note](../slices/findings.md), let \(d\) and \(c\) denote the weights of \(D\) and \(C\), \(z\) the capacity slack, and \(L_k=3\xi(2/3)^{k+1}\) the reverse tail cutoff. For the \(j\)-th pivot bin let \(t_j\) be the secondary eligible pair weight on vertices \(1,\ldots,k\) outside that bin. The total weight of secondary pair primes dividing \(q\) is at most \(1-c\) since they are disjoint from \(C\). Thus **before** summing over the three bins we lose only \(1-c\) from the original total. Each remaining edge avoids at least one bin. This gives
\[
 \sum_j t_j\ge d/2-3z/2-(1-c)-L_k-o(1).
\]
Recover the pivot labels as in G2. The remaining factors at secondary vertices are now known, so apply the ordering lemma. Either a bin already gives cost exponent at most \(\xi+\sigma+o(1)\), or averaging gives
\[
 \min_j E_j
 \le \xi+\sigma-z/2+(2c-d)/6
      -\frac{\alpha}{3}(d/2-3z/2-1+c-L_k)+o(1)
 \le \xi+\sigma+\frac\alpha3+\frac{1-3\alpha}{6}c+\frac{\alpha L_k}{3}+o(1).
\]
We used \(z\ge-o(1)\) and \(d\ge c\). The coefficient of \(c\) is positive, so at \(c\le1\) the excess beyond \(\xi+\sigma\) is at most \((1-\alpha)/6+\alpha L_k/3+o(1)\). Take the limsup of the counting exponent for fixed \(k\) and then let \(k\to\infty\).

Consequently \(11/6\le\xi<x_*\) permits \(\sigma=(x_*-\xi)/2\), giving \(O(Q^{2-\sigma+o(1)})\) inputs of denominator at most \(Q\) terminating by root \(Q^\xi\), including the large-square-part exception. At \(\xi=x_*\), the density argument in G2 gives \(c\le1-\eta\) except for a family whose relative upper density tends to zero as \(\eta\downarrow0\). Choosing \(\sigma=(1-3\alpha)\eta/12\) gives a strict power saving for each fixed \(\eta\) on that restricted family. This gives \(o(Q^2)\) at \(x_*\) itself. This proof supplies no control over arbitrarily late terminations.
