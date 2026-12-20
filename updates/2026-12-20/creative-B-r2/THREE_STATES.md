# One product of three remainder classes isolates 19/36

**Unconditional paper result.** A Pell extension can preserve the exact squareclass of any one positive rational shift, as in [the verified theorem](quadratic/PellTail.lean#L254). There is a sharp difference for a product of three shifts from an actual greedy prefix.

Suppose a rational \(y\) has first roots \(2,3,4\) and a positive remainder after those three subtractions. Denote the three successive remainders by \(s_1,s_2,s_3\). Then

\[
           s_1 s_2 s_3\in(\mathbb Q^\times)^2
           \quad\Longleftrightarrow\quad y=19/36 .
\]

The forward direction even holds for the three affine expressions \(s_j\) below whenever \(s_3>0\), independent of the initial choices. Hence the terminating-approximants construction cannot preserve this one product at this input. In particular it cannot preserve all three individual squareclasses there.

## Greedy prefix and curve

For \(19/36\) the first root is 2. The next two are the least unused positive roots at their steps since they are affordable. The remainders are

\[
  s_1=y-\tfrac14=\tfrac5{18},\quad
  s_2=y-\tfrac{13}{36}=\tfrac16,\quad
  s_3=y-\tfrac{61}{144}=\tfrac5{48}.
\]

Their product is \((5/72)^2\). The seed belongs to the lower real window since even \(\sum_{j=2}^9j^{-2}>19/36\). For any other proposed input put \(X=144y-61\). Now \(144(s_3,s_2,s_1)=(X,X+9,X+25)\). The square test is equivalent to a rational point with \(X>0\) on

\[
                     E:\quad Y^2=X(X+9)(X+25).
\]

## Full rational 2-descent

Use the usual injection of \(E(\mathbb Q)/2E(\mathbb Q)\) into triples of squareclasses. It takes the classes of the three factors, replaces a zero factor by the product of the other two and sends infinity to the identity. See [Granville, Proposition 4.1](https://dms.umontreal.ca/~andrew/Courses/EllipticCurvesNotesII.pdf#page=19). The version displayed there for a depressed monic cubic gives this version by translating the three roots and the variable together, then scaling by a common square to restore integral roots.

For a point with no zero factor, write \(X=u/w^2\) in lowest terms. The denominator is a square because every negative valuation of \(X\) occurs three times in the cubic. The three integers
\[
                    u,\quad u+9w^2,\quad u+25w^2
\]
have square product. A prime occurring to odd order must therefore occur to odd order in exactly two entries. Their differences and \(\gcd(u,w)=1\) force prime 3 for the first pair, 5 for the first and third, and 2 for the second and third. The third entry is positive, and the other two have equal signs. Thus the possible signed squarefree parts are
\[
          (d_0,d_1,d_2)=(\sigma 3^a 5^b,\ \sigma 3^a 2^c,\ 5^b2^c),
       \qquad \sigma\in\{-1,1\},\qquad a,b,c\in\{0,1\}.
\]

Modulo 3, if \(3\mid u\), the third integer is a nonzero square modulo 3. Its squarefree part then requires \(b=c\). If \(3\nmid u\), the first two are equal units modulo 3, so \(a=0\) and their squarefree parts again give \(b=c\).

Modulo 5, if \(5\mid u\), the second integer is a nonzero square modulo 5, so \(a=c\) since \(-1\) is a square and 2 and 3 are nonsquares. If \(5\nmid u\), the first and third are equal units, forcing \(b=0\) and again \(a=c\). Thus \(a=b=c\). The points with a zero factor have classes \((1,1,1)\) or \((-1,-1,1)\), so the entire image has size at most four.

By finite generation and the rank formula in [Stoll, Theorem 21.4 and Lemma 21.6](https://www.mathe2.uni-bayreuth.de/stoll/teaching/ElliptischeKurven-SS2023/Notes-EllipticCurves-pub-screen.pdf#page=92), the four rational points of order dividing 2 already account for a quotient of size four. Therefore the rank is zero. Reduction at 7 is good and gives exactly eight points including infinity. By [Stoll, Theorem 19.5](https://www.mathe2.uni-bayreuth.de/stoll/teaching/ElliptischeKurven-SS2023/Notes-EllipticCurves-pub-screen.pdf#page=82) this bounds the torsion order by eight. All eight points are visible over the rationals,
\[
          O,\quad (-25,0),\quad(-9,0),\quad (0,0),\quad
          (-15,\pm30),\quad (15,\pm120).
\]
The only positive \(X\) is 15. This gives \(y=(15+61)/144=19/36\).

## What is still missing

[The replay](experiments/three_states.py) checks the residue tests, both reductions at 7 and 11, the eight points, and 30 exact positive subtractions. It does not implement Mordell's theorem or certify a rank computation by a search for small points.

The later triples need not pass the square test. For example \(s_4=77/1200\), and \((s_2s_3s_4)/(s_1s_2s_3)=s_4/s_1=231/1000\) is nonsquare. The isolation result is compatible with \(19/36\) itself terminating. It defeats the approximation argument for this particular piece of global data, without creating a conserved quantity.
