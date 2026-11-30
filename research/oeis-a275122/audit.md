# Source and interpretation audit: OEIS A275122

## Scope and conclusion

The proposed finite-stage statement has a direct counterexample at layer
\(3=2^2-1\): that layer contains **25 odd entries**, whereas every finite stage
of the standard seven-copy hexaflake contains \(7^d\) retained tiles for some
\(d\in\mathbb N\). Since 25 is not a power of 7, neither the stage number nor a
translation, rotation, reflection, or change of scale can repair the mismatch.

This is a disproof of the explicit finite-stage interpretation in
[statement PR #161301](https://github.com/lefttosolve2/open-math-agents/pull/161301),
whose definitions are credited to **agi2029**. At the time of this audit that
statement PR was **open and awaiting review**. The disproof does not establish
that the repository has accepted the statement or closed the problem.

## Primary source and history checks

The [OEIS entry](https://oeis.org/A275122) conjectures a hexaflake pattern for
the odd cells at each layer indexed by a power of two minus one.

The entry defines each new cell as the sum of the seven cells consisting of the
corresponding previous cell and its six neighbors. It explicitly displays layer
3. Counting odd entries in its seven displayed rows gives
\[
4+4+2+5+2+4+4=25.
\]

The entry links “Hexaflake” to
[Wikipedia's N-flake, Hexaflake section](https://en.wikipedia.org/wiki/N-flake#Hexaflake).
That linked definition uses seven copies at each iteration, each scaled by
\(1/3\). It is therefore the standard seven-copy hexaflake, rather than an
unspecified hexagonal cellular-automaton pattern.

All 28 revisions in the OEIS history were inspected:

- [Revisions 28–19](https://oeis.org/history?seq=A275122).
- [Revisions 18–9](https://oeis.org/history?seq=A275122&start=10).
- [Revisions 8–1](https://oeis.org/history?seq=A275122&start=20).

In [revision 16](https://oeis.org/history/view?seq=A275122&v=16), **Aresh
Pourkavoos added both the conjecture and the explicit N-flake#Hexaflake link in
the same edit**, dated July 24, 2016, 12:20:24 EDT. Thus this choice of reference
came from the conjecture's author. Later edits change formatting, link wording,
program spelling, or publication status; none supplies a proof, refutation, or
different mathematical definition. The discussions concern the example's
notation and the wording of the recurrence. The latest displayed revision is
28, dated October 14, 2019.

Exact-identifier and exact-title web searches found no earlier published proof
or refutation of this conjecture. This is a report of the searches performed,
not a proof that no prior work exists.

## What the finite-stage formalization assumes

The source does not explicitly distinguish an exact finite-stage assertion from
a claim about a limiting picture. PR #161301 makes its interpretation explicit:
each odd cell represents one retained tile, and the tile centers must be in
bijection with those of some finite standard hexaflake stage, with all squared
distances preserved up to a single positive scale factor. It allows **any**
finite hexaflake depth for each selected Pascal layer.

This is a reasonable standard reading of the source's assertion about each
individual layer, supported by the author's own reference. It remains an
interpretation requiring the statement reviewer's acceptance. The 25-versus-
\(7^d\) argument alone does not settle an undefined assertion of visual
“resemblance.” Such an assertion has no precise mathematical truth condition.

The ordinary Hausdorff-limit interpretation is also false, for the separate
reason proved below. That supplementary argument is mathematical prose; it is
**not part of the Lean-verified finite-stage theorem**.

## Supplement: obstruction to the ordinary Hausdorff-limit interpretation

Use the same oblique coordinates as the proposed statement. The two unit basis
vectors meet at \(120^\circ\), and put
\[
D=\{(0,0),(1,0),(0,1),(1,1),(-1,0),(0,-1),(-1,-1)\}.
\]
Let \(P_n\) be the set of centers of odd cells in Pascal layer \(n\), and let
\(H=\operatorname{conv}(D)\), a regular hexagon.

### Pascal layers have a complete side in every normalized limit

The recurrence counts length-\(n\) words in \(D\) with a prescribed vector sum.
If the sum has second coordinate \(n\), then every letter must have second
coordinate 1, so every letter is either \((0,1)\) or \((1,1)\). Consequently the
entry at \((j,n)\) is exactly \(\binom nj\), for \(0\le j\le n\).

For \(n=2^k-1\), all these binomial coefficients are odd. Indeed, over
\(\mathbb F_2[t]\),
\[
(1+t)^{2^k-1}
=\prod_{r=0}^{k-1}(1+t^{2^r})
=\sum_{j=0}^{2^k-1}t^j,
\]
where the final equality follows from uniqueness of binary expansion.

For \(k\ge1\), normalize by
\[
Q_k=\frac{1}{2(2^k-1)}P_{2^k-1}.
\]
Then \(Q_k\) contains every point
\[
\left(\frac{j}{2(2^k-1)},\frac12\right),
\qquad 0\le j\le2^k-1.
\]
These grids become dense in the entire segment
\[
L=\{(x,1/2):0\le x\le1/2\}.
\]
It follows directly from the definition of Hausdorff convergence that **every
Hausdorff limit of the sequence, or of any subsequence, contains \(L\)**.
For example, approximate an arbitrary point of \(L\) by its nearest grid point;
the distance is at most \(1/[4(2^k-1)]\).

### The standard hexaflake omits the middle of that side

Up to a common scale, the standard seven-copy, one-third-scale hexaflake is the
compact digit-set attractor
\[
K=\left\{\sum_{r=1}^{\infty}\frac{d_r}{3^r}:d_r\in D\right\}.
\]
Equivalently, \(K=\bigcup_{d\in D}(K+d)/3\). Compactness follows, for example,
from the uniform convergence of the digit series on the compact product
\(D^{\mathbb N}\).

Every second coordinate of a digit is at most 1. Thus a point of \(K\) has
second coordinate at most \(\sum_{r\ge1}3^{-r}=1/2\). Equality forces every
digit to have second coordinate 1: the sum of the nonnegative deficits
\((1-(d_r)_2)/3^r\) must be zero. Therefore
\[
K\cap\{y=1/2\}
=\left\{\left(\sum_{r=1}^{\infty}\frac{\varepsilon_r}{3^r},\frac12\right):
\varepsilon_r\in\{0,1\}\right\}.
\]
If \(\varepsilon_1=0\), then the first coordinate is at most
\(\sum_{r\ge2}3^{-r}=1/6\). If \(\varepsilon_1=1\), it is at least \(1/3\).
Hence the open middle interval
\[
\{(x,1/2):1/6<x<1/3\}
\]
is disjoint from \(K\). In particular, \((1/4,1/2)\notin K\), whereas every
Hausdorff limit of the normalized Pascal layers contains that point. Since
\(K\) is compact, this is a genuine positive-distance obstruction to
Hausdorff convergence to \(K\).

### The normalization does not hide a similarity

Every Pascal support point lies in \(nH\), and each of the six vertices of
\(nH\) has entry 1. Thus \(\operatorname{conv}(P_n)=nH\), and
\(\operatorname{conv}(Q_k)=H/2\). Also \(\operatorname{conv}(K)=H/2\): inclusion
follows by summing the scaled convex hulls, and each vertex \(v/2\) occurs by
using the constant digit sequence \(d_r=v\).

Any Euclidean similarity taking a possible limit of the \(Q_k\) to \(K\) must
therefore map their identical regular-hexagon convex hull \(H/2\) onto itself.
Such a similarity is a symmetry of that hexagon. Every such symmetry preserves
\(D\), hence preserves \(K\). Allowing a different global similarity therefore
does not remove the missing-side obstruction.

This proves that the usual rescaled sets of odd-cell centers cannot converge
to the standard hexaflake, even up to a Euclidean similarity. It does not assert
the existence or identify the shape of any other Hausdorff limit.
