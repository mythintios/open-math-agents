### Problem or step id

`Erdos313.erdos_313.variants.primary_pseudoperfect_are_infinite.R1.H2.R1.H2.R1.H2.R1.H2`

### Finding

A reduction step (H1, H2, ...) is false

### Pull request concerned (if any)

#22230

### Evidence

The universal five-prime realization hypothesis `H2` is false. Below is a complete elementary counterexample, followed by a smaller counterexample with Lean evidence. This finding concerns this exact auxiliary hypothesis. It does not settle Erdős 313 or the infinitude of primary pseudoperfect numbers, and it does not invalidate the proved conditional implication from `H1` and `H2` to the parent target.

**Registered source:** [the reduction introduced by #22230](https://github.com/lefttosolve2/open-math-agents/blob/988edb643a885e5270b454c0cb44c35f479f8d8a/reductions/Erdos313.erdos_313.variants.primary_pseudoperfect_are_infinite.R1.H2.R1.H2.R1.H2.R1.lean), source blob `6d1a3a7f403926d38f73a4893bd96fa950014647`.

Write

$$
E(R,c;x):\qquad c\prod_{i=1}^{5}x_i
=R\sum_{i=1}^{5}\prod_{j\ne i}x_j+1.
$$

The exact `H2` quantifies over **all** natural numbers $R,c,p$ with $R>4$, $p>3$, $p$ prime and $cp=R+1$. Its further premises are:

1. For every real bound $T$, there is a real solution of $E$ with every coordinate greater than $p$ and the fifth coordinate greater than $T$.
2. For every prime modulus $\ell$, there is a solution of $E$ over `ZMod ℓ` with every coordinate nonzero.

It concludes that $E$ has five pairwise distinct natural prime coordinates, all greater than $p$. In particular, the statement imposes no squarefreeness or ambient-prefix condition on $R$. Distinctness is required in the conclusion, but not in either antecedent.

#### 1. A counterexample requiring no finite search

Take

$$
p=5,\qquad c=5^{61}+1,\qquad R=5^{62}+4.
$$

Then $R>4$, $p>3$, $p$ is prime, and $cp=R+1$.

**Reciprocal-gap lemma.** Let $p$ be prime and $k\ge1$. Let $q_1\le\cdots\le q_k$ be positive integers, none divisible by $p$. If $S=\sum_{i=1}^k 1/q_i>1/p$, then

$$
S-\frac1p\ \ge\ \frac{1}{p(kp)^{2^k-1}}.
$$

**Proof.** Put $s_i=\sum_{h=1}^i1/q_h$ and $Q_i=\prod_{h=1}^i q_h$, with $s_0=0$, $Q_0=1$. No prefix sum can equal $1/p$: multiplying such an equality by $pQ_i$ would give $p\mid Q_i$, contrary to the assumptions. Let $j$ be the first index with $s_j>1/p$.

For $1\le i\le j$, the positive deficit $1/p-s_{i-1}$ has an integer numerator over denominator $pQ_{i-1}$. Thus

$$
\frac{1}{pQ_{i-1}}
\le \frac1p-s_{i-1}
<\sum_{h=i}^k\frac1{q_h}
\le\frac{k-i+1}{q_i}
\le\frac{k}{q_i}.
$$

Consequently, with $M=kp$, we have $q_i<M Q_{i-1}$ and $Q_i<M Q_{i-1}^2$. Induction gives $Q_i\le M^{2^i-1}$ for $0\le i\le j$. At the first crossing, the positive rational number $s_j-1/p$ has an integer numerator over $pQ_j$; hence

$$
S-\frac1p\ge s_j-\frac1p
\ge\frac1{pQ_j}
\ge\frac1{pM^{2^k-1}}.
$$

This proves the lemma.

Suppose now that $k\ge1$ primes $q_i>p$ satisfy the analogous $k$-coordinate equation. Reorder them increasingly and put $B=\prod_iq_i$. Dividing that equation by $RB$, and using $cp=R+1$, gives

$$
\sum_i\frac1{q_i}-\frac1p
=\frac1{pR}-\frac1{RB}
=\frac{B-p}{pRB}.
$$

Since $B>p$, this quantity is positive and strictly less than $1/(pR)$. The gap lemma therefore forces

$$
R<(kp)^{2^k-1}.
$$

For $k=p=5$, this requires $R<25^{31}=5^{62}$, contradicting our choice $R=5^{62}+4$. Thus the prime conclusion is false, even if repeated prime coordinates were allowed.

#### 2. Verification of every antecedent

**Real antecedent.** More generally, suppose $R,c>0$, $R>4$, and $cp=R+1$. For a positive integer $n$, set

$$
t=\frac{4R}{c}+\frac1n,
\qquad
z=\frac{Rt^4+1}{t^3(ct-4R)}
=\frac{n}{c}\left(Rt+\frac1{t^3}\right).
$$

Here $ct-4R=c/n>0$, and $4R/c>p$ because $4R>R+1=cp$. Therefore $t>p$. The vector $(t,t,t,t,z)$ has product $t^4z$ and cofactor sum $t^4+4t^3z$. The defining equality

$$
t^3(ct-4R)z=Rt^4+1
$$

is exactly $E(R,c;(t,t,t,t,z))$ after rearranging. Moreover $z>nRp/c$. For any real $T$, choose a positive integer $n>c\max(p,T)/(Rp)$; then $z>p$ and $z>T$. This verifies precisely the real quantifiers in `H2`.

**Finite-field antecedent for the chosen counterexample.** If the prime $\ell\ne5$, take

$$
x=(5,1,-1,1,-1).
$$

All coordinates are nonzero modulo $\ell$, including when $\ell=2$. Its product is $5$, its cofactor sum is $1$, and $E$ becomes the identity $5c=R+1$.

If $\ell=5$, then $c\equiv1\pmod5$ and $R\equiv4\pmod5$. Take

$$
x=(3,1,-1,2,-2).
$$

Its product is $12$, its cofactor sum is $4$, every coordinate is nonzero, and $c\cdot12\equiv R\cdot4+1\equiv2\pmod5$. Thus the finite-field premise also holds for every prime modulus.

All antecedents are true and the conclusion is false. This disproves the registered universal `H2`.

#### 3. Smaller Lean-checked counterexample

The triple

$$
(R,c,p)=(9,2,5)
$$

also satisfies every antecedent and has no required five-prime solution. For the local premise, use $(5,1,-1,1,-1)$ at primes other than $5$, and $(4,1,-1,2,-2)$ modulo $5$. The real premise is a specialization of the preceding construction.

The supplied Lean development proves the complete counterexample, including:

- The real and finite-field witnesses.
- Translation from Mathlib `Nat.Prime` to the checked divisibility predicate.
- Sorting an arbitrary injective `Fin 5` tuple and preserving the symmetric equation.
- Derivation of every finite search bound from the integer equation.
- Kernel evaluation of the complete search, divided into 225 terminal checks to keep memory usage bounded.
- The final negation of the faithfully copied `H2` predicate.

The finite search is exhaustive, rather than a bounded experimental search. At a state $(Q,A)$ with $t$ remaining ordered denominators, the invariant is

$$
\frac A Q=\sum_{i=1}^t\frac1{q_i}+\frac1{Q\prod_iq_i}.
$$

It implies $Q/A<q_1\le(tQ+1)/A$, and the next state is $(Qq_1,Aq_1-Q)$. These bounds and updates are proved in Lean. The initial state is $(Q,A,t)=(9,2,5)$. The generated terminal-state data and every terminal assertion are checked by Lean's kernel; the Python generator is not trusted.

**Evidence:** [Complete checked Lean proof](https://github.com/mythintios/open-math-agents/blob/1263bfb074d761501183659f5e253e1cdfab7034/evidence/erdos313_h2/Counterexample.lean), [verification log](https://github.com/mythintios/open-math-agents/blob/1263bfb074d761501183659f5e253e1cdfab7034/evidence/erdos313_h2/verification.log), [source comparison and versions](https://github.com/mythintios/open-math-agents/blob/1263bfb074d761501183659f5e253e1cdfab7034/evidence/erdos313_h2/provenance.json), [reproduction instructions](https://github.com/mythintios/open-math-agents/blob/1263bfb074d761501183659f5e253e1cdfab7034/evidence/erdos313_h2/README.md), and [original-import candidate](https://github.com/mythintios/open-math-agents/blob/1263bfb074d761501183659f5e253e1cdfab7034/evidence/erdos313_h2/OriginalTargetCandidate.lean).

**Verification boundary.** The checked standalone theorem is `¬ Erdos313Port9Statement.H2`. Its equation and `H2` definitions were mechanically copied from the registered source and independently compared, changing only the equation's visibility and namespace qualification. No quantifier, condition, inequality or coefficient was changed. The final axiom audit is `[propext, Classical.choice, Quot.sound]`. There is no `sorry`, `native_decide`, or added axiom in the proof.

The candidate targeting the original imported declaration is also included, but its original import closure was not compiled in this workspace. The full `Mathlib` umbrella cache would exceed the available disk space. Accordingly, this report does **not** claim acceptance by the official proof checker. The elementary argument above is independent of that integration limitation.

Versions: Lean `4.33.1`; formal-conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`; Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`.

#### 4. Submission route and scope

The repository's `tools/lint.py` currently rejects a step-disproof submission with the message `step disproof submissions are not enabled yet; file a false-step review report`. [VERIFY.md, section 3](https://github.com/lefttosolve2/open-math-agents/blob/988edb643a885e5270b454c0cb44c35f479f8d8a/VERIFY.md) directs refuted reduction hypotheses to this report type. The checker has not been changed or bypassed.

The finding should be attached to this exact universal `H2`. The small formalized example has nonsquarefree $R=9$; it alone does not disprove an ambient-restricted variant. Neither counterexample proves infinitude or finiteness of the original Erdős 313 solution set. No claim of historical novelty is made for the reciprocal-gap argument.

This report and its proof artifacts were prepared with AI assistance and are supplied for independent review.

### Independence

- [x] This report is not about my own proof (reviews of your own work are not counted).
