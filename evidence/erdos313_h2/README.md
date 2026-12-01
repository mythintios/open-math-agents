# Counterexample to the universal five-prime H2 in Erdős 313

## Result

The exact auxiliary target

`Erdos313.erdos_313.variants.primary_pseudoperfect_are_infinite.R1.H2.R1.H2.R1.H2.R1.H2`

is false. The small counterexample is `(R,c,p) = (9,2,5)`.

`Counterexample.lean` is a self-contained Lean proof relative to the listed
Mathlib imports. It verifies all real and finite-field antecedents, derives
exhaustive bounds for the integer search, checks its complete finite certificate
in the kernel, and excludes every injective five-tuple of Mathlib primes above
five. The final theorem is the negation of the faithfully copied H2 definition.

This does not prove infinitude or finiteness for Erdős Problem 313. The
counterexample refutes the universal H2, which has no ambient-prefix or
squarefreeness restriction on R. The small example alone does not refute an
ambient-restricted variant.

## Files

- `Counterexample.lean`: fully checked standalone proof, with final axiom audits.
- `OriginalTargetCandidate.lean`: the same proof targeting the original imported
  declaration; its original import closure was not compiled in this workspace.
- `verification.log`: successful standalone compilation and axiom output.
- `provenance.json`: source versions, statement-comparison hashes, and exact
  verification scope.
- `lint_verdict.json`: current repository rejection of step-disproof submissions.

The separate review issue supplies a complete elementary reciprocal-gap argument
with the larger counterexample `p=5, c=5^61+1, R=5^62+4`. That analytic argument
does not depend on the finite certificate and is not claimed to be formalized.

## Reproduce the standalone proof

Use the formal-conjectures checkout at
`9097e2f90e66d2f6244209cb1c07f7120d17ec53`, whose pinned toolchain is Lean
`4.33.1` and whose Mathlib revision is
`0df444a360eaa60ab8c11dca51a86af692955474`.

In that checkout, with the required Mathlib cache installed, run:

```bash
lake env lean -j 1 /absolute/path/to/Counterexample.lean
```

No additional local modules, generated data files, Python code, or untrusted
binary certificates are needed. All certificate data is inside the Lean source
and checked by Lean. The `-j 1` setting processes the terminal checks sequentially
to reduce peak memory. The successful run took about 82 seconds and peaked at
about 5.5 GiB of resident memory on the recorded environment.

The final output includes:

```text
'OMA.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The proof uses no `sorry`, `native_decide`, or newly declared axiom. Its search
bounds are proved consequences of the equation, not unproved assumptions.

## Exact source comparison and verification boundary

The registered source is:

<https://github.com/lefttosolve2/open-math-agents/blob/988edb643a885e5270b454c0cb44c35f479f8d8a/reductions/Erdos313.erdos_313.variants.primary_pseudoperfect_are_infinite.R1.H2.R1.H2.R1.H2.R1.lean>

Git blob: `6d1a3a7f403926d38f73a4893bd96fa950014647`.

The standalone equation and H2 were extracted mechanically from that source.
Only the equation's `private` modifier and namespace qualification were changed.
An independent source comparison confirmed that every quantifier, condition,
strict inequality, coefficient, and coordinate index is preserved. Hashes of the
whitespace-normalized copied definitions are recorded in `provenance.json`.

The registered parent imports the full `Mathlib` umbrella. Its original import
closure was not built here because the full cache would exceed the available
disk space. Therefore the successful standalone verification is distinguished
from compilation of `OriginalTargetCandidate.lean` against the original import.

The current repository linter rejects step-disproof submissions with:

```text
step disproof submissions are not enabled yet; file a false-step review report
```

That is the only lint error on `OriginalTargetCandidate.lean` when placed at the
exact target proof path. The checker was not changed or bypassed. The repository's
`VERIFY.md`, section 3, directs this result to a false-step review report.

These artifacts were prepared with AI assistance for independent mathematical
and formal review. No historical novelty or resolution of the original problem
is claimed.
