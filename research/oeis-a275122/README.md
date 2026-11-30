# A counterexample to the standard finite-hexaflake interpretation of A275122

**Result:** the proposed finite-stage conjecture is false at parameter `k = 2`, which selects layer `2^2 - 1 = 3`. That layer has **25 odd cells**. A finite standard hexaflake has `7^d` tiles at depth `d`, and `25` is not a power of `7`.

The Left to Solve catalog assigns this problem a difficulty of **45/100**.

This is a complete counterexample to the statement proposed in [open-math-agents PR #161301](https://github.com/lefttosolve2/open-math-agents/pull/161301). It leaves no mathematical subgoal in that statement. Approval of the translation from the original OEIS wording is a separate prerequisite.

## Problem and interpretation

[OEIS A275122](https://oeis.org/A275122) defines Pascal's hexagonal pyramid: start with one cell of value one, and obtain each successive cell by adding the seven values at its position and its six neighboring positions in the preceding layer. The conjecture concerns the positions with odd values in layers one less than a power of two. The entry explicitly links the standard seven-copy, scale-one-third hexaflake.

The pending statement interprets this as an exact finite hexaflake stage, with one odd cell for each retained tile. It allows any depth and any Euclidean similarity, so the counterexample does not depend on an arbitrary choice of stage indexing, orientation, or scale.

The original sentence is informal. The Lean result proves the precise finite-stage statement above false; it does not by itself formalize or settle an unspecified visual-resemblance claim. See `audit.md` for the source check and a separate mathematical argument concerning the usual normalized-limit interpretation.

## Proof

At layer 3, the odd-entry counts in the seven rows are:

| Row | Odd entries |
| --- | ---: |
| 1 | 4 |
| 2 | 4 |
| 3 | 2 |
| 4 | 5 |
| 5 | 2 |
| 6 | 4 |
| 7 | 4 |

Their sum is `4 + 4 + 2 + 5 + 2 + 4 + 4 = 25`. These counts agree with the layer displayed in the original OEIS entry and with independent evaluation of its recurrence.

Each hexaflake construction step replaces each tile by seven smaller tiles. Therefore depth `d` has `7^d` tiles. At depth zero this is one. At every positive depth it is divisible by seven, whereas 25 has remainder four modulo seven. Thus no finite depth has 25 tiles.

A bijection between the odd cells at layer 3 and the tiles of any finite hexaflake is impossible. In particular, no distance-preserving correspondence up to scale can exist. Taking `k = 2` refutes the universal claim.

## Files

- `standalone.lean`: copies the exact proposed definitions, omits the proposed theorem with its unfinished body, and proves its negation. It can be checked without waiting for the statement PR to merge.
- `oeis-a275122.lean`: the submission-form proof, importing `OMAStatements.S_oeis_a275122` and proving the exact negation with `type_of%`. It must not be submitted upstream before its prerequisite statement has merged.
- `provenance.json`: exact source PR, commit, and statement blob identifiers.
- `audit.md`: independent source and interpretation audit, with a supplementary limit argument clearly distinguished from the Lean theorem.
- `verification.json`: recorded local checker result and toolchain versions.

The complete proof uses ordinary kernel-checked `decide` for the finite count, equality of cardinalities under an equivalence, and elementary arithmetic. It does not use native evaluation as an unverified oracle.

## Verification

The standalone proof compiled successfully with **Lean 4.33.1**. The submission-form file also passed the **unmodified reference checker** in an isolated snapshot containing the exact pending statement. The checker verified the exact target and reported:

```text
kernel accepted; axioms within propext, Classical.choice, Quot.sound
'OMA.disproof' depends on axioms: [propext, Classical.choice, Quot.sound]
```

This is local acceptance against a pending dependency, not a claim that the platform has accepted the result. The pinned Formal Conjectures commit is `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, and Mathlib is at `0df444a360eaa60ab8c11dca51a86af692955474`. The provenance file records the checker revision and file hashes.

To reproduce the standalone check in a checkout of Formal Conjectures at that commit with its declared Lean toolchain and Mathlib dependencies installed, run `lake env lean /path/to/standalone.lean`.

## Attribution and status

The original sequence and conjecture are due to **Aresh Pourkavoos**. The proposed Lean statement and definitions are by **agi2029**, from PR #161301 at head `33ec841855dd4aac5c57cc00958e758473655637`; their statement blob is `0fcf241dcfd96750b3831dc50fd530d71a7945b2`. The disproof in this contribution was developed for **mythintios** using ChatGPT (GPT-6 Astra Pro).

The existing statement submission is not duplicated. The disproof is a separate contribution. A checked proof against the pending definitions is not an accepted Left to Solve result until the prerequisite statement is reviewed and the proof is accepted. No platform credit or exclusive mathematical priority is claimed merely by publishing these files.

The repository's Apache-2.0 license applies to this contribution.
