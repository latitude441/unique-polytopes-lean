# Lean proofs for "Projectively unique polytopes in every dimension at least four"

Lean 4 proofs for the paper *Projectively unique polytopes in every dimension at least four* by W. J. Cahill, version 2, January 2027. Version 1, posted on 28 December 2026, is longer and has a longer title. This is the release `unique-polytopes-v2.14` of 1 January 2027. It differs from `unique-polytopes-v2.13` in two points: new import lines in three files make the build compile the largest files one after another, so that it needs less memory, and the texts now say that the author compared the formal statements of the main theorems with the printed ones. No statement or proof changed.

A convex polytope is projectively unique if every isomorphism from its face lattice to that of another polytope is induced by a projective transformation. The paper proves that there are infinitely many combinatorial types of projectively unique `d`-polytopes for each `d ≥ 4`, as G. M. Ziegler conjectured (A. S. Ziegler proved this concurrently). It gives such a polytope with exactly `N` vertices for each `N ≥ 384 + (d - 4)`, a lower bound for the number of types, the least fields of realization in dimension four, and 4-polytopes for which a count of parameters fails.

**Toolchain:** `leanprover/lean4:v4.36.0-rc1`, with Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

## Earlier work

In dimensions two and three there are only finitely many types of projectively unique polytopes. K. A. Adiprasito and G. M. Ziegler (*Many projectively unique polytopes*, Invent. Math. 199, 2015) found infinitely many in each dimension `d ≥ 69`. G. M. Ziegler conjectured in a lecture of 2022 that there are infinitely many for each `d ≥ 4`. A. S. Ziegler proved this in a preprint of 27 December 2026 ([10.5281/zenodo.25697872](https://doi.org/10.5281/zenodo.25697872)); version 1 of the paper of this repository is of 28 December 2026. The two proofs use different polytopes. No theorem here uses a result of these works. The preprint of A. S. Ziegler has a Lean 4 archive; according to its abstract, that archive proves projective uniqueness for a polytope with 394 vertices and for an infinite family in each dimension at least four. For the other theorems of this repository we know of no earlier formal proof. On 1 January 2027 we searched an index of public libraries of formal proofs, made on 10 December 2026, and found none; such a search cannot exclude one.

## What to read

- `Challenge.lean`: the six main statements, with every definition they need, from Mathlib only. The proofs are left as `sorry` there.
- `Solution.lean`: the same six statements, proved.
- `UniquePolytopes/ShortPaper/`: the main theorems under the printed numbers of the paper (`Main.lean`), and the pentagon of the introduction (`Pentagon.lean`). `ShortSets.lean` is about a table of an appendix that this version does not print.
- `UniquePolytopes/` and `Library/`: the proofs. Most proofs of the printed statements were written for version 1 and are in the release `unique-polytopes-v1`; other files were written for a longer version of the paper, which is not published. Where these folders say "version 2" or "the second version", they mean that longer version, and not version 2 of the public record, which is the paper of this release; "version 1" is the first public version. `CLAIMS.tsv`, `CORRESPONDENCE.md`, `PROOF-ROUTES.md`, `Specification.md`, `SpecificationAudit.md` and the comments in these folders use the numbers of that longer version; the table below has the numbers of the paper. The folder `UniquePolytopes/ShortPaper/` is different: its comments have the numbers of the paper, and there "version 2" is the paper. These folders also hold results that the paper does not print, for example polytopes with 19 and more vertices (`UniquePolytopes/VertexNumbers.lean`).

## Printed statements

"Compared" means that `lake comparator` checks that the proved statement is the one in `Challenge.lean`. The other statements are proved in this repository, but no comparison file states them.

| Printed | Kind | Lean name | Compared (`Challenge.lean`) |
|---|---|---|---|
| 1.1 | theorem | `UniquePolytopes.ShortPaper.theorem_1_1`, `UniquePolytopes.thm_main` | `Palomar.theorem_1_1` |
| 1.2 | theorem | `UniquePolytopes.ShortPaper.theorem_1_2`, `UniquePolytopes.thm_field` | `Palomar.theorem_1_2` |
| 1.3 | theorem | `UniquePolytopes.ShortPaper.theorem_1_3`, `UniquePolytopes.thm_flag_false` | `Palomar.theorem_1_3` |
| 2.1 | lemma | `UniquePolytopes.lem_pyramid_pu`, `UniquePolytopes.lem_pyramid_type`, `UniquePolytopes.PyramidField.pyramid_realization` | no |
| 3.1 | lemma | `UniquePolytopes.lem_holes` | no |
| 3.2 | lemma | `UniquePolytopes.lem_samecap` | no |
| 3.3 | definition | `UniquePolytopes.PrintedDefinitions.P`, `UniquePolytopes.PrintedDefinitions.definition_3_3` | definition; `UniquePolytopes.Challenge.points` in Challenge.lean |
| 3.4 | theorem | `UniquePolytopes.ShortPaper.theorem_3_4`, `UniquePolytopes.thm_PnT` | `Palomar.theorem_3_4` |
| 3.5 | lemma | `UniquePolytopes.lem_kernel` | no |
| 3.6 | lemma | `UniquePolytopes.lem_facets` | no |
| 3.7 | lemma | `UniquePolytopes.lem_planes` | no |
| 3.8 | lemma | `UniquePolytopes.lem_centre` | no |
| 3.9 | lemma | `UniquePolytopes.lem_parallel` | no |
| 3.10 | lemma | `UniquePolytopes.lem_regular` | no |
| 4.1 | proposition | `UniquePolytopes.ShortPaper.proposition_4_1`, `UniquePolytopes.thm_count`, `ShortProofs.Count.thm_count_short` | `Palomar.proposition_4_1` |
| 5.1 | lemma | `UniquePolytopes.lem_model` | no |
| 5.2 | proposition | `UniquePolytopes.prop_reduction` | no |
| 6.1 | proposition | `UniquePolytopes.prop_integer` | no |
| 7.1 | definition | `PT4.PapLay.System`, `UniquePolytopes.PrintedDefinitions.ArithmeticSystem`, `UniquePolytopes.PrintedDefinitions.definition_10_1`, `UniquePolytopes.PrintedDefinitions.caps_by_numbers` | no |
| 7.2 | theorem | `UniquePolytopes.thm_completion_printed`, `UniquePolytopes.printed_caps`, `UniquePolytopes.printed_blocks`, `UniquePolytopes.thm_completion` | no |
| 7.3 | lemma | `UniquePolytopes.lem_host` | no |
| 8.1 | lemma | `UniquePolytopes.lem_arith_par`, `UniquePolytopes.lem_arith_new`, `UniquePolytopes.lem_arith_sum`, `UniquePolytopes.lem_arith_square` | no |
| 8.2 | proposition | `UniquePolytopes.prop_system` | no |
| 8.3 | proposition | `UniquePolytopes.ShortPaper.proposition_8_3`, `UniquePolytopes.Strength.least_field`, `UniquePolytopes.Strength.least_fields_of_dim_four` | `Palomar.proposition_8_3` |
| 9.1 | lemma | `UniquePolytopes.lem_gadget` | no |
| 9.2 | lemma | `UniquePolytopes.lem_acnode` | no |
| 9.3 | remark | `UniquePolytopes.Remark124.remark_12_4`, `UniquePolytopes.Remark124.elimination`, `UniquePolytopes.Remark124.degree_two_part` | no |
| 9.4 | lemma | `UniquePolytopes.lem_five` | no |
| 9.5 | proposition | `UniquePolytopes.prop_acnunique` | no |
| 9.6 | proposition | `UniquePolytopes.prop_acncount`, `UniquePolytopes.Strength.flag_exact`, `UniquePolytopes.Strength.every_integer_rational`, `UniquePolytopes.Strength.every_integer` | no |
| Section 1 | example | `UniquePolytopes.ShortPaper.Pentagon.affine_regular` | no |

Section 4 of the paper cites two published bounds to compare its count with the number of all types. Both have proofs here, in the form in which the paper uses them: `UniquePolytopes.Remark13.published_lower` proves the inequality of Padrol, Philippe and Santos (Math. Ann. 389 (2024), Theorem 1.1) from a count of projectively unique polytopes, which is not their proof, and `SignPatterns.alon` proves the bound of Alon (Mathematika 33 (1986), Theorem 5.1) for a fixed dimension and a large number of vertices. `UniquePolytopes.Remark13.remark_1_3_comparison` has the comparison, for each `d ≥ 4` and without a hypothesis.

## Check

```bash
lake exe cache get
lake build Challenge Solution
lake build
lake comparator --config comparator.json
bash check.sh UniquePolytopes    # the axioms of every theorem in UniquePolytopes/CLAIMS.tsv
```

`VERIFY.md` has the expected output of each command and the file hashes. `bash check.sh` without a name does all checks except the last one of the list above.

Use `LEAN_NUM_THREADS` to limit the memory; the largest single file needs about 18 GB. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

## How it was made

AI systems wrote the Lean statements and proofs under the direction of the author, who chose the questions and is responsible for the work. The author compared the formal statements of the main theorems with the printed ones. No person has compared the other formal statements. For most of the printed statements AI readers compared the formal statement with the print of version 1; `UniquePolytopes/CORRESPONDENCE.md` has their verdicts, with the numbers of the longer version. On 31 December 2026 an AI reader read the six statements of `Challenge.lean` in their present form, without comments, proofs and the paper, and another AI agent compared this reading with the text of the paper: all six say the same. The statement on the pentagon was read in the same way and compared with a draft of the paper, also with the verdict "the same". For the other statements the comparison has not been repeated with the text of the paper.

## Licence

The Lean code and the comments inside the `.lean` files are under the Apache License 2.0 (`LICENSE`); for the texts see `UniquePolytopes/LICENSE-TEXT.md`.
