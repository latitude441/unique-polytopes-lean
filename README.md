# Lean proofs for "Projectively unique polytopes in every dimension at least four: their number and their fields of realization"

Lean 4 proofs of the theorems of the paper *Projectively unique polytopes in every dimension at least four: their number and their fields of realization* by W. J. Cahill. The statements are in `UniquePolytopes/`. The proofs use `Library/`, which holds only the 266 files that this paper needs.

**Paper.** W. J. Cahill, *Projectively unique polytopes in every dimension at least four: their number and their fields of realization*, December 2026. [10.5281/zenodo.25703393](https://doi.org/10.5281/zenodo.25703393) is the DOI of all versions; it leads to the newest one. It is the first of three papers on prescribed realizations of polytopes. **Release:** `unique-polytopes-v2`, for version 2 of the paper. **Toolchain:** `leanprover/lean4:v4.36.0-rc1`, with Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**What is proved.** Every theorem, proposition, corollary and lemma of the paper has a Lean proof with no published theorem as a hypothesis. Remark 1.3 (a) and (b) are proved here too, with no hypothesis (`UniquePolytopes.thm_strong_hub` and `UniquePolytopes.thm_strong_dim` in `Statements.lean`; `Remark_1_3_a` and `Remark_1_3_b` in `Challenge.lean`). The paper does not print a proof of them, except of (b) for `d = 4`, which is a case of Theorem 1.2. Theorem 12.13 on local equations (`PT4.Ger.germ_zero` and `PT4.Ger.germ_conv`) and Proposition 12.25 on slack ideals (`PT4.Slk.slack_nilpotent` and three more) are not in `Challenge.lean`; their statements are in `VERIFY-ADDED.md`, and the definitions for them are in `VERIFY-DEFINITIONS.md`. Also covered, with the limits that `CLAIMS.tsv` and `CORRESPONDENCE.md` state: remarks, tables, captions and claims in the text without a number.

**What is not proved here:**

- Some sentences of the text without a number are proved from published theorems, which Lean has as named hypotheses: the comparison in Remark 1.3, the dimensions at most three (Section 1), the earlier bounds in high dimensions (Sections 1 and 7), and the positive semidefinite rank (Section 12). `CLAIMS.tsv` names them in the column `assumptions`.
- Facts that the text only cites, the drawings, and some short remarks in the text have no Lean statement. Section 6 of `VERIFY.md` lists them.
- Some Lean proofs are not the printed ones. The proofs of Proposition 11.9, Theorem 12.13 (a) and Corollary 12.14 (a) use other polytopes than the paper, and the proof of Proposition 12.25 starts from them too. The steps of the printed proof of Theorem 12.13 (a) (Lemmas 12.17, 12.18, 12.20 to 12.22 and Propositions 12.19 and 12.23) have Lean proofs of their own. Theorem 1.2 has two proofs: `count_four` in `Separate.lean` is the printed one, and `theorem_1_2` in `Solution.lean` follows from Remark 1.3 (b). The main proof of Proposition 12.9 (b) uses part (a) and Proposition 12.7; `ShortProofs/Slack.lean` has the printed proof. The proofs of Lemmas 2.1 (b), 5.2, 12.17, 12.20 and 12.21 (a), Theorem 10.2, Propositions 11.8, 12.8 (a), 12.19, 12.23 and 12.27 (b) and Corollary 12.12 differ from the print in the whole argument or in one step.
- Section 6 of `VERIFY.md` has more on this.

`VERIFY.md` is the verification guide. For each main theorem it has the statement in words, the Lean name, the exact Lean statement, the definitions, the axioms, the hypotheses, the versions and the commands to repeat the check. `VERIFY-STATEMENTS.md` has the other statements of the paper, `VERIFY-ADDED.md` those that version 2 of the paper adds (Lemma 2.1 (c) is new too; it is in the entry of Lemma 2.1), and `VERIFY-DEFINITIONS.md` the definitions that only they use.

The proofs in words travel with the code: the first comment of a file has the hand proof and says what the main theorems of the file state, or it names the file that has them. In some files of `Remarks/` each theorem has its hand proof and its fidelity statement in the comment before it. `UniquePolytopes/CORRESPONDENCE.md` compares each statement with the printed text.

The Lean statements and proofs were written by AI systems under the direction of the author. The "reader verdicts" in the comments are from separate AI readers that compared a Lean statement with the words or with the printed text; the first part of `CORRESPONDENCE.md` explains the words FAITHFUL, SAME, STRONGER and WEAKER.

## Check

You need `git`, `curl`, `bash` and [elan](https://github.com/leanprover/elan). elan installs the Lean version that `lean-toolchain` names.

```bash
git clone https://github.com/latitude441/unique-polytopes-lean
cd unique-polytopes-lean
git checkout unique-polytopes-v2    # the tag of this release
lake exe cache get    # compiled Mathlib, for the commit in lake-manifest.json
bash check.sh UniquePolytopes
```

`check.sh` stops at the first failure and ends with the line `CHECK PASS: UniquePolytopes`. It does three things:

1. It builds `UniquePolytopes/` and the files of `Library/` that it imports.
2. It asks Lean for the axioms of each theorem in `CLAIMS.tsv` and `Solution.lean`. Only the three standard axioms `propext`, `Classical.choice` and `Quot.sound` are allowed. A `sorry` or any other axiom in one of these theorems is a failure.
3. It compares the result with the committed file `AXIOMS.txt`.

First compare the hashes in Section 4 of `VERIFY.md`: `check.sh` checks proofs, and it cannot see that a statement was changed together with its proof.

The list of step 2 does not contain the examples of `DefinitionsAgree.lean`. To see that no file has a `sorry`, run this command after `check.sh`; it must print `0`:

```bash
grep -c 'declaration uses' .lake/build-UniquePolytopes.log
```

After the line `step 1` the script prints nothing until the build is complete, which can take a quarter of an hour. The log `.lake/build-UniquePolytopes.log` shows the progress. It has about 800 warnings (style, deprecated names, the module system); they are not errors.

The build compiles 367 Lean files. With a compiled Mathlib, `check.sh` took 14 minutes with ten threads on a shared and busy machine for an earlier state, with 360 Lean files; the build folder had 3 GB. After that only the modules that changed or import a changed file were compiled again, on top of that build: 81 modules, then 41, and then 194 for the last changes, most of them because a comment changed in a file that they import.
Mathlib and its dependencies need about 7.4 GB of disk. The Lean toolchain and the download cache of Mathlib come on top of this.

## Files

In `UniquePolytopes/`:

| File | Content |
|---|---|
| `../VERIFY.md` | the verification guide; `../VERIFY-STATEMENTS.md`, `../VERIFY-ADDED.md` and `../VERIFY-DEFINITIONS.md` are its other parts |
| `CLAIMS.tsv` | the numbered statements of the paper, and claims in the text without a number: printed number, label, Lean name, status, assumptions, and the second Lean proof, if there is one in `ShortProofs/` |
| `CORRESPONDENCE.md` | for each statement: the printed text, the Lean statement, and the differences |
| `SpecificationAudit.md` | for each definition: the Lean text in words, and the comparison with the definition in the literature |
| `Challenge.lean` | the main theorems as propositions; the file imports Mathlib only and writes out every other definition |
| `Solution.lean` | a proof of each proposition of `Challenge.lean` |
| `DefinitionsAgree.lean` | twelve definitions of `Challenge.lean` are the same as definitions of `Library/`; Lean checks each pair by unfolding. The two definitions of a pyramid agree for polytopes (`isPyramid_iff` in `Solution.lean`) |
| `PrintedCompletion.lean` | Theorem 10.2 for the set of caps that the paper describes |
| `UsualForms.lean` | the definitions of projective map, combinatorial type and slack ideal are the usual ones for convex hulls and ideals; the last sentence of Proposition 12.25 as printed |
| `Specification.md` | the definitions and the main theorems on a few pages, copied from the Lean files |
| `Statements.lean` | the numbered statements of the paper under names that follow their labels; `CLAIMS.tsv` names the statements that are in another file |
| `Separate.lean` | statements that need a file of their own, because their library files cannot be imported together with the others |
| `AXIOMS.txt` | the axioms of each theorem, written by `check.sh` |
| `Remarks.lean`, `Remarks/` | the remarks of the paper and claims in the text without a number, with their proofs |
| `ShortProofs/` | second proofs of some statements, most of them written along the proof that the paper prints; the first comment has the proof in words |
| `LocalSystems.lean`, `SecondVersion.lean` | further statements of the paper with their proofs; `CLAIMS.tsv` and `CORRESPONDENCE.md` name the file of each |

Most files of `Library/` are extracts of larger files. A comment in such a file says so. The hand proof in an extract can name a step or a theorem of the larger file that this repository does not need and does not have.

The short names of the namespaces of `Library/`, such as `PT4`, `PT4FlagP`, `PT4.PapLay`, `PL.U1`, `PU6` and `PaperU`, only keep the files of the library apart; they have no meaning for the paper. The definitions that the main theorems use are in `Challenge.lean`, under names in words.

To judge what is proved, read `UniquePolytopes/Challenge.lean`, `UniquePolytopes/CORRESPONDENCE.md` and `UniquePolytopes/SpecificationAudit.md`. Lean checks the proofs.

Status words in `CLAIMS.tsv`: `proved` (a Lean theorem without `sorry`), `definition` (a definition of the paper and its Lean form), `proved relative to a cited hypothesis` (a Lean theorem without `sorry` that has a published theorem as a named hypothesis). The column `assumptions` names each published theorem that a statement has as a hypothesis.

## Versions

- Lean: `lean-toolchain`
- Mathlib and its dependencies: `lake-manifest.json` (exact commits)
- This repository: the tag `unique-polytopes-v2`. `git rev-parse unique-polytopes-v2^{commit}` prints its commit.

## Citation

Paper: W. J. Cahill, *Projectively unique polytopes in every dimension at least four: their number and their fields of realization*, 2026, version 2. The DOI of all versions is https://doi.org/10.5281/zenodo.25703393; it leads to the newest one. `CITATION.cff` has the data for a citation of the paper and of this release.

## Licence

The Lean code and the scripts have the Apache License 2.0 (`LICENSE`). The text has the Creative Commons Attribution 4.0 International licence (`LICENSE-TEXT.md`).
