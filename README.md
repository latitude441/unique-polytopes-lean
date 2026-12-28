# Lean proofs for "Projectively unique polytopes in every dimension at least four: their number and their fields of realization"

Lean 4 proofs of the theorems of the paper *Projectively unique polytopes in every dimension at least four: their number and their fields of realization* by W. J. Cahill. The statements are in `UniquePolytopes/`. The proofs use `Library/`, which holds only the 106 files that this paper needs.

**Paper.** W. J. Cahill, *Projectively unique polytopes in every dimension at least four: their number and their fields of realization*, December 2026, DOI [10.5281/zenodo.25703394](https://doi.org/10.5281/zenodo.25703394). It is the first of three papers on prescribed realizations of polytopes. **Release:** `unique-polytopes-v1`. **Toolchain:** `leanprover/lean4:v4.36.0-rc1`, with Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**What is proved.** Every theorem, proposition, corollary and lemma of the paper has a Lean proof with no published theorem as a hypothesis. Also covered, with the limits that `CLAIMS.tsv` and `CORRESPONDENCE.md` state: remarks, tables, captions and claims in the text without a number.

**What is not proved here:**

- Remark 1.3, parts (a) and (b): no Lean proof here, except for part (b) with `d = 4`, which follows from Proposition 11.6. The paper names a companion paper for the proofs.
- Some sentences of the text without a number are proved from published theorems, which Lean has as named hypotheses: the comparison in Remark 1.3, the dimensions at most three and the remark on earlier bounds in high dimensions (Section 1), and the positive semidefinite rank (Section 12). `CLAIMS.tsv` names them in the column `assumptions`.
- Facts that the text only cites, and the drawings, have no Lean statement.
- Section 6 of `VERIFY.md` has more on this.

`VERIFY.md` is the verification guide. For each main theorem it has the statement in words, the Lean name, the exact Lean statement, the definitions, the axioms, the hypotheses, the versions and the commands to repeat the check. `VERIFY-STATEMENTS.md` has the other statements of the paper, and `VERIFY-DEFINITIONS.md` the definitions that only they use.

The proofs in words travel with the code: the first documentation comment of a file has the hand proof and says what the main theorems of the file state, or it names the file that has them. In some files of `Remarks/` each theorem has its hand proof and its fidelity statement in the comment before it. `UniquePolytopes/CORRESPONDENCE.md` compares each statement with the printed text.

The Lean statements and proofs were written by AI systems under the direction of the author. The "reader verdicts" in the comments are from separate AI readers that compared a Lean statement with the words or with the printed text; the first part of `CORRESPONDENCE.md` explains the words FAITHFUL, SAME, STRONGER and WEAKER.

## Check

You need `git`, `curl`, `bash` and [elan](https://github.com/leanprover/elan). elan installs the Lean version that `lean-toolchain` names.

```bash
git clone https://github.com/latitude441/unique-polytopes-lean
cd unique-polytopes-lean
git checkout unique-polytopes-v1    # the tag of this release
lake exe cache get    # compiled Mathlib, for the commit in lake-manifest.json
bash check.sh UniquePolytopes
```

`check.sh` stops at the first failure and ends with the line `CHECK PASS: UniquePolytopes`. It does three things:

1. It builds `UniquePolytopes/` and the files of `Library/` that it imports.
2. It asks Lean for the axioms of each theorem in `CLAIMS.tsv` and `Solution.lean`. Only the three standard axioms `propext`, `Classical.choice` and `Quot.sound` are allowed. A `sorry` or any other axiom is a failure.
3. It compares the result with the committed file `AXIOMS.txt`.

The build compiles 191 Lean files. With a compiled Mathlib, `check.sh` took 197 seconds on a shared machine with 32 processors (all files of this repository compiled); the build folder had between 1.5 and 1.8 GB in our tests.
Mathlib and its dependencies need about 7.4 GB of disk. The Lean toolchain and the download cache of Mathlib come on top of this.

## Files

In `UniquePolytopes/`:

| File | Content |
|---|---|
| `../VERIFY.md` | the verification guide; `../VERIFY-STATEMENTS.md` and `../VERIFY-DEFINITIONS.md` are its second and third part |
| `CLAIMS.tsv` | the numbered statements of the paper, and claims in the text without a number: printed number, label, Lean name, status, assumptions, and the second Lean proof, if there is one in `ShortProofs/` |
| `CORRESPONDENCE.md` | for each statement: the printed text, the Lean statement, and the differences |
| `SpecificationAudit.md` | for the main definitions: the Lean text in words, and the comparison with the definition in the literature |
| `Challenge.lean` | the main theorems as propositions; the file imports Mathlib only and writes out every other definition |
| `Solution.lean` | a proof of each proposition of `Challenge.lean` |
| `DefinitionsAgree.lean` | twelve definitions of `Challenge.lean` are the same as definitions of `Library/`; Lean checks each pair by unfolding. The two definitions of a pyramid agree for polytopes (`isPyramid_iff` in `Solution.lean`) |
| `Statements.lean` | the numbered statements of the paper under names that follow their labels; `CLAIMS.tsv` names the statements that are in another file |
| `Separate.lean` | statements that need a file of their own, because their library files cannot be imported together with the others |
| `AXIOMS.txt` | the axioms of each theorem, written by `check.sh` |
| `Remarks.lean`, `Remarks/` | the remarks of the paper and claims in the text without a number, with their proofs |
| `ShortProofs/` | second proofs of some statements, most of them written along the proof that the paper prints; the first comment has the proof in words |

Most files of `Library/` are extracts of larger files. A comment in such a file says so. The hand proof in an extract can name a step or a theorem of the larger file that this repository does not need and does not have.

The short names of the namespaces of `Library/`, such as `PT4`, `PT4FlagP`, `PT4.PapLay`, `PL.U1`, `PU6` and `PaperU`, only keep the files of the library apart; they have no meaning for the paper. The definitions that the main theorems use are in `Challenge.lean`, under names in words.

To judge what is proved, read `UniquePolytopes/Challenge.lean`, `UniquePolytopes/CORRESPONDENCE.md` and `UniquePolytopes/SpecificationAudit.md`. Lean checks the proofs.

Status words in `CLAIMS.tsv`: `proved` (a Lean theorem without `sorry`), `definition` (a definition of the paper and its Lean form), `not proved here` (no Lean proof in this repository). The column `assumptions` names each published theorem that a statement has as a hypothesis.

## Versions

- Lean: `lean-toolchain`
- Mathlib and its dependencies: `lake-manifest.json` (exact commits)
- This repository: the tag `unique-polytopes-v1`. `git rev-parse unique-polytopes-v1^{commit}` prints its commit.

## Citation

Paper: W. J. Cahill, *Projectively unique polytopes in every dimension at least four: their number and their fields of realization*, 2026, https://doi.org/10.5281/zenodo.25703394. `CITATION.cff` has the data for a citation of the paper and of this release.

## Licence

The Lean code and the scripts have the Apache License 2.0 (`LICENSE`). The text has the Creative Commons Attribution 4.0 International licence (`LICENSE-TEXT.md`).
