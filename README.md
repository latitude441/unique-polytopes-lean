# Lean proofs for "Projectively unique polytopes in every dimension at least four: their number and their fields of realization"

Lean 4 proofs of the theorems of the paper *Projectively unique polytopes in every dimension at least four: their number and their fields of realization* by W. J. Cahill. The statements are in `UniquePolytopes/`. The proofs use `Library/`, which holds only the 339 files that this paper and the results on 19 and 20 vertices need.

**Paper.** W. J. Cahill, *Projectively unique polytopes in every dimension at least four: their number and their fields of realization*, December 2026. [10.5281/zenodo.25703393](https://doi.org/10.5281/zenodo.25703393) is the DOI of all versions; it leads to the newest one that is published. It is the first of three papers on prescribed realizations of polytopes. **Release:** `unique-polytopes-v2.5`, for version 2 of the paper. **Toolchain:** `leanprover/lean4:v4.36.0-rc1`, with Mathlib `957aaac3eedba59f06dde6e25469a7a0c556097c`.

**New in `unique-polytopes-v2.5`:** `Challenge.lean`, the file of the main statements, says more.

- `Remark_1_3_a` has the printed bound `N ≥ d + 15`; before, it had the bound `N ≥ d + 17` of an earlier text.
- Theorem 12.13 on local equations (`Theorem_12_13_a`, `Theorem_12_13_b`) and Proposition 12.25 on slack ideals (`Proposition_12_25`) are now in it, with all their definitions. `Solution.lean` proves them from the theorems that the repository had before.

Four Lean files changed: `Challenge.lean`, `Solution.lean`, `DefinitionsAgree.lean`, and one `open` line of `Remarks/LeastFieldDegree.lean`. `Library/`, the settings and the check script are those of `unique-polytopes-v2.4`, byte for byte.

**New in `unique-polytopes-v2.4`:** corrections of the text pages only. Remark 1.3 and question (1) of Section 13 are quoted from the present text of the paper, with the bound `N ≥ d + 15`, and the pages name the Lean theorem with this bound. The quotations in ten other entries of `CORRESPONDENCE.md` and in the `VERIFY` pages now have the present wording, and in three entries the omissions are now marked with `[...]`. All Lean files, the settings and the check script are those of `unique-polytopes-v2.3`, byte for byte.

**New in `unique-polytopes-v2.3`:**

- the formal proofs of Proposition 11.9, Theorem 12.13 (a), Corollary 12.14 (a) and Proposition 12.23 now follow the printed ones, and that of Proposition 12.25 starts from the printed polytope;
- `AsPrintedForms.lean`: the formulas (14.6), (14.7) and (14.8), and formula (14.3) for all real coefficients, in the words of the paper;
- `PROOF-ROUTES.md`: for each numbered statement, whether the formal proof follows the printed one;
- two families of AI readers compared the Lean statements of Section 14 with the print (Section 6 of `VERIFY.md`).

Of the Lean statements of `unique-polytopes-v2.2` that `CLAIMS.tsv` names, only `PT4.LocSys.polytope_of_zero` changed: it now names the polytope of the paper.

**New in `unique-polytopes-v2.2`:**

- Theorem 1.1 in its present form: for each `d ≥ 4` and each `N ≥ 105 + (d - 4)` there is a projectively unique `d`-polytope with exactly `N` vertices that all have rational coordinates (`RationalVertexNumbers.lean`; the proofs are in `Library/Rational/`), and the statements of Section 14 of the paper;
- `AsPrinted.lean`: Theorem 1.1 and Section 14 in the words of the paper, proved from `Library/Rational/`;
- `Theorem_1_1` of `Challenge.lean` and `theorem_1_1` of `Solution.lean` are now the present Theorem 1.1. The theorem of version 1 (each `N ≥ 384 + (d - 4)`, no statement on the coordinates) has the names `Theorem_1_1_version_1` and `theorem_1_1_version_1`.

The integer grid, the quadratic functions with a centre, the five special functions and the main steps of the reconstruction in Section 14 and in `Library/Rational/` are due to A. S. Ziegler, *Infinitely many projectively unique polytopes in every dimension at least four*, preprint, version 1, 27 December 2026, [doi:10.5281/zenodo.25697872](https://doi.org/10.5281/zenodo.25697872). Here the roles of vertices and facets are exchanged.

**What is proved.** Every theorem, proposition, corollary and lemma of the paper has a Lean proof with no published theorem as a hypothesis. Two families of AI readers compared the Lean statements of Section 14 with the print, among altered statements. No separate reader has compared the Lean statements of the present Theorem 1.1, of formula (14.3) for real coefficients (`eq_14_3_real`), of the new form of Proposition 11.9 (`one_solution_printed`), and of Theorem 12.13 and Proposition 12.25 in the form of `Challenge.lean` with the print; Section 6 of `VERIFY.md` says what was done. Remark 1.3 (a) and (b) are proved here too, with no hypothesis (`Remark_1_3_a` and `Remark_1_3_b` in `Challenge.lean`; the proofs are `UniquePolytopes.VertexNumbers.every_number` in `VertexNumbers.lean` and `UniquePolytopes.thm_strong_dim` in `Statements.lean`). The paper does not print a proof of them, except of (b) for `d = 4`, which is a case of Theorem 1.2. Theorem 12.13 on local equations and Proposition 12.25 on slack ideals are in `Challenge.lean` too; the theorems that prove them are `PT4.Ger.germ_zero`, `PT4.Ger.germ_conv` and `PT4.Slk.slack_nilpotent`, with their statements in `VERIFY-ADDED.md`. Also covered, with the limits that `CLAIMS.tsv` and `CORRESPONDENCE.md` state: remarks, tables, captions and claims in the text without a number.

**What is not proved here:**

- Some sentences of the text without a number are proved from published theorems, which Lean has as named hypotheses: the comparison in Remark 1.3, the dimensions at most three (Section 1), the earlier bounds in high dimensions (Sections 1 and 7), and the positive semidefinite rank (Section 12). `CLAIMS.tsv` names them in the column `assumptions`.
- Facts that the text only cites, the drawings, and some short remarks in the text have no Lean statement. Section 6 of `VERIFY.md` lists them.
- Some Lean proofs are not the printed ones. Theorem 1.2 has two proofs: `count_four` in `Separate.lean` is the printed one, and `theorem_1_2` in `Solution.lean` follows from Remark 1.3 (b). The main proof of Proposition 12.9 (b) uses part (a) and Proposition 12.7; `ShortProofs/Slack.lean` has the printed proof. `UniquePolytopes/PROOF-ROUTES.md` has the full list: the Lean proofs of 19 of the numbered statements differ from the print, in the whole argument or in at least one step.
- Section 6 of `VERIFY.md` has more on this.

`VERIFY.md` is the verification guide. For each main theorem it has the statement in words, the Lean name, the exact Lean statement, the definitions, the axioms, the hypotheses, the versions and the commands to repeat the check. `VERIFY-STATEMENTS.md` has the other statements of the paper, `VERIFY-ADDED.md` those that version 2 of the paper adds (Lemma 2.1 (c) is new too; it is in the entry of Lemma 2.1), and `VERIFY-DEFINITIONS.md` the definitions that only they use.

The proofs in words travel with the code: the first comment of a file has the hand proof and says what the main theorems of the file state, or it names the file that has them. In some files of `Remarks/` each theorem has its hand proof and its fidelity statement in the comment before it. `UniquePolytopes/CORRESPONDENCE.md` compares each statement with the printed text.

The Lean statements and proofs were written by AI systems under the direction of the author. The "reader verdicts" in the comments are from separate AI readers that compared a Lean statement with the words or with the printed text; the first part of `CORRESPONDENCE.md` explains the words FAITHFUL, SAME, STRONGER and WEAKER.

## Check

You need Linux, `git`, `curl` and `bash`. The first two lines install [elan](https://github.com/leanprover/elan), which installs the Lean version that `lean-toolchain` names.

```bash
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh -s -- -y   # only if you have no elan
. "$HOME/.elan/env"                                                # puts lake on the PATH of this shell
git clone https://github.com/latitude441/unique-polytopes-lean
cd unique-polytopes-lean
git checkout unique-polytopes-v2.5    # the tag of this release
for f in check.sh lakefile.toml lake-manifest.json lean-toolchain Library UniquePolytopes; do echo "$(git rev-parse "unique-polytopes-v2.5:$f")  $f"; done
                                      # these lines must be those of Section 4 of VERIFY.md
lake exe cache get                    # compiled Mathlib, for the commit in lake-manifest.json
LEAN_NUM_THREADS=8 bash check.sh UniquePolytopes    # for 64 GB of memory; with 32 GB put 2 in place of 8
```

`check.sh` stops at the first failure and ends with the line `CHECK PASS: UniquePolytopes`. It does three things:

1. It builds `UniquePolytopes/` and the files of `Library/` that it imports.
2. It asks Lean for the axioms of each theorem in `CLAIMS.tsv` and `Solution.lean`. Only the three standard axioms `propext`, `Classical.choice` and `Quot.sound` are allowed. A `sorry` or any other axiom in one of these theorems is a failure.
3. It compares the result with the committed file `AXIOMS.txt`.

The `for` line prints hashes of the files. Compare them with Section 4 of `VERIFY.md` before you build: `check.sh` checks proofs, and it cannot see that a statement was changed together with its proof.

The list of step 2 does not contain the examples of `DefinitionsAgree.lean`. To see that no file has a `sorry`, run this command after `check.sh`; it must print `0` (the exit code of `grep` is then 1, and this is correct):

```bash
grep -c 'declaration uses' .lake/build-UniquePolytopes.log
```

After the line `step 1` the script prints nothing until the build is complete. To see the progress, run `tail -f .lake/build-UniquePolytopes.log` in a second terminal. The count in the log starts near 18,200 of 19,052, because it includes the files of Mathlib; so it is near the end from the start and then moves slowly. The log has about 1,000 warnings (style, deprecated names, the module system); they are not errors.

The build compiles 446 Lean files.

**What it costs.** We measured one run of `unique-polytopes-v2.1`, which has 16 files fewer, from an empty build folder with this command, 8 threads, on a shared and busy machine: 1,231 seconds (21 minutes) for `check.sh`, after about one minute for `lake exe cache get`.
- **Memory: have 64 GB for 8 threads, and not less than 32 GB for 2.** The largest single process reached 18.3 GB; with 8 threads all processes of the build together reached 52 GB (file `Library/TwentyOne/RunC.lean` for the largest one). Two other checks of ours ran on the machine at the same time. The release `unique-polytopes-v2`, with 63 fewer files, took 460 seconds there with 8 threads, with 50 GB for all processes. 13 of the 16 files that are new since `unique-polytopes-v2.1` took 135 seconds together, `UniquePolytopes/AsPrintedForms.lean` took 24 seconds, `Library/LinearSize/PrintedNames.lean` 48 seconds and `Library/LinearSize/PrintedLength.lean` 27 seconds; the longest of the 13 are `Library/Rational/SmallNumbers.lean` (44 seconds) and `UniquePolytopes/AsPrinted.lean` (22 seconds).
- **Threads.** `LEAN_NUM_THREADS` limits the number of files that are compiled at the same time. Without it Lean uses all cores. With 32 GB use `LEAN_NUM_THREADS=2`; we tested only 8 threads.
- **Disk: have 16 GB free.** The Lean toolchain has 3.1 GB, Mathlib and its packages 7.3 GB, the download cache of Mathlib 0.5 GB, and the build folder 3.9 GB.

Stronger checks are in Section 5 of `VERIFY.md`: the kernel of Lean runs again on the compiled files, and a program compares `Solution.lean` with `Challenge.lean`.

The index quotes a second paper of the author, [CU], *Projective uniqueness and the number of convex polytopes*. Its DOI, 10.5281/zenodo.25704680, answers "not found" until that paper is published. The DOI of this paper leads to version 1 until version 2 is published.

## Files

In `UniquePolytopes/`:

| File | Content |
|---|---|
| `../VERIFY.md` | the verification guide; `../VERIFY-STATEMENTS.md`, `../VERIFY-ADDED.md` and `../VERIFY-DEFINITIONS.md` are its other parts |
| `CLAIMS.tsv` | the numbered statements of the paper, and claims in the text without a number: printed number, label, Lean name, status, assumptions, and the second Lean proof, if there is one in `ShortProofs/` |
| `CORRESPONDENCE.md` | for each statement: the printed text, the Lean statement, and the differences |
| `PROOF-ROUTES.md` | for each numbered statement: whether the formal proof follows the printed one, and where it differs |
| `SpecificationAudit.md` | for each definition: the Lean text in words, and the comparison with the definition in the literature |
| `Challenge.lean` | the main theorems as propositions, with Theorem 1.1 also in the form of version 1; the file imports Mathlib only and writes out every other definition |
| `Solution.lean` | a proof of each proposition of `Challenge.lean` |
| `DefinitionsAgree.lean` | fourteen definitions of `Challenge.lean` are the same as definitions of `Library/`; Lean checks each pair by unfolding. The two definitions of a facet and those of a pyramid agree for polytopes (`facet_eq` and `isPyramid_iff` in `Solution.lean`) |
| `PrintedCompletion.lean` | Theorem 10.2 for the set of caps that the paper describes |
| `UsualForms.lean` | the definitions of projective map, combinatorial type and slack ideal are the usual ones for convex hulls and ideals; the last sentence of Proposition 12.25 as printed |
| `Specification.md` | the definitions and the main theorems on a few pages, copied from the Lean files |
| `Statements.lean` | the numbered statements of the paper under names that follow their labels; `CLAIMS.tsv` names the statements that are in another file |
| `Separate.lean` | statements that need a file of their own, because their library files cannot be imported together with the others |
| `AXIOMS.txt` | the axioms of each theorem, written by `check.sh` |
| `Remarks.lean`, `Remarks/` | the remarks of the paper and claims in the text without a number, with their proofs |
| `ShortProofs/` | second proofs of some statements, most of them written along the proof that the paper prints; the first comment has the proof in words |
| `RationalVertexNumbers.lean` | Theorem 1.1: rational coordinates and each number of vertices from `105 + (d - 4)` on; the proofs are in `Library/Rational/` |
| `AsPrinted.lean` | Theorem 1.1 and the statements of Section 14 in the words of the paper: polytopes as sets, functions as functions, and the printed tables; each one is proved from `Library/Rational/` |
| `AsPrintedForms.lean` | the formulas (14.6), (14.7) and (14.8), which are steps in the proof of Theorem 14.3, and formula (14.3) for all real coefficients, in the words of the paper |
| `VertexNumbers.lean` | 19 vertices, 20 vertices and each larger number; the proofs are in `Library/Nineteen/` and `Library/Twenty/` |
| `LocalSystems.lean`, `SecondVersion.lean` | further statements of the paper with their proofs; `CLAIMS.tsv` and `CORRESPONDENCE.md` name the file of each |

Most files of `Library/` are extracts of larger files. A comment in such a file says so. The hand proof in an extract can name a step or a theorem of the larger file that this repository does not need and does not have.

The short names of the namespaces of `Library/`, such as `PT4`, `PT4FlagP`, `PT4.PapLay`, `PL.U1`, `PU6` and `PaperU`, only keep the files of the library apart; they have no meaning for the paper. The definitions that the main theorems use are in `Challenge.lean`, under names in words.

To judge what is proved, read `UniquePolytopes/Challenge.lean`, `UniquePolytopes/CORRESPONDENCE.md` and `UniquePolytopes/SpecificationAudit.md`. Lean checks the proofs.

Status words in `CLAIMS.tsv`: `proved` (a Lean theorem without `sorry`), `definition` (a definition of the paper and its Lean form), `proved relative to a cited hypothesis` (a Lean theorem without `sorry` that has a published theorem as a named hypothesis). The column `assumptions` names each published theorem that a statement has as a hypothesis.

## Versions

- Lean: `lean-toolchain`
- Mathlib and its dependencies: `lake-manifest.json` (exact commits)
- This repository: the tag `unique-polytopes-v2.5`. `git rev-parse unique-polytopes-v2.5^{commit}` prints its commit.

## Citation

Paper: W. J. Cahill, *Projectively unique polytopes in every dimension at least four: their number and their fields of realization*, 2026, version 2. The DOI of all versions is https://doi.org/10.5281/zenodo.25703393; it leads to the newest one. `CITATION.cff` has the data for a citation of the paper and of this release.

## Licence

The Lean code and the scripts have the Apache License 2.0 (`LICENSE`). The text has the Creative Commons Attribution 4.0 International licence (`LICENSE-TEXT.md`).
