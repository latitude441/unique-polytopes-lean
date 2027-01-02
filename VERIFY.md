# How to check this release

Lean proofs for the paper *Projectively unique polytopes in every dimension at least four* by W. J. Cahill, version 2 (January 2027). Release `unique-polytopes-v2.14`.

## 1. What is proved, and what is compared

The compared theorems are:

- `Palomar.theorem_1_1` (Theorem 1.1): for each `d ≥ 4` there are infinitely many combinatorial types of projectively unique `d`-polytopes, and there is one with exactly `N` vertices for each `N ≥ 384 + (d - 4)`.
- `Palomar.theorem_1_2` (Theorem 1.2): for each real number field `K` there are infinitely many types of projectively unique 4-polytopes that have a realization over a subfield `L` of the reals exactly if `L` contains `K`.
- `Palomar.theorem_1_3` (Theorem 1.3): for each constant `C` the inequality `f03 ≥ 4(f0 + f3) - C` fails for infinitely many types of projectively unique 4-polytopes that are not pyramids.
- `Palomar.theorem_3_4` (Theorem 3.4): for each `n ≥ 42` prime to 5 and each allowed set `T` of cells, the explicit points `P(n,T)` are the `8n + |T|` vertices of a projectively unique 4-polytope.
- `Palomar.proposition_4_1` (Proposition 4.1): for each `d ≥ 4` and `ε > 0`, and all large `N`, there are at least `N^((1 - ε)N)` projectively unique `d`-polytopes with exactly `N` vertices, no two of them combinatorially equivalent.
- `Palomar.proposition_8_3` (Proposition 8.3): each projectively unique polytope has a least field of realization, a real number field; in dimension four these fields are exactly the real number fields, each for infinitely many types.

`Challenge.lean` states these results from Mathlib definitions only, and each proof there is `sorry`. `Solution.lean` has the same 6 theorems with proofs. The program `lake comparator` checks that the statements agree, that the proofs use only the permitted axioms, and that the Lean kernel accepts them.

The other statements in the table of `README.md` have Lean proofs too, but `Challenge.lean` does not state them, and the comparison does not cover them.

Lean cannot tell you whether a statement says what the paper says. For that, read `Challenge.lean`.

**Axioms.** The proofs use only the three standard axioms of Lean and Mathlib: `propext`, `Classical.choice` and `Quot.sound`. `sorryAx`, the sign of a missing proof, is not among them.

## 2. Commands

You need Linux, `git`, `bash` and [elan](https://github.com/leanprover/elan); the last step also needs `bwrap` (package `bubblewrap`). The versions of Lean and Mathlib are in `lean-toolchain` and `lake-manifest.json`. `LEAN_NUM_THREADS=4` in front of a command limits the number of threads and so the memory.

```bash
bash check.sh files      # hashes and form of the files; needs no Lean
lake exe cache get       # compiled Mathlib
bash check.sh build      # lake build, then lake build Challenge Solution
bash check.sh axioms     # the axioms of 62 names, among them all Lean names in the table of README.md
bash check.sh compare    # lake comparator --config comparator.json
```

`bash check.sh` alone does the four steps in this order. `bash check.sh UniquePolytopes` is a longer axiom check: it takes the 342 theorems that `UniquePolytopes/` lists in `CLAIMS.tsv` and `Solution.lean`, with the numbers of a longer version of the paper, and compares the result with `UniquePolytopes/AXIOMS.txt`. It ends with `CHECK PASS: UniquePolytopes`.

## 3. Expected output

```text
step files: hashes of VERIFY.md, form of the files
  14 hashes agree
  459 Lean files: each is a module of at most 10000 lines, and sorry is only in Challenge.lean
  comparator.json: 6 theorems, three permitted axioms
step build: lake build (from an empty build folder this can take an hour; log: .lake/check-build.log)
  Build completed successfully (19080 jobs).
  Build completed successfully (18523 jobs).
step axioms
  62 names, only the axioms propext, Classical.choice, Quot.sound
step compare: lake comparator --config comparator.json (log: .lake/check-compare.log)
  Lean default kernel accepts the solution
  Your solution is okay!
CHECK PASS: all
```

If a step fails, the script prints a line that starts with `FAIL:` and stops with an exit code that is not 0. The numbers of jobs can differ a little from one run to the next. The build log has a warning for each `sorry` in `Challenge.lean`; this is correct.

## 4. What was run

All runs in the first table are of 1 January 2027, on the Lean files, the settings and the `check.sh` that section 5 lists. After them only texts changed: this page, `README.md`, `CITATION.cff` and `formalization.yaml`. Then `bash check.sh files` was run again, and it passes.

| Command | Result |
|---|---|
| `lake build Challenge Solution` from an empty build folder (only the compiled Mathlib was there), on 16 cores with `LEAN_NUM_THREADS=16` | exit code 0, 18523 jobs, 1199 seconds. The build used at most 17.4 GiB of memory; the largest process, for `Library/TwentyOne/RunC.lean`, used 16.7 GiB. |
| In a second folder, also from an empty build folder: `lake build Challenge Solution`, then a build of the modules that depend on the three changed files, then `lake build` | exit code 0 for each, 19080 jobs in the last; 459 of 459 Lean files compiled |
| `bash check.sh files` | `CHECK PASS: files` |
| `bash check.sh axioms`, with the compiled files of the second folder | `CHECK PASS: axioms`, 62 names |
| `bash check.sh UniquePolytopes`, in the same folder | `CHECK PASS: UniquePolytopes`, 342 theorems |
| `lake comparator --config comparator.json` | `Your solution is okay!` Lean's default kernel accepts the solution. |
| `lake comparator` with the further kernels con-ron and NanoDa of Lean v4.36.0-rc1 added to a copy of `comparator.json` | `Your solution is okay!` Lean's default kernel, con-ron (55547 declarations) and NanoDa accept the solution. |
| `lake comparator --config comparator.json` with a changed `Challenge.lean` (383 in place of 384 in Theorem 1.1) | refused, as it must be |
| `leanchecker NAME`, one call for each of the 16 modules in `Library/TwentyOne/`, the 7 modules in `Library/SignPatterns/`, the 83 modules in `UniquePolytopes/Remarks/`, and `Challenge`, `Solution`, `UniquePolytopes.Statements`, `UniquePolytopes.ShortPaper.Main` | exit code 0 for all 110 |

The build, axiom and comparison steps of `bash check.sh` were run as these separate commands and not in one call.

Two runs were made on the files of `unique-polytopes-v2.13`, also on 1 January 2027, and were not repeated after the new import lines:

| Command | Result |
|---|---|
| The five theorems that were new or lost a hypothesis in `unique-polytopes-v2.12` (named below), exported with `leanexport` with all that they use; `lake comparator` with this one export as challenge and as solution, and the three kernels | the three kernels accept the proofs, and the proofs use only the three permitted axioms. Both sides are the same file, so this run tests the proofs and not the statements. |
| the function `replayFromImports` of `leanchecker` for the module `UniquePolytopes.Remarks` alone, which only has import lines and comments | no error |

Do not give `leanchecker` the name `UniquePolytopes.Remarks`. It stands for this module and all modules in the folder `UniquePolytopes/Remarks/`, in one process, and `leanchecker` of Lean v4.36.0-rc1 then stops with a segmentation fault (exit code 139), with one thread too. This is a fault of that program and not a verdict on the files: each of these modules passes in its own call.

This release differs from `unique-polytopes-v2.13` in three Lean files and in texts. `Elim4.lean`, `RunB.lean` and `RunC.lean` in `Library/TwentyOne/` have new import lines, with comments on them. These lines only set the order of the build, so that the largest files are compiled one after another and the build needs less memory. No statement, definition or proof changed, and the other Lean files, the settings and `check.sh` are the same, byte for byte. The texts that changed are `README.md` and `CITATION.cff` (the release name), `README.md` and `formalization.yaml` (the sentences on who compared the formal statements with the printed text: the author compared those of the main theorems) and this page.

`unique-polytopes-v2.13` differs from `unique-polytopes-v2.12` only in `README.md` and `CITATION.cff` (the release name), `formalization.yaml` (the date and the relationship of the preprint of A. S. Ziegler, and a note on evaluation in the kernel) and this page. Its Lean files, settings and `check.sh` are those of `unique-polytopes-v2.12`, byte for byte.

The build covers the libraries `Library`, `UniquePolytopes`, `Challenge` and `Solution`. The six theorems of `Challenge.lean`, with their definitions, are those of `unique-polytopes-v2.11`; in that file only the date of the paper in the first comment changed. `Solution.lean` is the same, byte for byte.

New in `unique-polytopes-v2.12`, since `unique-polytopes-v2.11`: three theorems on Remark 1.3 of the longer version of the paper had published theorems as hypotheses, and now they have none. `UniquePolytopes.Remark13.lower_bound_all_types` and `UniquePolytopes.Remark13.comparison_dim_four` had the lower bound of Padrol, Philippe and Santos (Math. Ann. 389 (2024), Theorem 1.1) as a hypothesis, and `UniquePolytopes.Remark13.remark_1_3_comparison` had this bound and the upper bound of Alon (Mathematika 33 (1986), Theorem 5.1). `UniquePolytopes.Remark13.published_lower` now proves the first bound, by another way than theirs, and `SignPatterns.alon` the second, in the form that `UniquePolytopes/CORRESPONDENCE.md` prints. The rest of the three statements is the same. Seven Lean files are new, all in `Library/SignPatterns/`, and five files changed: `S1_3.lean` and `AllTypesLowerBound.lean` in `UniquePolytopes/Remarks/`, and, in comments only, `Challenge.lean`, `UniquePolytopes/Remarks.lean` and `UniquePolytopes/ShortPaper/Main.lean`. The six compared theorems do not use the new files and the two files with changed theorems. The licence pages now say that the comments inside the `.lean` files are under the Apache License 2.0, as the code is. The pages give January 2027 as the date of the paper.

The machine was a rented Linux server. AI agents started the commands and wrote this page. `lake comparator` ran there through a small wrapper that changes some options of the sandbox program `bwrap`, because the server was itself a container. The build used the compiled Mathlib that `lake exe cache get` gives.

## 5. File hashes

These are SHA-256 values. The value of a folder is the SHA-256 of the list that `sha256sum` prints for its files, sorted by name, without `*.olean` and `*.ilean`. For example, for `Library/`:

```bash
find Library -type f ! -name '*.olean' ! -name '*.ilean' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

The list has every file and folder of the release except this page.

```text
e057ff56bb7e4cb54ccb234ff1c3da9827f8e5f826a8007aaa101c6353fc3fd0  .gitignore
ba1f53864656d4a4918aa7fa721a27a479aaea6fda1d593208595aa58c394f46  CITATION.cff
18328c77e860d45f770787c166f907c9734ab7fcf04c33b05346297bc8bf1f3e  Challenge.lean
dc149098545d3c9aa61ff6662ea27f39f9d66f7dfc7f14ddf04a61829db38c00  LICENSE
987cb90b1bedc6a4ebdfb8498271b2ad57460e11e79e6ebd0527ca8e05283201  Library/
00e6ef03c6defc1e7d3f61773112a72466f373d7b9e66acb2c57e01df58917f6  README.md
e45910b341f26654ac34b3477cac42b3dc33c449ea8b15e811053b3a3599c01f  Solution.lean
2a1426596229ea2d5a3fecb6811fac46d1d0a704b3c0514552fc649c8c8ab22f  UniquePolytopes/
e9c3f25b042b20032984f6a14ced4e9cb93a27cfdaf989eecc562947db514bcc  check.sh
48517ca658231a81f065035c1290c0012bed6526530c4483060118fcd53f5ff1  comparator.json
b2a5c98f10534e137bbb3b11ca404334cb40a363a92812639dd29eac4e69ba90  formalization.yaml
1cf2810e848a4cd4664264ab77b7c4fcbfa78dfa46e27e991104733a1dab9e83  lake-manifest.json
784e8b13fbd1de9fa208492efa3d642edc520c0a672d8952759ed8a9a8ebe145  lakefile.toml
d581a24b57a4ae9e0b2132ca8ac7cc3ac336a9fc2751fe6b29414e2d434d54c4  lean-toolchain
```
