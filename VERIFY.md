# How to check this release

Lean proofs for the paper *Projectively unique polytopes in every dimension at least four* by W. J. Cahill, version 2 (December 2026). Release `unique-polytopes-v2.7`.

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

`bash check.sh` alone does the four steps in this order. `bash check.sh UniquePolytopes` is a longer axiom check: it takes the 340 theorems that `UniquePolytopes/` lists in `CLAIMS.tsv` and `Solution.lean`, with the numbers of a longer version of the paper, and compares the result with `UniquePolytopes/AXIOMS.txt`. It ends with `CHECK PASS: UniquePolytopes`.

## 3. Expected output

```text
step files: hashes of VERIFY.md, form of the files
  15 hashes agree
  452 Lean files: each is a module of at most 10000 lines, and sorry is only in Challenge.lean
  comparator.json: 6 theorems, three permitted axioms
step build: lake build (from an empty build folder this can take an hour; log: .lake/check-build.log)
  Build completed successfully (19060 jobs).
  Build completed successfully (18523 jobs).
step axioms
  62 names, only the axioms propext, Classical.choice, Quot.sound
step compare: lake comparator --config comparator.json (log: .lake/check-compare.log)
  Lean default kernel accepts the solution
  Your solution is okay!
CHECK PASS: all
```

If a step fails, the script prints a line that starts with `FAIL:` and stops with an exit code that is not 0. The numbers of jobs can differ a little from one run to the next. The build log has a warning for each `sorry` in `Challenge.lean`; this is correct.

## 4. What was run on these files

| Command | Run on these files | Result |
|---|---|---|
| `lake build` of all four libraries from an empty build folder | yes, 31 December 2026, before the last changes of the documents and of the comments in three Lean files | exit code 0, 19067 jobs, 452 of 452 Lean files compiled, 618 seconds with 12 threads |
| `bash check.sh` and `bash check.sh UniquePolytopes` directly after that build | yes, 31 December 2026, before the same changes | `CHECK PASS: all`, 231 seconds; `CHECK PASS: UniquePolytopes`, 22 seconds |
| `bash check.sh files` | yes, 31 December 2026 | pass |
| `bash check.sh build` | yes, 31 December 2026, before the last change of the release name | pass, 19060 and 18523 jobs |
| `bash check.sh axioms` | yes, 31 December 2026, before the last change of the release name | pass, 62 names |
| `bash check.sh compare` | yes, 31 December 2026, before the last change of the release name | pass, the Lean kernel accepts |
| `bash check.sh UniquePolytopes` | yes, 31 December 2026, before the last change of the release name | pass, 340 theorems |
| `lake build` | yes, 31 December 2026, before the last change of the release name | exit code 0, 19060 jobs |
| `lake comparator --config comparator.json` | yes, 31 December 2026, before the last change of the release name | exit code 0, the Lean kernel accepts |
| the same with the option `--paranoid` | yes, 31 December 2026, before the last changes of the comments and the documents | con-ron, con-leche, NanoDa, lean4lean and the Lean kernel accept |
| the comparison with a changed `Challenge.lean` (383 in place of 384) | yes, 31 December 2026, before the last changes of the comments and the documents | refused, as it must be |

The machine was a rented Linux server. AI agents started the commands and wrote this page. `lake comparator` ran there through a small wrapper that changes some options of the sandbox program `bwrap`, because the server was itself a container. The build from an empty build folder used the compiled Mathlib that `lake exe cache get` gives; its four libraries are `Library`, `UniquePolytopes`, `Challenge` and `Solution`. After it only comments changed in `Challenge.lean`, `UniquePolytopes/ShortPaper/Main.lean` and `UniquePolytopes/RationalVertexNumbers.lean`. Then all steps of `check.sh` were run again, and this run started from the files that the build had compiled. After it only the release name and the version number of the paper changed: in the text pages, and in one comment line each of `Challenge.lean` and `UniquePolytopes/ShortPaper/Main.lean`. On the final files `bash check.sh files` was run.

## 5. File hashes

These are SHA-256 values. The value of a folder is the SHA-256 of the list that `sha256sum` prints for its files, sorted by name, without `*.olean` and `*.ilean`. For example, for `Library/`:

```bash
find Library -type f ! -name '*.olean' ! -name '*.ilean' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

The list has every file and folder of the release except this page.

```text
9ca1079da1eb805f0cdf26d0de3f2320e28e2d1cb2dfaf3afad0178aafbabc7b  .gitignore
12283dc83cfb33d4cb3f46f416960160a44ecc2111dd65344774647aa29681a3  CITATION.cff
bbeb2471c8f87775a3756e9681248a8623672dcb340b2c1c80fda4aaab9fd792  Challenge.lean
dc149098545d3c9aa61ff6662ea27f39f9d66f7dfc7f14ddf04a61829db38c00  LICENSE
b51ca1df00abee4c829db3b932abde8ff3dfe007797333d0cc5240ad7f5c6189  LICENSE-TEXT.md
e73cd6087ee995a680a904640f91bf368d55b619d09d8fd7357bc12b08ea60be  Library/
194d5ac9ea378e80eee0c7341bda01e3f5559457f0e91f8084a10a97befe1383  README.md
e45910b341f26654ac34b3477cac42b3dc33c449ea8b15e811053b3a3599c01f  Solution.lean
dbfdac56601485787552c20163e4c862e67a45b764136816f980c03b3b36e17b  UniquePolytopes/
e9c3f25b042b20032984f6a14ced4e9cb93a27cfdaf989eecc562947db514bcc  check.sh
48517ca658231a81f065035c1290c0012bed6526530c4483060118fcd53f5ff1  comparator.json
000debd1a8e87d78ac3b0bf58d34d260402a37a6197aa393e104bf16d5d187e1  formalization.yaml
19ee467edb27b6162a200eece90dddc4cf2fb0d088aab535293011e6a9724c22  lake-manifest.json
cfdbe221a3f7ec556ac554e1d288d6ab0e965c0803f13b2f9ebccee85bcfaf58  lakefile.toml
d581a24b57a4ae9e0b2132ca8ac7cc3ac336a9fc2751fe6b29414e2d434d54c4  lean-toolchain
```
