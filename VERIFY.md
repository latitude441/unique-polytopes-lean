# How to check this release

Lean proofs for the paper *Projectively unique polytopes in every dimension at least four* by W. J. Cahill, version 2 (December 2026). Release `unique-polytopes-v2.11`.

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
  14 hashes agree
  452 Lean files: each is a module of at most 10000 lines, and sorry is only in Challenge.lean
  comparator.json: 6 theorems, three permitted axioms
step build: lake build (from an empty build folder this can take an hour; log: .lake/check-build.log)
  Build completed successfully (19066 jobs).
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

All runs are of 1 January 2027, on the files that section 5 lists. After them only this page changed.

| Command | Result |
|---|---|
| `lake build` from an empty build folder: only the compiled Mathlib was there, and no compiled file of this repository | exit code 0, 19066 jobs; 452 of 452 Lean files in 565 seconds with `LEAN_NUM_THREADS=16` |
| `bash check.sh`, on the same files and with the compiled files of that build | `CHECK PASS: all`, with the output of section 3 |
| `bash check.sh UniquePolytopes`, on the same files | `CHECK PASS: UniquePolytopes`, 340 theorems |
| `lake comparator --config comparator.json`, with the further kernels con-ron and NanoDa of Lean v4.36.0-rc1 added to a copy of `comparator.json` | `Your solution is okay!` Lean's default kernel, con-ron and NanoDa accept the solution; con-ron counts 55547 declarations. The run took 9 minutes, after that build. |
| `leanchecker UniquePolytopes.Remarks.SmallestDimension`, on the compiled file of an earlier build of the same Lean files | exit code 0 |
| `lake comparator --config comparator.json` with a changed `Challenge.lean` (383 in place of 384 in Theorem 1.1) | refused, as it must be |

The build covers the libraries `Library`, `UniquePolytopes`, `Challenge` and `Solution`. Since `unique-polytopes-v2.10` one Lean file has changed, `UniquePolytopes/Remarks/SmallestDimension.lean`. Its theorems `UniquePolytopes.Text.low_dimension` and `UniquePolytopes.Text.four_smallest` had the classification of Adiprasito and Ziegler (Invent. Math. 199 (2015), Section 1) as a hypothesis, and now they have no hypothesis. The six theorems of `Challenge.lean` do not use this file.

The machine was a rented Linux server. AI agents started the commands and wrote this page. `lake comparator` ran there through a small wrapper that changes some options of the sandbox program `bwrap`, because the server was itself a container. The build used the compiled Mathlib that `lake exe cache get` gives.

## 5. File hashes

These are SHA-256 values. The value of a folder is the SHA-256 of the list that `sha256sum` prints for its files, sorted by name, without `*.olean` and `*.ilean`. For example, for `Library/`:

```bash
find Library -type f ! -name '*.olean' ! -name '*.ilean' -print0 | LC_ALL=C sort -z | xargs -0 sha256sum | sha256sum
```

The list has every file and folder of the release except this page.

```text
e057ff56bb7e4cb54ccb234ff1c3da9827f8e5f826a8007aaa101c6353fc3fd0  .gitignore
6d74f41278f492b2ce6cbd031362f597410b952c8be75d865a368a7296c28ce1  CITATION.cff
dd3381fc139e9846a412e670fbc912bd40291dd3a014926cc33246c53405568a  Challenge.lean
dc149098545d3c9aa61ff6662ea27f39f9d66f7dfc7f14ddf04a61829db38c00  LICENSE
b7b83b07996b3135680a2d4afff469c30cf6b82ecc06380297442986ea66b15e  Library/
d0e93633dd6ebb0a03456c9b0fae27dd55c7c13a19315aaccfdace2ef76d5839  README.md
e45910b341f26654ac34b3477cac42b3dc33c449ea8b15e811053b3a3599c01f  Solution.lean
671262bf34f18aa766b25a911b873d7412da3300f4c6fcb9a48a484b12db4149  UniquePolytopes/
e9c3f25b042b20032984f6a14ced4e9cb93a27cfdaf989eecc562947db514bcc  check.sh
48517ca658231a81f065035c1290c0012bed6526530c4483060118fcd53f5ff1  comparator.json
6d606161ddc810c27f47313a49035cb38c747f62bb0d78dacbe27e6494247b5e  formalization.yaml
1cf2810e848a4cd4664264ab77b7c4fcbfa78dfa46e27e991104733a1dab9e83  lake-manifest.json
784e8b13fbd1de9fa208492efa3d642edc520c0a672d8952759ed8a9a8ebe145  lakefile.toml
d581a24b57a4ae9e0b2132ca8ac7cc3ac336a9fc2751fe6b29414e2d434d54c4  lean-toolchain
```
