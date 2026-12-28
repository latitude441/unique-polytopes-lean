#!/usr/bin/env bash
# check.sh PAPER: build one paper folder and check the axioms of its theorems. It stops at the first failure.
#   bash check.sh UniquePolytopes
# Step 1: `lake build PAPER` compiles the folder and every module of Library/ that it imports.
# Step 2: every Lean name in PAPER/CLAIMS.tsv (column 4) and every theorem of PAPER/Solution.lean is looked up in the compiled files. A small
#         Lean file lists the axioms of each one. Only propext, Classical.choice and Quot.sound are allowed; sorryAx or any other axiom is a failure.
#         That file imports every module PAPER/*.lean, without Separate.lean and the modules of PAPER that Separate.lean imports.
#         Names that these last modules state are looked up in a second file, because they cannot be imported together with the others.
#         The names in column 8 (`second_proof`) are looked up in a third file, which imports every module of PAPER/ShortProofs/.
# Step 3: the list is compared with the committed PAPER/AXIOMS.txt. With --write the list replaces that file instead.
# The script does not show that the statements are those of a release: a statement that was changed together with its proof passes. The file hashes in the VERIFY.md of the release show that.
# Needs: elan, git, bash, and the Mathlib cache (lake exe cache get).
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p .lake
paper=${1:?usage: bash check.sh PAPER [--write]}
mode=${2:-}
[ -f "$paper/CLAIMS.tsv" ] || { echo "FAIL: there is no folder $paper with a CLAIMS.tsv"; exit 2; }

echo "step 1: lake build $paper"
lake build "$paper" > ".lake/build-$paper.log" 2>&1 || { grep -E '^error|✖' ".lake/build-$paper.log" | head -20; echo "FAIL: step 1 (full log: .lake/build-$paper.log)"; exit 3; }
tail -1 ".lake/build-$paper.log"

echo "step 2: axioms"
names=$( { tail -n +2 "$paper/CLAIMS.tsv" | cut -f4 | tr ' ' '\n' | grep -v '^-*$'
           [ ! -f "$paper/Solution.lean" ] || sed -n 's/^theorem \([A-Za-z0-9_]*\).*/\1/p' "$paper/Solution.lean" | sed "s/^/$paper.Solution./"; } | awk '!seen[$0]++')
short=""; [ ! -d "$paper/ShortProofs" ] || short=$(tail -n +2 "$paper/CLAIMS.tsv" | cut -f8 | tr ' ' '\n' | grep -v '^-*$' | awk '!seen[$0]++' || true)
modules=""; [ ! -d "$paper/ShortProofs" ] || modules=$(cd "$paper/ShortProofs" && ls *.lean | sed "s/\.lean$//; s/^/$paper.ShortProofs./")
[ -z "$modules" ] || [ -n "$short" ] || { echo "FAIL: $paper/ShortProofs has modules, but column 8 of CLAIMS.tsv is empty"; exit 4; }
count=$(printf '%s\n' "$names" "$short" | grep -c .)
list() { # list "MODULES" NAMES [FILE]: one line `name: axioms` for each name
  local file=.lake/axioms-${3:-$1}.lean
  { echo "import Lean"
    printf '%s\n' "$1" | sed 's/^/import /'
    echo "open Lean Elab Command"
    echo 'elab "#axioms_of " x:ident : command => do'
    echo '  let n ← liftCoreM <| realizeGlobalConstNoOverload x'
    echo '  let axs ← liftCoreM <| collectAxioms n'
    echo '  IO.println s!"{n}: {", ".intercalate ((axs.map toString).qsort (· < ·)).toList}"'
    printf '%s\n' "$2" | sed 's/^/#axioms_of /'
  } > "$file"
  lake env lean "$file" || { echo "FAIL: step 2 (Lean could not list the axioms in ${3:-$1})" >&2; exit 4; }
}
apart=""; top=Solution; [ -f "$paper/Solution.lean" ] || top=Statements
separate="$paper.Separate"
if [ -f "$paper/Separate.lean" ]; then
  own=$(sed -n "s/^import \($paper\.[A-Za-z0-9_]*\)$/\1/p" "$paper/Separate.lean")
  apart=$( { sed -n 's/^theorem \([A-Za-z0-9_]*\).*/\1/p' "$paper/Separate.lean" | sed "s/^/$paper./"
             for m in $own; do space=$(sed -n 's/^namespace //p' "$paper/${m#"$paper".}.lean" | head -1); printf '%s\n' "$names" | grep -F "$space." || true; done; } | awk '!seen[$0]++')
  separate=$(printf '%s\n' "$separate" $own)
fi
together=$(cd "$paper" && ls *.lean | sed "s/\.lean$//; s/^/$paper./" | grep -vxF "$separate")
{ list "$together" "$(printf '%s\n' "$names" | grep -vxF "${apart:-none}")" "$paper.$top"
  if [ -n "$apart" ]; then list "$paper.Separate" "$apart"; fi
  if [ -n "$short" ]; then list "$modules" "$short" "$paper.ShortProofs"; fi
} > ".lake/axioms-$paper.txt" || { cat ".lake/axioms-$paper.txt"; exit 4; }
listed=$(wc -l < ".lake/axioms-$paper.txt")
[ "$listed" -eq "$count" ] || { echo "FAIL: step 2 ($listed of $count theorems listed)"; exit 4; }
bad=$(sed 's/^[^:]*: *//' ".lake/axioms-$paper.txt" | tr ',' '\n' | sed 's/^ *//' | grep -vxE 'propext|Classical\.choice|Quot\.sound|' | sort -u || true)
[ -z "$bad" ] || { echo "FAIL: step 2 (other axioms: $bad)"; grep -F "$(printf '%s\n' "$bad" | head -1)" ".lake/axioms-$paper.txt" | head; exit 4; }
echo "$listed theorems, only the axioms propext, Classical.choice, Quot.sound"

echo "step 3: $paper/AXIOMS.txt"
if [ "$mode" = --write ]; then cp ".lake/axioms-$paper.txt" "$paper/AXIOMS.txt"; echo "written"
else cmp ".lake/axioms-$paper.txt" "$paper/AXIOMS.txt" || { echo "FAIL: step 3 (the list differs from the committed file)"; exit 5; }; fi
echo "note: this check does not compare the statements with those of the release; the file hashes in the VERIFY.md of the release do that"
echo "CHECK PASS: $paper"
