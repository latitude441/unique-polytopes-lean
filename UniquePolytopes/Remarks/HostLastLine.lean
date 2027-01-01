/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GridForms.Host

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Table 10.1, the last line: the columns and the rows that the caps in `C₁` use.

HAND PROOF. By (A1) a cap `w` in `C₁` has `w(x,z) > 0` if `x ≥ N_1` or `z ≥ M_1`. A cell that `w` uses is a cell of the hole (`w < 0`) or of the rim (`w = 0`). So `w ≤ 0` at this cell,
and neither `x ≥ N_1` nor `z ≥ M_1` holds.

FIDELITY. Printed (Table 10.1, last line): "the caps in $\cC_1$ & $x<N_1$ & $z<M_1$", with "We say that a cap \emph{uses} the cells of its hole and of its rim." and
"(A1) For $w\in\cC_1$ we have $w(x,z)>0$ if $x\ge N_1$ or $z\ge M_1$."
Lean (`table_10_1_last`): if `C₁` satisfies (A1), `w` is in `C₁`, and `w` is negative or 0 at the cell in the column with the number `t` and the row `r`, then the column is `< N_1` and the
row is `< M_1`. The columns are `col N1 Y t`, as in Lemma 10.3 (`lem_host`) and in the theorem on the first seven lines. As printed.

Fidelity (verdict of a reader who did not write the file): `table_10_1_last` SAME.
-/

namespace UniquePolytopes.Text
open PT4.Arith PT4.PapForm

/-- Table 10.1, last line: the caps in `C₁` use only cells with `x < N₁` and `z < M₁`. -/
theorem table_10_1_last {N1 M1 : ℕ} {Y : Finset ℝ} {C1 : Set Ell} (hA1 : A1 N1 M1 C1) {w : Ell} (hw : w ∈ C1) {t r : ℕ}
    (h : w.F (col N1 Y t) r < 0 ∨ w.F (col N1 Y t) r = 0) : col N1 Y t < N1 ∧ r < M1 := by
  constructor
  · by_contra hc
    have := hA1 w hw (col N1 Y t) r (.inl (not_lt.1 hc))
    rcases h with h | h <;> linarith
  · by_contra hc
    have := hA1 w hw (col N1 Y t) r (.inr (by exact_mod_cast not_lt.1 hc))
    rcases h with h | h <;> linarith

end UniquePolytopes.Text
#print axioms UniquePolytopes.Text.table_10_1_last
