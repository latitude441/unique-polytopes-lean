/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Caps.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

This file has definitions only and no theorem. The setting is that of the file with the caps: cells are pairs (t, r) of residues modulo n, there are eight forced families of caps, and the family a has a kind (D, D', X or X') and a number (0, 5, 10, 18, 23, 28, 35, 45).

fce. The centre of the forced cap of the family a in the row j is the cell (3 j + number(a), j).
FV. A cell s satisfies FV if it is in the hole of no forced cap: for every family a and every row j, s is not the centre fce(a, j) plus an offset of the hole of the kind of a.
FB. A cell s satisfies FB if it is in the rim of at least one forced cap: for some family a and some row j, s is the centre fce(a, j) plus an offset of the rim of the kind of a.
gx. For a family w of vectors of R^5 with any index set, gx lists all vertices: the vectors VE_i of the first polygon, the vectors UE_j of the second polygon, the vectors of the forced caps, and the given vectors w_k. These last vectors are the general caps. The definition asks no condition of them.

There is nothing to prove in this file. The conditions on the general caps and the theorems on the polytope with these vertices are in the files that use these definitions.

=== STATEMENTS
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4.Cap

section

variable {n : ℕ} {κ : Type}

/-- the centre of a forced cap (family, row) -/
def fce (a : Fin 8 × ZMod n) : Cl n := (3 * a.2 + ((fam a.1).2 : ZMod n), a.2)

/-- the cell is in no hole of a forced cap -/
def FV (s : Cl n) : Prop := ∀ a : Fin 8 × ZMod n, ¬ InHole (fam a.1).1 (fce a) s

/-- the cell is a boundary cell of a forced cap -/
def FB (s : Cl n) : Prop := ∃ a : Fin 8 × ZMod n, InBd (fam a.1).1 (fce a) s

/-- the vertices: polygons, forced caps, general caps -/
noncomputable def gx (n : ℕ) {κ : Type} (w : κ → E5) : Vx n κ → E5
  | .inl (.inl i) => VE i
  | .inl (.inr j) => UE j
  | .inr (.inl a) => cap (fam a.1).1 (fce a)
  | .inr (.inr k) => w k

end

end PT4.Cap
