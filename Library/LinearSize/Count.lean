/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.Helpers

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE NUMBER OF VERTICES OF THE POLYTOPE OF A SYSTEM OF STEPS. For each system E of sums and square steps (`ES` of `Library/LocalStructure/Helpers.lean`, names I, sums K, square steps R) and each N, the polytopes that the engine builds from the layout `lay E N` have exactly 6 N + 659 |I| + 1435 (|K| + |R|) + 2485 vertices.
HAND PROOF. VV iota N1 M1 c = ZMod (N1 + c + 101) + ZMod (M1 + 101) + iota + C0, and C0 has 5 (N1 + M1) + 3 c + 987 elements (card_Ix0). So |VV| = 6 (N1 + M1) + 4 c + |iota| + 1189.
For lay E N: the places are the images of the injective map pl on I x Bool + (K + R) x Th, so c = 2|I| + 3(|K| + |R|); the caps are iota = (I x Th + (K + R) x Th x Bool + K) + R, so |iota| = 3|I| + 7(|K| + |R|); N1 = N + 48|I| + 96(|K| + |R|) + 196; M1 = 20 |iota| + 20.
Then |VV| = 6N + 288|I| + 576T + 1176 + 120|iota| + 120 + 8|I| + 12T + |iota| + 1189 = 6N + 659|I| + 1435T + 2485 with T = |K| + |R|.
FIDELITY. `card_VV` counts the label type of the polytope Qc. `lay_engine` is PT4.Eng.engine_Qc for the input `lay_input`, with V the label type of the polytopes; the labels of a polytope are its vertices without repetition (PU6.IsPolytope asks for convex independence), so Fintype.card V is the number of vertices. The field clause is joined with PT4.Gf.lay_field.

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
(`lay_engine`) Let E be a system of sums and square steps of the form that `Library/Universal/Lay.lean` takes, with i unknowns and t sums and square steps together, let a family of points y of a set Y list all solutions of E without repetition, inside the bounds of the layout, and let N be a natural number. Then there are one set V of exactly 6 N + 659 i + 1435 t + 2485 names and 4-polytopes Q_y on V with one face lattice, such that Q_y and Q_y' are projectively equivalent with names only for y = y', each list of points with these faces, with any names, is projectively equivalent to exactly one Q_y, and Q_y is equivalent to a polytope with coordinates in a subfield L of R if and only if all values of the solution y are in L.
-/

/-! # Linear size: count

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module PT4.Red PT4.Arith PT4.Cls
namespace PT4.Sz

section

variable {I K R : Type} [Fintype I] [Fintype K] [Fintype R] (E : PT4.Gf.ES I K R) (N : ℕ)
/-- THE ENGINE FOR A SYSTEM OF STEPS, WITH THE NUMBER OF VERTICES: for each family Y of points that lists all solutions of E without repetition -/
theorem lay_engine (h : E.Ok) {Y : Type} (val : Y → I → ℝ) (hv : ∀ y, E.Sl (val y)) (hn : ∀ y, E.Nr (val y)) (inj : Function.Injective val)
    (all : ∀ v, E.Sl v → ∃ y, val y = v) :
    ∃ (V : Type) (_ : Fintype V) (Q : Y → V → Fin 4 → ℝ), Fintype.card V = 6 * N + 659 * Fintype.card I + 1435 * (Fintype.card K + Fintype.card R) + 2485 ∧
      (∀ y, PU6.IsPolytope (Q y)) ∧
      (∀ y y', PU6.IsCombIso (Q y) (Q y') (Equiv.refl V)) ∧
      (∀ y y', PU6.IsProjIso (Q y) (Q y') (Equiv.refl V) ↔ y = y') ∧
      (∀ (y : Y) (κ : Type) [Fintype κ] (w : κ → Fin 4 → ℝ) (σ : V ≃ κ), PU6.IsCombIso (Q y) w σ → ∃! y', PU6.IsProjIso (Q y') w σ) ∧
      (∀ (y : Y) (L : Subfield ℝ), (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ) (σ : V ≃ κ),
        PU6.IsPolytope w ∧ PU6.IsProjIso (Q y) w σ ∧ ∀ v l, w v l ∈ L) ↔ ∀ i, val y i ∈ L) := by
  have inp := PT4.Gf.lay_input E N h val hv hn inj all
  obtain ⟨h1, h2, h3, h4, h5⟩ := PT4.Eng.engine_Qc inp
  let fV : Fintype (PT4.Cls.VV (PT4.Gf.Qc' I K R ⊕ R) (PT4.Gf.lay E N).N1 (PT4.Gf.lay E N).M1 (PT4.Gf.lay E N).S.card) := Fintype.ofFinite _
  refine ⟨_, fV, inp.Q, ?_, h1, h2, h3, h4, fun y L => (h5 y L).trans (PT4.Gf.lay_field E N (val y) L)⟩
  rw [mul_add 1435, ← add_assoc (6 * N + 659 * Fintype.card I), ← PT4.Lg.card_lay E N, Nat.card_eq_fintype_card]

end

end PT4.Sz
