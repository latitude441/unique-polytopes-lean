/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 8: the text after (8.4) and the statement (8.5)

## Hand proof

Let P be a polytope over a grid with (G2), (G3), (G4), let Q be a polytope with an isomorphism from the face lattice of P, and let w be the vertex of Q that belongs to a cap. Let ψ, o, α, β be the forms and the vector of Proposition 8.2.
Write w = y + y' with y in V and y' in U. The functions of w are f(α) = α(y) on E_V and g(β) = β(y') on E_U.

`second_kind`. Suppose that each open cell is in the rim of the cap. Then the function of the cap is 0 at all open cells. By (G2) the functions in F that are 0 at the open cells of two neighbouring columns x_0, x_1 are the multiples of
v_0, and v_0 does not depend on z. But the coefficient of z^2 in the cap is positive. This is a contradiction. So some open cell is not in the rim. There the form of the facet of Q is positive at w.

`cap_values` is (8.4): by (5.2) the value of the form at w is f(α_t) + g(β_r), and by the isomorphism it is 0 exactly if the cell is in the rim.

`not_constant` is (8.5). Let f be constant with the value c. The rim has open cells in three different rows, so by (8.4) g has the value -c at three of the points β_r. These are vertices of a convex polygon, and an affine function on the plane
with the same value at three vertices of a convex polygon is constant. So g has the value -c at each β_r, and f + g is 0 at each open cell. This contradicts `second_kind`. The other half is the same with rows and columns exchanged.

## Fidelity statement

Printed (Section 8):

(8.4) "f(α_t)+g(β_r)=0 at the open rim cells of w, f(α_t)+g(β_r)>0 at the other open cells."

"There is an open cell of the second kind. Indeed, the function of the cap is not 0, and the values at the open cells have the common kernel 0. So in P, and hence in Q, some facet of an open cell does not contain this vertex."

(8.5) "if the rim of a cap has open cells in three different rows and in three different columns, then its functions f and g are not constant."

Lean: the hypotheses are those of `prop_reduction` (Proposition 8.2), and the choice of ψ, o, α, β is any choice with (4.1). `Xq q σ (.inr (.inr w))` is the vector (1, vertex) of Q with the name of the cap w. `OpenC` says that a cell is open. The
decomposition w = y + y' is any decomposition with y in V and y' in U; at least one exists by Proposition 8.2. "f is constant" is: there is c with α(y) = c for all α in E_V, that is, for all linear forms α on V with α(o) = 1. In
`second_kind` the last part says that the form of the facet is positive at the vertex, so the facet does not contain it. In `not_constant` each half has only the condition that it needs: three rows for f, three columns for g.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER, WEAKER and DIFFERENT are the result of a comparison of that reading with the printed sentence.
* `cap_values` : SAME, for given cell forms and a given centre; in the paper they come from Proposition 8.2.
* `second_kind` : STRONGER: of the conditions on the grid it uses only (G2).
* `not_constant` : STRONGER: each half is stated alone. The two halves together give (8.5).
-/

namespace UniquePolytopes.Text

open Module PT4.Arith PT4.PapForm PaperU PT4.Red PT4.Red.Int

variable {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set Ell}

/-- **The text after (8.4).** Some open cell is not in the rim of the cap w, and the facet of this cell does not contain the vertex of Q that belongs to w. -/
theorem second_kind (hn : 5 ≤ n) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b)
    (hc : ∀ w ∈ CC, IsCap w) (g2 : G2 n m x z CC) {κ : Type} (q : κ → Fin 4 → ℝ) (σ : Nm n m CC ≃ κ)
    (ψ : ZMod n → ZMod m → Dual ℝ E5) (hψ : CellForms8 x z (Xq q σ) ψ) (w : CC) :
    ∃ (t : ZMod n) (r : ZMod m), OpenC x z CC t.val r.val ∧ w.1.F (x t.val) (z r.val) ≠ 0 ∧ 0 < ψ t r (Xq q σ (.inr (.inr w))) := by
  have key : ∃ (t : ZMod n) (r : ZMod m), OpenC x z CC t.val r.val ∧ ¬ Inc8 x z CC t r (.inr (.inr w) : Nm n m CC) := by
    by_contra ni
    push Not at ni
    obtain ⟨c, h⟩ := ker_v (n := n) (m := m) (CC := CC) hn hx hz g2 0 w.1.vec fun s r ok _ => by rw [fn_vec]; exact ni s r ok
    have : w.1.mu = c * 0 := congrFun h 4
    rw [mul_zero] at this
    exact (hc w.1 w.2).2.1.ne' this
  obtain ⟨t, r, ok, ni⟩ := key
  exact ⟨t, r, ok, ni, (hψ t r ok _).2 ni⟩

omit [NeZero n] [NeZero m] in
/-- **(8.4)** for a decomposition of the vertex. -/
theorem cap_values {κ : Type} (q : κ → Fin 4 → ℝ) (σ : Nm n m CC ≃ κ)
    (ψ : ZMod n → ZMod m → Dual ℝ E5) (hψ : CellForms8 x z (Xq q σ) ψ) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ)))
    (C : Centre8 x z (Xq q σ) ψ o α β) (w : CC) (y : V8 (Xq q σ)) (y' : U8 (Xq q σ)) (e : Xq q σ (.inr (.inr w)) = y + y')
    (t : ZMod n) (r : ZMod m) (ok : OpenC x z CC t.val r.val) :
    (w.1.F (x t.val) (z r.val) = 0 → α t y + β r y' = 0) ∧ (w.1.F (x t.val) (z r.val) ≠ 0 → 0 < α t y + β r y') := by
  have val : ψ t r (Xq q σ (.inr (.inr w))) = α t y + β r y' := by
    rw [e, map_add, ← C.ra t r ok, ← C.rb t r ok]; rfl
  rw [← val]
  exact hψ t r ok (.inr (.inr w))

/-- **(8.5)** If the rim of a cap has open cells in three different rows and in three different columns, then its functions f and g are not constant. -/
theorem not_constant (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (hc : ∀ w ∈ CC, IsCap w)
    (g2 : G2 n m x z CC) (g3 : G3 n m x z CC) (g4 : G4 n m x z CC) {p : Nm n m CC → Fin 4 → ℝ} (hp : IsModel n m x z CC p)
    {κ : Type} (q : κ → Fin 4 → ℝ) (hq : PU6.IsPolytope q) (σ : Nm n m CC ≃ κ) (hσ : PU6.IsCombIso p q σ)
    (ψ : ZMod n → ZMod m → Dual ℝ E5) (hψ : CellForms8 x z (Xq q σ) ψ) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ)))
    (C : Centre8 x z (Xq q σ) ψ o α β) (w : CC) (y : V8 (Xq q σ)) (y' : U8 (Xq q σ)) (e : Xq q σ (.inr (.inr w)) = y + y') :
    ((∃ (t : Fin 3 → ZMod n) (r : Fin 3 → ZMod m), Function.Injective r ∧ ∀ k, OpenC x z CC (t k).val (r k).val ∧ w.1.F (x (t k).val) (z (r k).val) = 0) →
      ¬ ∃ c : ℝ, ∀ a : Dual ℝ (V8 (Xq q σ)), a ⟨o, C.oV⟩ = 1 → a y = c) ∧
    ((∃ (t : Fin 3 → ZMod n) (r : Fin 3 → ZMod m), Function.Injective t ∧ ∀ k, OpenC x z CC (t k).val (r k).val ∧ w.1.F (x (t k).val) (z (r k).val) = 0) →
      ¬ ∃ c : ℝ, ∀ b : Dual ℝ (U8 (Xq q σ)), b ⟨o, C.oU⟩ = 1 → b y' = c) := by
  obtain ⟨P1, P2⟩ := pol8 hn hm g2 g3 g4 hp q hq σ hσ ψ hψ o α β C
  obtain ⟨F, hF⟩ := co_af hn P1 y
  obtain ⟨G, hG⟩ := co_af hm P2 y'
  obtain ⟨t0, r0, ok0, ni0, -⟩ := second_kind hn hx hz hc g2 q σ ψ hψ w
  have pos := (cap_values q σ ψ hψ o α β C w y y' e t0 r0 ok0).2 ni0
  constructor
  · rintro ⟨t, r, inj, rim⟩ ⟨c, hc'⟩
    have f1 : ∀ s, α s y = c := fun s => hc' _ (C.a1 s)
    have g1 : ∀ k, β (r k) y' = -c := fun k => by
      have := (cap_values q σ ψ hψ o α β C w y y' e _ _ (rim k).1).1 (rim k).2
      rw [f1] at this; linarith
    have a0 := g1 0; have a1 := g1 1; have a2 := g1 2
    rw [hG] at a0 a1 a2
    simp only [af] at a0 a1 a2
    obtain ⟨z1, z2⟩ := poly_nc (by omega) (co_poly hm P2) (inj.ne (by decide : (0 : Fin 3) ≠ 1)) (inj.ne (by decide : (1 : Fin 3) ≠ 2))
      (inj.ne (by decide : (0 : Fin 3) ≠ 2)) (v := G.2.1) (w := G.2.2) (by linarith) (by linarith)
    rw [f1, hG] at pos
    simp only [af, z1, z2] at pos a0
    linarith
  · rintro ⟨t, r, inj, rim⟩ ⟨c, hc'⟩
    have f1 : ∀ s, β s y' = c := fun s => hc' _ (C.b1 s)
    have g1 : ∀ k, α (t k) y = -c := fun k => by
      have := (cap_values q σ ψ hψ o α β C w y y' e _ _ (rim k).1).1 (rim k).2
      rw [f1] at this; linarith
    have a0 := g1 0; have a1 := g1 1; have a2 := g1 2
    rw [hF] at a0 a1 a2
    simp only [af] at a0 a1 a2
    obtain ⟨z1, z2⟩ := poly_nc (by omega) (co_poly hn P1) (inj.ne (by decide : (0 : Fin 3) ≠ 1)) (inj.ne (by decide : (1 : Fin 3) ≠ 2))
      (inj.ne (by decide : (0 : Fin 3) ≠ 2)) (v := F.2.1) (w := F.2.2) (by linarith) (by linarith)
    rw [f1, hF] at pos
    simp only [af, z1, z2] at pos a0
    linarith

end UniquePolytopes.Text

#print axioms UniquePolytopes.Text.second_kind
#print axioms UniquePolytopes.Text.cap_values
#print axioms UniquePolytopes.Text.not_constant
