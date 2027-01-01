/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.PaperForms.Polygon
public import Library.GridForms.Reduction

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Proposition 8.2, "Projectively unique polytopes in every dimension at least four: their number and their fields of realization".

Objects. The grid has columns at real numbers x_0 < ... < x_(n-1) and rows at z_0 < ... < z_(m-1), and CC is a set of functions w(x,z) = la (x - c)^2 + mu (z - d)^2 - rho with la, mu, rho > 0 (caps). The columns are indexed modulo n and the rows modulo m. A cell (t,r) is open if no cap is negative at (x_t, z_r); its rim caps are those with the value 0. The grid conditions are: (G2) each row and each column has at least three open cells; (G3) for each row r with 1 <= r <= m-2 there are three caps with places i_1, i_2, i_3 <= n-2, pairwise different and not neighbours modulo n, such that the four cells {i_k, i_k + 1} x {r-1, r+1} are open and in the rim of the k-th cap, and the same with rows and columns exchanged; (G4) the open cells are connected through common rows and common columns. A cap is rigid if each combination of 1, x, x^2, z, z^2 that is 0 on its rim is a multiple of it. A model p (IsModel) is a polytope in R^4 with one vertex for each column, each row and each cap, whose facets at open cells are given by the cell functions. q is a second polytope and s a combinatorial isomorphism from p to q. V and U are the spans in R x R^4 of the vectors (1, q) of the column vertices and of the row vertices. A family psi of forms is a family of cell forms (CellForms8) if at each open cell (t,r) psi_(t,r) is 0 at the vectors of the vertices of the facet and positive at all other vertices. The data o, alpha, beta are a centre (Centre8) if o is in V and in U, alpha_t is a form on V and beta_r a form on U, all with the value 1 at o, and psi_(t,r) restricts to alpha_t on V and to beta_r on U at each open cell.

pol8. The dimensions of V and U are 3 by the first part of the proposition (lemma prop_8_2_a). Each column has an open cell and each row has an open cell, by G2 (lemmas open_col and open_row). For an open cell (t,r) and a column vertex v_i we have alpha_t(v_i) = psi_(t,r)(v_i). By the sign property this is >= 0, and it is 0 if and only if v_i is a vertex of the facet of (t,r), that is i = t or i = t-1 (lemma key0). So the vectors of the columns, o and alpha have the property Pol of the convex polygons. For the rows the argument is the same.

prop_reduction. (a) is prop_8_2_a: from three domino caps in a row and G4 the spans have dimension 3 and meet in one line. The generator o0 of the line is not 0 because the dimension is 1.
The forms exist: a facet of the polytope q has a supporting form that is 0 on the facet and positive at the other vertices; choose one for each open cell and any form for the others (lemma forms8).
Restriction: the caps of G3 and the open cells of G2 give the table of the signs (lemma tabs), and the connection of the open cells (G2, G4) gives a common vector o of V and U with phi_(t,r)(o) > 0 at all open cells (lemma centre'). Take c_(t,r) = 1/phi_(t,r)(o) at open cells and c_(t,r) = 1 elsewhere. For two open cells of one column the restrictions to V of the rescaled forms are 0 at the same two neighbouring column vertices and have the value 1 at o, and these three vectors are a basis of V; so the restrictions are equal (in the file by lemma coef), and this is alpha_t. The rows give beta_r (lemma restrict8).
Now let psi, o, alpha, beta be any family of cell forms with a centre. V meets U in a line and contains o, which is not 0, so the line is span{o}. The convexity statements are Pol.convex for the two families of pol8. As V + U is the whole space, each w is y + y', and at an open cell psi_(t,r)(y + y') = alpha_t(y) + beta_r(y') by the restriction.
(c) Let gamma and gamma' be injective affine maps from R^2 onto {f(o) = 1} in the duals of V and of U with gamma(x_t, x_t^2) = alpha_t and gamma'(z_r, z_r^2) = beta_r. For y in V the function (a,b) -> gamma(a,b)(y) is affine, so alpha_t(y) is a combination of 1, x_t, x_t^2 with coefficients linear in y; for y' in U the same holds with 1, z_r, z_r^2. The sum gives a linear map G from R x R^4 to R^5 (coefficients of 1, x, x^2, z, z^2), well defined since on span{o} both ways give the constant function 1. G is a bijection because gamma and gamma' are onto. Its value function at (x_t, z_r) is psi_(t,r) at open cells. For a column vertex v_i the function depends on x alone, is of degree at most 2, and is 0 at the two columns i and i+1 whose cells contain this vertex; so it is a multiple of the standard function of this vertex, and the sign property gives a positive factor. The rows are the same. For a rigid cap whose rim cells are all open the function of G(1,q) is 0 at all rim cells, so by rigidity it is a multiple of the function of the cap, and the factor is positive by the sign property (lemma prop_8_2_c).

=== STATEMENTS
* pol8 : Let n, m >= 5, let the grid x, z with the set CC of ellipse functions satisfy G2, G3 and G4, let p be a polytope model over the grid (IsModel), q a polytope with any name type, s a combinatorial isomorphism from p to q, psi a family of forms on R x R^4 (one for each cell) with the sign property at the open cells, and o, alpha, beta a centre of psi (o in V and U; alpha_t(o) = beta_r(o) = 1; psi_(t,r) restricts to alpha_t on V and beta_r on U at open cells). Then the vectors of the column vertices in V with o and alpha have the property Pol modulo n (dim V = 3; alpha_t(o) = 1; alpha_t(v_i) >= 0, and = 0 iff t = i or t = i+1), and the vectors of the row vertices in U with o and beta have it modulo m.
  Reader verdict: FAITHFUL
* prop_reduction : Let n, m >= 5, x strictly increasing on indices below n and z below m, CC a set of ellipse functions that are caps (positive coefficients), with the grid conditions G2, G3, G4 (G1 is not assumed). Let p be any polytope over this grid (IsModel), q a polytope with any name type and s a combinatorial isomorphism from p to q. V, U are the spans of the vectors (1,q) of the column and row vertices. (a) dim V = dim U = 3 and V meets U in span{o} for some o not 0. (b) Forms with the sign property at open cells exist; for each such family phi there are factors c_(t,r) > 0, o, alpha, beta such that c phi has the sign property and restricts to alpha_t on V and beta_r on U with values 1 at o. For each family psi, o, alpha, beta of this kind: V meets U in span{o}; the alpha_t are injective, lie in {f(o) = 1}, are exactly the extreme points of their convex hull, for each s some linear function is >= 0 on them and 0 exactly at alpha_s, alpha_(s+1), and the others are strictly on one side of the line through alpha_s, alpha_(s+1); the same for beta; each w in R x R^4 is y + y' with y in V, y' in U; and psi_(t,r)(y + y') = alpha_t(y) + beta_r(y') at open cells. (c) If there are injective affine maps from R^2 onto {f(o) = 1} in the duals of V and U with (x_t, x_t^2) -> alpha_t and (z_r, z_r^2) -> beta_r for all t and r, there is a linear isomorphism G from R x R^4 to R^5 such that the function 1, x, x^2, z, z^2 with coefficients G(y) has the value psi_(t,r)(y) at (x_t, z_r) for all y and all open cells, and G sends (1,q) of each column vertex, each row vertex, and each rigid cap whose rim cells are all open to a positive multiple of the standard vector of the same name.
  Reader verdict: FAITHFUL
-/

/-!
Proposition prop:reduction of the paper (): the reduction for the polytopes over a grid.
Library parts: PT4.PapForm.prop_8_2_a (part (a) and (eq:restrict) for one choice of the forms) and PT4.PapForm.prop_8_2_c (part (c)). New here: the forms are given (only positive factors are chosen), and (eq:convex), (eq:fg).
-/

open Module PT4.Arith PT4.PapForm

namespace PaperU

section
variable {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set Ell}

/-- the vertices v_t of Q as elements of V, and u_r as elements of U -/
def vV {κ : Type} (q : κ → Fin 4 → ℝ) (σ : Nm n m CC ≃ κ) (t : ZMod n) : V8 (Xq q σ) := ⟨Xq q σ (.inl t), Submodule.subset_span ⟨t, rfl⟩⟩
def uU {κ : Type} (q : κ → Fin 4 → ℝ) (σ : Nm n m CC ≃ κ) (r : ZMod m) : U8 (Xq q σ) := ⟨Xq q σ (.inr (.inl r)), Submodule.subset_span ⟨r, rfl⟩⟩

/-- each column and each row has an open cell -/
theorem open_col (g2 : G2 n m x z CC) (t : ZMod n) : ∃ r : ZMod m, OpenC x z CC t.val r.val := by
  obtain ⟨u, -, -, hu, -⟩ := three_of (g2.2 t.val (ZMod.val_lt t))
  exact ⟨(u : ZMod m), by rw [ZMod.val_natCast_of_lt hu.1]; exact hu.2⟩
theorem open_row (g2 : G2 n m x z CC) (r : ZMod m) : ∃ t : ZMod n, OpenC x z CC t.val r.val := by
  obtain ⟨u, -, -, hu, -⟩ := three_of (g2.1 r.val (ZMod.val_lt r))
  exact ⟨(u : ZMod n), by rw [ZMod.val_natCast_of_lt hu.1]; exact hu.2⟩

/-- the restrictions alpha_t and beta_r are polar polygons -/
theorem pol8 (hn : 5 ≤ n) (hm : 5 ≤ m) (g2 : G2 n m x z CC) (g3 : G3 n m x z CC) (g4 : G4 n m x z CC) {p : Nm n m CC → Fin 4 → ℝ} (hp : IsModel n m x z CC p)
    {κ : Type} (q : κ → Fin 4 → ℝ) (hq : PU6.IsPolytope q) (σ : Nm n m CC ≃ κ) (hσ : PU6.IsCombIso p q σ)
    (ψ : ZMod n → ZMod m → Dual ℝ E5) (hψ : CellForms8 x z (Xq q σ) ψ) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ))) (C : Centre8 x z (Xq q σ) ψ o α β) :
    Pol (vV q σ) ⟨o, C.oV⟩ α ∧ Pol (uU q σ) ⟨o, C.oU⟩ β := by
  obtain ⟨dV, dU, -⟩ := prop_8_2_a hn hm g2 g3 g4 hp q hq σ hσ
  have A : ∀ t i, 0 ≤ α t (vV q σ i) ∧ (α t (vV q σ i) = 0 ↔ t = i ∨ t = i + 1) := fun t i => by
    obtain ⟨r, ok⟩ := open_col g2 t
    have e : α t (vV q σ i) = ψ t r (Xq q σ (.inl i)) := by rw [← C.ra t r ok]; rfl
    obtain ⟨h1, h2⟩ := key0.1 (hψ t r ok (.inl i))
    rw [e, h2]
    refine ⟨h1, ⟨?_, ?_⟩⟩
    · rintro (h | h); exacts [.inr (by rw [h]; ring), .inl h.symm]
    · rintro (h | h); exacts [.inr h.symm, .inl (by rw [h]; ring)]
  have B : ∀ r i, 0 ≤ β r (uU q σ i) ∧ (β r (uU q σ i) = 0 ↔ r = i ∨ r = i + 1) := fun r i => by
    obtain ⟨t, ok⟩ := open_row g2 r
    have e : β r (uU q σ i) = ψ t r (Xq q σ (.inr (.inl i))) := by rw [← C.rb t r ok]; rfl
    obtain ⟨h1, h2⟩ := key0.1 (hψ t r ok (.inr (.inl i)))
    rw [e, h2]
    refine ⟨h1, ⟨?_, ?_⟩⟩
    · rintro (h | h); exacts [.inr (by rw [h]; ring), .inl h.symm]
    · rintro (h | h); exacts [.inr h.symm, .inl (by rw [h]; ring)]
  exact ⟨⟨dV, C.a1, fun t i => (A t i).1, fun t i => (A t i).2⟩, ⟨dU, C.b1, fun t i => (B t i).1, fun t i => (B t i).2⟩⟩

/-- (eq:restrict) for given forms: positive factors, the common vector o and the restrictions -/
theorem restrict8 (hn : 5 ≤ n) (hm : 5 ≤ m) (g2 : G2 n m x z CC) (g3 : G3 n m x z CC) (g4 : G4 n m x z CC) (p : Nm n m CC → Fin 4 → ℝ)
    {κ : Type} (q : κ → Fin 4 → ℝ) (hq : PU6.IsPolytope q) (σ : Nm n m CC ≃ κ) (φ : ZMod n → ZMod m → Dual ℝ E5) (hφ : CellForms8 x z (Xq q σ) φ) :
    ∃ (c : ZMod n → ZMod m → ℝ) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ))),
      (∀ t r, 0 < c t r) ∧ CellForms8 x z (Xq q σ) (fun t r => c t r • φ t r) ∧ Centre8 x z (Xq q σ) (fun t r => c t r • φ t r) o α β := by
  classical
  have hd : finrank ℝ E5 = 5 := by simp [E5]
  obtain ⟨T1, T2⟩ := tabs hn hm g2 g3 (names p hq σ) hφ
  obtain ⟨o, oV, oU, pos, -, -⟩ := centre' hn hm hd T1 T2 (conn_of g2 g4)
  have rv : ∀ t, ∀ y ∈ V8 (Xq q σ), ∃ c : ℝ, ∀ r, OpenC x z CC t.val r.val → (φ t r o)⁻¹ * φ t r y = c := by
    intro t y hy
    obtain ⟨-, -, c, -, h1⟩ := coef hm hn hd T2 t hy
    obtain ⟨-, -, d, -, h2⟩ := coef hm hn hd T2 t oV
    refine ⟨d⁻¹ * c, fun r ok => ?_⟩
    obtain ⟨p1, e1⟩ := h1 r ok
    obtain ⟨-, e2⟩ := h2 r ok
    have p2 := pos t r ok
    have d0 : d ≠ 0 := by rintro rfl; rw [e2, zero_mul] at p2; exact lt_irrefl _ p2
    rw [e1, e2]; field_simp
  have ru : ∀ r, ∀ y ∈ U8 (Xq q σ), ∃ c : ℝ, ∀ t, OpenC x z CC t.val r.val → (φ t r o)⁻¹ * φ t r y = c := by
    intro r y hy
    obtain ⟨-, -, c, -, h1⟩ := coef hn hm hd T1 r hy
    obtain ⟨-, -, d, -, h2⟩ := coef hn hm hd T1 r oU
    refine ⟨d⁻¹ * c, fun t ok => ?_⟩
    obtain ⟨p1, e1⟩ := h1 t ok
    obtain ⟨-, e2⟩ := h2 t ok
    have p2 := pos t r ok
    have d0 : d ≠ 0 := by rintro rfl; rw [e2, zero_mul] at p2; exact lt_irrefl _ p2
    rw [e1, e2]; field_simp
  choose rt hrt using open_col (x := x) (z := z) (CC := CC) g2
  choose tr htr using open_row (x := x) (z := z) (CC := CC) g2
  let c : ZMod n → ZMod m → ℝ := fun t r => if OpenC x z CC t.val r.val then (φ t r o)⁻¹ else 1
  have cv : ∀ t r, OpenC x z CC t.val r.val → c t r = (φ t r o)⁻¹ := fun t r h => ite_eq_left h
  have c0 : ∀ t r, 0 < c t r := fun t r => by
    by_cases h : OpenC x z CC t.val r.val
    · rw [cv t r h]; exact inv_pos.2 (pos t r h)
    · show 0 < (if _ then _ else _ : ℝ); rw [ite_eq_right h]; exact one_pos
  refine ⟨c, o, fun t => ((φ t (rt t) o)⁻¹ • φ t (rt t)) ∘ₗ (V8 (Xq q σ)).subtype, fun r => ((φ (tr r) r o)⁻¹ • φ (tr r) r) ∘ₗ (U8 (Xq q σ)).subtype, c0, fun t r ok y => ?_,
    ⟨oV, oU, fun t => inv_mul_cancel₀ (pos _ _ (hrt t)).ne', fun r => inv_mul_cancel₀ (pos _ _ (htr r)).ne', fun t r ok => ?_, fun t r ok => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := hφ t r ok y
    exact ⟨fun h => by show c t r * φ t r (Xq q σ y) = 0; rw [h1 h, mul_zero], fun h => mul_pos (c0 t r) (h2 h)⟩
  · refine LinearMap.ext fun y => ?_
    obtain ⟨d, hd⟩ := rv t y y.2
    show c t r * φ t r y = _
    rw [cv t r ok]
    exact (hd r ok).trans (hd _ (hrt t)).symm
  · refine LinearMap.ext fun y => ?_
    obtain ⟨d, hd⟩ := ru r y y.2
    show c t r * φ t r y = _
    rw [cv t r ok]
    exact (hd t ok).trans (hd _ (htr r)).symm

/-- **Proposition prop:reduction.** STATEMENT IN WORDS. Let P be a polytope over the grid as in Lemma lem:model, let (G2), (G3), (G4) hold, and let Q be any polytope with an isomorphism from the face lattice of P.
(a) dim V = dim U = 3 and V meet U is a line span(o). (b) For all forms psi of the facets of Q for the open cells there are positive factors with (eq:restrict); for each such choice: (eq:convex) the points alpha_t are the vertices of a convex
n-gon in E_V, in this cyclic order, with all other points strictly on one side of each side line, and the same for the m points beta_r; (eq:fg) each w in R^5 is w_V + w_U, and psi_(t,r)(w) = alpha_t(w_V) + beta_r(w_U) for all open cells. (c) If there are affine bijections
R^2 -> E_V with (x_t, x_t^2) -> alpha_t and R^2 -> E_U with (z_r, z_r^2) -> beta_r, then there is a linear bijection G : R^5 -> F with (G y)(s) = psi_s(y) at all open cells s. It maps v_t, u_r to positive multiples of the functions with the same names, and the same for each vertex of a rigid cap with an open rim.
HAND PROOF. (a) and (eq:restrict): three dominoes in each inner row force four consecutive u_r into a space of dimension 3 (signs of three numbers), and (G4) makes the restrictions of all forms to V meet U proportional; then divide by the values at o (`plane`, `centre'`, `coef`). (eq:convex): the function alpha -> alpha(v_s) is >= 0 at all alpha_t and 0 exactly
for t = s, s+1; an element of V* is known by its values at the basis o, v_s, v_(s+1). (eq:fg): V + U = R^5 and (eq:restrict). (c): `prop_8_2_c`.
FIDELITY. `IsModel` is the conclusion (a), (b) of Lemma lem:model for P, so P is any such polytope. (G1) is not needed and not assumed. The functions of the space F are vectors (e0, e1, e2, e3, e4) in R^5 with the value `fn e x z` = e0 + e1 x + e2 x^2 + e3 z + e4 z^2. "Affine bijection to E_V" = affine map to V*, injective, with the image E_V. Nothing printed is left out. -/
theorem prop_reduction (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (hc : ∀ w ∈ CC, IsCap w)
    (g2 : G2 n m x z CC) (g3 : G3 n m x z CC) (g4 : G4 n m x z CC) {p : Nm n m CC → Fin 4 → ℝ} (hp : IsModel n m x z CC p)
    {κ : Type} (q : κ → Fin 4 → ℝ) (hq : PU6.IsPolytope q) (σ : Nm n m CC ≃ κ) (hσ : PU6.IsCombIso p q σ) :
    -- (a)
    (finrank ℝ (V8 (Xq q σ)) = 3 ∧ finrank ℝ (U8 (Xq q σ)) = 3 ∧ ∃ o : E5, o ≠ 0 ∧ V8 (Xq q σ) ⊓ U8 (Xq q σ) = Submodule.span ℝ {o}) ∧
    -- the forms of the facets exist
    (∃ ψ, CellForms8 x z (Xq q σ) ψ) ∧
    -- (b), (eq:restrict)
    (∀ φ, CellForms8 x z (Xq q σ) φ → ∃ (c : ZMod n → ZMod m → ℝ) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ))),
      (∀ t r, 0 < c t r) ∧ CellForms8 x z (Xq q σ) (fun t r => c t r • φ t r) ∧ Centre8 x z (Xq q σ) (fun t r => c t r • φ t r) o α β) ∧
    ∀ (ψ : ZMod n → ZMod m → Dual ℝ E5) (_ : CellForms8 x z (Xq q σ) ψ) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ))) (C : Centre8 x z (Xq q σ) ψ o α β),
      V8 (Xq q σ) ⊓ U8 (Xq q σ) = Submodule.span ℝ {o} ∧
      -- (b), (eq:convex)
      (ConvexGon (⟨o, C.oV⟩ : V8 (Xq q σ)) α ∧ ConvexGon (⟨o, C.oU⟩ : U8 (Xq q σ)) β) ∧
      -- (b), (eq:fg)
      ((∀ w : E5, ∃ (y : V8 (Xq q σ)) (y' : U8 (Xq q σ)), w = y + y') ∧
        ∀ (y : V8 (Xq q σ)) (y' : U8 (Xq q σ)) t r, OpenC x z CC t.val r.val → ψ t r (y + y') = α t y + β r y') ∧
      -- (c)
      ∀ (γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ (V8 (Xq q σ))) (_ : Function.Injective γ) (_ : Set.range γ = {a | a ⟨o, C.oV⟩ = 1}) (_ : ∀ t : ZMod n, γ (x t.val, x t.val ^ 2) = α t)
        (γ' : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ (U8 (Xq q σ))) (_ : Function.Injective γ') (_ : Set.range γ' = {b | b ⟨o, C.oU⟩ = 1}) (_ : ∀ r : ZMod m, γ' (z r.val, z r.val ^ 2) = β r),
        ∃ G : E5 ≃ₗ[ℝ] (Fin 5 → ℝ), (∀ y, ∀ t r, OpenC x z CC t.val r.val → fn (G y) (x t.val) (z r.val) = ψ t r y) ∧
          (∀ t : ZMod n, ∃ k : ℝ, 0 < k ∧ G (1, q (σ (.inl t))) = k • vec8 n m x z CC (.inl t)) ∧
          (∀ r : ZMod m, ∃ k : ℝ, 0 < k ∧ G (1, q (σ (.inr (.inl r)))) = k • vec8 n m x z CC (.inr (.inl r))) ∧
          ∀ w : CC, Rigid n m x z w.1 → (∀ t r, t < n → r < m → w.1.F (x t) (z r) = 0 → OpenC x z CC t r) → ∃ k : ℝ, 0 < k ∧ G (1, q (σ (.inr (.inr w)))) = k • vec8 n m x z CC (.inr (.inr w)) := by
  obtain ⟨dV, dU, ψ0, o0, α0, β0, -, C0, L0, sup⟩ := prop_8_2_a hn hm g2 g3 g4 hp q hq σ hσ
  have o00 : o0 ≠ 0 := by
    intro h
    have := C0.a1 0
    rw [show (⟨o0, C0.oV⟩ : (V8 (Xq q σ))) = 0 from Subtype.ext h, map_zero] at this
    exact zero_ne_one this
  refine ⟨⟨dV, dU, o0, o00, L0⟩, forms8 hp q σ hσ, fun φ hφ => restrict8 hn hm g2 g3 g4 p q hq σ φ hφ, fun ψ hψ o α β C => ?_⟩
  obtain ⟨P1, P2⟩ := pol8 hn hm g2 g3 g4 hp q hq σ hσ ψ hψ o α β C
  have on : o ≠ 0 := by
    intro h
    have := C.a1 0
    rw [show (⟨o, C.oV⟩ : (V8 (Xq q σ))) = 0 from Subtype.ext h, map_zero] at this
    exact zero_ne_one this
  refine ⟨?_, ⟨P1.convex hn, P2.convex hm⟩, ⟨fun w => ?_, fun y y' t r ok => ?_⟩, fun γ γi γr γt γ' γi' γr' γt' =>
    prop_8_2_c hn hm hx hz hc g2 g3 g4 hp q hq σ hσ ψ hψ o α β C γ γi γr γt γ' γi' γr' γt'⟩
  · rw [L0]
    have b : o ∈ Submodule.span ℝ {o0} := by rw [← L0]; exact ⟨C.oV, C.oU⟩
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rwa [Submodule.span_singleton_le_iff_mem]
    · rw [finrank_span_singleton on, finrank_span_singleton o00]
  · have : w ∈ (V8 (Xq q σ)) ⊔ (U8 (Xq q σ)) := by rw [sup]; trivial
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 this
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, e.symm⟩
  · rw [map_add, ← C.ra t r ok, ← C.rb t r ok]; rfl

end

end PaperU

#print axioms PaperU.prop_reduction
