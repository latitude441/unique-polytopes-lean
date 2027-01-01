/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalSystems.PrintedCaps
public import Library.PaperForms.IntegerPoints
public import Library.GridLayout.Completion
public import Library.FinitelyManyFacets.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # The theorem on completion, for the printed set C₀

The theorem `completion_printed_set` is the printed theorem on completion with the set C₀ of Section 10 as printed (`PT4.PapForm.C0`). In `PT4.PapLay.completion_printed` the set C₀ is only said to exist, and its proof uses the set `PT4.PapLay.C0`, in which the rows of the three caps D'_x of a column depend on the number of the column and not on x. Here the proof is a new one. It follows the printed proof and uses the general forms of Lemma 8.1, of Proposition 8.2 and of Proposition 9.1.

HAND PROOF. Let C be the union of the printed set C₀ and of C₁. The columns are x_0 < x_1 < ..., and the rows are 0, 1, ..., M₁ + 100.
(1) Conditions (`sysC`). By Lemma 10.3 (`PT4.PapForm.lemma_10_3`) the caps of C₀ are rigid and (G2), (G3), (G4) hold, and by (A2) also (G1). The caps of C₁ are rigid by (A3).
(2) Existence (`model_exists`, `isP_of_model`). Lemma 8.1 (`PT4.PapForm.lemma_8_1`) with the evaluations at the open cells gives P(C). No cap is a multiple of another one: a positive multiple has the same hole, and by (G1) the holes are disjoint and not empty.
(3) The integer points (`unique_of_model`). Let Q be a polytope with an isomorphism from the face lattice of P(C). Proposition 8.2 (a) gives the spaces V, U, the vector o and the forms α_x, β_z. The caps D, X, D', X' and the three level caps of C₀ are the caps that Proposition 9.1 needs, and by (G1) their rim cells are open. So there are affine bijections γ, γ' of the plane with E_V, E_U and with γ(k, k²) = α_k, γ'(k, k²) = β_k for all integers k that occur. All rows are integers.
(4) Condition (A4). Put a_x = γ⁻¹(α_x). For the vertex v_t the number α_x(v_t) is an affine function of a_x, it is ≥ 0, and it is 0 only for x = x_t, x_{t+1}. So the points a_x are the vertices of a convex polygon in the order of the columns, and a_k = (k, k²). Let w be a cap in C₁. Its vertex in Q is y + y' with y in V and y' in U. So the form of the open cell (x, z) has at this vertex the value α_x(y) + β_z(y'), an affine function of a_x plus a polynomial of degree at most 2 in z. It is 0 at the rim cells, since they are open. If it were 0 at all cells, then each open cell would be a rim cell of w, and w would be a multiple of v_0 by (G2), which is false. So (A4) gives a_y = (y, y²) for y in Y.
(5) Projective uniqueness. Now γ(x, x²) = α_x for all columns x, and Proposition 8.2 (c) gives a linear bijection from R⁵ to the space of functions that maps the vector of each vertex of Q to a positive multiple of the function with the same name. The composition with the bijection of P(C) is the projective map.
(6) A realization over L if Y ⊂ L (`real_over`). Each v_t and u_r has its coefficients in L. Let w be a cap in C. Take an L-linear map π from R to L with π(1) = 1 and apply it to the coefficients of w/λ, where λ is the coefficient of x². The new function is 0 at the rim cells, since their coordinates are in L. As w is rigid, it is a multiple of w, and the coefficient of x² is 1. So it is w/λ, and w/λ has its coefficients in L (`cap_over`). Some linear form is positive at the functions of all vertices. This is an open condition on the coefficients of the form, so there is such a form H with rational coefficients. If the coefficient of H with the number j is not 0, then H and the other four coordinates are linear coordinates on R⁵, and the points with the coordinates e_i/H(e), i ≠ j, for the functions e of the vertices are a projective image of P(C) with coordinates in L.
(7) A realization over L gives Y ⊂ L (`down_sides`). By (5) there are a linear map A and numbers k ≠ 0 such that k A(v_t) is in L⁵ for each side v_t, with k = k(t). Let P_q be the function (x - c)(x - c - 1) for c = N₁ + q, q = 0, 1, 2, 3. These are functions v_t, and P_3 = P_0 - 3 P_1 + 3 P_2. The vectors of P_0, P_1, P_2 are independent, and an equation between vectors in L⁵, with the first three independent, has coefficients in L (`coef_L`). So with the number k of P_3 the vectors k A(P_q) are in L⁵, and then k A(1), k A(x), k A(x²) are in L⁵. Let y be in Y, and let x⁻ < y < x⁺ be the neighbouring columns. The side (x - y)(x - x⁺) gives in the same way that y + x⁺ and y x⁺ are in L, and the side (x - x⁻)(x - y) gives that x⁻ + y and x⁻ y are in L. So x⁺ - x⁻ and y (x⁺ - x⁻) are in L, and y is in L.

FIDELITY. `System` is the printed definition of an arithmetic system (`PT4.PapLay.System`: N₁, M₁, Y, C₁ and (A1) to (A4)) and there is no other condition; (A5) is not used. `PT4.PapForm.C0` is the printed set: the row services, the column services with q = M₁ + 60 if N₁ - 3 ≤ x ≤ N₁ + 37 and q = M₁ if not, and the three level caps. C is the finite set with exactly the elements of C₀ and of C₁. P(C) is each family p with `IsP`: p is the list of the vertices of a polytope of dimension 4, a linear bijection maps the functions v_t, u_r and the caps to positive multiples of the vectors (1, p), and the names with the value 0 at an open cell are the vertices of a facet. Two such families are projectively equivalent (`PT4.PapLay.isP_proj`). "Projectively unique" and "realization over L" are as in `PT4.PapLay.completion_printed`: each isomorphism of the face lattice of P(C) to that of a polytope is induced by a projective map; and a realization over L is a polytope with the same face lattice and with all coordinates of the vertices in L. -/

open Module PT4.Red PT4.Arith PT4.PapLay

namespace PT4.LocSys

section
variable {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ C : Finset Ell}

/-! ## 1. The conditions for the union of the printed set and of C₁ -/

/-- the conditions of Section 8 for the set C and the grid of an arithmetic system -/
structure SysC (N1 M1 : ℕ) (Y : Finset ℝ) (C : Finset Ell) : Prop where
  caps : ∀ w ∈ (C : Set Ell), PT4.PapForm.IsCap w
  rig : ∀ w ∈ (C : Set Ell), PT4.PapForm.Rigid (nn N1 Y) (mm M1) (col N1 Y) row w
  g1 : PT4.PapForm.G1 (nn N1 Y) (mm M1) (col N1 Y) row (C : Set Ell)
  g2 : PT4.PapForm.G2 (nn N1 Y) (mm M1) (col N1 Y) row (C : Set Ell)
  g3 : PT4.PapForm.G3 (nn N1 Y) (mm M1) (col N1 Y) row (C : Set Ell)
  g4 : PT4.PapForm.G4 (nn N1 Y) (mm M1) (col N1 Y) row (C : Set Ell)

/-- The union C of the printed set C₀ and of C₁ satisfies (G1) to (G4), and all its caps are rigid. HAND PROOF. (1) of the heading. -/
theorem sysC (hs : System N1 M1 Y C₁) (hC : ∀ w, w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁) : SysC N1 M1 Y C := by
  have eC : (C : Set Ell) = PT4.PapForm.C0 N1 M1 Y ∪ (C₁ : Set Ell) := Set.ext hC
  obtain ⟨a, -, -, -, -, -, g2, g3, g4, g1⟩ := PT4.PapForm.lemma_10_3 (dat_of hs) hs.A1
  have g1 := g1 ⟨fun w hw => by
      obtain ⟨t, ht, r, hr, h⟩ := hs.A2hole w hw
      exact ⟨t, r, ht, hr, h⟩, fun w hw w' hw' ne t r ht hr => hs.A2disj w hw w' hw' ne t ht r hr, fun w hw w' hw' t r ht hr h => hs.A2rim w hw w' hw' t ht r hr h.1 h.2⟩
  rw [← eC] at g1 g2 g3 g4
  refine ⟨fun w hw => ?_, fun w hw => ?_, g1, g2, g3, g4⟩
  · rcases (hC w).1 hw with h | h
    · exact (a.2 w h).1
    · exact hs.caps w h
  · rcases (hC w).1 hw with h | h
    · exact (a.2 w h).2
    · intro e he
      obtain ⟨k, hk⟩ := hs.A3 w h e fun t ht r hr h0 => he t r ht hr h0
      refine ⟨k, ev_inj fun y s => ?_⟩
      rw [hk, ← ev_cap]; simp only [ev, Pi.smul_apply, smul_eq_mul]; ring

/-- the number of the columns is at least 5 -/
theorem nn5 : 5 ≤ nn N1 Y := by simp only [nn]; omega
/-- the number of the rows is at least 5 -/
theorem mm5 : 5 ≤ mm M1 := by simp only [mm]; omega

/-- the rows are increasing -/
theorem row_lt (a b : ℕ) (h : a < b) (_ : b < mm M1) : row a < row b := by simp only [row]; exact_mod_cast h

/-! ## 2. The polytope exists -/

/-- The polytope of Lemma 8.1 exists for the set C. HAND PROOF. (2) of the heading. -/
theorem model_exists (hg : PT4.Arith.Good N1 Y) (P : SysC N1 M1 Y C) : ∃ p, PT4.PapForm.IsModel (nn N1 Y) (mm M1) (col N1 Y) row (C : Set Ell) p := by
  have hx : ∀ a b, a < b → b < nn N1 Y → col N1 Y a < col N1 Y b := fun a b h h' => col_mono hg h h'
  obtain ⟨p, h, -, -⟩ := PT4.PapForm.lemma_8_1 (n := nn N1 Y) (m := mm M1) (x := col N1 Y) (z := row) (CC := (C : Set Ell)) nn5 mm5 hx row_lt C.finite_toSet P.caps P.g2
    (fun w hw w' hw' ne k e => by
      obtain ⟨t, r, ht, hr, neg⟩ := P.g1.1 w hw
      have v : w'.F (col N1 Y t) (row r) = k * w.F (col N1 Y t) (row r) := by
        rw [← ev_cap, ← ev_cap, e]; simp only [ev, Pi.smul_apply, smul_eq_mul]; ring
      have la : w'.la = k * w.la := congrFun e 2
      have k0 : 0 < k := by
        have a := (P.caps w hw).1; have b := (P.caps w' hw').1
        rw [la] at b; exact (pos_iff_pos_of_mul_pos b).2 a
      exact P.g1.2.1 w hw w' hw' ne t r ht hr ⟨neg, by rw [v]; exact mul_neg_of_pos_of_neg k0 neg⟩)
    {ψ | ∃ t r, t < nn N1 Y ∧ r < mm M1 ∧ PT4.PapForm.OpenC (col N1 Y) row (C : Set Ell) t r ∧ ψ = TL (pt (col N1 Y t)) (pt (row r))}
    (((Set.finite_lt_nat (nn N1 Y)).prod (Set.finite_lt_nat (mm M1))).image (fun q : ℕ × ℕ => TL (pt (col N1 Y q.1)) (pt (row q.2))) |>.subset (by
      rintro ψ ⟨t, r, ht, hr, -, rfl⟩; exact ⟨(t, r), ⟨ht, hr⟩, rfl⟩))
    (fun t r ht hr o => ⟨_, ⟨t, r, ht, hr, o, rfl⟩, fun e => by rw [PT4.PapForm.fn_T]; rfl⟩)
    (by
      rintro ψ ⟨t, r, ht, hr, o, rfl⟩ y
      have o' : PT4.PapForm.OpenC (col N1 Y) row (C : Set Ell) ((t : ZMod (nn N1 Y))).val ((r : ZMod (mm M1))).val := by rw [PT4.Arith.vt ht, PT4.Arith.vr hr]; exact o
      have := (PT4.PapForm.val8 nn5 mm5 hx row_lt _ _ o' y).1
      rw [PT4.Arith.vt ht, PT4.Arith.vr hr, PT4.PapForm.fn_T] at this
      exact this)
    (fun w hw e he => P.rig w hw e fun t r ht hr z => by
      have := he _ ⟨t, r, ht, hr, P.g1.2.2 w hw t r ht hr z, rfl⟩ (by show T _ _ w.vec = 0; rw [T_vec]; exact z)
      rw [PT4.PapForm.fn_T]; exact this)
  exact ⟨p, h⟩

/-- The vector of coefficients of a name belongs to the printed function v_t, u_r or the cap. HAND PROOF. Expand the products (x - x_t)(x - x_(t+1)) and (x - x_0)(x_(n-1) - x). -/
theorem fun_vec8 (i : Name (nn N1 Y) (mm M1) C) (y s : ℝ) : ev (PT4.PapForm.vec8 (nn N1 Y) (mm M1) (col N1 Y) row (C : Set Ell) i) y s = fun_ (nn N1 Y) (mm M1) (col N1 Y) row C i y s := by
  have side : ∀ (n : ℕ) (f : ℕ → ℝ) (t : ℕ), t < n → ∀ y : ℝ, PT4.Arith.side n f t 0 + PT4.Arith.side n f t 1 * y + PT4.Arith.side n f t 2 * y ^ 2 = vfun n f t y := by
    intro n f t ht y
    by_cases h : t + 1 < n
    · simp only [PT4.Arith.side, vfun, h, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
    · have e : n - 1 = t := by omega
      simp only [PT4.Arith.side, vfun, h, ite_false, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  rcases i with t | r | w
  · show ev (PT4.PapForm.vec8 (nn N1 Y) (mm M1) (col N1 Y) row (C : Set Ell) (.inl (t : ZMod (nn N1 Y)))) y s = vfun _ _ _ _
    rw [← side _ _ _ t.isLt]
    have e : (ZMod.val (n := nn N1 Y) t) = (t : ℕ) := rfl
    simp only [ev, PT4.PapForm.vec8, e, Matrix.cons_val]; ring
  · show ev (PT4.PapForm.vec8 (nn N1 Y) (mm M1) (col N1 Y) row (C : Set Ell) (.inr (.inl (r : ZMod (mm M1))))) y s = vfun _ _ _ _
    rw [← side _ _ _ r.isLt]
    have e : (ZMod.val (n := mm M1) r) = (r : ℕ) := rfl
    simp only [ev, PT4.PapForm.vec8, e, Matrix.cons_val]; ring
  · exact ev_cap w.1 y s

/-- A polytope as in Lemma 8.1 is P(C) in the sense of `IsP`. HAND PROOF. The names and the functions are the same. A face that contains the vertices of an open cell is the face of the cell or the whole polytope (`PT4.PapLay.cell_max`). -/
theorem isP_of_model (hg : PT4.Arith.Good N1 Y) {p : Name (nn N1 Y) (mm M1) C → Fin 4 → ℝ} (hp : PT4.PapForm.IsModel (nn N1 Y) (mm M1) (col N1 Y) row (C : Set Ell) p) :
    IsP (nn N1 Y) (mm M1) (col N1 Y) row C p := by
  obtain ⟨h1, ⟨Θ, l, h2⟩, h3⟩ := hp
  have hx : ∀ a b, a < b → b < nn N1 Y → col N1 Y a < col N1 Y b := fun a b h h' => col_mono hg h h'
  have hb : ∃ Θ : (Fin 5 → ℝ) ≃ₗ[ℝ] (ℝ × (Fin 4 → ℝ)), ∀ i, ∃ e : Fin 5 → ℝ, (∀ y s, ev e y s = fun_ (nn N1 Y) (mm M1) (col N1 Y) row C i y s) ∧ ∃ k : ℝ, 0 < k ∧ Θ e = k • ((1 : ℝ), p i) :=
    ⟨Θ, fun i => ⟨_, fun_vec8 i, l i, (h2 i).1, (h2 i).2⟩⟩
  refine ⟨h1, hb, fun t ht r hr o => ⟨?_, ?_, fun Z' hZ' sub => cell_max (by have := nn5 (N1 := N1) (Y := Y); omega) (by have := mm5 (M1 := M1); omega) hx row_lt hb ht hr hZ' sub⟩⟩
  · have o' : PT4.PapForm.OpenC (col N1 Y) row (C : Set Ell) ((t : ZMod (nn N1 Y))).val ((r : ZMod (mm M1))).val := by
      rw [PT4.Arith.vt ht, PT4.Arith.vr hr]; exact fun w hw => not_lt.2 (o w hw)
    obtain ⟨a, b⟩ := h3 (t : ZMod (nn N1 Y)) (r : ZMod (mm M1)) o'
    have e : {i : Name (nn N1 Y) (mm M1) C | fun_ (nn N1 Y) (mm M1) (col N1 Y) row C i (col N1 Y t) (row r) = 0} = {y | PT4.PapForm.Inc8 (col N1 Y) row (C : Set Ell) (t : ZMod (nn N1 Y)) (r : ZMod (mm M1)) y} := Set.ext fun i => by
      have := (a i).2
      rw [PT4.Arith.vt ht, PT4.Arith.vr hr] at this
      show fun_ _ _ _ _ _ i _ _ = 0 ↔ _
      rw [← fun_vec8]; exact this
    rw [e]; exact b.1
  · obtain ⟨i, hi⟩ := v_off (n := nn N1 Y) (by have := nn5 (N1 := N1) (Y := Y); omega) hx ht
    intro h
    have : (Sum.inl i : Name (nn N1 Y) (mm M1) C) ∈ {i | fun_ (nn N1 Y) (mm M1) (col N1 Y) row C i (col N1 Y t) (row r) = 0} := by rw [h]; trivial
    exact hi this

/-! ## 3. The caps of Proposition 9.1 -/

/-- a cap of C with integer rim cells in the grid has the property `HasCap` of Proposition 9.1. HAND PROOF. By (G1) the rim cells are open. -/
theorem hasCap_of (hg : PT4.Arith.Good N1 Y) (P : SysC N1 M1 Y C) {w : Ell} (hw : w ∈ C) {f : ℝ → ℝ → ℝ} (hf : ∀ a b, w.F a b = f a b) {R : List (ℝ × ℝ)} (S : List (ℤ × ℤ))
    (hR : R = S.map fun s => ((s.1 : ℝ), (s.2 : ℝ))) (hS : ∀ s ∈ S, (0 ≤ s.1 ∧ s.1 ≤ N1 + 100 ∧ 0 ≤ s.2 ∧ s.2 ≤ M1 + 100) ∧ f (s.1 : ℝ) (s.2 : ℝ) = 0) :
    PaperU.HasCap (nn N1 Y) (mm M1) (col N1 Y) row (C : Set Ell) f R := by
  refine ⟨⟨w, hw, hf⟩, fun p hp => ?_⟩
  rw [hR] at hp
  obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hp
  obtain ⟨⟨h1, h2, h3, h4⟩, h0⟩ := hS s hs
  obtain ⟨a, ea⟩ := Int.eq_ofNat_of_zero_le h1
  obtain ⟨b, eb⟩ := Int.eq_ofNat_of_zero_le h3
  obtain ⟨t, ht, e⟩ := PT4.PapForm.ex_col hg a (by omega)
  have e1 : col N1 Y t = (s.1 : ℝ) := by rw [e, ea]; simp
  have e2 : row b = (s.2 : ℝ) := by rw [eb]; simp [row]
  have hb : b < mm M1 := by simp only [mm]; omega
  exact ⟨t, b, ht, hb, e1, e2, P.g1.2.2 w hw t b ht hb (by rw [hf, e1, e2]; exact h0)⟩

/-! ## 4. Projective uniqueness -/

open PaperU in
/-- The polytope of Lemma 8.1 for the printed set C₀ and an arithmetic system is projectively unique. HAND PROOF. (3), (4), (5) of the heading. -/
theorem unique_of_model (hs : System N1 M1 Y C₁) (hC : ∀ w, w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁) {p : PT4.PapForm.Nm (nn N1 Y) (mm M1) (C : Set Ell) → Fin 4 → ℝ}
    (hp : PT4.PapForm.IsModel (nn N1 Y) (mm M1) (col N1 Y) row (C : Set Ell) p) : PU6.ProjectivelyUnique p := by
  intro κ _ q hq σ hσ
  have hg : PT4.Arith.Good N1 Y := hs.hY
  have P := sysC hs hC
  have hn : 5 ≤ nn N1 Y := nn5
  have hm : 5 ≤ mm M1 := mm5
  have hx : ∀ a b, a < b → b < nn N1 Y → col N1 Y a < col N1 Y b := fun a b h h' => col_mono hg h h'
  have hz : ∀ a b, a < b → b < mm M1 → row a < row b := row_lt
  have inC : ∀ c : Ix0, c.Ok N1 M1 Y.card → PT4.PapForm.capP N1 M1 Y c ∈ C := fun c o => (hC _).2 (Or.inl ((PT4.PapForm.mem_C0 hg hs.hN _).2 ⟨c, o, rfl⟩))
  obtain ⟨-, -, ψ, o, α, β, hψ, Ce, -, sup⟩ := PT4.PapForm.prop_8_2_a hn hm P.g2 P.g3 P.g4 hp q hq σ hσ
  -- the integer points
  obtain ⟨⟨γ, γi, γr, γk⟩, γ', γi', γr', γk'⟩ := PaperU.prop_integer hn hm hx hz P.caps P.g2 P.g3 P.g4 hp q hq σ hσ ψ hψ o α β Ce (N := (N1 : ℤ) + 100) (M := (M1 : ℤ) + 100)
    (fun k h0 h1 => by
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      obtain ⟨t, ht, e⟩ := PT4.PapForm.ex_col hg n (by omega)
      exact ⟨t, ht, by rw [e]; simp⟩)
    (fun k h0 h1 => by
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h0
      exact ⟨n, by simp only [mm]; omega, by simp [row]⟩)
    (fun i h1 h2 => by
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
      have hP := PC_spec N1 M1 n
      obtain ⟨a, ha⟩ : ∃ a, a = PC N1 M1 n + 15 + 3 * (n % 3) := ⟨_, rfl⟩
      refine ⟨((a : ℤ) : ℝ), hasCap_of hg P (inC (.cD n) (by simp only [Ix0.Ok]; omega)) (fun x z => by simp only [PT4.PapForm.capP, cap0, ← ha, eD, Ell.F, fD]; push_cast; ring)
        [((n : ℤ), (a : ℤ) + 1), ((n : ℤ), (a : ℤ) - 1), ((n : ℤ) + 1, (a : ℤ) + 1), ((n : ℤ) + 1, (a : ℤ) - 1), ((n : ℤ) - 1, (a : ℤ)), ((n : ℤ) + 2, (a : ℤ))] (by simp [cD]) ?_⟩
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by dsimp only; omega, by simp only [fD]; push_cast; ring⟩)
    (fun i h1 h2 => by
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
      have hP := PC_spec N1 M1 n
      obtain ⟨a, ha⟩ : ∃ a, a = PC N1 M1 n + 24 + 3 * (n % 4) := ⟨_, rfl⟩
      refine ⟨((a : ℤ) : ℝ), hasCap_of hg P (inC (.cX n) (by simp only [Ix0.Ok]; omega)) (fun x z => by simp only [PT4.PapForm.capP, cap0, ← ha, eX, Ell.F, fX]; push_cast; ring)
        [((n : ℤ) + 1, (a : ℤ) + 1), ((n : ℤ) + 1, (a : ℤ) - 1), ((n : ℤ) - 1, (a : ℤ) + 1), ((n : ℤ) - 1, (a : ℤ) - 1), ((n : ℤ) + 2, (a : ℤ)), ((n : ℤ) - 2, (a : ℤ))] (by simp [cX]) ?_⟩
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by dsimp only; omega, by simp only [fX]; push_cast; ring⟩)
    (fun j h1 h2 => by
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
      have hP := PR_spec N1 M1 n
      obtain ⟨a, ha⟩ : ∃ a, a = PR N1 M1 n + 15 + 3 * (n % 3) := ⟨_, rfl⟩
      refine ⟨((a : ℤ) : ℝ), hasCap_of hg P (inC (.rD n) (by simp only [Ix0.Ok]; omega)) (fun x z => by simp only [PT4.PapForm.capP, cap0, ← ha, eD', Ell.F, fD']; push_cast; ring)
        [((a : ℤ) + 1, (n : ℤ)), ((a : ℤ) - 1, (n : ℤ)), ((a : ℤ) + 1, (n : ℤ) + 1), ((a : ℤ) - 1, (n : ℤ) + 1), ((a : ℤ), (n : ℤ) - 1), ((a : ℤ), (n : ℤ) + 2)] (by simp [cD']) ?_⟩
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by dsimp only; omega, by simp only [fD']; push_cast; ring⟩)
    (fun j h1 h2 => by
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ j)
      have hP := PR_spec N1 M1 n
      obtain ⟨a, ha⟩ : ∃ a, a = PR N1 M1 n + 24 + 3 * (n % 4) := ⟨_, rfl⟩
      refine ⟨((a : ℤ) : ℝ), hasCap_of hg P (inC (.rX n) (by simp only [Ix0.Ok]; omega)) (fun x z => by simp only [PT4.PapForm.capP, cap0, ← ha, eX', Ell.F, fX']; push_cast; ring)
        [((a : ℤ) + 1, (n : ℤ) + 1), ((a : ℤ) + 1, (n : ℤ) - 1), ((a : ℤ) - 1, (n : ℤ) + 1), ((a : ℤ) - 1, (n : ℤ) - 1), ((a : ℤ), (n : ℤ) + 2), ((a : ℤ), (n : ℤ) - 2)] (by simp [cX']) ?_⟩
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by dsimp only; omega, by simp only [fX']; push_cast; ring⟩)
    (c := (N1 : ℤ) + 40) (d := (N1 : ℤ) + 48) (c' := (M1 : ℤ) + 45) (e := (N1 : ℤ) + 47) (e' := (M1 : ℤ) + 56) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by
      obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (N1 : ℤ) + 40 := ⟨_, rfl⟩
      obtain ⟨c', hc'⟩ : ∃ c' : ℤ, c' = (M1 : ℤ) + 45 := ⟨_, rfl⟩
      rw [← hc, ← hc']
      refine hasCap_of hg P (inC .L1 trivial) (fun x z => by simp only [PT4.PapForm.capP, cap0, Ell.F, fL1, hc, hc']; push_cast; ring)
        [(c, c' + 8), (c, c' - 8), (c + 1, c' + 7), (c + 1, c' - 7), (c - 1, c' + 7), (c - 1, c' - 7), (c + 2, c' + 2), (c + 2, c' - 2), (c - 2, c' + 2), (c - 2, c' - 2)] (by simp [cL1]) ?_
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by dsimp only; omega, by simp only [fL1]; push_cast; ring⟩)
    (by
      obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (N1 : ℤ) + 48 := ⟨_, rfl⟩
      obtain ⟨c', hc'⟩ : ∃ c' : ℤ, c' = (M1 : ℤ) + 45 := ⟨_, rfl⟩
      rw [← hc, ← hc']
      refine hasCap_of hg P (inC .L2 trivial) (fun x z => by simp only [PT4.PapForm.capP, cap0, Ell.F, fL2, hc, hc']; push_cast; ring)
        [(c, c' + 8), (c, c' - 8), (c + 2, c' + 7), (c + 2, c' - 7), (c - 2, c' + 7), (c - 2, c' - 7), (c + 4, c' + 2), (c + 4, c' - 2), (c - 4, c' + 2), (c - 4, c' - 2)] (by simp [cL2]) ?_
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by dsimp only; omega, by simp only [fL2]; push_cast; ring⟩)
    (by
      obtain ⟨c, hc⟩ : ∃ c : ℤ, c = (N1 : ℤ) + 47 := ⟨_, rfl⟩
      obtain ⟨c', hc'⟩ : ∃ c' : ℤ, c' = (M1 : ℤ) + 56 := ⟨_, rfl⟩
      rw [← hc, ← hc']
      refine hasCap_of hg P (inC .L3 trivial) (fun x z => by simp only [PT4.PapForm.capP, cap0, Ell.F, fL3, hc, hc']; push_cast; ring)
        [(c + 8, c'), (c - 8, c'), (c + 7, c' + 1), (c + 7, c' - 1), (c - 7, c' + 1), (c - 7, c' - 1), (c + 2, c' + 2), (c + 2, c' - 2), (c - 2, c' + 2), (c - 2, c' - 2)] (by simp [cL3]) ?_
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨by dsimp only; omega, by simp only [fL3]; push_cast; ring⟩)
  -- the points a_x
  have pre : ∀ t : ZMod (nn N1 Y), ∃ b : ℝ × ℝ, γ b = α t := fun t => by
    have : α t ∈ Set.range γ := by rw [γr]; exact Ce.a1 t
    exact this
  choose b hb using pre
  have bv : ∀ t y, α t y = PT4.PapForm.Lam γ y 0 + PT4.PapForm.Lam γ y 1 * (b t).1 + PT4.PapForm.Lam γ y 2 * (b t).2 := fun t y => by
    have := PT4.PapForm.lam_val γ y (b t).1 (b t).2
    rw [Prod.mk.eta, hb t] at this
    rw [this]; ring
  obtain ⟨P1, -⟩ := PaperU.pol8 hn hm P.g2 P.g3 P.g4 hp q hq σ hσ ψ hψ o α β Ce
  have pb : PT4.Red.Poly b := fun i => ⟨_, _, _, fun t => by rw [← bv t (vV q σ i)]; exact ⟨P1.pos t i, P1.zer t i⟩⟩
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ × ℝ, ∀ t < nn N1 Y, A (col N1 Y t) = b (t : ZMod (nn N1 Y)) := by
    classical
    refine ⟨fun y => if h : ∃ t, t < nn N1 Y ∧ col N1 Y t = y then b ((h.choose : ℕ) : ZMod (nn N1 Y)) else 0, fun t ht => ?_⟩
    have h : ∃ s, s < nn N1 Y ∧ col N1 Y s = col N1 Y t := ⟨t, ht, rfl⟩
    have e : h.choose = t := by
      by_contra ne
      exact PT4.PapForm.inj_of hx h.choose_spec.1 ht ne h.choose_spec.2
    show (if h : ∃ s, s < nn N1 Y ∧ col N1 Y s = col N1 Y t then b ((h.choose : ℕ) : ZMod (nn N1 Y)) else 0) = _
    rw [dite_eq_left h, e]
  have aint : ∀ k : ℕ, k ≤ N1 + 100 → A k = ((k : ℝ), (k : ℝ) ^ 2) := fun k hk => by
    obtain ⟨t, ht, e⟩ := PT4.PapForm.ex_col hg k hk
    have e1 : A k = b (t : ZMod (nn N1 Y)) := by rw [← hA t ht, e]
    rw [e1]
    apply γi
    rw [hb]
    have := γk (k : ℤ) (t : ZMod (nn N1 Y)) (by omega) (by omega) (by rw [PT4.Arith.vt ht, e]; simp)
    rw [Int.cast_natCast] at this
    exact this.symm
  have rint : ∀ r : ZMod (mm M1), γ' (row r.val, row r.val ^ 2) = β r := fun r => by
    have h := ZMod.val_lt r
    have := γk' (r.val : ℤ) r (by omega) (by simp only [mm] at h; omega) (by simp [row])
    rw [Int.cast_natCast] at this
    exact this
  -- the two functions of the vertex of a cap
  have fits : ∀ w (hw : w ∈ C), Fits (nn N1 Y) (mm M1) (col N1 Y) row A w := fun w hw => by
    let W : PT4.PapForm.E5 := PT4.PapForm.Xq q σ (.inr (.inr ⟨w, hw⟩))
    have : W ∈ PT4.PapForm.V8 (PT4.PapForm.Xq q σ) ⊔ PT4.PapForm.U8 (PT4.PapForm.Xq q σ) := by rw [sup]; trivial
    obtain ⟨y1, h1, y2, h2, e⟩ := Submodule.mem_sup.1 this
    have val : ∀ t < nn N1 Y, ∀ r < mm M1, PT4.PapForm.OpenC (col N1 Y) row (C : Set Ell) t r → PT4.Arith.aff (PT4.PapForm.Lam γ ⟨y1, h1⟩) (A (col N1 Y t)) +
        (PT4.PapForm.Lam γ' ⟨y2, h2⟩ 0 + PT4.PapForm.Lam γ' ⟨y2, h2⟩ 1 * row r + PT4.PapForm.Lam γ' ⟨y2, h2⟩ 2 * row r ^ 2) = ψ t r W := fun t ht r hr ok => by
      have ok' : PT4.PapForm.OpenC (col N1 Y) row (C : Set Ell) ((t : ZMod (nn N1 Y))).val ((r : ZMod (mm M1))).val := by rw [PT4.Arith.vt ht, PT4.Arith.vr hr]; exact ok
      have a1 : ψ t r y1 = α t ⟨y1, h1⟩ := by rw [← Ce.ra _ _ ok']; rfl
      have a2 : ψ t r y2 = β r ⟨y2, h2⟩ := by rw [← Ce.rb _ _ ok']; rfl
      rw [← e, map_add, a1, a2, bv, ← rint, PT4.PapForm.lam_val, PT4.Arith.vr hr, hA t ht]
      simp only [PT4.Arith.aff]; ring
    have inc : ∀ t < nn N1 Y, ∀ r < mm M1, PT4.PapForm.OpenC (col N1 Y) row (C : Set Ell) t r → (w.F (col N1 Y t) (row r) = 0 → ψ t r W = 0) ∧ (ψ t r W = 0 → w.F (col N1 Y t) (row r) = 0) := fun t ht r hr ok => by
      have ok' : PT4.PapForm.OpenC (col N1 Y) row (C : Set Ell) ((t : ZMod (nn N1 Y))).val ((r : ZMod (mm M1))).val := by rw [PT4.Arith.vt ht, PT4.Arith.vr hr]; exact ok
      obtain ⟨u1, u2⟩ := hψ _ _ ok' (.inr (.inr ⟨w, hw⟩))
      have ie : PT4.PapForm.Inc8 (col N1 Y) row (C : Set Ell) (t : ZMod (nn N1 Y)) (r : ZMod (mm M1)) (.inr (.inr ⟨w, hw⟩)) ↔ w.F (col N1 Y t) (row r) = 0 := by
        show w.F _ _ = 0 ↔ _
        rw [PT4.Arith.vt ht, PT4.Arith.vr hr]
      refine ⟨fun h => u1 (ie.2 h), fun h => ie.1 ?_⟩
      by_contra ni
      exact (u2 ni).ne' h
    refine ⟨PT4.PapForm.Lam γ ⟨y1, h1⟩, PT4.PapForm.Lam γ' ⟨y2, h2⟩, fun t ht r hr h0 => ?_, ?_⟩
    · have ok := P.g1.2.2 w hw t r ht hr h0
      rw [val t ht r hr ok]; exact (inc t ht r hr ok).1 h0
    · by_contra no
      push Not at no
      obtain ⟨c, h⟩ := PT4.PapForm.ker_v (n := nn N1 Y) (m := mm M1) (CC := (C : Set Ell)) hn hx hz P.g2 0 w.vec fun s r ok _ => by
        have hs := ZMod.val_lt s
        have hr := ZMod.val_lt r
        rw [PT4.PapForm.fn_vec]
        exact (inc _ hs _ hr ok).2 (by rw [← val _ hs _ hr ok]; exact no _ hs _ hr)
      have : w.mu = c * 0 := congrFun h 4
      rw [mul_zero] at this
      exact (P.caps w hw).2.1.ne' this
  -- condition (A4)
  have H := hs.A4 A (by
      intro t ht
      obtain ⟨u, v, w, H⟩ := polygon_of_Poly pb t ht
      refine ⟨u, v, w, fun s hs' => ?_⟩
      have := H s hs'
      simp only [hA s hs']
      exact this) aint fun w hw => fits w ((hC w).2 (Or.inr hw))
  have γt : ∀ t : ZMod (nn N1 Y), γ (col N1 Y t.val, col N1 Y t.val ^ 2) = α t := fun t => by
    have ht := ZMod.val_lt t
    rw [← hb t]
    congr 1
    have e : A (col N1 Y t.val) = b t := by rw [hA _ ht, ZMod.natCast_zmod_val]
    rw [← e]
    rcases col_mem hg ht with h | ⟨k, hk, h⟩
    · exact (H _ h).symm
    · rw [h]; exact (aint k hk).symm
  -- the projective map
  obtain ⟨G, -, G1, G2, G3⟩ := PT4.PapForm.prop_8_2_c hn hm hx hz P.caps P.g2 P.g3 P.g4 hp q hq σ hσ ψ hψ o α β Ce γ γi γr γt γ' γi' γr' rint
  have GG : ∀ y : PT4.PapForm.Nm (nn N1 Y) (mm M1) (C : Set Ell), ∃ k : ℝ, 0 < k ∧ G (1, q (σ y)) = k • PT4.PapForm.vec8 (nn N1 Y) (mm M1) (col N1 Y) row (C : Set Ell) y := by
    rintro (t | r | w)
    · exact G1 t
    · exact G2 r
    · exact G3 w (P.rig w.1 w.2) (P.g1.2.2 w.1 w.2)
  choose k hk using GG
  obtain ⟨-, ⟨Θ, l, hl⟩, -⟩ := hp
  refine ⟨(G.trans Θ).symm, fun y => (k y * l y)⁻¹, fun y => ⟨inv_pos.2 (mul_pos (hk y).1 (hl y).1), ?_⟩⟩
  rw [LinearEquiv.symm_apply_eq, map_smul, LinearEquiv.trans_apply, (hk y).2, map_smul, (hl y).2, smul_smul, smul_smul]
  show _ = ((k y * l y)⁻¹ * k y * l y) • _
  rw [mul_assoc, inv_mul_cancel₀ (mul_pos (hk y).1 (hl y).1).ne', one_smul]

/-! ## 5. A realization over L -/

/-- A rigid cap of the grid has a positive multiple with coefficients in L, if all numbers of Y are in L. HAND PROOF. (6) of the heading: an L-linear map π from R to L with π(1) = 1, applied to the coefficients of w/λ. -/
theorem cap_over (hg : PT4.Arith.Good N1 Y) (L : Subfield ℝ) (hL : ∀ y ∈ Y, y ∈ L) {w : Ell} (hw : PT4.PapForm.IsCap w) (hr : PT4.PapForm.Rigid (nn N1 Y) (mm M1) (col N1 Y) row w) :
    ∃ c : ℝ, 0 < c ∧ ∀ j, c * w.vec j ∈ L := by
  obtain ⟨π, p1, p2, p3, p4⟩ := proj_L L
  obtain ⟨k, hk⟩ := hr (fun j => π (w.vec j / w.la)) fun t r ht _ h => by
    have xL : col N1 Y t ∈ L := by
      rcases col_mem hg ht with h | ⟨k, _, h⟩
      · exact hL _ h
      · rw [h]; exact natCast_mem L k
    have zL : row r ∈ L := natCast_mem L r
    have e : π (w.F (col N1 Y t) (row r) / w.la) = PT4.PapForm.fn (fun j => π (w.vec j / w.la)) (col N1 Y t) (row r) := by
      rw [← PT4.PapForm.fn_vec]
      simp only [PT4.PapForm.fn]
      rw [show (w.vec 0 + w.vec 1 * col N1 Y t + w.vec 2 * col N1 Y t ^ 2 + w.vec 3 * row r + w.vec 4 * row r ^ 2) / w.la = w.vec 0 / w.la + w.vec 1 / w.la * col N1 Y t + w.vec 2 / w.la * col N1 Y t ^ 2 +
        w.vec 3 / w.la * row r + w.vec 4 / w.la * row r ^ 2 by ring]
      rw [p3, p3, p3, p3, p4 _ xL, p4 _ (L.pow_mem xL 2), p4 _ zL, p4 _ (L.pow_mem zL 2)]
    rw [← e, h, zero_div]; exact p2 0 L.zero_mem
  have k1 : 1 = k * w.la := by
    have := congrFun hk 2
    have e : w.vec 2 = w.la := rfl
    simp only [Pi.smul_apply, smul_eq_mul, e] at this
    rw [div_self hw.1.ne', p2 1 L.one_mem] at this
    exact this
  refine ⟨k, pos_of_mul_pos_left (k1 ▸ one_pos) hw.1.le, fun j => ?_⟩
  have := congrFun hk j
  simp only [Pi.smul_apply, smul_eq_mul] at this
  rw [← this]; exact p1 _

/-- The functions v_t have coefficients in L, if all columns are in L. HAND PROOF. The coefficients are, up to signs, 1, the sum and the product of two columns. -/
theorem side_over (L : Subfield ℝ) {n : ℕ} {f : ℕ → ℝ} (hf : ∀ t < n, f t ∈ L) {t : ℕ} (ht : t < n) (j : Fin 3) : PT4.Arith.side n f t j ∈ L := by
  have h0 := hf 0 (by omega)
  have ht' := hf t ht
  unfold PT4.Arith.side
  split_ifs with h
  · have h1 := hf _ h
    fin_cases j
    exacts [L.mul_mem ht' h1, L.neg_mem (L.add_mem ht' h1), L.one_mem]
  · fin_cases j
    exacts [L.neg_mem (L.mul_mem ht' h0), L.add_mem ht' h0, L.neg_mem L.one_mem]

/-- The function of each vertex has a positive multiple with coefficients in L, if all numbers of Y are in L. HAND PROOF. The columns and the rows are in L. For v_t and u_r this is `side_over`, and for a cap it is `cap_over`. -/
theorem vec_over (hg : PT4.Arith.Good N1 Y) (P : SysC N1 M1 Y C) (L : Subfield ℝ) (hL : ∀ y ∈ Y, y ∈ L) (i : PT4.PapForm.Nm (nn N1 Y) (mm M1) (C : Set Ell)) :
    ∃ c : ℝ, 0 < c ∧ ∀ j, c * PT4.PapForm.vec8 (nn N1 Y) (mm M1) (col N1 Y) row (C : Set Ell) i j ∈ L := by
  have cL : ∀ t < nn N1 Y, col N1 Y t ∈ L := fun t ht => by
    rcases col_mem hg ht with h | ⟨k, _, h⟩
    · exact hL _ h
    · rw [h]; exact natCast_mem L k
  have rL : ∀ r < mm M1, row r ∈ L := fun r _ => natCast_mem L r
  rcases i with t | r | w
  · refine ⟨1, one_pos, fun j => ?_⟩
    have s := side_over L cL (ZMod.val_lt t)
    rw [one_mul]
    fin_cases j
    exacts [s 0, s 1, s 2, L.zero_mem, L.zero_mem]
  · refine ⟨1, one_pos, fun j => ?_⟩
    have s := side_over L rL (ZMod.val_lt r)
    rw [one_mul]
    fin_cases j
    exacts [s 0, L.zero_mem, L.zero_mem, s 1, s 2]
  · exact cap_over hg L hL (P.caps w.1 w.2) (P.rig w.1 w.2)

/-- The image of a polytope of dimension 4 under a projective map with positive factors at all vertices is a polytope, and the images of the vertices are its vertices. HAND PROOF. The vectors (1, p) span the space, the first coordinate is positive at them, and each of them is exposed. The linear bijection keeps these properties. -/
theorem poly_image {ι : Type} [Fintype ι] {p q : ι → Fin 4 → ℝ} (hp : PU6.IsPolytope p) (h : PU6.IsProjIso p q (Equiv.refl ι)) : PU6.IsPolytope q := by
  obtain ⟨g, k, hk⟩ := h
  have H : PU6.HPoly fun i => ((1 : ℝ), p i) := by
    refine ⟨PT4Fin.span_of_affine p hp.1, ⟨LinearMap.fst ℝ ℝ (Fin 4 → ℝ), fun i => one_pos⟩, fun i => ?_⟩
    obtain ⟨φ, h1, h2⟩ := (PT4.PapLay.face_form {i}).1 (PT4Fin.face_vertex p hp.2 i)
    have z : ∀ j, φ (1, p j) = 0 ↔ j = i := fun j => (Set.ext_iff.1 h2 j).symm
    exact ⟨φ, (z i).2 rfl, fun j hj => lt_of_le_of_ne (h1 j) fun e => hj ((z j).1 e.symm)⟩
  exact poly_chart g.symm _ H q k (fun i => (hk i).1) fun i => by rw [← map_smul, LinearEquiv.eq_symm_apply]; exact (hk i).2

/-- If all numbers of Y are in L, then P(C) has a realization over L. HAND PROOF. (6) of the heading. -/
theorem real_over (hg : PT4.Arith.Good N1 Y) (P : SysC N1 M1 Y C) {p : PT4.PapForm.Nm (nn N1 Y) (mm M1) (C : Set Ell) → Fin 4 → ℝ}
    (hp : PT4.PapForm.IsModel (nn N1 Y) (mm M1) (col N1 Y) row (C : Set Ell) p) (L : Subfield ℝ) (hL : ∀ y ∈ Y, y ∈ L) :
    ∃ q : PT4.PapForm.Nm (nn N1 Y) (mm M1) (C : Set Ell) → Fin 4 → ℝ, PU6.IsPolytope q ∧ PU6.IsProjIso p q (Equiv.refl _) ∧ ∀ i j, q i j ∈ L := by
  obtain ⟨hpp, ⟨Θ, l, hl⟩, -⟩ := hp
  let _ : Fintype (PT4.PapForm.Nm (nn N1 Y) (mm M1) (C : Set Ell)) := Fintype.ofFinite _
  let v := PT4.PapForm.vec8 (nn N1 Y) (mm M1) (col N1 Y) row (C : Set Ell)
  -- a form with rational coefficients that is positive at all functions
  let U : Set (Fin 5 → ℝ) := ⋂ y, {h | 0 < ∑ j, h j * v y j}
  have Uo : IsOpen U := isOpen_iInter_of_finite fun y => isOpen_lt continuous_const (by fun_prop)
  have Un : U.Nonempty := by
    refine ⟨fun j => (Θ (Pi.single j 1)).1, Set.mem_iInter.2 fun y => ?_⟩
    have e : ∑ j, (Θ (Pi.single j 1)).1 * v y j = (Θ (v y)).1 := by
      conv_rhs => rw [← Finset.univ_sum_single (v y), map_sum, Prod.fst_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : (Pi.single j (v y j) : Fin 5 → ℝ) = v y j • Pi.single j 1 := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [this, map_smul, Prod.smul_fst, smul_eq_mul, mul_comm]
    show 0 < ∑ j, (Θ (Pi.single j 1)).1 * v y j
    rw [e, (hl y).2]
    show 0 < l y * 1
    rw [mul_one]; exact (hl y).1
  obtain ⟨h, hh, hU⟩ := (dense_pi Set.univ fun (_ : Fin 5) _ => (Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ))).exists_mem_open Uo Un
  have pos : ∀ y, 0 < ∑ j, h j * v y j := fun y => Set.mem_iInter.1 hU y
  have hhL : ∀ j, h j ∈ L := fun j => by
    obtain ⟨a, ha⟩ := hh j (Set.mem_univ j)
    rw [← ha]; exact SubfieldClass.ratCast_mem L a
  obtain ⟨j0, hj0⟩ : ∃ j, h j ≠ 0 := by
    by_contra no
    push Not at no
    have := pos (.inl 0)
    simp [no] at this
  -- the coordinates
  let T0 : (Fin 5 → ℝ) →ₗ[ℝ] (ℝ × (Fin 4 → ℝ)) :=
    { toFun := fun e => (∑ j, h j * e j, fun i => e (j0.succAbove i))
      map_add' := fun a b => Prod.ext (by simp [mul_add, Finset.sum_add_distrib]) rfl
      map_smul' := fun c a => Prod.ext (by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Prod.smul_mk, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring) rfl }
  have inj : Function.Injective T0 := by
    rw [injective_iff_map_eq_zero]
    intro e he
    have e1 : ∑ j, h j * e j = 0 := congrArg Prod.fst he
    have e2 : ∀ i, e (j0.succAbove i) = 0 := fun i => congrFun (congrArg Prod.snd he) i
    rw [Fin.sum_univ_succAbove _ j0] at e1
    simp only [e2, mul_zero, Finset.sum_const_zero, add_zero] at e1
    funext j
    rcases Fin.eq_self_or_eq_succAbove j0 j with rfl | ⟨i, rfl⟩
    · exact (mul_eq_zero.1 e1).resolve_left hj0
    · exact e2 i
  let T : (Fin 5 → ℝ) ≃ₗ[ℝ] (ℝ × (Fin 4 → ℝ)) := LinearEquiv.ofInjectiveOfFinrankEq T0 inj (by simp)
  have hT : ∀ e, T e = (∑ j, h j * e j, fun i => e (j0.succAbove i)) := fun e => rfl
  let q : PT4.PapForm.Nm (nn N1 Y) (mm M1) (C : Set Ell) → Fin 4 → ℝ := fun y i => v y (j0.succAbove i) / ∑ j, h j * v y j
  have pr : PU6.IsProjIso p q (Equiv.refl _) := by
    refine ⟨Θ.symm.trans T, fun y => (l y)⁻¹ * ∑ j, h j * v y j, fun y => ⟨mul_pos (inv_pos.2 (hl y).1) (pos y), ?_⟩⟩
    have a : ((1 : ℝ), p y) = (l y)⁻¹ • Θ (v y) := by rw [(hl y).2, smul_smul, inv_mul_cancel₀ (hl y).1.ne', one_smul]
    rw [a, LinearEquiv.trans_apply, map_smul, LinearEquiv.symm_apply_apply, map_smul, mul_smul, hT]
    congr 1
    refine Prod.ext ?_ ?_
    · show _ = _ * (1 : ℝ)
      rw [mul_one]
    · funext i
      show v y (j0.succAbove i) = (∑ j, h j * v y j) * (v y (j0.succAbove i) / ∑ j, h j * v y j)
      rw [mul_div_cancel₀ _ (pos y).ne']
  refine ⟨q, poly_image hpp pr, pr, fun y i => ?_⟩
  obtain ⟨c, c0, hc⟩ := vec_over hg P L hL y
  have e : q y i = (c * v y (j0.succAbove i)) / ∑ j, h j * (c * v y j) := by
    have : ∑ j, h j * (c * v y j) = c * ∑ j, h j * v y j := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [this, mul_div_mul_left _ _ c0.ne']
  rw [e]
  exact L.div_mem (hc _) (L.sum_mem fun j _ => L.mul_mem (hhL j) (hc j))

/-! ## 6. A realization over L gives Y ⊂ L -/

/-- all five coordinates are in L -/
def OnL (L : Subfield ℝ) (e : ℝ × (Fin 4 → ℝ)) : Prop := e.1 ∈ L ∧ ∀ j, e.2 j ∈ L

/-- a sum of two vectors with coordinates in L has coordinates in L -/
theorem OnL.add {L : Subfield ℝ} {a b : ℝ × (Fin 4 → ℝ)} (ha : OnL L a) (hb : OnL L b) : OnL L (a + b) := ⟨L.add_mem ha.1 hb.1, fun j => L.add_mem (ha.2 j) (hb.2 j)⟩

/-- a multiple, with a factor in L, of a vector with coordinates in L has coordinates in L -/
theorem OnL.smul {L : Subfield ℝ} {c : ℝ} (hc : c ∈ L) {a : ℝ × (Fin 4 → ℝ)} (ha : OnL L a) : OnL L (c • a) := ⟨L.mul_mem hc ha.1, fun j => L.mul_mem hc (ha.2 j)⟩

/-- Let u, v, w, t be vectors with coordinates in L, let u, v, w be linearly independent, and let t = a u + b v + c w. Then a, b, c are in L. HAND PROOF. Let π be an L-linear map from R to L that is the identity on L. Apply it to the coordinates: t = π(a) u + π(b) v + π(c) w. By independence a = π(a), b = π(b), c = π(c). -/
theorem coef_L (L : Subfield ℝ) {u v w t : ℝ × (Fin 4 → ℝ)} (hu : OnL L u) (hv : OnL L v) (hw : OnL L w) (ht : OnL L t) (ind : ∀ a b c : ℝ, a • u + b • v + c • w = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    {a b c : ℝ} (e : t = a • u + b • v + c • w) : a ∈ L ∧ b ∈ L ∧ c ∈ L := by
  obtain ⟨π, p1, p2, p3, p4⟩ := proj_L L
  have e' : t = π a • u + π b • v + π c • w := by
    refine Prod.ext ?_ (funext fun j => ?_)
    · have := congrArg Prod.fst e
      simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this ⊢
      rw [← p2 _ ht.1, this, p3, p3, p4 _ hu.1, p4 _ hv.1, p4 _ hw.1]
    · have := congrFun (congrArg Prod.snd e) j
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      rw [← p2 _ (ht.2 j), this, p3, p3, p4 _ (hu.2 j), p4 _ (hv.2 j), p4 _ (hw.2 j)]
  obtain ⟨h1, h2, h3⟩ := ind (a - π a) (b - π b) (c - π c) (by
    have := e.symm.trans e'
    rw [← sub_eq_zero] at this
    rw [← this]; module)
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_eq_zero.1 h1]; exact p1 _
  · rw [sub_eq_zero.1 h2]; exact p1 _
  · rw [sub_eq_zero.1 h3]; exact p1 _

/-- Let B be a linear bijection and let q be points with coordinates in L such that B maps the vector (1, q) of each vertex v_t to a multiple of the function v_t, with a factor that is not 0. Then all numbers of Y are in L. HAND PROOF. (7) of the heading. -/
theorem down_sides (hg : PT4.Arith.Good N1 Y) (L : Subfield ℝ) {q : ZMod (nn N1 Y) → Fin 4 → ℝ} (hq : ∀ t j, q t j ∈ L) (B : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)) {k : ZMod (nn N1 Y) → ℝ}
    (hk : ∀ t, k t ≠ 0 ∧ B (1, q t) = k t • ![side (nn N1 Y) (col N1 Y) t.val 0, side (nn N1 Y) (col N1 Y) t.val 1, side (nn N1 Y) (col N1 Y) t.val 2, 0, 0]) : ∀ y ∈ Y, y ∈ L := by
  -- the function x² - s x + p, as a vector, and its image
  let F : ℝ → ℝ → Fin 5 → ℝ := fun s p => ![p, -s, 1, 0, 0]
  let A : (Fin 5 → ℝ) → ℝ × (Fin 4 → ℝ) := fun e => B.symm e
  have Aadd : ∀ a b, A (a + b) = A a + A b := fun a b => map_add _ _ _
  have Asm : ∀ (c : ℝ) a, A (c • a) = c • A a := fun c a => map_smul _ _ _
  have on : ∀ t : ℕ, t + 1 < nn N1 Y → ∃ c : ℝ, c ≠ 0 ∧ OnL L (c • A (F (col N1 Y t + col N1 Y (t + 1)) (col N1 Y t * col N1 Y (t + 1)))) := fun t ht => by
    obtain ⟨h1, h2⟩ := hk (t : ZMod (nn N1 Y))
    refine ⟨_, h1, ?_⟩
    rw [PT4.Arith.vt (by omega : t < nn N1 Y)] at h2
    have e : k t • A (F (col N1 Y t + col N1 Y (t + 1)) (col N1 Y t * col N1 Y (t + 1))) = (1, q t) := by
      rw [← Asm]
      show B.symm _ = _
      rw [LinearEquiv.symm_apply_eq, h2]
      congr 1
      simp only [F, side, ht, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [e]; exact ⟨L.one_mem, hq _⟩
  -- the sides between the integer columns N₁ + i
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = N1 := ⟨_, rfl⟩
  have cL : c ∈ L := by rw [hc]; exact natCast_mem L N1
  have big : ∀ (i : ℕ) (s p : ℝ), i ≤ 3 → s = 2 * c + 2 * i + 1 → p = (c + i) * (c + i + 1) → ∃ d : ℝ, d ≠ 0 ∧ OnL L (d • A (F s p)) := fun i s p hi es ep => by
    have := on (N1 + Y.card + i) (by simp only [nn]; omega)
    rw [col_big hg i (by omega), show N1 + Y.card + i + 1 = N1 + Y.card + (i + 1) by omega, col_big hg (i + 1) (by omega), ← hc] at this
    rw [show c + (i : ℝ) + (c + ((i + 1 : ℕ) : ℝ)) = s by rw [es]; push_cast; ring, show (c + (i : ℝ)) * (c + ((i + 1 : ℕ) : ℝ)) = p by rw [ep]; push_cast; ring] at this
    exact this
  obtain ⟨k0, n0, o0⟩ := big 0 (2 * c + 1) (c * (c + 1)) (by omega) (by push_cast; ring) (by push_cast; ring)
  obtain ⟨k1, n1, o1⟩ := big 1 (2 * c + 3) ((c + 1) * (c + 2)) (by omega) (by push_cast; ring) (by push_cast; ring)
  obtain ⟨k2, n2, o2⟩ := big 2 (2 * c + 5) ((c + 2) * (c + 3)) (by omega) (by push_cast; ring) (by push_cast; ring)
  obtain ⟨k3, n3, o3⟩ := big 3 (2 * c + 7) ((c + 3) * (c + 4)) (by omega) (by push_cast; ring) (by push_cast; ring)
  have A0 : ∀ e, A e = 0 → e = 0 := fun e h => (LinearEquiv.map_eq_zero_iff B.symm).1 h
  have comb : ∀ a b d : ℝ, ∀ u v w : Fin 5 → ℝ, a • A u + b • A v + d • A w = A (a • u + b • v + d • w) := fun a b d u v w => by rw [Aadd, Aadd, Asm, Asm, Asm]
  -- the factors of the first three sides
  obtain ⟨r0, r1, r2⟩ := coef_L L o0 o1 o2 o3 (a := k3 / k0) (b := -3 * (k3 / k1)) (c := 3 * (k3 / k2)) (fun x y z h => by
      rw [smul_smul, smul_smul, smul_smul, comb] at h
      have h := A0 _ h
      have h0 := congrFun h 0
      have h1 := congrFun h 1
      have h2 := congrFun h 2
      simp only [F, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply] at h0 h1 h2
      have z2 : z * k2 = 0 := by linear_combination (1 / 2) * h0 + (c + 1) / 2 * h1 + (c + 1) ^ 2 / 2 * h2
      have z1 : y * k1 = 0 := by linear_combination (1 / 2) * h0 + c / 2 * h1 + c ^ 2 / 2 * h2 - 3 * z2
      have z0 : x * k0 = 0 := by linear_combination h2 - z1 - z2
      exact ⟨(mul_eq_zero.1 z0).resolve_right n0, (mul_eq_zero.1 z1).resolve_right n1, (mul_eq_zero.1 z2).resolve_right n2⟩) (by
      rw [smul_smul, smul_smul, smul_smul, comb, ← Asm]
      congr 1
      have e0 : k3 / k0 * k0 = k3 := div_mul_cancel₀ _ n0
      have e1 : -3 * (k3 / k1) * k1 = -3 * k3 := by rw [mul_assoc, div_mul_cancel₀ _ n1]
      have e2 : 3 * (k3 / k2) * k2 = 3 * k3 := by rw [mul_assoc, div_mul_cancel₀ _ n2]
      rw [e0, e1, e2]
      funext j
      fin_cases j <;> simp [F] <;> ring)
  have three : (3 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 3
  have two : (2 : ℝ) ∈ L := by exact_mod_cast natCast_mem L 2
  have half : (1 / 2 : ℝ) ∈ L := L.div_mem L.one_mem two
  have r1 : k3 / k1 ∈ L := by
    have := L.div_mem r1 (L.neg_mem three)
    rwa [mul_div_cancel_left₀ _ (by norm_num : (-3 : ℝ) ≠ 0)] at this
  have r2 : k3 / k2 ∈ L := by
    have := L.div_mem r2 three
    rwa [mul_div_cancel_left₀ _ (by norm_num : (3 : ℝ) ≠ 0)] at this
  have u0 := OnL.smul r0 o0
  have u1 := OnL.smul r1 o1
  have u2 := OnL.smul r2 o2
  rw [smul_smul, div_mul_cancel₀ _ n0] at u0
  rw [smul_smul, div_mul_cancel₀ _ n1] at u1
  rw [smul_smul, div_mul_cancel₀ _ n2] at u2
  -- the images of 1, x, x²
  let E0 : Fin 5 → ℝ := ![1, 0, 0, 0, 0]
  let E1 : Fin 5 → ℝ := ![0, 1, 0, 0, 0]
  let E2 : Fin 5 → ℝ := ![0, 0, 1, 0, 0]
  have b0 : OnL L (k3 • A E0) := by
    have := ((OnL.smul half u0).add (OnL.smul (L.neg_mem L.one_mem) u1)).add (OnL.smul half u2)
    convert this using 1
    rw [smul_smul, smul_smul, smul_smul, comb, ← Asm]
    congr 1; funext j; fin_cases j <;> simp [F, E0] <;> ring
  have b1 : OnL L (k3 • A E1) := by
    have := ((OnL.smul half u0).add (OnL.smul (L.neg_mem half) u1)).add (OnL.smul (L.add_mem cL L.one_mem) b0)
    convert this using 1
    rw [smul_smul, smul_smul, smul_smul, comb, ← Asm]
    congr 1; funext j; fin_cases j <;> simp [F, E0, E1] <;> ring
  have b2 : OnL L (k3 • A E2) := by
    have := ((OnL.smul L.one_mem u0).add (OnL.smul (L.add_mem (L.mul_mem two cL) L.one_mem) b1)).add (OnL.smul (L.neg_mem (L.mul_mem cL (L.add_mem cL L.one_mem))) b0)
    convert this using 1
    rw [smul_smul, smul_smul, smul_smul, comb, ← Asm]
    congr 1; funext j; fin_cases j <;> simp [F, E0, E1, E2] <;> ring
  -- sum and product of two neighbouring columns
  have sp : ∀ t : ℕ, t + 1 < nn N1 Y → col N1 Y t + col N1 Y (t + 1) ∈ L ∧ col N1 Y t * col N1 Y (t + 1) ∈ L := fun t ht => by
    obtain ⟨d, d0, od⟩ := on t ht
    obtain ⟨s, hs⟩ : ∃ s, s = col N1 Y t + col N1 Y (t + 1) := ⟨_, rfl⟩
    obtain ⟨p, hp⟩ : ∃ p, p = col N1 Y t * col N1 Y (t + 1) := ⟨_, rfl⟩
    rw [← hs, ← hp] at od ⊢
    obtain ⟨m0, m1, m2⟩ := coef_L L b0 b1 b2 od (a := d / k3 * p) (b := d / k3 * -s) (c := d / k3) (fun x y z h => by
        rw [smul_smul, smul_smul, smul_smul, comb] at h
        have h := A0 _ h
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        have h2 := congrFun h 2
        simp only [E0, E1, E2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Pi.zero_apply, mul_one, mul_zero, add_zero, zero_add] at h0 h1 h2
        exact ⟨(mul_eq_zero.1 h0).resolve_right n3, (mul_eq_zero.1 h1).resolve_right n3, (mul_eq_zero.1 h2).resolve_right n3⟩) (by
        rw [smul_smul, smul_smul, smul_smul, comb, ← Asm]
        congr 1
        have e0 : d / k3 * k3 = d := div_mul_cancel₀ _ n3
        have e1 : d / k3 * p * k3 = d * p := by rw [mul_right_comm, e0]
        have e2 : d / k3 * -s * k3 = d * -s := by rw [mul_right_comm, e0]
        rw [e0, e1, e2]
        funext j; fin_cases j <;> simp [F, E0, E1, E2])
    have q0 : d / k3 ≠ 0 := div_ne_zero d0 n3
    constructor
    · have := L.neg_mem (L.div_mem m1 m2)
      rwa [mul_div_cancel_left₀ _ q0, neg_neg] at this
    · have := L.div_mem m0 m2
      rwa [mul_div_cancel_left₀ _ q0] at this
  intro y hy
  obtain ⟨t, ht, e⟩ := col_surj hg (x := y) (Or.inl hy)
  have y0 := hg y hy
  have t1 : 1 ≤ t := by
    by_contra h
    have : t = 0 := by omega
    rw [this, PT4.PapForm.col_zero hg] at e
    exact absurd e y0.1.ne
  have t2 : t + 1 < nn N1 Y := by
    by_contra h
    have : t = nn N1 Y - 1 := by omega
    rw [this, PT4.PapForm.col_last hg] at e
    have := y0.2.1
    rw [← e] at this; push_cast at this; linarith
  obtain ⟨s1, p1⟩ := sp t t2
  obtain ⟨s2, p2⟩ := sp (t - 1) (by omega)
  rw [Nat.sub_add_cancel t1] at s2 p2
  have lt : col N1 Y (t - 1) < col N1 Y (t + 1) := col_mono hg (by omega) t2
  have := L.div_mem (L.sub_mem p1 p2) (L.sub_mem s1 s2)
  have ne : col N1 Y t + col N1 Y (t + 1) - (col N1 Y (t - 1) + col N1 Y t) ≠ 0 := by intro h; linarith
  rw [← e]
  convert this using 1
  rw [eq_div_iff ne]; ring

/-! ## 7. The theorem -/

/-- THEOREM (completion), for the printed set C₀.
Printed words: "Let an arithmetic system be given. There is a finite set C₀ of rigid caps such that the set C = C₀ ∪ C₁ satisfies (G1) to (G4), and the polytope P(C) is projectively unique. For each subfield L of R, the polytope P(C) has a realization over L if and only if Y ⊂ L." Here C₀ is the set that the paper describes after the theorem.
STATEMENT IN WORDS. Let (N₁, M₁, Y, C₁) be an arithmetic system, and let C be the finite set with exactly the elements of the printed set C₀ and of C₁. Then each element of C₀ is a rigid cap; C satisfies (G1), (G2), (G3), (G4) for the columns 0, ..., N₁ + 100 and Y and the rows 0, ..., M₁ + 100; a polytope P(C) exists; and each P(C) is projectively unique, and for each subfield L of R it has a realization with all coordinates in L if and only if each number of Y is in L.
HAND PROOF. See (1) to (7) of the heading. FIDELITY. See the heading. There is no condition besides `System`, and `exists_union` shows that the finite set C exists. -/
theorem completion_printed_set (hs : System N1 M1 Y C₁) (hC : ∀ w, w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁) :
    (∀ w ∈ PT4.PapForm.C0 N1 M1 Y, IsCap w ∧ Rigid (nn N1 Y) (mm M1) (col N1 Y) row w) ∧
      G1 (nn N1 Y) (mm M1) (col N1 Y) row C ∧ G2 (nn N1 Y) (mm M1) (col N1 Y) row C ∧ G3 (nn N1 Y) (mm M1) (col N1 Y) row C ∧ G4 (nn N1 Y) (mm M1) (col N1 Y) row C ∧
      (∃ p, IsP (nn N1 Y) (mm M1) (col N1 Y) row C p) ∧
      ∀ p, IsP (nn N1 Y) (mm M1) (col N1 Y) row C p → PU6.ProjectivelyUnique p ∧
        ∀ L : Subfield ℝ, (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ), PU6.IsPolytope w ∧ PU6.CombEquiv p w ∧ ∀ i j, w i j ∈ L) ↔ ∀ y ∈ Y, y ∈ L := by
  have hg : PT4.Arith.Good N1 Y := hs.hY
  have P := sysC hs hC
  obtain ⟨p0, h0⟩ := model_exists hg P
  have i0 : IsP (nn N1 Y) (mm M1) (col N1 Y) row C p0 := isP_of_model hg h0
  refine ⟨fun w hw => p_caps hs hC w ((hC w).2 (Or.inl hw)), p_g1 hs hC, p_g2 hs hC, p_g3 hs hC, ?_, ⟨p0, i0⟩, fun p hp => ?_⟩
  · intro a b a1 a2 oa b1 b2 ob
    refine Relation.ReflTransGen.mono ?_ _ _ (P.g4 a b ⟨a1, a2, fun w hw => not_lt.2 (oa w hw)⟩ ⟨b1, b2, fun w hw => not_lt.2 (ob w hw)⟩)
    rintro c d ⟨⟨c1, c2, c3⟩, ⟨d1, d2, d3⟩, h⟩
    exact ⟨⟨c1, c2, fun w hw => not_lt.1 (c3 w hw)⟩, ⟨d1, d2, fun w hw => not_lt.1 (d3 w hw)⟩, h⟩
  · have Q : PU6.IsProjIso p0 p (Equiv.refl _) := isP_proj i0 hp
    have U0 : PU6.ProjectivelyUnique p0 := unique_of_model hs hC h0
    refine ⟨pu_transfer Q U0, fun L => ⟨?_, fun hL => ?_⟩⟩
    · rintro ⟨κ, _, w, h1, ⟨τ, h2⟩, h3⟩
      obtain ⟨g, k, hk⟩ := U0 κ w h1 τ (comb_trans (proj_comb Q) h2)
      obtain ⟨-, ⟨Θ, l, hl⟩, -⟩ := h0
      refine down_sides hg L (q := fun t => w (τ (Sum.inl t))) (fun t j => h3 _ j) (g.symm.trans Θ.symm) (k := fun t => (k (Sum.inl t))⁻¹ * (l (Sum.inl t))⁻¹) fun t => ?_
      have a := hk (Sum.inl t)
      have b := hl (Sum.inl t)
      refine ⟨mul_ne_zero (inv_ne_zero a.1.ne') (inv_ne_zero b.1.ne'), ?_⟩
      have a2 : ((1 : ℝ), w (τ (Sum.inl t))) = (k (Sum.inl t))⁻¹ • g (1, p0 (Sum.inl t)) := by
        rw [a.2, smul_smul, inv_mul_cancel₀ a.1.ne', one_smul]; rfl
      rw [a2, LinearEquiv.trans_apply, map_smul, LinearEquiv.symm_apply_apply, map_smul, mul_smul]
      congr 1
      have e : Θ ![side (nn N1 Y) (col N1 Y) t.val 0, side (nn N1 Y) (col N1 Y) t.val 1, side (nn N1 Y) (col N1 Y) t.val 2, 0, 0] = l (Sum.inl t) • ((1 : ℝ), p0 (Sum.inl t)) := b.2
      rw [LinearEquiv.symm_apply_eq, map_smul, e, smul_smul, inv_mul_cancel₀ b.1.ne', one_smul]
    · obtain ⟨q, h1, h2, h3⟩ := real_over hg P h0 L hL
      exact ⟨_, Fintype.ofFinite _, q, h1, ⟨_, comb_trans (proj_comb (proj_symm Q)) (proj_comb h2)⟩, h3⟩

end

end PT4.LocSys
