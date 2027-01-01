/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.FirstOrderFlexes
public import UniquePolytopes.Remarks.ComplexFamily

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# P(a,b) has at least 2ab nontrivial first-order flexes

HAND PROOF. Let `x_y = (1, P_y)` and let `a_F` be the facet forms. For a flex `(xi, eta)` put `g(F, y) = eta_F(x_y) + a_F(xi_y)`. For a trivial flex `g(F, y) = (d_F + c_y) a_F(x_y)`. So for facets `F`, `G` and vertices `y`, `y'` on none of them the cross difference
`g(F,y)/a_F(x_y) - g(F,y')/a_F(x_y') - g(G,y)/a_G(x_y) + g(G,y')/a_G(x_y')` is a linear function that is zero on the trivial flexes. We give `2ab` such functions and show that they take all values on the flexes; this proves the bound.
Write the vertices as functions `F(x,z) = e_0 + e_1 x + e_2 x^2 + e_3 z + e_4 z^2` as in Section 8. The facet at the point `s = (k + tau, l)` of a copy has the form `c F[s]`, `F[s] = (1-tau) F(k,l) + tau F(k+1,l)`, `c != 0`. Let `F'[s] = F(k+1,l) - F(k,l)`.
Choose `d_1`, `d_3` for each copy and put `d_2 = -(d_1 + 3 d_3)/30`, `d_4 = ... = d_7 = 0`. The two functions `omega_1`, `omega_2` of `gA`, `gB` (moved to the copy) satisfy `omega_i[s_n] + d_n W_i'[s_n] = 0` for `n = 1, 2, 3`, and `omega_1[s_4] = omega_1[s_5] = 0`,
`omega_2[s_6] = omega_2[s_7] = 0`; this is a calculation with the coefficients. Let `W_1`, `W_2` of each copy change by `omega_1`, `omega_2`, and let no other vertex change. Let the form at `s_n` change by `c d_n F'[s_n]`. The incidences on these facets hold: the vertices `v_k`, `u_(l-1)`, `u_l`
are zero at both ends of the grid edge, and the two caps are the calculation. The forms of the facets without a `W_1`, `W_2` do not change. Each other facet has at most four vertices, and their vectors span a space of dimension four; so they are independent, and there is a change of the form with
the values that the incidences ask for. So this is a flex. For the facet `F` at `s_1` or `s_3`, for `y = v_(k-1)`, `y' = v_(k+1)` and for `G` at an open cell that is on neither vertex, the values of `y` at the two ends are `0, 2` and those of `y'` are `2, 0`. So the cross difference is
`d (1/tau + 1/(1-tau))`, which takes each value.

FIDELITY. Printed (Proposition 12.10 (c)): "For the polytope P(a,b) with a,b>=1 this dimension is at least 2ab", where "this dimension" is the dimension of the space of the first-order flexes modulo the trivial ones.
Lean (`flexes_pab`): for all natural numbers `a`, `b` (0 allowed, where the bound is empty), for each `P` that is `P(a,b)` (`IsPab`) and for each choice of the facet forms, the quotient of `flexes` by `trivialFlexes` (the two spaces of `FirstOrderFlexes`) has dimension at least `2ab`. Reader, who saw the Lean statement without its comments and without the paper: SAME.
-/

namespace UniquePolytopes.Strength

open Module Matrix UniquePolytopes.Challenge

noncomputable section

section general

variable {ι : Type} {v : ι → Fin 4 → ℝ} {b : Facet v → ℝ} {a : Facet v → Fin 4 → ℝ}

/-- the left side of the flex equation of the pair `(F, i)` -/
def prt (b : Facet v → ℝ) (a : Facet v → Fin 4 → ℝ) (p : (ι → Fin 5 → ℝ) × (Facet v → Fin 5 → ℝ)) (F : Facet v) (i : ι) : ℝ := p.2 F ⬝ᵥ xv v i + av v b a F ⬝ᵥ p.1 i

theorem prt_trivial (q) (F : Facet v) (i : ι) : prt b a (trivialMap v b a q) F i = (q.2.2 F + q.2.1 i) * (av v b a F ⬝ᵥ xv v i) := by
  show (q.2.2 F • av v b a F - av v b a F ᵥ* q.1) ⬝ᵥ xv v i + av v b a F ⬝ᵥ (q.1 *ᵥ xv v i + q.2.1 i • xv v i) = _
  rw [sub_dotProduct, smul_dotProduct, dotProduct_add, dotProduct_smul, ← dotProduct_mulVec, smul_eq_mul, smul_eq_mul]; ring

/-- cross differences that take all values on the flexes bound the dimension modulo the trivial flexes -/
theorem finrank_ge [Finite ι] {κ : Type} [Fintype κ] (F G : κ → Facet v) (i j : κ → ι)
    (z1 : ∀ k, av v b a (F k) ⬝ᵥ xv v (i k) ≠ 0) (z2 : ∀ k, av v b a (F k) ⬝ᵥ xv v (j k) ≠ 0) (z3 : ∀ k, av v b a (G k) ⬝ᵥ xv v (i k) ≠ 0) (z4 : ∀ k, av v b a (G k) ⬝ᵥ xv v (j k) ≠ 0)
    (ex : ∀ t : κ → ℝ, ∃ p ∈ flexes v b a, ∀ k, prt b a p (F k) (i k) / (av v b a (F k) ⬝ᵥ xv v (i k)) - prt b a p (F k) (j k) / (av v b a (F k) ⬝ᵥ xv v (j k)) -
      prt b a p (G k) (i k) / (av v b a (G k) ⬝ᵥ xv v (i k)) + prt b a p (G k) (j k) / (av v b a (G k) ⬝ᵥ xv v (j k)) = t k) :
    Fintype.card κ ≤ finrank ℝ (flexes v b a ⧸ (trivialFlexes v b a).comap (flexes v b a).subtype) := by
  classical
  have : Fintype ι := Fintype.ofFinite _
  have : Finite (Facet v) := Subtype.finite
  have : Fintype (Facet v) := Fintype.ofFinite _
  have add : ∀ p q F i, prt b a (p + q) F i = prt b a p F i + prt b a q F i := fun p q F i => by
    show (p.2 F + q.2 F) ⬝ᵥ xv v i + av v b a F ⬝ᵥ (p.1 i + q.1 i) = _
    rw [add_dotProduct, dotProduct_add, prt, prt]; ring
  have smul : ∀ (c : ℝ) p F i, prt b a (c • p) F i = c * prt b a p F i := fun c p F i => by
    show (c • p.2 F) ⬝ᵥ xv v i + av v b a F ⬝ᵥ (c • p.1 i) = _
    rw [smul_dotProduct, dotProduct_smul, prt, smul_eq_mul, smul_eq_mul]; ring
  let L : flexes v b a →ₗ[ℝ] (κ → ℝ) :=
    { toFun := fun p k => prt b a p.1 (F k) (i k) / (av v b a (F k) ⬝ᵥ xv v (i k)) - prt b a p.1 (F k) (j k) / (av v b a (F k) ⬝ᵥ xv v (j k)) -
        prt b a p.1 (G k) (i k) / (av v b a (G k) ⬝ᵥ xv v (i k)) + prt b a p.1 (G k) (j k) / (av v b a (G k) ⬝ᵥ xv v (j k))
      map_add' := fun p q => funext fun k => by
        simp only [Submodule.coe_add, add, Pi.add_apply]; ring
      map_smul' := fun c p => funext fun k => by
        simp only [Submodule.coe_smul, smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring }
  have hL : (trivialFlexes v b a).comap (flexes v b a).subtype ≤ LinearMap.ker L := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩
    have hq : trivialMap v b a q = p := hq
    subst hq
    rw [LinearMap.mem_ker]
    funext k
    show prt b a (trivialMap v b a q) (F k) (i k) / _ - prt b a (trivialMap v b a q) (F k) (j k) / _ - prt b a (trivialMap v b a q) (G k) (i k) / _ + prt b a (trivialMap v b a q) (G k) (j k) / _ = 0
    simp only [prt_trivial]
    rw [mul_div_cancel_right₀ _ (z1 k), mul_div_cancel_right₀ _ (z2 k), mul_div_cancel_right₀ _ (z3 k), mul_div_cancel_right₀ _ (z4 k)]; ring
  let M := Submodule.liftQ _ L hL
  have top : LinearMap.range M = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro t
    obtain ⟨p, hp, h⟩ := ex t
    exact ⟨Submodule.Quotient.mk ⟨p, hp⟩, funext h⟩
  have := LinearMap.finrank_range_le M
  rwa [top, finrank_top, finrank_fintype_fun_eq_card] at this

/-- the vector of a linear form on `ℝ × ℝ^4` -/
def fv (ψ : (ℝ × (Fin 4 → ℝ)) →ₗ[ℝ] ℝ) : Fin 5 → ℝ := Fin.cons (ψ (1, 0)) fun k => ψ (0, Pi.single k 1)

theorem fv_dot (ψ : (ℝ × (Fin 4 → ℝ)) →ₗ[ℝ] ℝ) (u : ℝ × (Fin 4 → ℝ)) : fv ψ ⬝ᵥ (Fin.cons u.1 u.2 : Fin 5 → ℝ) = ψ u := by
  have h : u = u.1 • ((1, 0) : ℝ × (Fin 4 → ℝ)) + ∑ k, u.2 k • ((0, Pi.single k 1) : ℝ × (Fin 4 → ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · funext m
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h]
  rw [map_add, map_sum, map_smul]
  simp only [map_smul, smul_eq_mul, dotProduct, fv, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simp [mul_comm]

/-- the form of the facet `F` as a linear form on `ℝ × ℝ^4` -/
def ph (b : Facet v → ℝ) (a : Facet v → Fin 4 → ℝ) (F : Facet v) : (ℝ × (Fin 4 → ℝ)) →ₗ[ℝ] ℝ where
  toFun u := av v b a F ⬝ᵥ (Fin.cons u.1 u.2 : Fin 5 → ℝ)
  map_add' u w := by
    have : (Fin.cons (u + w).1 (u + w).2 : Fin 5 → ℝ) = (Fin.cons u.1 u.2 : Fin 5 → ℝ) + (Fin.cons w.1 w.2 : Fin 5 → ℝ) := by
      funext k; refine Fin.cases ?_ (fun k => ?_) k <;> rfl
    rw [this, dotProduct_add]
  map_smul' c u := by
    have : (Fin.cons (c • u).1 (c • u).2 : Fin 5 → ℝ) = c • (Fin.cons u.1 u.2 : Fin 5 → ℝ) := by
      funext k; refine Fin.cases ?_ (fun k => ?_) k <;> rfl
    rw [this, dotProduct_smul]; rfl

theorem ph_one (F : Facet v) (i : ι) : ph b a F (1, v i) = av v b a F ⬝ᵥ xv v i := rfl

theorem ph_zero (hf : AreFacetForms v b a) (F : Facet v) (i : ι) : av v b a F ⬝ᵥ xv v i = 0 ↔ i ∈ F.1 := by
  have : av v b a F ⬝ᵥ xv v i = b F + ∑ k, a F k * v i k := by simp [av, xv, dotProduct, Fin.sum_univ_succ]
  rw [this]; exact (hf F i).2

/-- a flex from the changes of the vertices and the changes of the forms -/
theorem flex_of (u : ι → ℝ × (Fin 4 → ℝ)) (ψ : Facet v → (ℝ × (Fin 4 → ℝ)) →ₗ[ℝ] ℝ) (h : ∀ F i, i ∈ F.1 → ψ F (1, v i) + ph b a F (u i) = 0) :
    ∃ p ∈ flexes v b a, ∀ F i, prt b a p F i = ψ F (1, v i) + ph b a F (u i) := by
  let p : (ι → Fin 5 → ℝ) × (Facet v → Fin 5 → ℝ) := (fun i => Fin.cons (u i).1 (u i).2, fun F => fv (ψ F))
  have e : ∀ F i, prt b a p F i = ψ F (1, v i) + ph b a F (u i) := fun F i => by
    show fv (ψ F) ⬝ᵥ xv v i + _ = _
    rw [← fv_dot (ψ F) (1, v i)]; rfl
  exact ⟨p, fun F i hi => (e F i).trans (h F i hi), e⟩

/-- two forms that are zero on a facet are proportional -/
theorem form_unique (F : Facet v) (φ ψ : (ℝ × (Fin 4 → ℝ)) →ₗ[ℝ] ℝ) (h1 : ∀ i ∈ F.1, φ (1, v i) = 0) (h2 : ∀ i ∈ F.1, ψ (1, v i) = 0) (h0 : φ ≠ 0) : ∃ c : ℝ, ψ = c • φ := by
  let S := Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin 4 → ℝ))) '' F.1)
  have s1 : S ≤ LinearMap.ker φ := Submodule.span_le.2 (by rintro _ ⟨i, hi, rfl⟩; exact h1 i hi)
  have s2 : S ≤ LinearMap.ker ψ := Submodule.span_le.2 (by rintro _ ⟨i, hi, rfl⟩; exact h2 i hi)
  have s3 : finrank ℝ S = 4 := F.2.2
  obtain ⟨w, hw⟩ : ∃ w, φ w ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (LinearMap.ext h)
  have s4 : S = LinearMap.ker φ := by
    refine Submodule.eq_of_le_of_finrank_le s1 ?_
    have k1 := LinearMap.finrank_range_add_finrank_ker φ
    have k2 : 0 < finrank ℝ (LinearMap.range φ) := by
      have : Nontrivial (LinearMap.range φ) := ⟨⟨φ w, w, rfl⟩, 0, fun h => hw (congrArg Subtype.val h)⟩
      exact finrank_pos
    have k3 : finrank ℝ (ℝ × (Fin 4 → ℝ)) = 5 := by simp
    omega
  refine ⟨ψ w / φ w, LinearMap.ext fun x => ?_⟩
  have k : x - (φ x / φ w) • w ∈ LinearMap.ker ψ := by
    refine s2 ?_
    rw [s4, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hw, sub_self]
  rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul] at k
  rw [LinearMap.smul_apply, smul_eq_mul, sub_eq_zero.1 k]; field_simp

/-- a facet with at most four vertices has a form with arbitrary values at them -/
theorem form_values [Finite ι] (F : Facet v) (h : F.1.ncard ≤ 4) (t : ι → ℝ) : ∃ ψ : (ℝ × (Fin 4 → ℝ)) →ₗ[ℝ] ℝ, ∀ i ∈ F.1, ψ (1, v i) = t i := by
  classical
  have : Fintype F.1 := Fintype.ofFinite _
  let w : F.1 → ℝ × (Fin 4 → ℝ) := fun i => (1, v i)
  have hr : Set.range w = (fun i => ((1, v i) : ℝ × (Fin 4 → ℝ))) '' F.1 := by rw [Set.image_eq_range]
  have li : LinearIndependent ℝ w := by
    rw [linearIndependent_iff_card_le_finrank_span, hr]
    have : finrank ℝ (Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin 4 → ℝ))) '' F.1)) = 4 := F.2.2
    show _ ≤ finrank ℝ (Submodule.span ℝ _)
    rw [this, ← Nat.card_eq_fintype_card]; exact h
  obtain ⟨g, hg⟩ := LinearMap.exists_extend ((Basis.span li).constr ℝ fun i : F.1 => t i)
  refine ⟨g, fun i hi => ?_⟩
  have h1 := LinearMap.congr_fun hg (Basis.span li ⟨i, hi⟩)
  rw [Basis.constr_basis] at h1
  rw [← h1, LinearMap.comp_apply, Submodule.subtype_apply, Basis.span_apply]

end general

section special

open PT4.Red PT4.Arith PT4.Acn PT4.PapForm PL.U3

variable {a b : ℕ}

/-- the value at `(k + τ, l)` on a grid edge -/
def edL (k τ l : ℝ) : (Fin 5 → ℝ) →ₗ[ℝ] ℝ where
  toFun e := edgeVal k τ l (fn e)
  map_add' e e' := by simp only [edgeVal, fn, Pi.add_apply]; ring
  map_smul' c e := by simp only [edgeVal, fn, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- the derivative along the grid edge -/
def ddL (k l : ℝ) : (Fin 5 → ℝ) →ₗ[ℝ] ℝ where
  toFun e := fn e (k + 1) l - fn e k l
  map_add' e e' := by simp only [fn, Pi.add_apply]; ring
  map_smul' c e := by simp only [fn, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- a function moved by `(x0, z0)` -/
def sh (g : Fin 5 → ℝ) (x0 z0 : ℝ) : Fin 5 → ℝ :=
  ![g 0 - g 1 * x0 + g 2 * x0 ^ 2 - g 3 * z0 + g 4 * z0 ^ 2, g 1 - 2 * g 2 * x0, g 2, g 3 - 2 * g 4 * z0, g 4]

theorem fn_sh (g : Fin 5 → ℝ) (x0 z0 x z : ℝ) : fn (sh g x0 z0) x z = fn g (x - x0) (z - z0) := by
  simp only [fn, sh, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- the changes of `W_1` and `W_2` for the numbers `d_1`, `d_3` of a copy -/
def gA (p q : ℝ) : Fin 5 → ℝ := ![380 / 3 * p, -200 / 3 * p, 0, -2935 / 9 * p + 10 * q, 715 / 9 * p - 10 * q]
def gB (p q : ℝ) : Fin 5 → ℝ := ![-40 * p + 30 / 7 * q, -300 / 7 * q, 0, 18 * p - 147 / 2 * q, -2 * p + 201 / 14 * q]

/-- the numbers `d_1, ..., d_7` of a copy -/
def dl (p q : ℝ) : Fin 7 → ℝ := ![p, -(p + 3 * q) / 30, q, 0, 0, 0, 0]

/-- the changes of the functions -/
def om (p q : Fin a → Fin b → ℝ) : Nms a b → Fin 5 → ℝ
  | .inr (.inr (.inl (i, j, κ))) => if κ = 4 then sh (gA (p i j) (q i j)) (12 + 17 * (i : ℕ)) (6 + 14 * (j : ℕ))
      else if κ = 5 then sh (gB (p i j) (q i j)) (12 + 17 * (i : ℕ)) (6 + 14 * (j : ℕ)) else 0
  | _ => 0

theorem om_zero (p q : Fin a → Fin b → ℝ) {w : Nms a b} (h : w ∉ Wset a b) : om p q w = 0 := by
  rcases w with t | t | ⟨i, j, κ⟩ | c
  · rfl
  · rfl
  · have k : ¬ 4 ≤ (κ : ℕ) := fun k => h ⟨⟨(i, j, κ), k⟩, rfl⟩
    have k1 : κ ≠ 4 := by rintro rfl; exact k (by decide)
    have k2 : κ ≠ 5 := by rintro rfl; exact k (by decide)
    simp only [om, k1, k2, ite_false]
  · rfl

/-- the calculation for the caps -/
theorem cap_calc (p q : ℝ) (ν : Fin 7) (κ : Fin 6) (hκ : κ = z1 ν ∨ κ = z2 ν) :
    dl p q ν * (Pr κ (kk ν + 1) (ll ν) - Pr κ (kk ν) (ll ν)) +
      ((1 - tt ν) * fn (if κ = 4 then gA p q else if κ = 5 then gB p q else 0) (kk ν) (ll ν) + tt ν * fn (if κ = 4 then gA p q else if κ = 5 then gB p q else 0) (kk ν + 1) (ll ν)) = 0 := by
  fin_cases ν <;> rcases hκ with rfl | rfl <;>
    simp [dl, Pr, co, z1, z2, kk, ll, tt, nt, fn, gA, gB] <;> ring

theorem gad_edge (i : Fin a) (j : Fin b) (ν : Fin 7) (κ : Fin 6) :
    ddL (kC i ν) (lC j ν) (gad a b (i, j, κ)).vec = Pr κ (kk ν + 1) (ll ν) - Pr κ (kk ν) (ll ν) := by
  show fn _ _ _ - fn _ _ _ = _
  rw [fn_vec, fn_vec, gad_F, gad_F]
  simp only [kC, lC]; push_cast
  congr 2 <;> ring

/-- the incidences on the facets at the seven points -/
theorem edge_eq (p q : Fin a → Fin b → ℝ) (i : Fin a) (j : Fin b) (ν : Fin 7) (w : Nms a b) (hw : w ∈ five i j ν) :
    dl (p i j) (q i j) ν * ddL (kC i ν) (lC j ν) (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) w) + edL (kC i ν) (tt ν) (lC j ν) (om p q w) = 0 := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := tab_num ν
  obtain ⟨-, -, b1, b2⟩ := tabB (num ν)
  have hi := i.isLt
  have hj := j.isLt
  set s : Gs a b := (i, j, num ν) with hs
  have ek : kC i ν = (pk s : ℕ) := by simp only [kC, pk, hs, n1]; push_cast; ring
  have el : lC j ν = (pr s : ℕ) := by simp only [lC, pr, hs, n3]; push_cast; ring
  have r1 : 1 ≤ pr s := by simp only [pr]; omega
  have bk : pk s + 2 < 17 * a + 1 := by simp only [pk, hs]; omega
  have bl : pr s + 1 < 14 * b + 1 := by simp only [pr, hs]; omega
  have nA : nn (17 * a + 1) ∅ = 17 * a + 102 := by simp only [nn, Finset.card_empty]
  have mB : mm (14 * b + 1) = 14 * b + 102 := rfl
  have cap : ∀ κ, κ = z1 ν ∨ κ = z2 ν → dl (p i j) (q i j) ν * ddL (kC i ν) (lC j ν) (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) (.inr (.inr (.inl (i, j, κ))))) +
      edL (kC i ν) (tt ν) (lC j ν) (om p q (.inr (.inr (.inl (i, j, κ))))) = 0 := by
    intro κ hκ
    have h1 : ddL (kC i ν) (lC j ν) (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) (.inr (.inr (.inl (i, j, κ))))) = _ := gad_edge i j ν κ
    have h2 : om p q (.inr (.inr (.inl (i, j, κ)))) = sh (if κ = 4 then gA (p i j) (q i j) else if κ = 5 then gB (p i j) (q i j) else 0) (12 + 17 * (i : ℕ)) (6 + 14 * (j : ℕ)) := by
      simp only [om]
      split_ifs
      · rfl
      · rfl
      · funext m; fin_cases m <;> simp [sh]
    rw [h1, h2, ← cap_calc (p i j) (q i j) ν κ hκ]
    congr 1
    show edgeVal _ _ _ (fn _) = _
    simp only [edgeVal, fn_sh, kC, lC]; push_cast
    congr 3 <;> ring
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · have : vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) (.inl ((kC i ν : ℤ) : ZMod _)) = ![(pk s : ℝ) * (pk s + 1), -(2 * pk s + 1), 1, 0, 0] := by
      rw [ek, Int.cast_natCast]; exact vecV (by omega)
    rw [this, show om p q (.inl ((kC i ν : ℤ) : ZMod _)) = 0 from rfl, map_zero, ek]
    show _ * (fn _ _ _ - fn _ _ _) + 0 = 0
    simp only [fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
  · have e : ((lC j ν - 1 : ℤ) : ZMod (mm (14 * b + 1))) = ((pr s - 1 : ℕ) : ZMod (mm (14 * b + 1))) := by
      rw [el, Nat.cast_sub r1]; push_cast; ring
    rw [e, vecU (by omega), show om p q (.inr (.inl ((pr s - 1 : ℕ) : ZMod _))) = 0 from rfl, map_zero, el]
    show _ * (fn _ _ _ - fn _ _ _) + 0 = 0
    simp only [fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
  · have : vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) (.inr (.inl ((lC j ν : ℤ) : ZMod _))) = ![(pr s : ℝ) * (pr s + 1), 0, 0, -(2 * pr s + 1), 1] := by
      rw [el, Int.cast_natCast]; exact vecU (by omega)
    rw [this, show om p q (.inr (.inl ((lC j ν : ℤ) : ZMod _))) = 0 from rfl, map_zero, el]
    show _ * (fn _ _ _ - fn _ _ _) + 0 = 0
    simp only [fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
  · exact cap _ (Or.inl rfl)
  · exact cap _ (Or.inr rfl)

/-- the facet at the point `s_ν` as the zero set of its form -/
theorem mset_zero (i : Fin a) (j : Fin b) (ν : Fin 7) (w : Nms a b) :
    w ∈ mset (i, j, num ν) ↔ edL (kC i ν) (tt ν) (lC j ν) (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) w) = 0 := by
  obtain ⟨n1, n2, n3, -⟩ := tab_num ν
  have ek : kC i ν = (pk (i, j, num ν) : ℕ) := by simp only [kC, pk, n1]; push_cast; ring
  have el : lC j ν = (pr (i, j, num ν) : ℕ) := by simp only [lC, pr, n3]; push_cast; ring
  have ev : ∀ e : Fin 5 → ℝ, edgeVal (kC i ν) (tt ν) (lC j ν) (fn e) = PT4.Red.T (spt (px (i, j, num ν)) (pk (i, j, num ν))) (pt (pr (i, j, num ν) : ℝ)) e := by
    intro e
    rw [ek, el, pk_px]
    simp only [edgeVal, fn, PT4.Red.T, spt, pt, tt, n2]
    push_cast; ring
  show _ ↔ edgeVal _ _ _ (fn _) = 0
  rw [ev]
  exact ((spec_val (gad_spc a b) (i, j, num ν) w).2).symm

theorem mset_five (i : Fin a) (j : Fin b) (ν : Fin 7) : mset (i, j, num ν) = five i j ν := by
  obtain ⟨Θ, l, h⟩ := acn_model a b
  rw [← (five_gen a b _ Θ l (fun v => (h v).1) (fun v => (h v).2) i j ν).2.2.1]
  ext w; exact mset_zero i j ν w

theorem num_num : ∀ ν : Fin 7, num (num ν) = ν := by decide +kernel

theorem mset_W (s : Gs a b) : ∃ w ∈ mset s, w ∈ Wset a b := by
  rcases tabW s.2.2 with k | k
  · exact ⟨.inr (.inr (.inl (p1 s))), Or.inl rfl, ⟨⟨p1 s, k⟩, rfl⟩⟩
  · exact ⟨.inr (.inr (.inl (p2 s))), Or.inr rfl, ⟨⟨p2 s, k⟩, rfl⟩⟩

/-- an open cell whose facet contains neither of two given `v_t` -/
theorem avoid_pair (t t' : ZMod (nn (17 * a + 1) ∅)) : ∃ x : Cel a b, ok (17 * a + 1) (14 * b + 1) ∅ (gad a b) x.1 x.2 ∧ (.inl t : Nms a b) ∉ cset x ∧ (.inl t' : Nms a b) ∉ cset x := by
  classical
  have hn : 100 ≤ nn (17 * a + 1) ∅ := by rw [nA_eq]; omega
  obtain ⟨c, hc⟩ : ∃ c, c ∉ ({t, t + 1, t', t' + 1} : Finset (ZMod (nn (17 * a + 1) ∅))) := by
    by_contra hk
    push Not at hk
    have h1 := Finset.card_le_card (fun c _ => hk c : (Finset.univ : Finset (ZMod (nn (17 * a + 1) ∅))) ⊆ _)
    rw [Finset.card_univ, ZMod.card] at h1
    have h2 := Finset.card_le_four (a := t) (b := t + 1) (c := t') (d := t' + 1)
    omega
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  obtain ⟨r, hr, -, -⟩ := col_free (gad_sys a b) c 0 0
  exact ⟨(c, r), hr, fun h => h.elim hc.1 hc.2.1, fun h => h.elim hc.2.2.1 hc.2.2.2⟩

/-- **`P(a,b)` has at least `2ab` nontrivial first-order flexes.** -/
theorem flexes_pab (a b : ℕ) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) {β : Facet P → ℝ} {α : Facet P → Fin 4 → ℝ} (hf : AreFacetForms P β α) :
    2 * (a * b) ≤ finrank ℝ (flexes P β α ⧸ (trivialFlexes P β α).comap (flexes P β α).subtype) := by
  classical
  have hPv := ((prop_acnunique a b).2 P hP).1
  have iso := proj_combIso (model_proj hP.isModel)
  have : Finite (NmP a b) := Finite.of_equiv _ (ren a b)
  let : Fintype (NmP a b) := Fintype.ofFinite _
  let σ := ren a b
  let e : {Z : Set (Nms a b) // PT4Fin.IsFacet (acn a b) Z} ≃ Facet P := (facetEquiv iso).trans (Equiv.subtypeEquivRight (PT4Fin.isFacet_iff P hPv))
  have mem : ∀ F i, σ i ∈ (e F).1 ↔ i ∈ F.1 := fun F i => σ.injective.mem_set_image
  have crd : ∀ F, (e F).1.ncard = F.1.ncard := fun F => Set.ncard_image_of_injective _ σ.injective
  obtain ⟨-, ⟨Θ, l, hΘ⟩, -⟩ := hP.isModel
  let V : Nms a b → Fin 5 → ℝ := vec (17 * a + 1) (14 * b + 1) ∅ (gad a b)
  have hV : ∀ w, Θ.symm (1, P (σ w)) = (l (σ w))⁻¹ • V w := fun w => by
    have h := (hΘ (σ w)).2
    rw [ren_vec] at h
    rw [LinearEquiv.symm_apply_eq, map_smul, h, smul_smul, inv_mul_cancel₀ (hΘ (σ w)).1.ne', one_smul]
  -- the flexes of the proof
  have ex : ∀ p q : Fin a → Fin b → ℝ, ∃ f ∈ flexes P β α,
      (∀ (x : Cel a b) (o : ok (17 * a + 1) (14 * b + 1) ∅ (gad a b) x.1 x.2) (w : Nms a b), w ∉ Wset a b → prt β α f (e ⟨cset x, cset_facet x o⟩) (σ w) = 0) ∧
      ∀ (i : Fin a) (j : Fin b) (ν : Fin 7) (w : Nms a b), w ∉ Wset a b →
        prt β α f (e ⟨mset (i, j, num ν), mset_facet _⟩) (σ w) * edL (kC i ν) (tt ν) (lC j ν) (V w) =
          dl (p i j) (q i j) ν * ddL (kC i ν) (lC j ν) (V w) * (av P β α (e ⟨mset (i, j, num ν), mset_facet _⟩) ⬝ᵥ xv P (σ w)) := by
    intro p q
    let u : NmP a b → ℝ × (Fin 4 → ℝ) := fun y => (l y)⁻¹ • Θ (om p q (σ.symm y))
    have uz : ∀ w, w ∉ Wset a b → u (σ w) = 0 := fun w hw => by
      show (l (σ w))⁻¹ • Θ (om p q (σ.symm (σ w))) = 0
      rw [σ.symm_apply_apply, om_zero p q hw, map_zero, smul_zero]
    have key : ∀ F : {Z : Set (Nms a b) // PT4Fin.IsFacet (acn a b) Z}, ∃ ψ : (ℝ × (Fin 4 → ℝ)) →ₗ[ℝ] ℝ, (∀ y ∈ (e F).1, ψ (1, P y) + ph β α (e F) (u y) = 0) ∧
        ((∀ w ∈ F.1, w ∉ Wset a b) → ψ = 0) ∧ ∀ i j ν, F.1 = mset (i, j, num ν) → ∃ c : ℝ, ph β α (e F) = c • (edL (kC i ν) (tt ν) (lC j ν)).comp Θ.symm.toLinearMap ∧
          ψ = (c * dl (p i j) (q i j) ν) • (ddL (kC i ν) (lC j ν)).comp Θ.symm.toLinearMap := by
      intro F
      by_cases rg : ∀ w ∈ F.1, w ∉ Wset a b
      · refine ⟨0, fun y hy => ?_, fun _ => rfl, fun i j ν h => ?_⟩
        · obtain ⟨w, rfl⟩ := σ.surjective y
          rw [uz w (rg w ((mem F w).1 hy)), map_zero, LinearMap.zero_apply, add_zero]
        · obtain ⟨w, h1, h2⟩ := mset_W (i, j, num ν)
          exact absurd h2 (rg w (by rw [h]; exact h1))
      rcases facet_card F.2 rg with h4 | ⟨⟨i, j, m⟩, hs⟩
      · obtain ⟨ψ, hψ⟩ := form_values (e F) (by rw [crd]; exact h4) fun y => - ph β α (e F) (u y)
        refine ⟨ψ, fun y hy => by rw [hψ y hy, neg_add_cancel], fun h => absurd h rg, fun i j ν h => ?_⟩
        have := mset_ncard (i, j, num ν)
        rw [← h] at this; omega
      · obtain ⟨ν, rfl⟩ : ∃ ν, num ν = m := ⟨num m, num_num m⟩
        let E := (edL (kC i ν) (tt ν) (lC j ν)).comp Θ.symm.toLinearMap
        have E1 : ∀ w, E (1, P (σ w)) = (l (σ w))⁻¹ * edL (kC i ν) (tt ν) (lC j ν) (V w) := fun w => by
          show edL _ _ _ (Θ.symm (1, P (σ w))) = _
          rw [hV, map_smul, smul_eq_mul]
        have hE : ∀ w, E (1, P (σ w)) = 0 ↔ w ∈ F.1 := fun w => by
          rw [E1, mul_eq_zero, hs, mset_zero]
          exact ⟨fun h => h.resolve_left (inv_ne_zero (hΘ (σ w)).1.ne'), Or.inr⟩
        obtain ⟨c, hc⟩ := form_unique (e F) E (ph β α (e F)) (fun y hy => by
            obtain ⟨w, rfl⟩ := σ.surjective y
            exact (hE w).2 ((mem F w).1 hy)) (fun y hy => (ph_zero hf _ _).2 hy) (fun h => by
            obtain ⟨t, ht⟩ := facet_avoid F.2
            exact ht ((hE _).1 (by rw [h]; rfl)))
        refine ⟨(c * dl (p i j) (q i j) ν) • (ddL (kC i ν) (lC j ν)).comp Θ.symm.toLinearMap, fun y hy => ?_, fun h => absurd h rg, fun i' j' ν' h => ?_⟩
        · obtain ⟨w, rfl⟩ := σ.surjective y
          have hw : w ∈ five i j ν := by rw [← mset_five, ← hs]; exact (mem F w).1 hy
          have k := edge_eq p q i j ν w hw
          rw [hc]
          show (c * dl (p i j) (q i j) ν) * ddL _ _ (Θ.symm (1, P (σ w))) + c * edL _ _ _ (Θ.symm ((l (σ w))⁻¹ • Θ (om p q (σ.symm (σ w))))) = 0
          rw [hV, map_smul, map_smul, map_smul, LinearEquiv.symm_apply_apply, σ.symm_apply_apply, smul_eq_mul, smul_eq_mul]
          linear_combination c * (l (σ w))⁻¹ * k
        · rw [hs] at h
          have h := mset_inj h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, h'⟩ := h
          have h' : ν = ν' := by rw [← num_num ν, h', num_num]
          subst h'
          exact ⟨c, hc, rfl⟩
    choose ψ k1 k2 k3 using key
    obtain ⟨f, f1, f2⟩ := flex_of (b := β) (a := α) u (fun F => ψ (e.symm F)) (fun F y hy => by
      obtain ⟨F, rfl⟩ := e.surjective F
      rw [e.symm_apply_apply]; exact k1 F y hy)
    refine ⟨f, f1, fun x o w hw => ?_, fun i j ν w hw => ?_⟩
    · rw [f2, e.symm_apply_apply, k2 _ (cset_rig x), uz w hw, map_zero, LinearMap.zero_apply, add_zero]
    · rw [f2, e.symm_apply_apply, uz w hw, map_zero, add_zero]
      obtain ⟨c, h1, h2⟩ := k3 ⟨mset (i, j, num ν), mset_facet _⟩ i j ν rfl
      rw [← ph_one, h1, h2]
      show (c * dl (p i j) (q i j) ν) * ddL _ _ (Θ.symm (1, P (σ w))) * _ = _ * (c * edL _ _ _ (Θ.symm (1, P (σ w))))
      rw [hV, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  -- the cross differences
  let κ := Fin a × Fin b × Bool
  let μ : Bool → Fin 7 := fun c => cond c 0 2
  let pk' : κ → ℕ := fun k => pk (k.1, k.2.1, num (μ k.2.2))
  let y1 : κ → Nms a b := fun k => .inl ((pk' k - 1 : ℕ) : ZMod _)
  let y2 : κ → Nms a b := fun k => .inl ((pk' k + 1 : ℕ) : ZMod _)
  have hk : ∀ k, 1 ≤ pk' k ∧ pk' k + 2 < nn (17 * a + 1) ∅ := fun k => by
    obtain ⟨-, -, b1, -⟩ := tabB (num (μ k.2.2))
    have := k.1.isLt
    rw [nA_eq]; simp only [pk', pk]; omega
  have n1 : ∀ k, y1 k ∉ mset (k.1, k.2.1, num (μ k.2.2)) := fun k h => by
    have h : ((pk' k - 1 : ℕ) : ZMod (nn (17 * a + 1) ∅)).val = pk' k := h
    have := hk k
    rw [ZMod.val_natCast_of_lt (by omega)] at h; omega
  have n2 : ∀ k, y2 k ∉ mset (k.1, k.2.1, num (μ k.2.2)) := fun k h => by
    have h : ((pk' k + 1 : ℕ) : ZMod (nn (17 * a + 1) ∅)).val = pk' k := h
    have := hk k
    rw [ZMod.val_natCast_of_lt (by omega)] at h; omega
  have nW : ∀ t, (.inl t : Nms a b) ∉ Wset a b := by rintro t ⟨g, h⟩; cases h
  choose x o c1 c2 using fun k : κ => avoid_pair (a := a) (b := b) ((pk' k - 1 : ℕ) : ZMod _) ((pk' k + 1 : ℕ) : ZMod _)
  let F : κ → Facet P := fun k => e ⟨mset (k.1, k.2.1, num (μ k.2.2)), mset_facet _⟩
  let G : κ → Facet P := fun k => e ⟨cset (x k), cset_facet (x k) (o k)⟩
  have m1 : ∀ k, av P β α (F k) ⬝ᵥ xv P (σ (y1 k)) ≠ 0 := fun k h => n1 k ((mem _ _).1 ((ph_zero hf _ _).1 h))
  have m2 : ∀ k, av P β α (F k) ⬝ᵥ xv P (σ (y2 k)) ≠ 0 := fun k h => n2 k ((mem _ _).1 ((ph_zero hf _ _).1 h))
  have card : Fintype.card κ = 2 * (a * b) := by simp [κ]; ring
  rw [← card]
  refine finrank_ge F G (fun k => σ (y1 k)) (fun k => σ (y2 k)) m1 m2
    (fun k h => c1 k ((mem _ _).1 ((ph_zero hf _ _).1 h))) (fun k h => c2 k ((mem _ _).1 ((ph_zero hf _ _).1 h))) fun t => ?_
  obtain ⟨f, f1, f2, f3⟩ := ex (fun i j => 9 / 100 * t (i, j, true)) (fun i j => 6 / 25 * t (i, j, false))
  refine ⟨f, f1, fun k => ?_⟩
  have g1 : prt β α f (G k) (σ (y1 k)) = 0 := f2 (x k) (o k) _ (nW _)
  have g2 : prt β α f (G k) (σ (y2 k)) = 0 := f2 (x k) (o k) _ (nW _)
  have g3 := f3 k.1 k.2.1 (μ k.2.2) (y1 k) (nW _)
  have g4 := f3 k.1 k.2.1 (μ k.2.2) (y2 k) (nW _)
  have ek : ((kC k.1 (μ k.2.2) : ℤ) : ℝ) = (pk' k : ℕ) := by
    obtain ⟨n1, -⟩ := tab_num (μ k.2.2)
    have : kC k.1 (μ k.2.2) = (pk' k : ℕ) := by simp only [kC, pk', pk, n1]; push_cast; ring
    rw [this, Int.cast_natCast]
  have hk1 := hk k
  have w1 : V (y1 k) = ![((pk' k - 1 : ℕ) : ℝ) * (((pk' k - 1 : ℕ) : ℝ) + 1), -(2 * ((pk' k - 1 : ℕ) : ℝ) + 1), 1, 0, 0] := vecV (by omega)
  have w2 : V (y2 k) = ![((pk' k + 1 : ℕ) : ℝ) * (((pk' k + 1 : ℕ) : ℝ) + 1), -(2 * ((pk' k + 1 : ℕ) : ℝ) + 1), 1, 0, 0] := vecV (by omega)
  have a1 : ∀ τ l : ℝ, edL (pk' k : ℕ) τ l (V (y1 k)) = 2 * τ ∧ ddL (pk' k : ℕ) l (V (y1 k)) = 2 := fun τ l => by
    rw [w1, Nat.cast_sub hk1.1]
    constructor
    · show edgeVal _ _ _ (fn _) = _
      simp only [edgeVal, fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
    · show fn _ _ _ - fn _ _ _ = _
      simp only [fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
  have a2 : ∀ τ l : ℝ, edL (pk' k : ℕ) τ l (V (y2 k)) = 2 * (1 - τ) ∧ ddL (pk' k : ℕ) l (V (y2 k)) = -2 := fun τ l => by
    rw [w2]
    constructor
    · show edgeVal _ _ _ (fn _) = _
      simp only [edgeVal, fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
    · show fn _ _ _ - fn _ _ _ = _
      simp only [fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
  rw [ek, (a1 _ _).1, (a1 0 _).2] at g3
  rw [ek, (a2 _ _).1, (a2 0 _).2] at g4
  rw [g1, g2, zero_div, zero_div, sub_zero, add_zero]
  have q1 : prt β α f (F k) (σ (y1 k)) / (av P β α (F k) ⬝ᵥ xv P (σ (y1 k))) * tt (μ k.2.2) = dl (9 / 100 * t (k.1, k.2.1, true)) (6 / 25 * t (k.1, k.2.1, false)) (μ k.2.2) := by
    rw [div_mul_eq_mul_div, div_eq_iff (m1 k)]; linear_combination g3 / 2
  have q2 : prt β α f (F k) (σ (y2 k)) / (av P β α (F k) ⬝ᵥ xv P (σ (y2 k))) * (1 - tt (μ k.2.2)) = - dl (9 / 100 * t (k.1, k.2.1, true)) (6 / 25 * t (k.1, k.2.1, false)) (μ k.2.2) := by
    rw [div_mul_eq_mul_div, div_eq_iff (m2 k)]; linear_combination g4 / 2
  generalize prt β α f (F k) (σ (y1 k)) / (av P β α (F k) ⬝ᵥ xv P (σ (y1 k))) = X1 at q1 ⊢
  generalize prt β α f (F k) (σ (y2 k)) / (av P β α (F k) ⬝ᵥ xv P (σ (y2 k))) = X2 at q2 ⊢
  obtain ⟨i, j, c⟩ := k
  cases c
  · have h1 : tt (μ false) = 2 / 5 := by simp [μ, tt, nt]; norm_num
    have h2 : ∀ p q, dl p q (μ false) = q := fun p q => rfl
    simp only [h1, h2] at q1 q2
    show X1 - X2 = t (i, j, false)
    linarith
  · have h1 : tt (μ true) = 1 / 10 := by simp [μ, tt, nt]; norm_num
    have h2 : ∀ p q, dl p q (μ true) = p := fun p q => rfl
    simp only [h1, h2] at q1 q2
    show X1 - X2 = t (i, j, true)
    linarith

end special

end

end UniquePolytopes.Strength

#print axioms UniquePolytopes.Strength.flexes_pab
