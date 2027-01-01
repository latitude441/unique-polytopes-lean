/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Solution
public import UniquePolytopes.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Normalization of a holomorphic family of vectors and forms

HAND PROOF. Let `X_i(t)`, `A_F(t)` be holomorphic near `t = 0`, let `T` be a tree on the vertices and forms, and let `a_F(x_i) != 0` for each edge, where `x = X(0)`, `a = A(0)`. Take the factor 1 at a root of the tree. The path from a node to the root gives the factor of the
node as a product of values `A_F(X_i)/a_F(x_i)` and of their inverses, so that `c_i c_F A_F(t)(X_i(t)) = a_F(x_i)` for each edge: two adjacent nodes `u`, `w` have paths that differ by the edge, because paths in a tree are unique. The factors are holomorphic and 1 at `t = 0`.
If five vectors `x_(B j)` are a basis, then `c X_(B j)(t)` is a basis for small `t`, and the linear map `g(t)` that sends it to `x_(B j)` is holomorphic (Cramer) and is 1 at `t = 0`. The family `c_i g(X_i)`, `c_F A_F g^(-1)` is normalized. The last lemma: a form that is zero at four independent
vectors extends to a holomorphic family of forms that are zero at a holomorphic family of four vectors (Cramer again).

FIDELITY. These are auxiliary statements of the theorem `nodes` (module `ProductOfNodes`). They have no row of their own in `CLAIMS.tsv`.
-/

namespace UniquePolytopes.Strength.Nrm

open Matrix Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem an_dot {n : ℕ} {u w : E → Fin n → ℂ} {t0 : E} (hu : ∀ k, AnalyticAt ℂ (fun t => u t k) t0) (hw : ∀ k, AnalyticAt ℂ (fun t => w t k) t0) : AnalyticAt ℂ (fun t => u t ⬝ᵥ w t) t0 := by
  simp only [dotProduct]
  exact Finset.analyticAt_fun_sum _ fun k _ => (hu k).mul (hw k)

theorem an_det {n : ℕ} {M : E → Matrix (Fin n) (Fin n) ℂ} {t0 : E} (h : ∀ i j, AnalyticAt ℂ (fun t => M t i j) t0) : AnalyticAt ℂ (fun t => (M t).det) t0 := by
  simp only [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun i _ => h _ _)

theorem an_inv {n : ℕ} {M : E → Matrix (Fin n) (Fin n) ℂ} {t0 : E} (h : ∀ i j, AnalyticAt ℂ (fun t => M t i j) t0) (d : (M t0).det ≠ 0) (i j : Fin n) :
    AnalyticAt ℂ (fun t => (M t)⁻¹ i j) t0 := by
  have e : (fun t => (M t)⁻¹ i j) = fun t => ((M t).det)⁻¹ * ((M t).updateRow j (Pi.single i 1)).det := by
    funext t
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv', Matrix.adjugate_apply]
  rw [e]
  refine ((an_det h).inv d).mul (an_det fun p q => ?_)
  by_cases hp : p = j
  · subst hp; simp only [Matrix.updateRow_self]; exact analyticAt_const
  · simp only [Matrix.updateRow_ne hp]; exact h p q

section tree

variable {V : Type}

/-- the factor of the first node of a walk -/
noncomputable def fac (ρ : V → V → E → ℂ) : ∀ {u w : V} {T : SimpleGraph V}, T.Walk u w → E → ℂ
  | _, _, _, .nil => fun _ => 1
  | u, _, _, .cons (v := v) _ p => fun t => (ρ u v t)⁻¹ * (fac ρ p t)⁻¹

theorem fac_nil {T : SimpleGraph V} (ρ : V → V → E → ℂ) (u : V) : fac ρ (.nil : T.Walk u u) = fun _ => 1 := by rw [fac]

theorem fac_cons {T : SimpleGraph V} (ρ : V → V → E → ℂ) {u v w : V} (h : T.Adj u v) (p : T.Walk v w) : fac ρ (.cons h p) = fun t => (ρ u v t)⁻¹ * (fac ρ p t)⁻¹ := by rw [fac]

theorem fac_an {T : SimpleGraph V} (ρ : V → V → E → ℂ) (an : ∀ u w, T.Adj u w → AnalyticAt ℂ (ρ u w) 0) (one : ∀ u w, T.Adj u w → ρ u w 0 = 1) {u w : V} (p : T.Walk u w) :
    AnalyticAt ℂ (fac ρ p) 0 ∧ fac ρ p 0 = 1 := by
  induction p with
  | nil => rw [fac_nil]; exact ⟨analyticAt_const, rfl⟩
  | cons h p ih =>
    rw [fac_cons]
    refine ⟨((an _ _ h).inv (by rw [one _ _ h]; exact one_ne_zero)).mul (ih.1.inv (by rw [ih.2]; exact one_ne_zero)), ?_⟩
    show (ρ _ _ 0)⁻¹ * (fac ρ p 0)⁻¹ = 1
    rw [one _ _ h, ih.2]; simp

theorem tree_factors [Finite V] {T : SimpleGraph V} (hT : T.IsTree) (ρ : V → V → E → ℂ) (symm : ∀ u w, ρ u w = ρ w u) (an : ∀ u w, T.Adj u w → AnalyticAt ℂ (ρ u w) 0)
    (one : ∀ u w, T.Adj u w → ρ u w 0 = 1) :
    ∃ c : V → E → ℂ, (∀ u, AnalyticAt ℂ (c u) 0 ∧ c u 0 = 1) ∧ ∀ᶠ t in 𝓝 0, (∀ u, c u t ≠ 0) ∧ ∀ u w, T.Adj u w → c u t * c w t * ρ u w t = 1 := by
  classical
  obtain ⟨r⟩ := hT.connected.nonempty
  choose p hp hu using fun u => hT.existsUnique_path u r
  let c : V → E → ℂ := fun u => fac ρ (p u)
  have hc : ∀ u, AnalyticAt ℂ (c u) 0 ∧ c u 0 = 1 := fun u => fac_an ρ an one (p u)
  have step : ∀ u w (h : T.Adj u w), p u = .cons h (p w) ∨ p w = .cons h.symm (p u) := by
    intro u w h
    by_cases k : u ∈ (p w).support
    · right
      have h1 : (p w).takeUntil u k = .cons h.symm .nil :=
        (hT.existsUnique_path w u).unique ((hp w).takeUntil k) (by
          rw [SimpleGraph.Walk.cons_isPath_iff]
          exact ⟨SimpleGraph.Walk.IsPath.nil, by simpa using h.ne'⟩)
      have h2 : (p w).dropUntil u k = p u := hu u _ ((hp w).dropUntil k)
      have h3 := (p w).take_spec k
      rw [h1, h2] at h3
      exact h3.symm
    · left
      exact (hu u _ ((SimpleGraph.Walk.cons_isPath_iff h (p w)).2 ⟨hp w, k⟩)).symm
  refine ⟨c, hc, ?_⟩
  have e1 : ∀ᶠ t in 𝓝 (0 : E), ∀ u, c u t ≠ 0 := eventually_all.2 fun u => (hc u).1.continuousAt.eventually_ne (by rw [(hc u).2]; exact one_ne_zero)
  have e2 : ∀ᶠ t in 𝓝 (0 : E), ∀ u w, T.Adj u w → ρ u w t ≠ 0 := eventually_all.2 fun u => eventually_all.2 fun w => by
    by_cases h : T.Adj u w
    · filter_upwards [(an u w h).continuousAt.eventually_ne (by rw [one u w h]; exact one_ne_zero)] with t ht _ using ht
    · exact Eventually.of_forall fun t k => absurd k h
  filter_upwards [e1, e2] with t h1 h2
  refine ⟨h1, fun u w h => ?_⟩
  have g1 := h1 u
  have g2 := h1 w
  have g3 := h2 u w h
  rcases step u w h with k | k
  · have : c u t = (ρ u w t)⁻¹ * (c w t)⁻¹ := by show fac ρ (p u) t = _; rw [k, fac_cons]
    rw [this]; field_simp
  · have : c w t = (ρ w u t)⁻¹ * (c u t)⁻¹ := by show fac ρ (p w) t = _; rw [k, fac_cons]
    rw [this, symm w u]; field_simp

end tree

/-- **Normalization.** -/
theorem normalize {ι Φ : Type} [Finite ι] [Finite Φ] {n : ℕ} (x : ι → Fin n → ℂ) (a : Φ → Fin n → ℂ) (X : E → ι → Fin n → ℂ) (A : E → Φ → Fin n → ℂ)
    (hX : ∀ i k, AnalyticAt ℂ (fun t => X t i k) 0) (hA : ∀ F k, AnalyticAt ℂ (fun t => A t F k) 0) (X0 : X 0 = x) (A0 : A 0 = a)
    (B : Fin n → ι) (hB : (Matrix.of fun k j => x (B j) k).det ≠ 0) {T : SimpleGraph (ι ⊕ Φ)} (hT : T.IsTree)
    (bip : ∀ u w, T.Adj u w → (∃ i F, u = .inl i ∧ w = .inr F) ∨ ∃ i F, w = .inl i ∧ u = .inr F) (off : ∀ i F, T.Adj (.inl i) (.inr F) → a F ⬝ᵥ x i ≠ 0) :
    ∃ (X' : E → ι → Fin n → ℂ) (A' : E → Φ → Fin n → ℂ) (c : ι → E → ℂ) (d : Φ → E → ℂ), (∀ i k, AnalyticAt ℂ (fun t => X' t i k) 0) ∧ (∀ F k, AnalyticAt ℂ (fun t => A' t F k) 0) ∧ X' 0 = x ∧ A' 0 = a ∧
      ∀ᶠ t in 𝓝 0, (∀ i, c i t ≠ 0) ∧ (∀ F, d F t ≠ 0) ∧ (∀ F i, A' t F ⬝ᵥ X' t i = d F t * c i t * (A t F ⬝ᵥ X t i)) ∧ (∀ j, X' t (B j) = x (B j)) ∧
        ∀ i F, T.Adj (.inl i) (.inr F) → A' t F ⬝ᵥ X' t i = a F ⬝ᵥ x i := by
  classical
  let q : Φ → ι → E → ℂ := fun F i t => (A t F ⬝ᵥ X t i) / (a F ⬝ᵥ x i)
  let ρ : ι ⊕ Φ → ι ⊕ Φ → E → ℂ := fun u w => match u, w with
    | .inl i, .inr F => q F i
    | .inr F, .inl i => q F i
    | _, _ => fun _ => 1
  have qa : ∀ F i, AnalyticAt ℂ (q F i) 0 := fun F i => by
    simp only [q, div_eq_mul_inv]; exact (an_dot (hA F) (hX i)).mul analyticAt_const
  have q1 : ∀ i F, T.Adj (.inl i) (.inr F) → q F i 0 = 1 := fun i F h => by
    show (A 0 F ⬝ᵥ X 0 i) / _ = 1
    rw [X0, A0]; exact div_self (off i F h)
  obtain ⟨c, hc, ev⟩ := tree_factors (E := E) hT ρ (by rintro (i | F) (i' | F') <;> rfl)
    (fun u w h => by
      rcases bip u w h with ⟨i, F, rfl, rfl⟩ | ⟨i, F, rfl, rfl⟩
      · exact qa F i
      · exact qa F i)
    (fun u w h => by
      rcases bip u w h with ⟨i, F, rfl, rfl⟩ | ⟨i, F, rfl, rfl⟩
      · exact q1 i F h
      · exact q1 i F h.symm)
  let M : E → Matrix (Fin n) (Fin n) ℂ := fun t => Matrix.of fun k j => c (.inl (B j)) t * X t (B j) k
  let M0 : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k j => x (B j) k
  have MM : M 0 = M0 := by
    ext k j
    show c (.inl (B j)) 0 * X 0 (B j) k = x (B j) k
    rw [(hc _).2, X0, one_mul]
  have aM : ∀ i j, AnalyticAt ℂ (fun t => M t i j) 0 := fun i j => (hc _).1.mul (hX _ _)
  have dM : (M 0).det ≠ 0 := by rw [MM]; exact hB
  have aG : ∀ i j, AnalyticAt ℂ (fun t => (M0 * (M t)⁻¹) i j) 0 := fun i j => by
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (an_inv aM dM k j)
  have aH : ∀ i j, AnalyticAt ℂ (fun t => (M t * M0⁻¹) i j) 0 := fun i j => by
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => (aM i k).mul analyticAt_const
  have u0 : IsUnit M0.det := isUnit_iff_ne_zero.2 hB
  refine ⟨fun t i => c (.inl i) t • ((M0 * (M t)⁻¹) *ᵥ X t i), fun t F => c (.inr F) t • (A t F ᵥ* (M t * M0⁻¹)), fun i => c (.inl i), fun F => c (.inr F), fun i k => ?_, fun F k => ?_, ?_, ?_, ?_⟩
  · exact (hc _).1.mul (an_dot (aG k) (hX i))
  · exact (hc _).1.mul (an_dot (hA F) fun j => aH j k)
  · funext i
    show c (.inl i) 0 • ((M0 * (M 0)⁻¹) *ᵥ X 0 i) = x i
    rw [(hc _).2, MM, Matrix.mul_nonsing_inv _ u0, X0, one_mulVec, one_smul]
  · funext F
    show c (.inr F) 0 • (A 0 F ᵥ* (M 0 * M0⁻¹)) = a F
    rw [(hc _).2, MM, Matrix.mul_nonsing_inv _ u0, A0, vecMul_one, one_smul]
  · filter_upwards [ev, (an_det aM).continuousAt.eventually_ne dM] with t ⟨h1, h2⟩ h3
    have u1 : IsUnit (M t).det := isUnit_iff_ne_zero.2 h3
    have id : (M t * M0⁻¹) * (M0 * (M t)⁻¹) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc M0⁻¹, Matrix.nonsing_inv_mul _ u0, Matrix.one_mul, Matrix.mul_nonsing_inv _ u1]
    have key : ∀ F i, (c (.inr F) t • (A t F ᵥ* (M t * M0⁻¹))) ⬝ᵥ (c (.inl i) t • ((M0 * (M t)⁻¹) *ᵥ X t i)) = c (.inr F) t * c (.inl i) t * (A t F ⬝ᵥ X t i) := fun F i => by
      rw [smul_dotProduct, dotProduct_smul, ← dotProduct_mulVec, mulVec_mulVec, id, one_mulVec, smul_eq_mul, smul_eq_mul, mul_assoc]
    refine ⟨fun i => h1 _, fun F => h1 _, key, fun j => ?_, fun i F h => ?_⟩
    · show c (.inl (B j)) t • ((M0 * (M t)⁻¹) *ᵥ X t (B j)) = x (B j)
      have e1 : c (.inl (B j)) t • X t (B j) = M t *ᵥ Pi.single j 1 := by
        rw [mulVec_single_one]; rfl
      rw [← mulVec_smul, e1, mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ u1, Matrix.mul_one, mulVec_single_one]; rfl
    · have h4 : c (.inl i) t * c (.inr F) t * ((A t F ⬝ᵥ X t i) / (a F ⬝ᵥ x i)) = 1 := h2 _ _ h
      have h5 := off i F h
      refine (key F i).trans ?_
      field_simp at h4
      linear_combination h4

/-- a form that is zero at four independent vectors moves with the vectors -/
theorem four_form (w : E → Fin 4 → Fin 5 → ℂ) (hw : ∀ j k, AnalyticAt ℂ (fun t => w t j k) 0) (w0 : Fin 4 → Fin 5 → ℝ) (h0 : ∀ j k, w 0 j k = (w0 j k : ℂ)) (li : LinearIndependent ℝ w0)
    (b : Fin 5 → ℂ) (hb : ∀ j, b ⬝ᵥ w 0 j = 0) : ∃ β : E → Fin 5 → ℂ, (∀ k, AnalyticAt ℂ (fun t => β t k) 0) ∧ β 0 = b ∧ ∀ᶠ t in 𝓝 0, ∀ j, β t ⬝ᵥ w t j = 0 := by
  obtain ⟨u, hu⟩ := exists_linearIndependent_cons_of_lt_finrank li (by simp)
  let N0 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of (Fin.cons u w0 : Fin 5 → Fin 5 → ℝ)
  have d0 : N0.det ≠ 0 := by
    have : LinearIndependent ℝ N0.row := hu
    have := (Matrix.linearIndependent_row_iff_isUnit).1 this
    exact ((Matrix.isUnit_iff_isUnit_det _).1 this).ne_zero
  let uc : Fin 5 → ℂ := fun k => u k
  let N : E → Matrix (Fin 5) (Fin 5) ℂ := fun t => Matrix.of (Fin.cons uc (w t) : Fin 5 → Fin 5 → ℂ)
  have N1 : N 0 = N0.map (algebraMap ℝ ℂ) := by
    ext i k
    refine Fin.cases rfl (fun j => ?_) i
    exact h0 j k
  have d1 : (N 0).det ≠ 0 := by
    rw [N1, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero _).2 d0
  have aN : ∀ i k, AnalyticAt ℂ (fun t => N t i k) 0 := fun i k => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact analyticAt_const
    · exact hw j k
  let r : Fin 5 → ℂ := Fin.cons (uc ⬝ᵥ b) 0
  have r0 : N 0 *ᵥ b = r := by
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    show w 0 j ⬝ᵥ b = 0
    rw [dotProduct_comm]; exact hb j
  refine ⟨fun t => (N t)⁻¹ *ᵥ r, fun k => an_dot (an_inv aN d1 k) fun _ => analyticAt_const, ?_, ?_⟩
  · show (N 0)⁻¹ *ᵥ r = b
    rw [← r0, mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 d1), one_mulVec]
  · filter_upwards [(an_det aN).continuousAt.eventually_ne d1] with t ht j
    have h1 : N t *ᵥ ((N t)⁻¹ *ᵥ r) = r := by rw [mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 ht), one_mulVec]
    rw [dotProduct_comm]
    exact congrFun h1 j.succ

end UniquePolytopes.Strength.Nrm

#print axioms UniquePolytopes.Strength.Nrm.normalize
#print axioms UniquePolytopes.Strength.Nrm.four_form
