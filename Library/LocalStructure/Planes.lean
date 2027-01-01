/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.IntegerFaces

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE PLANE STEP OF THE REDUCTION THEOREM OVER A LOCAL ALGEBRA A (residue field ℝ). In each A-lift of the table of a realization in ℝ^5, two real forms that kill all the vectors U r of one factor lift to two forms over A that kill all the lifted vectors of this factor.
HAND PROOF. (1) `genA`: five vectors over A whose residues are independent generate A^5 (the determinant has a residue that is not 0, so it is a unit). `liftkill`: if x_1..x_k in A^5 have independent residues and the real form l kills the residues, then a form over A with residue l kills
the x_a: take real forms R_b dual to the residues; the matrix G = (R_b(x_a)) has residue 1, so it is invertible, and l - sum_b c_b R_b with G c = (l(x_a)) works; c has residue 0.
(2) `combA`: a vector killed by the lifted forms of the valid cells (i,r), (i+1,r) is a combination over A of V i, U(r-1), U r: write it in the vectors V(i-1), V i, V(i+1), U(r-1), U r; the first form kills all but V(i+1), where its value is a unit; the second all but V(i-1).
(3) `stepA`: let the forms λ1, λ2 over A kill U(j-2), U(j-1), U j, and let row j have three domino caps. By (2) a domino cap W at the column i is x V i + y U j + b U(j+1) and also x' V i + d U(j-2) + d' U(j-1). The residue of b is not 0 (`bne`: else W is a multiple of V i over ℝ, and the
further rim cell gives W = 0). Apply λk: b λk(U(j+1)) = (x' - x) λk(V i). So λ1(U(j+1)) λ2(V i) = λ2(U(j+1)) λ1(V i), because b is a unit. Two of the three columns have V i, V q with λ1(V i) λ2(V q) - λ2(V i) λ1(V q) a unit (only the closing side i0 can be parallel to another side). So λ1, λ2 kill U(j+1).
No power of the maximal ideal is used, so A need not be Artinian. (4) `killA`: start with three neighbours (`liftkill`) and go round by (3), as in `planes` of `Library/NumberFields/Reduct.lean`.
FIDELITY. `Side` is the real table of `Library/NumberFields/Reduct.lean`; `SideA` says that VA, UA, WA, FA over A have the real vectors and forms as residues and that all incidences of valid cells hold over A. The statement is for every lift.

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
Let vectors over a test ring A lift the vectors of a real table, with forms over A for the valid cells. Then a real form that is 0 at the residues of vectors with independent residues lifts to a form over A that is 0 at the vectors (`liftkill`), and, if the real sides of the other factor are not parallel (but for one exception), two real forms that are 0 at all vectors of one factor lift to two forms over A that are 0 at all lifted vectors of this factor (`killA`).
-/

/-! # Local structure: planes

An extract: this file holds only the declarations that the theorems of this repository use. -/

open scoped Matrix
open Module PT4.Red
namespace PT4.LocSch

section lin

variable {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A)
theorem pv_mulVecA {k n : ℕ} (M : Matrix (Fin k) (Fin n) A) (x : Fin n → A) : L.pv (M *ᵥ x) = (M.map L.π) *ᵥ L.pv x := by
  funext i; simp [Loc.pv, Matrix.mulVec, dotProduct, map_sum, map_mul]

theorem det_unit {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (h : (M.map L.π).det ≠ 0) : IsUnit M.det := by
  apply L.unit
  have : L.π M.det = (M.map L.π).det := by
    have := RingHom.map_det (L.π : A →+* ℝ) M
    simpa [RingHom.mapMatrix_apply] using this
  rw [this]; exact h

/-- five vectors with independent residues generate A^5 -/
theorem genA {n : ℕ} (x : Fin n → Fin n → A) (h : LinearIndependent ℝ fun i => L.pv (x i)) (w : Fin n → A) : ∃ c : Fin n → A, w = ∑ i, c i • x i := by
  have hd : ((Matrix.of x).map L.π).det ≠ 0 := by
    have : LinearIndependent ℝ ((Matrix.of x).map L.π).row := h
    have u := Matrix.linearIndependent_row_iff_isUnit.1 this
    exact ((Matrix.isUnit_iff_isUnit_det _).1 u).ne_zero
  have hu := det_unit L _ hd
  refine ⟨w ᵥ* (Matrix.of x)⁻¹, ?_⟩
  have e : (w ᵥ* (Matrix.of x)⁻¹) ᵥ* (Matrix.of x) = w := by
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hu, Matrix.vecMul_one]
  conv_lhs => rw [← e]
  rw [Matrix.vecMul_eq_sum]; rfl

/-- a real form that kills the residues of vectors with independent residues lifts to a form that kills the vectors -/
theorem liftkill {k n : ℕ} (x : Fin k → Fin n → A) (h : LinearIndependent ℝ fun i => L.pv (x i)) (l : Fin n → ℝ) (hl : ∀ i, l ⬝ᵥ L.pv (x i) = 0) :
    ∃ μ : Fin n → A, L.pv μ = l ∧ ∀ i, μ ⬝ᵥ x i = 0 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Fintype.linearCombination ℝ fun i => L.pv (x i)) (LinearMap.ker_eq_bot'.2 fun c hc => funext fun i => Fintype.linearIndependent_iff.1 h c (by rwa [Fintype.linearCombination_apply] at hc) i)
  have dual : ∀ a, g (L.pv (x a)) = Pi.single a 1 := by
    intro a
    have := LinearMap.congr_fun hg (Pi.single a 1)
    rw [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [← this]; congr 1
    rw [Fintype.linearCombination_apply_single, one_smul]
  let R : Matrix (Fin n) (Fin k) ℝ := (LinearMap.toMatrix' g)ᵀ
  let X : Matrix (Fin k) (Fin n) A := Matrix.of x
  have XR : (X.map L.π) * R = 1 := by
    ext a b
    have e := congrFun (dual a) b
    rw [← LinearMap.toMatrix'_mulVec g] at e
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply] at e
    rw [show (if a = b then (1 : ℝ) else 0) = if b = a then 1 else 0 by simp [eq_comm], ← e]
    exact Finset.sum_congr rfl fun j _ => by simp [R, X, Loc.pv, mul_comm]
  let G := X * R.map (algebraMap ℝ A)
  have Gr : G.map L.π = 1 := by
    rw [← XR]; ext a b; simp [G, Matrix.mul_apply, map_sum, map_mul]
  have Gu : IsUnit G.det := det_unit L _ (by rw [Gr, Matrix.det_one]; exact one_ne_zero)
  let l' : Fin n → A := fun j => algebraMap ℝ A (l j)
  let c := G⁻¹ *ᵥ (X *ᵥ l')
  have pl : L.pv l' = l := pv_alg L l
  have c0 : L.pv c = 0 := by
    have : L.pv (X *ᵥ l') = 0 := by
      rw [pv_mulVecA, pl]; funext a
      have := hl a
      rw [dotProduct_comm] at this
      exact this
    show L.pv (G⁻¹ *ᵥ (X *ᵥ l')) = 0
    rw [pv_mulVecA, this, Matrix.mulVec_zero]
  refine ⟨l' - R.map (algebraMap ℝ A) *ᵥ c, ?_, fun a => ?_⟩
  · have : L.pv (R.map (algebraMap ℝ A) *ᵥ c) = 0 := by rw [pv_mulVecA, c0, Matrix.mulVec_zero]
    funext j
    have t := congrFun this j
    have p := congrFun pl j
    simp only [Loc.pv, Pi.sub_apply, map_sub, Pi.zero_apply] at t p ⊢
    rw [t, p, sub_zero]
  · have : X *ᵥ (l' - R.map (algebraMap ℝ A) *ᵥ c) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
      show X *ᵥ l' - G *ᵥ (G⁻¹ *ᵥ (X *ᵥ l')) = 0
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ Gu, Matrix.one_mulVec, sub_self]
    rw [dotProduct_comm]
    exact congrFun this a

end lin

section

variable {A : Type} [CommRing A] [Algebra ℝ A] {L : Loc A}
variable {n m : ℕ} {κ : Type} {V : ZMod n → Fin 5 → ℝ} {U : ZMod m → Fin 5 → ℝ} {W : κ → Fin 5 → ℝ} {F : ZMod n → ZMod m → Dual ℝ (Fin 5 → ℝ)}
  {ok : ZMod n → ZMod m → Prop} {rim : κ → ZMod n → ZMod m → Prop} {VA : ZMod n → Fin 5 → A} {UA : ZMod m → Fin 5 → A} {WA : κ → Fin 5 → A} {FA : ZMod n → ZMod m → Fin 5 → A}
/-- THE LIFTED TABLE: vectors and forms over A with the real ones as residues, and all incidences of the valid cells over A -/
structure SideA (L : Loc A) (V : ZMod n → Fin 5 → ℝ) (U : ZMod m → Fin 5 → ℝ) (W : κ → Fin 5 → ℝ) (F : ZMod n → ZMod m → Dual ℝ (Fin 5 → ℝ)) (ok : ZMod n → ZMod m → Prop) (rim : κ → ZMod n → ZMod m → Prop)
    (VA : ZMod n → Fin 5 → A) (UA : ZMod m → Fin 5 → A) (WA : κ → Fin 5 → A) (FA : ZMod n → ZMod m → Fin 5 → A) : Prop where
  rv : ∀ i, L.pv (VA i) = V i
  ru : ∀ j, L.pv (UA j) = U j
  rw : ∀ c, L.pv (WA c) = W c
  rF : ∀ t r, ok t r → ∀ x, F t r x = L.pv (FA t r) ⬝ᵥ x
  zv : ∀ t r, ok t r → ∀ i, t = i ∨ t = i + 1 → FA t r ⬝ᵥ VA i = 0
  zu : ∀ t r, ok t r → ∀ j, r = j ∨ r = j + 1 → FA t r ⬝ᵥ UA j = 0
  zw : ∀ t r, ok t r → ∀ c, rim c t r → FA t r ⬝ᵥ WA c = 0

/-- the table seen from the other factor -/
theorem SideA.swap (S : SideA L V U W F ok rim VA UA WA FA) :
    SideA L U V W (fun r t => F t r) (fun r t => ok t r) (fun c r t => rim c t r) UA VA WA (fun r t => FA t r) :=
  ⟨S.ru, S.rv, S.rw, fun r t o => S.rF t r o, fun r t o => S.zu t r o, fun r t o => S.zv t r o, fun r t o => S.zw t r o⟩

theorem SideA.val (S : SideA L V U W F ok rim VA UA WA FA) {t : ZMod n} {r : ZMod m} (o : ok t r) (x : Fin 5 → A) : L.π (FA t r ⬝ᵥ x) = F t r (L.pv x) := by
  rw [pv_dot, S.rF t r o]

/-- a vector killed by the forms of (i,r), (i+1,r) is a combination of V i, U(r-1), U r over A -/
theorem combA (hn : 4 ≤ n) (hm : 4 ≤ m) (h : Side V U W F ok rim) (S : SideA L V U W F ok rim VA UA WA FA) (i : ZMod n) (r : ZMod m) (o1 : ok i r) (o2 : ok (i + 1) r) (w : Fin 5 → A)
    (w1 : FA i r ⬝ᵥ w = 0) (w2 : FA (i + 1) r ⬝ᵥ w = 0) : ∃ a b c : A, w = a • VA i + b • UA (r - 1) + c • UA r := by
  have n1 := nz1 hn
  have n2 := nz2 hn
  have li : LinearIndependent ℝ fun k => L.pv ((![VA (i - 1), VA i, VA (i + 1), UA (r - 1), UA r] : Fin 5 → Fin 5 → A) k) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_five] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, S.rv, S.ru] at hg
    obtain ⟨a0, a1, a2, a3, a4⟩ := ind5 hn hm h i r o1 o2 hg
    intro k
    fin_cases k
    · exact a0
    · exact a1
    · exact a2
    · exact a3
    · exact a4
  obtain ⟨g, q⟩ := genA L _ li w
  rw [Fin.sum_univ_five] at q
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at q
  have hc : g 2 = 0 := by
    have e1 := congrArg (fun x => FA i r ⬝ᵥ x) q
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, w1, S.zv i r o1 (i - 1) (.inr (by ring)), S.zv i r o1 i (.inl rfl), S.zu i r o1 (r - 1) (.inr (by ring)), S.zu i r o1 r (.inl rfl), mul_zero, zero_add, add_zero] at e1
    have p1 := vp h o1 (i := i + 1) (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x))
    have u : IsUnit (FA i r ⬝ᵥ VA (i + 1)) := L.unit (by rw [S.val o1, S.rv]; exact p1.ne')
    exact u.mul_left_eq_zero.1 e1.symm
  have ha : g 0 = 0 := by
    have e1 := congrArg (fun x => FA (i + 1) r ⬝ᵥ x) q
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, w2, S.zv (i + 1) r o2 (i + 1) (.inl rfl), S.zv (i + 1) r o2 i (.inr rfl), S.zu (i + 1) r o2 (r - 1) (.inr (by ring)), S.zu (i + 1) r o2 r (.inl rfl), mul_zero, zero_add, add_zero] at e1
    have p1 := vp h o2 (i := i - 1) (fun x => n2 (by linear_combination x)) (fun x => n1 (by linear_combination x))
    have u : IsUnit (FA (i + 1) r ⬝ᵥ VA (i - 1)) := L.unit (by rw [S.val o2, S.rv]; exact p1.ne')
    exact u.mul_left_eq_zero.1 e1.symm
  refine ⟨g 1, g 3, g 4, ?_⟩
  rw [q, ha, hc]; simp

/-- over ℝ: the coefficient of U(j+1) in a domino cap is not 0 -/
theorem bne (hm : 4 ≤ m) (h : Side V U W F ok rim) {l1 l2 : Fin 5 → ℝ} (u1 : ∀ r, l1 ⬝ᵥ U r = 0) (u2 : ∀ r, l2 ⬝ᵥ U r = 0) (ne : ∀ i, ¬ (l1 ⬝ᵥ V i = 0 ∧ l2 ⬝ᵥ V i = 0))
    {i : ZMod n} {j : ZMod m} {c : κ} (D : Dom ok rim c i j) {x y b x' d d' : ℝ} (e : W c = x • V i + y • U j + b • U (j + 1)) (e' : W c = x' • V i + d • U (j - 2) + d' • U (j - 1)) : b ≠ 0 := by
  intro b0
  rw [b0, zero_smul, add_zero] at e
  have q := e.symm.trans e'
  have xx : x = x' := by
    by_contra k
    apply ne i
    have q1 := congrArg (fun v => l1 ⬝ᵥ v) q
    have q2 := congrArg (fun v => l2 ⬝ᵥ v) q
    simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, u1, u2, mul_zero, add_zero] at q1 q2
    have k' := sub_ne_zero.2 k
    exact ⟨(mul_eq_zero.1 (show (x - x') * _ = 0 by linear_combination q1)).resolve_left k', (mul_eq_zero.1 (show (x - x') * _ = 0 by linear_combination q2)).resolve_left k'⟩
  subst xx
  have z : d • U (j - 1 - 1) + d' • U (j - 1) + (-y) • U (j - 1 + 1) = 0 := by
    rw [show j - 1 - 1 = j - 2 by ring, show j - 1 + 1 = j by ring]
    linear_combination (norm := module) -q
  obtain ⟨-, -, y0⟩ := ind3 hm h (j - 1) z
  have y0' : y = 0 := neg_eq_zero.1 y0
  rw [y0', zero_smul, add_zero] at e
  obtain ⟨-, -, t, ot, rt, t1, t2⟩ := D
  have w1 := w0 h ot rt
  rw [e, map_smul, smul_eq_mul] at w1
  have hx : x = 0 := (mul_eq_zero.1 w1).resolve_right (vp h ot t1 t2).ne'
  exact Wne h c (by rw [e, hx, zero_smul])

/-- one domino cap: the values of λ1, λ2 at U(j+1) are proportional to their values at V i -/
theorem propA (hn : 4 ≤ n) (hm : 4 ≤ m) (h : Side V U W F ok rim) (S : SideA L V U W F ok rim VA UA WA FA) {l1 l2 : Fin 5 → ℝ} (u1 : ∀ r, l1 ⬝ᵥ U r = 0) (u2 : ∀ r, l2 ⬝ᵥ U r = 0)
    (ne : ∀ i, ¬ (l1 ⬝ᵥ V i = 0 ∧ l2 ⬝ᵥ V i = 0)) {i : ZMod n} {j : ZMod m} {c : κ} (D : Dom ok rim c i j) {μ1 μ2 : Fin 5 → A}
    (a1 : μ1 ⬝ᵥ UA (j - 2) = 0 ∧ μ1 ⬝ᵥ UA (j - 1) = 0 ∧ μ1 ⬝ᵥ UA j = 0) (a2 : μ2 ⬝ᵥ UA (j - 2) = 0 ∧ μ2 ⬝ᵥ UA (j - 1) = 0 ∧ μ2 ⬝ᵥ UA j = 0) :
    (μ1 ⬝ᵥ UA (j + 1)) * (μ2 ⬝ᵥ VA i) - (μ2 ⬝ᵥ UA (j + 1)) * (μ1 ⬝ᵥ VA i) = 0 := by
  obtain ⟨⟨o1, o2, o3, o4⟩, ⟨r1, r2, r3, r4⟩, -⟩ := id D
  obtain ⟨x, y, b, q⟩ := combA hn hm h S i (j + 1) o3 o4 (WA c) (S.zw _ _ o3 c r3) (S.zw _ _ o4 c r4)
  obtain ⟨x', d, d', q'⟩ := combA hn hm h S i (j - 1) o1 o2 (WA c) (S.zw _ _ o1 c r1) (S.zw _ _ o2 c r2)
  rw [show j + 1 - 1 = j by ring] at q
  rw [show j - 1 - 1 = j - 2 by ring] at q'
  have pvc : ∀ (α β γ : A) (v1 v2 v3 : Fin 5 → A), L.pv (α • v1 + β • v2 + γ • v3) = L.π α • L.pv v1 + L.π β • L.pv v2 + L.π γ • L.pv v3 := by
    intro α β γ v1 v2 v3; funext k; simp [Loc.pv]
  have ub : IsUnit b := by
    apply L.unit
    refine bne hm h u1 u2 ne D (x := L.π x) (y := L.π y) (x' := L.π x') (d := L.π d) (d' := L.π d') ?_ ?_
    · rw [← S.rw, q, pvc, S.rv, S.ru, S.ru]
    · rw [← S.rw, q', pvc, S.rv, S.ru, S.ru]
  have t1 := congrArg (fun v => μ1 ⬝ᵥ v) (q.symm.trans q')
  have t2 := congrArg (fun v => μ2 ⬝ᵥ v) (q.symm.trans q')
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul, a1.1, a1.2.1, a1.2.2, a2.1, a2.2.1, a2.2.2, mul_zero, add_zero] at t1 t2
  apply ub.mul_right_eq_zero.1
  linear_combination (μ2 ⬝ᵥ VA i) * t1 - (μ1 ⬝ᵥ VA i) * t2

/-- THE STEP: from three neighbours to the next one -/
theorem stepA (hn : 4 ≤ n) (hm : 4 ≤ m) (h : Side V U W F ok rim) (S : SideA L V U W F ok rim VA UA WA FA) {l1 l2 : Fin 5 → ℝ} (u1 : ∀ r, l1 ⬝ᵥ U r = 0) (u2 : ∀ r, l2 ⬝ᵥ U r = 0)
    (ne : ∀ i, ¬ (l1 ⬝ᵥ V i = 0 ∧ l2 ⬝ᵥ V i = 0)) {i0 : ZMod n} (np : ∀ i q, i ≠ i0 → q ≠ i0 → i ≠ q → (l1 ⬝ᵥ V i) * (l2 ⬝ᵥ V q) - (l2 ⬝ᵥ V i) * (l1 ⬝ᵥ V q) ≠ 0)
    {j : ZMod m} (D : Three ok rim j) {μ1 μ2 : Fin 5 → A} (m1 : L.pv μ1 = l1) (m2 : L.pv μ2 = l2)
    (a1 : μ1 ⬝ᵥ UA (j - 2) = 0 ∧ μ1 ⬝ᵥ UA (j - 1) = 0 ∧ μ1 ⬝ᵥ UA j = 0) (a2 : μ2 ⬝ᵥ UA (j - 2) = 0 ∧ μ2 ⬝ᵥ UA (j - 1) = 0 ∧ μ2 ⬝ᵥ UA j = 0) :
    μ1 ⬝ᵥ UA (j + 1) = 0 ∧ μ2 ⬝ᵥ UA (j + 1) = 0 := by
  have two : ∀ i q c c', i ≠ i0 → q ≠ i0 → i ≠ q → Dom ok rim c i j → Dom ok rim c' q j → μ1 ⬝ᵥ UA (j + 1) = 0 ∧ μ2 ⬝ᵥ UA (j + 1) = 0 := by
    intro i q c c' hi hq hiq D1 D2
    have p1 := propA hn hm h S u1 u2 ne D1 a1 a2
    have p2 := propA hn hm h S u1 u2 ne D2 a1 a2
    have u : IsUnit ((μ1 ⬝ᵥ VA i) * (μ2 ⬝ᵥ VA q) - (μ2 ⬝ᵥ VA i) * (μ1 ⬝ᵥ VA q)) := by
      apply L.unit
      rw [map_sub, map_mul, map_mul, pv_dot, pv_dot, pv_dot, pv_dot, m1, m2, S.rv, S.rv]
      exact np i q hi hq hiq
    exact ⟨u.mul_left_eq_zero.1 (by linear_combination (μ1 ⬝ᵥ VA i) * p2 - (μ1 ⬝ᵥ VA q) * p1), u.mul_left_eq_zero.1 (by linear_combination (μ2 ⬝ᵥ VA i) * p2 - (μ2 ⬝ᵥ VA q) * p1)⟩
  obtain ⟨c₁, c₂, c₃, i₁, i₂, i₃, D1, D2, D3, f12, f13, f23⟩ := D
  by_cases e1 : i₁ = i0
  · exact two i₂ i₃ _ _ (fun e => f12.1 (e1.trans e.symm)) (fun e => f13.1 (e1.trans e.symm)) f23.1 D2 D3
  by_cases e2 : i₂ = i0
  · exact two i₁ i₃ _ _ e1 (fun e => f23.1 (e2.trans e.symm)) f13.1 D1 D3
  exact two i₁ i₂ _ _ e1 e2 f12.1 D1 D2

/-- THE PLANES: two real forms that kill all U r lift to two forms over A that kill all lifted U r -/
theorem killA [NeZero m] (hn : 4 ≤ n) (hm : 4 ≤ m) (h : Side V U W F ok rim) (S : SideA L V U W F ok rim VA UA WA FA) {l1 l2 : Fin 5 → ℝ} (u1 : ∀ r, l1 ⬝ᵥ U r = 0) (u2 : ∀ r, l2 ⬝ᵥ U r = 0)
    (ne : ∀ i, ¬ (l1 ⬝ᵥ V i = 0 ∧ l2 ⬝ᵥ V i = 0)) {i0 : ZMod n} (np : ∀ i q, i ≠ i0 → q ≠ i0 → i ≠ q → (l1 ⬝ᵥ V i) * (l2 ⬝ᵥ V q) - (l2 ⬝ᵥ V i) * (l1 ⬝ᵥ V q) ≠ 0) :
    ∃ μ1 μ2 : Fin 5 → A, L.pv μ1 = l1 ∧ L.pv μ2 = l2 ∧ (∀ r, μ1 ⬝ᵥ UA r = 0) ∧ ∀ r, μ2 ⬝ᵥ UA r = 0 := by
  obtain ⟨j₀, hj⟩ := h.dom
  have li : LinearIndependent ℝ fun k => L.pv ((![UA (j₀ + 2 - 1), UA (j₀ + 2), UA (j₀ + 2 + 1)] : Fin 3 → Fin 5 → A) k) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, S.ru] at hg
    obtain ⟨a0, a1, a2⟩ := ind3 hm h (j₀ + 2) hg
    intro k
    fin_cases k
    · exact a0
    · exact a1
    · exact a2
  have start : ∀ l : Fin 5 → ℝ, (∀ r, l ⬝ᵥ U r = 0) → ∃ μ : Fin 5 → A, L.pv μ = l ∧ μ ⬝ᵥ UA (j₀ + 1) = 0 ∧ μ ⬝ᵥ UA (j₀ + 2) = 0 ∧ μ ⬝ᵥ UA (j₀ + 3) = 0 := by
    intro l hl
    obtain ⟨μ, k1, k2⟩ := liftkill L _ li l (fun i => by fin_cases i <;> simp [S.ru, hl])
    have z0 := k2 0; have z1 := k2 1; have z2 := k2 2
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at z0 z1 z2
    rw [show j₀ + 2 - 1 = j₀ + 1 by ring] at z0
    rw [show j₀ + 2 + 1 = j₀ + 3 by ring] at z2
    exact ⟨μ, k1, z0, z1, z2⟩
  obtain ⟨μ1, m1, b1⟩ := start l1 u1
  obtain ⟨μ2, m2, b2⟩ := start l2 u2
  let Z : ZMod m → Prop := fun r => μ1 ⬝ᵥ UA r = 0 ∧ μ2 ⬝ᵥ UA r = 0
  have key : ∀ u : ℕ, u + 3 ≤ m → Z (j₀ + 1 + u) ∧ Z (j₀ + 2 + u) ∧ Z (j₀ + 3 + u) := by
    intro u
    induction u with
    | zero =>
      intro _
      simp only [Nat.cast_zero, add_zero]
      exact ⟨⟨b1.1, b2.1⟩, ⟨b1.2.1, b2.2.1⟩, ⟨b1.2.2, b2.2.2⟩⟩
    | succ u ih =>
      intro hu
      obtain ⟨h1, h2, h3⟩ := ih (by omega)
      have e1 : j₀ + 1 + ((u + 1 : ℕ) : ZMod m) = j₀ + 2 + u := by push_cast; ring
      have e2 : j₀ + 2 + ((u + 1 : ℕ) : ZMod m) = j₀ + 3 + u := by push_cast; ring
      have e3 : j₀ + 3 + ((u + 1 : ℕ) : ZMod m) = j₀ + 3 + u + 1 := by push_cast; ring
      rw [e1, e2, e3]
      refine ⟨h2, h3, ?_⟩
      have k3 : ((u + 3 : ℕ) : ZMod m) ≠ 0 := nz _ (by omega) (by omega)
      have k2 : ((u + 2 : ℕ) : ZMod m) ≠ 0 := nz _ (by omega) (by omega)
      have k1 : ((u + 1 : ℕ) : ZMod m) ≠ 0 := nz _ (by omega) (by omega)
      push_cast at k1 k2 k3
      have f1 : j₀ + 3 + (u : ZMod m) - 2 = j₀ + 1 + u := by ring
      have f2 : j₀ + 3 + (u : ZMod m) - 1 = j₀ + 2 + u := by ring
      exact stepA hn hm h S u1 u2 ne np (hj (j₀ + 3 + u) (fun x => k3 (by linear_combination x)) (fun x => k2 (by linear_combination x)) (fun x => k1 (by linear_combination x))) m1 m2
        ⟨by rw [f1]; exact h1.1, by rw [f2]; exact h2.1, h3.1⟩ ⟨by rw [f1]; exact h1.2, by rw [f2]; exact h2.2, h3.2⟩
  have all : ∀ k, Z k := by
    intro k
    obtain ⟨w, hw, hk⟩ : ∃ w : ℕ, w < m ∧ k = j₀ + 1 + w := ⟨(k - j₀ - 1).val, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val]; ring⟩
    obtain ⟨_, l2, l3⟩ := key (m - 3) (by omega)
    rcases Nat.lt_or_ge w (m - 2) with c | c
    · rw [hk]; exact (key w (by omega)).1
    rcases Nat.lt_or_ge w (m - 1) with c' | c'
    · have : ((w : ℕ) : ZMod m) = 1 + ((m - 3 : ℕ) : ZMod m) := by
        rw [show w = 1 + (m - 3) by omega]; push_cast; ring
      rw [hk, this, show j₀ + 1 + (1 + ((m - 3 : ℕ) : ZMod m)) = j₀ + 2 + ((m - 3 : ℕ) : ZMod m) by ring]
      exact l2
    · have : ((w : ℕ) : ZMod m) = 2 + ((m - 3 : ℕ) : ZMod m) := by
        rw [show w = 2 + (m - 3) by omega]; push_cast; ring
      rw [hk, this, show j₀ + 1 + (2 + ((m - 3 : ℕ) : ZMod m)) = j₀ + 3 + ((m - 3 : ℕ) : ZMod m) by ring]
      exact l3
  exact ⟨μ1, μ2, m1, m2, fun r => (all r).1, fun r => (all r).2⟩

end

end PT4.LocSch
