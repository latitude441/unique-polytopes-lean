/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.Planes

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE REDUCTION THEOREM OVER A. In each A-lift of a table whose real vectors are V i = (*,*,*,0,0), U j = (*,0,0,*,*) and whose real forms are T(p t, q r), there are a matrix M over A with residue 1 and planar points a t, b r over A with residues p t, q r, such that each lifted form
of a valid cell is a unit times the form (1, a1 t, a2 t, b1 r, b2 r) after M.
HAND PROOF. By `killA` of `Library/LocalStructure/Planes.lean` the coordinate forms x1, x2 (which kill all real U) lift to λ1, λ2 that kill all lifted U, and x3, x4 lift to μ1, μ2 that kill all lifted V. The matrix M with the rows e0, λ1, λ2, μ1, μ2 has residue 1, so it is invertible. In the new coordinates each lifted U has the coordinates 1, 2
equal to 0 and each lifted V the coordinates 3, 4. The form of a valid cell in the new coordinates has residue (1, p t, q r); divide it by its first entry, a unit: (1, c1, c2, c3, c4). It kills V(t-1) and V t: two linear equations for (c1, c2) whose determinant is a unit, and in which r does not occur. So (c1, c2) depends on t only;
in the same way (c3, c4) depends on r only. (The centre o* of the text is the vector e0 of the new coordinates.)
FIDELITY. The statement is for every lift (`SideA`). The hypotheses on the real table (`np`, `nd`: sides that are not parallel) are facts on real numbers; they are proved for the engine in `Library/LocalStructure/Lifts.lean`.

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
Take a lifted table over A whose real vectors have the form of the engine and whose real sides are not parallel where the statement asks it. Then there are a matrix with residue 1 and planar points over A for the columns and the rows, such that the form of each valid cell is a unit times the form of its column point and its row point (`redA`).
-/

/-! # Local structure: reduction

An extract: this file holds only the declarations that the theorems of this repository use. -/

open scoped Matrix
open Module PT4.Red
namespace PT4.LocSch

section

variable {A : Type} [CommRing A] [Algebra ℝ A] {L : Loc A}
variable {n m : ℕ} {κ : Type} {V : ZMod n → Fin 5 → ℝ} {U : ZMod m → Fin 5 → ℝ} {W : κ → Fin 5 → ℝ} {F : ZMod n → ZMod m → Dual ℝ (Fin 5 → ℝ)}
  {ok : ZMod n → ZMod m → Prop} {rim : κ → ZMod n → ZMod m → Prop} {VA : ZMod n → Fin 5 → A} {UA : ZMod m → Fin 5 → A} {WA : κ → Fin 5 → A} {FA : ZMod n → ZMod m → Fin 5 → A}
/-- two linear equations with a unit determinant have one solution -/
theorem two_eq {x0 x1 x2 y0 y1 y2 c1 c2 d1 d2 : A} (u : IsUnit (x1 * y2 - x2 * y1)) (h1 : x0 + c1 * x1 + c2 * x2 = 0) (h2 : y0 + c1 * y1 + c2 * y2 = 0)
    (k1 : x0 + d1 * x1 + d2 * x2 = 0) (k2 : y0 + d1 * y1 + d2 * y2 = 0) : c1 = d1 ∧ c2 = d2 := by
  constructor
  · exact sub_eq_zero.1 (u.mul_left_eq_zero.1 (show (c1 - d1) * _ = 0 by linear_combination y2 * (h1 - k1) - x2 * (h2 - k2)))
  · exact sub_eq_zero.1 (u.mul_left_eq_zero.1 (show (c2 - d2) * _ = 0 by linear_combination -y1 * (h1 - k1) + x1 * (h2 - k2)))

theorem sdot (i : Fin 5) (x : Fin 5 → ℝ) : (Pi.single i (1 : ℝ) : Fin 5 → ℝ) ⬝ᵥ x = x i := by rw [single_dotProduct, one_mul]

/-- THE REDUCTION THEOREM OVER A -/
theorem redA [NeZero n] [NeZero m] (hn : 4 ≤ n) (hm : 4 ≤ m) (h : Side V U W F ok rim) (h' : Side U V W (fun r t => F t r) (fun r t => ok t r) (fun c r t => rim c t r))
    (S : SideA L V U W F ok rim VA UA WA FA) {p : ZMod n → ℝ × ℝ} {q : ZMod m → ℝ × ℝ} (hF : ∀ t r x, F t r x = T (p t) (q r) x)
    (V3 : ∀ i, V i 3 = 0 ∧ V i 4 = 0) (U3 : ∀ j, U j 1 = 0 ∧ U j 2 = 0) (neV : ∀ i, V i 2 ≠ 0) (neU : ∀ j, U j 4 ≠ 0)
    {i0 : ZMod n} {j0 : ZMod m} (npV : ∀ i k, i ≠ i0 → k ≠ i0 → i ≠ k → V i 1 * V k 2 - V i 2 * V k 1 ≠ 0) (npU : ∀ i k, i ≠ j0 → k ≠ j0 → i ≠ k → U i 3 * U k 4 - U i 4 * U k 3 ≠ 0)
    (ndV : ∀ t, V (t - 1) 1 * V t 2 - V (t - 1) 2 * V t 1 ≠ 0) (ndU : ∀ t, U (t - 1) 3 * U t 4 - U (t - 1) 4 * U t 3 ≠ 0) :
    ∃ (M : Matrix (Fin 5) (Fin 5) A) (a : ZMod n → A × A) (b : ZMod m → A × A), M.map L.π = 1 ∧ (∀ t, (L.π (a t).1, L.π (a t).2) = p t) ∧ (∀ r, (L.π (b r).1, L.π (b r).2) = q r) ∧
      ∀ t r, ok t r → ∃ k : A, L.π k = 1 ∧ FA t r = k • (tP (a t) (b r) ᵥ* M) := by
  obtain ⟨l1, l2, l1r, l2r, l1k, l2k⟩ := killA hn hm h S (l1 := Pi.single 1 1) (l2 := Pi.single 2 1) (fun r => by rw [sdot]; exact (U3 r).1) (fun r => by rw [sdot]; exact (U3 r).2)
    (fun i k => neV i (by rw [sdot, sdot] at k; exact k.2)) (i0 := i0) (fun i k a b c => by simp only [sdot]; exact npV i k a b c)
  obtain ⟨m1, m2, m1r, m2r, m1k, m2k⟩ := killA hm hn h' S.swap (l1 := Pi.single 3 1) (l2 := Pi.single 4 1) (fun r => by rw [sdot]; exact (V3 r).1) (fun r => by rw [sdot]; exact (V3 r).2)
    (fun i k => neU i (by rw [sdot, sdot] at k; exact k.2)) (i0 := j0) (fun i k a b c => by simp only [sdot]; exact npU i k a b c)
  let M : Matrix (Fin 5) (Fin 5) A := Matrix.of ![Pi.single 0 1, l1, l2, m1, m2]
  have Mr : M.map L.π = 1 := by
    ext i j
    have e1 := congrFun l1r j; have e2 := congrFun l2r j; have e3 := congrFun m1r j; have e4 := congrFun m2r j
    simp only [Loc.pv] at e1 e2 e3 e4
    fin_cases i
    · fin_cases j <;> simp [M, Matrix.one_apply]
    · show L.π (l1 j) = _; rw [e1]; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    · show L.π (l2 j) = _; rw [e2]; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    · show L.π (m1 j) = _; rw [e3]; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    · show L.π (m2 j) = _; rw [e4]; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  have Mu : IsUnit M.det := det_unit L _ (by rw [Mr, Matrix.det_one]; exact one_ne_zero)
  have pM : ∀ x, L.pv (M *ᵥ x) = L.pv x := fun x => by rw [pv_mulVecA, Mr, Matrix.one_mulVec]
  have M1 : ∀ x, (M *ᵥ x) 1 = l1 ⬝ᵥ x := fun x => rfl
  have M2 : ∀ x, (M *ᵥ x) 2 = l2 ⬝ᵥ x := fun x => rfl
  have M3 : ∀ x, (M *ᵥ x) 3 = m1 ⬝ᵥ x := fun x => rfl
  have M4 : ∀ x, (M *ᵥ x) 4 = m2 ⬝ᵥ x := fun x => rfl
  -- the forms in the new coordinates
  let α : ZMod n → ZMod m → Fin 5 → A := fun t r => FA t r ᵥ* M⁻¹
  have αM : ∀ t r, α t r ᵥ* M = FA t r := fun t r => by
    show (FA t r ᵥ* M⁻¹) ᵥ* M = FA t r
    rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ Mu, Matrix.vecMul_one]
  have αd : ∀ t r x, α t r ⬝ᵥ (M *ᵥ x) = FA t r ⬝ᵥ x := fun t r x => by rw [Matrix.dotProduct_mulVec, αM]
  have αr : ∀ t r, ok t r → ∀ j, L.π (α t r j) = tP (p t) (q r) j := by
    intro t r o j
    have e1 : L.pv (α t r) = L.pv (FA t r) := by
      rw [← αM t r]
      funext k
      have := congrFun (Matrix.vecMul_one (L.pv (α t r))) k
      rw [← Mr] at this
      rw [← this]
      simp [Loc.pv, Matrix.vecMul, dotProduct, map_sum, map_mul]
    have e2 : L.pv (FA t r) = tP (p t) (q r) := by
      funext k
      have := (S.rF t r o (Pi.single k 1)).symm.trans (hF t r (Pi.single k 1))
      rw [dotProduct_single, mul_one] at this
      rw [this]
      fin_cases k <;> simp [T, tP]
    exact congrFun (e1.trans e2) j
  have u0 : ∀ t r, ok t r → IsUnit (α t r 0) := fun t r o => L.unit (by rw [αr t r o]; simp [tP])
  -- the normalized coordinates
  let c : ZMod n → ZMod m → Fin 5 → A := fun t r j => Ring.inverse (α t r 0) * α t r j
  have cα : ∀ t r, ok t r → ∀ j, α t r 0 * c t r j = α t r j := fun t r o j => by
    show α t r 0 * (Ring.inverse (α t r 0) * α t r j) = _
    rw [← mul_assoc, Ring.mul_inverse_cancel _ (u0 t r o), one_mul]
  have cr : ∀ t r, ok t r → ∀ j, L.π (c t r j) = tP (p t) (q r) j := fun t r o j => by
    have := congrArg L.π (cα t r o j)
    rw [map_mul, αr t r o, αr t r o] at this
    simpa [tP] using this
  have eqV : ∀ t r, ok t r → ∀ i, t = i ∨ t = i + 1 → (M *ᵥ VA i) 0 + c t r 1 * (M *ᵥ VA i) 1 + c t r 2 * (M *ᵥ VA i) 2 = 0 := by
    intro t r o i hi
    have e := αd t r (VA i)
    rw [S.zv t r o i hi] at e
    simp only [dotProduct, Fin.sum_univ_five] at e
    have z3 : (M *ᵥ VA i) 3 = 0 := (M3 _).trans (m1k i)
    have z4 : (M *ᵥ VA i) 4 = 0 := (M4 _).trans (m2k i)
    rw [z3, z4] at e
    apply (u0 t r o).mul_right_eq_zero.1
    linear_combination e + (M *ᵥ VA i) 1 * cα t r o 1 + (M *ᵥ VA i) 2 * cα t r o 2
  have eqU : ∀ t r, ok t r → ∀ j, r = j ∨ r = j + 1 → (M *ᵥ UA j) 0 + c t r 3 * (M *ᵥ UA j) 3 + c t r 4 * (M *ᵥ UA j) 4 = 0 := by
    intro t r o j hj
    have e := αd t r (UA j)
    rw [S.zu t r o j hj] at e
    simp only [dotProduct, Fin.sum_univ_five] at e
    have z3 : (M *ᵥ UA j) 1 = 0 := (M1 _).trans (l1k j)
    have z4 : (M *ᵥ UA j) 2 = 0 := (M2 _).trans (l2k j)
    rw [z3, z4] at e
    apply (u0 t r o).mul_right_eq_zero.1
    linear_combination e + (M *ᵥ UA j) 3 * cα t r o 3 + (M *ᵥ UA j) 4 * cα t r o 4
  have uV : ∀ t, IsUnit ((M *ᵥ VA (t - 1)) 1 * (M *ᵥ VA t) 2 - (M *ᵥ VA (t - 1)) 2 * (M *ᵥ VA t) 1) := fun t => L.unit (by
    have e : ∀ i j, L.π ((M *ᵥ VA i) j) = V i j := fun i j => by have := congrFun (pM (VA i)) j; rw [S.rv] at this; exact this
    rw [map_sub, map_mul, map_mul, e, e, e, e]; exact ndV t)
  have uU : ∀ t, IsUnit ((M *ᵥ UA (t - 1)) 3 * (M *ᵥ UA t) 4 - (M *ᵥ UA (t - 1)) 4 * (M *ᵥ UA t) 3) := fun t => L.unit (by
    have e : ∀ i j, L.π ((M *ᵥ UA i) j) = U i j := fun i j => by have := congrFun (pM (UA i)) j; rw [S.ru] at this; exact this
    rw [map_sub, map_mul, map_mul, e, e, e, e]; exact ndU t)
  choose r0 hr0 _ using fun t => h'.row t 0 0
  choose t0 ht0 _ using fun r => h.row r 0 0
  have ca : ∀ t r, ok t r → c t r 1 = c t (r0 t) 1 ∧ c t r 2 = c t (r0 t) 2 := fun t r o =>
    two_eq (uV t) (eqV t r o (t - 1) (.inr (by ring))) (eqV t r o t (.inl rfl)) (eqV t _ (hr0 t) (t - 1) (.inr (by ring))) (eqV t _ (hr0 t) t (.inl rfl))
  have cb : ∀ t r, ok t r → c t r 3 = c (t0 r) r 3 ∧ c t r 4 = c (t0 r) r 4 := fun t r o =>
    two_eq (uU r) (eqU t r o (r - 1) (.inr (by ring))) (eqU t r o r (.inl rfl)) (eqU _ r (ht0 r) (r - 1) (.inr (by ring))) (eqU _ r (ht0 r) r (.inl rfl))
  refine ⟨M, fun t => (c t (r0 t) 1, c t (r0 t) 2), fun r => (c (t0 r) r 3, c (t0 r) r 4), Mr, fun t => ?_, fun r => ?_, fun t r o => ⟨α t r 0, ?_, ?_⟩⟩
  · exact Prod.ext ((cr t _ (hr0 t) 1).trans (by simp [tP])) ((cr t _ (hr0 t) 2).trans (by simp [tP]))
  · exact Prod.ext ((cr _ r (ht0 r) 3).trans (by simp [tP])) ((cr _ r (ht0 r) 4).trans (by simp [tP]))
  · rw [αr t r o]; simp [tP]
  · rw [← αM t r, ← Matrix.smul_vecMul]
    congr 1
    funext j
    have e1 := cα t r o 1; have e2 := cα t r o 2; have e3 := cα t r o 3; have e4 := cα t r o 4
    rw [(ca t r o).1] at e1; rw [(ca t r o).2] at e2; rw [(cb t r o).1] at e3; rw [(cb t r o).2] at e4
    fin_cases j
    · simp [tP]
    · exact e1.symm
    · exact e2.symm
    · exact e3.symm
    · exact e4.symm

end

end PT4.LocSch
