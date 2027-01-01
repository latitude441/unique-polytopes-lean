/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.Columns
public import Library.LocalStructure.Evaluation
public import Library.LocalStructure.Vanishing
public import Library.LocalStructure.Helpers

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE MAP FROM THE A-POINTS OF A STEP SYSTEM TO THE CLASSES OF A-REALIZATIONS OF ITS POLYTOPE, AND ITS INJECTIVITY. A is a commutative ℝ-algebra with residue map π onto ℝ, such that each element with residue ≠ 0 is a unit (`Loc` of `Library/LocalStructure/TestRings.lean`).
HAND PROOF. Let v0 be a real solution (near the given numbers) and z an A-point of the system with residue v0: z satisfies the sums and the square steps over A. On the set Y of real points with values in (0,1) that satisfy the sums,
every column and every coefficient of every cap is in the class of `Library/LocalStructure/Evaluation.lean` (col_P, EE_P', Dat_P with the class alg_ev), so it has a value at z (`van` of `Library/LocalStructure/Vanishing.lean` gives the transfer property: z - v0 solves the homogeneous sums over A).
These values are lifts of the real columns and caps. A rim value that is 0 at v0 is 0 on Y or is 2/3 of the defect of a square step on Y (`rim_val` of `Library/LocalStructure/Helpers.lean`); its value at z is 0 in both cases (the defect of z is 0). So `engineA` of `Library/LocalStructure/Columns.lean`
gives an A-realization XZ z. The first five columns are 0..4 on Y, and the column of the name i is hp i + y i on Y, so its value is hp i + z i. If XZ z and XZ z' are equivalent, `colA` of `Library/LocalStructure/Columns.lean` gives equal columns, so z = z'.
FIDELITY. `APt L E v0 z`: z : I → A has residue v0 and satisfies the sums and the square steps over A (2(14 + w) = 3((2+u)^2 + (m-2)^2)); this is an A-point of the scheme of the step system with residue v0. `map_ok`: XZ z is an
A-realization of the polytope of v0 (`Qc` of `Library/LocalStructure/Helpers.lean` of the layout). `map_inj`: the map z ↦ class of XZ z is injective. For each system E.Ok, each solution v0 near the given numbers, each N, each A.

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
Take a good step system (ES.Ok of `Library/LocalStructure/Helpers.lean`; names with values in (0,1); sums x_a + x_b = x_c + g with g = 0 or 1; square steps 14 + x_w = 3/2 ((2 + x_u)^2 + (x_m - 2)^2)), and a real solution v0 near the given numbers. An A-point is a solution z over A of the sums and square steps with residue v0. Each A-point z gives an A-realization XZ z of the polytope of v0 (`map_ok`). Different A-points give A-realizations that are not equivalent (`map_inj`, `pmap_inj`).
-/

/-! # Local structure: from solutions

An extract: this file holds only the declarations that the theorems of this repository use. -/

open scoped Matrix
open Module MvPolynomial PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo PT4.Nil
namespace PT4.LocSch

section

variable {I K R : Type} [Fintype I] [Fintype K] [Fintype R] [DecidableEq I] [DecidableEq K]
variable {A : Type} [CommRing A] [Algebra ℝ A]
/-- AN A-POINT OF THE STEP SYSTEM WITH RESIDUE v0 -/
structure APt (L : Loc A) (E : ES I K R) (v0 : I → ℝ) (z : I → A) : Prop where
  res : ∀ i, L.π (z i) = v0 i
  ln : ∀ k, z (E.a k) + z (E.b k) = z (E.c k) + (E.g k : A)
  sq : ∀ r, 2 * (14 + z (E.w r)) = 3 * ((2 + z (E.u r)) ^ 2 + (-2 + z (E.m r)) ^ 2)

/-- the matrix of the sums -/
def Msum (E : ES I K R) : Matrix K I ℝ := fun k i => (if i = E.a k then 1 else 0) + (if i = E.b k then 1 else 0) - (if i = E.c k then 1 else 0)

theorem msum_apply {B : Type} [CommRing B] [Algebra ℝ B] (E : ES I K R) (x : I → B) (k : K) :
    ((Msum E).map (algebraMap ℝ B) *ᵥ x) k = x (E.a k) + x (E.b k) - x (E.c k) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Msum, map_add, map_sub, apply_ite (algebraMap ℝ B), map_one, map_zero, add_mul, sub_mul, ite_mul, one_mul, zero_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem msum_real (E : ES I K R) (x : I → ℝ) (k : K) : (Msum E *ᵥ x) k = x (E.a k) + x (E.b k) - x (E.c k) := by
  have := msum_apply (B := ℝ) E x k
  simpa using this

/-- the transfer property at an A-point -/
theorem van_pt {L : Loc A} {E : ES I K R} {v0 : I → ℝ} (h0 : E.Sl v0) {z : I → A} (hz : APt L E v0 z) (P : MvPolynomial I ℝ) (hP : ∀ y ∈ Lw E, eval y P = 0) : aeval z P = 0 := by
  refine van (Msum E) (Lw E) v0 ?_ z ?_ P hP
  · let S := insert (1 : ℝ) (Finset.univ.image fun i => min (v0 i) (1 - v0 i))
    have hS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
    have pos : ∀ y ∈ S, 0 < y := by
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · norm_num
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy
        exact lt_min (h0.bd i).1 (by linarith [(h0.bd i).2])
    refine ⟨S.min' hS, (Finset.lt_min'_iff S hS).2 pos, fun U hU hb => ⟨fun i => ?_, fun k => ?_⟩⟩
    · have le : S.min' hS ≤ min (v0 i) (1 - v0 i) := Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      have := abs_lt.1 (hb i)
      have a1 := min_le_left (v0 i) (1 - v0 i)
      have a2 := min_le_right (v0 i) (1 - v0 i)
      simp only [Pi.add_apply]
      constructor <;> linarith
    · have := congrFun hU k
      rw [msum_real, Pi.zero_apply] at this
      simp only [Pi.add_apply]
      linear_combination h0.ln k + this
  · funext k
    rw [msum_apply, Pi.zero_apply]
    simp only [Pi.sub_apply]
    have e := congrArg (algebraMap ℝ A) (h0.ln k)
    simp only [map_add, map_intCast] at e
    linear_combination hz.ln k - e

variable (L : Loc A) (E : ES I K R) (N : ℕ) (v0 : I → ℝ)
open Classical in

/-- the lifted columns: the values at z of the columns (or the real column if there is no value) -/
noncomputable def liftC (z : I → A) (t : ℕ) : A :=
  if h : ∃ a, Ev (Lw E) v0 z (fun y => col (lay E N).N1 (Xv E N y.1) t) a then h.choose else algebraMap ℝ A (col (lay E N).N1 (Xv E N v0) t)

open Classical in

/-- the lifted caps -/
noncomputable def liftE (z : I → A) (κ : (Qc' I K R ⊕ R) ⊕ {d : Ix0 // d.Ok (lay E N).N1 (lay E N).M1 (lay E N).S.card}) (j : Fin 5) : A :=
  if h : ∃ a, Ev (Lw E) v0 z (fun y => (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N y.1) (Cv E N y.1) κ).vec j) a then h.choose
  else algebraMap ℝ A ((EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) κ).vec j)

variable {L E N v0}
theorem liftC_ev {z : I → A} {t : ℕ} (h : ∃ a, Ev (Lw E) v0 z (fun y => col (lay E N).N1 (Xv E N y.1) t) a) : Ev (Lw E) v0 z (fun y => col (lay E N).N1 (Xv E N y.1) t) (liftC E N v0 z t) := by
  unfold liftC; rw [dif_pos h]; exact h.choose_spec

theorem liftE_ev {z : I → A} {κ} {j : Fin 5} (h : ∃ a, Ev (Lw E) v0 z (fun y => (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N y.1) (Cv E N y.1) κ).vec j) a) :
    Ev (Lw E) v0 z (fun y => (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N y.1) (Cv E N y.1) κ).vec j) (liftE E N v0 z κ j) := by
  unfold liftE; rw [dif_pos h]; exact h.choose_spec

theorem liftC_res {z : I → A} (hz : APt L E v0 z) (l0 : v0 ∈ Lw E) (t : ℕ) : L.π (liftC E N v0 z t) = col (lay E N).N1 (Xv E N v0) t := by
  by_cases h : ∃ a, Ev (Lw E) v0 z (fun y => col (lay E N).N1 (Xv E N y.1) t) a
  · exact (liftC_ev h).res hz.res l0
  · unfold liftC; rw [dif_neg h]; simp

theorem liftE_res {z : I → A} (hz : APt L E v0 z) (l0 : v0 ∈ Lw E) (κ) : L.pv (liftE E N v0 z κ) = (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) κ).vec := by
  funext j
  by_cases h : ∃ a, Ev (Lw E) v0 z (fun y => (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N y.1) (Cv E N y.1) κ).vec j) a
  · exact (liftE_ev h).res hz.res l0
  · unfold Loc.pv liftE; rw [dif_neg h]; simp

/-- the values exist -/
theorem vals (h : E.Ok) (h0 : E.Sl v0) {z : I → A} (hz : APt L E v0 z) :
    (∀ t, t < (lay E N).N1 + (lay E N).S.card + 100 + 1 → ∃ a, Ev (Lw E) v0 z (fun y => col (lay E N).N1 (Xv E N y.1) t) a) ∧
    ∀ κ j, ∃ a, Ev (Lw E) v0 z (fun y => (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N y.1) (Cv E N y.1) κ).vec j) a := by
  have O := lay_ok E N h
  have l0 : v0 ∈ Lw E := ⟨h0.bd, h0.ln⟩
  have hP := alg_ev (Y := Lw E) hz.res l0
  have hf : ∀ y : Lw E, Fr (fv E y.1) := fun y => fv_fr E y.2.1
  have hfr : ∀ p, (fun f : Lw E → ℝ => ∃ a, Ev (Lw E) v0 z f a) fun y => fv E y.1 p := fv_P hP E (fun i => ⟨_, ev_coord i⟩)
  have hcol : ∀ t, t < (lay E N).N1 + (lay E N).S.card + 100 + 1 → (fun f : Lw E → ℝ => ∃ a, Ev (Lw E) v0 z f a) fun y => col (lay E N).N1 (Xv E N y.1) t :=
    fun t ht => col_P hP O.slt hf hfr ht
  have hcap := EE_P' (M1 := (lay E N).M1) (X := fun y : Lw E => Xv E N y.1) (C := fun y : Lw E => Cv E N y.1) (fun y => good_XS (hf y) O.slt) (fun y => card_XS (hf y) _) hP hcol (Dat_P hP O hf hfr)
  exact ⟨hcol, fun κ j => (hcap κ).vec hP j⟩

/-- the A-realization of an A-point -/
noncomputable def XZ (h : E.Ok) (h0 : E.Sl v0) (n0 : E.Nr v0) (z : I → A) : VV (Qc' I K R ⊕ R) (lay E N).N1 (lay E N).M1 (lay E N).S.card → Fin 5 → A :=
  XA (lay_grid N h h0 n0).1 (lay_grid N h h0 n0).2.1 (liftC E N v0 z) (liftE E N v0 z)

theorem alg_two : algebraMap ℝ A (3 / 2) * 2 = 3 := by
  rw [← map_ofNat (algebraMap ℝ A) 2, ← map_mul, ← map_ofNat (algebraMap ℝ A) 3]; norm_num

/-- THE MAP IS DEFINED: XZ z IS AN A-REALIZATION OF THE POLYTOPE OF v0 -/
theorem map_ok (h : E.Ok) (h0 : E.Sl v0) (n0 : E.Nr v0) {z : I → A} (hz : APt L E v0 z) :
    AReal L (Qc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) (lay_grid N h h0 n0).2.1) (XZ h h0 n0 z) := by
  have l0 : v0 ∈ Lw E := ⟨h0.bd, h0.ln⟩
  obtain ⟨hcol, hvec⟩ := vals (N := N) h h0 hz
  have hV := van_pt h0 hz
  refine engineA _ _ (lay_grid N h h0 n0).2.2 (liftC_res hz l0) (liftE_res hz l0) ?_
  intro κ t r ht hr zr
  have c := liftC_ev (hcol t ht)
  have e := fun j => liftE_ev (hvec κ j)
  -- the value of the rim value
  have val : ∀ v (hv : v ∈ Lw E), (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v) (Cv E N v) κ).F (col (lay E N).N1 (Xv E N v) t) r =
      (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v) (Cv E N v) κ).vec 0 + col (lay E N).N1 (Xv E N v) t * (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v) (Cv E N v) κ).vec 1 +
      (col (lay E N).N1 (Xv E N v) t * col (lay E N).N1 (Xv E N v) t) * (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v) (Cv E N v) κ).vec 2 +
      (r : ℝ) * (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v) (Cv E N v) κ).vec 3 + ((r : ℝ) * (r : ℝ)) * (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v) (Cv E N v) κ).vec 4 := by
    intro v hv
    rw [← T_vec]; simp only [T, pt]; ring
  have ev := ((((e 0).add (c.mul (e 1))).add ((c.mul c).mul (e 2))).add ((ev_const (r : ℝ)).mul (e 3))).add (((ev_const (r : ℝ)).mul (ev_const (r : ℝ))).mul (e 4))
  have ev' := ev.congr (g := fun y => (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N y.1) (Cv E N y.1) κ).F (col (lay E N).N1 (Xv E N y.1) t) r) fun y => (val y.1 y.2).symm
  have goal : tA (liftC E N v0 z t) (r : A) ⬝ᵥ liftE E N v0 z κ = liftE E N v0 z κ 0 + liftC E N v0 z t * liftE E N v0 z κ 1 + liftC E N v0 z t * liftC E N v0 z t * liftE E N v0 z κ 2 +
      algebraMap ℝ A (r : ℝ) * liftE E N v0 z κ 3 + algebraMap ℝ A (r : ℝ) * algebraMap ℝ A (r : ℝ) * liftE E N v0 z κ 4 := by
    rw [tA_dot, map_natCast]; ring
  show tA (liftC E N v0 z t) (r : A) ⬝ᵥ liftE E N v0 z κ = 0
  rw [goal]
  rcases rim_val N h h0 n0 κ ht r zr with rv | ⟨s, rv⟩
  · exact ev'.uniq hz.res hV ((ev_const 0).congr fun y => (rv y.1 y.2).symm) |>.trans (map_zero _)
  · -- 2/3 of the defect of the step s; its value at z is 0
    have d := (ev_const (2 / 3 : ℝ)).mul ((((ev_const (3 / 2 : ℝ)).mul ((((ev_const 2).add (ev_coord (E.u s))).mul ((ev_const 2).add (ev_coord (E.u s)))).add
      (((ev_const (-2)).add (ev_coord (E.m s))).mul ((ev_const (-2)).add (ev_coord (E.m s)))))).add ((ev_const (-14)).add ((ev_const (-1)).mul (ev_coord (E.w s))))))
      (Y := Lw E) (v0 := v0) (z := z)
    have d' := d.congr (g := fun y => (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N y.1) (Cv E N y.1) κ).F (col (lay E N).N1 (Xv E N y.1) t) r) fun y => by
      rw [rv y.1 y.2]; unfold dfc; ring
    rw [ev'.uniq hz.res hV d']
    have sq := hz.sq s
    have a2 : algebraMap ℝ A (3 / 2) * 2 = 3 := alg_two
    simp only [map_neg, map_one, map_ofNat]
    have h12 : algebraMap ℝ A (1 / 2) * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℝ A) 2, ← map_mul]; norm_num
    linear_combination (-(algebraMap ℝ A (2 / 3)) * (algebraMap ℝ A (3 / 2) * ((2 + z (E.u s)) * (2 + z (E.u s)) + (-2 + z (E.m s)) * (-2 + z (E.m s))) + (-14 + -1 * z (E.w s)))) * h12
      + (algebraMap ℝ A (2 / 3) * algebraMap ℝ A (1 / 2) * ((2 + z (E.u s)) * (2 + z (E.u s)) + (-2 + z (E.m s)) * (-2 + z (E.m s)))) * a2
      - (algebraMap ℝ A (2 / 3) * algebraMap ℝ A (1 / 2)) * sq

/-- THE MAP IS INJECTIVE: A-points whose A-realizations are equivalent are equal -/
theorem map_inj (h : E.Ok) (h0 : E.Sl v0) (n0 : E.Nr v0) {z z' : I → A} (hz : APt L E v0 z) (hz' : APt L E v0 z') (e : Eqv L (XZ (N := N) h h0 n0 z) (XZ h h0 n0 z')) : z = z' := by
  have O := lay_ok E N h
  have f0 := fv_fr E h0.bd
  have h4 : ∀ w : I → A, APt L E v0 w → ∀ t : ℕ, t ≤ 4 → liftC E N v0 w t = t := by
    intro w hw t ht
    have c := liftC_ev ((vals (N := N) h h0 hw).1 t (by omega))
    have k := c.uniq hw.res (van_pt h0 hw) ((ev_const (t : ℝ)).congr fun y => (lay_small N h y.2 t ht).symm)
    rw [k, map_natCast]
  have cols := colA _ _ (h4 z hz) (h4 z' hz') e
  funext i
  have hp : PT4.Gf.hp (I := I) i ∈ (lay E N).S := pl_mem E N (.inl (i, false))
  obtain ⟨t, t1, t2, t3⟩ := code_surj f0 O.slt (y := 2 * (PT4.Gf.hp i : ℤ) + 1) (Or.inr ⟨_, hp, rfl⟩)
  have t1' : t < (lay E N).N1 + (lay E N).S.card + 100 + 1 := by simpa only [nn, card_XS f0] using t1
  have cy : ∀ y : Lw E, PT4.Arith.col (lay E N).N1 (Xv E N y.1) t = (PT4.Gf.hp i : ℝ) + y.1 i := fun y => by
    have fε := fv_fr E y.2.1
    rw [(col_code fε O.slt (t := t) (by simp only [nn, card_XS fε]; exact t1')).1, ← cd_eq f0 fε O.slt t1', t3, vl_odd, fv_h]
    push_cast; ring
  have v1 := (liftC_ev ((vals (N := N) h h0 hz).1 t t1')).uniq hz.res (van_pt h0 hz) (((ev_const (PT4.Gf.hp i : ℝ)).add (ev_coord i)).congr fun y => (cy y).symm)
  have v2 := (liftC_ev ((vals (N := N) h h0 hz').1 t t1')).uniq hz'.res (van_pt h0 hz') (((ev_const (PT4.Gf.hp i : ℝ)).add (ev_coord i)).congr fun y => (cy y).symm)
  have := cols t t1'
  rw [v1, v2] at this
  exact add_left_cancel this

/-- THE MAP FROM THE A-POINTS OF THE STEP SYSTEM WITH RESIDUE v0 TO Def(A) OF THE POLYTOPE OF v0 -/
noncomputable def pmap (h : E.Ok) (h0 : E.Sl v0) (n0 : E.Nr v0) (z : {z : I → A // APt L E v0 z}) :
    Def L (Qc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) (lay_grid N h h0 n0).2.1) :=
  Quotient.mk _ ⟨XZ h h0 n0 z.1, map_ok h h0 n0 z.2⟩

/-- (2) INJECTIVITY OF THE MAP -/
theorem pmap_inj (h : E.Ok) (h0 : E.Sl v0) (n0 : E.Nr v0) : Function.Injective (pmap (L := L) (N := N) h h0 n0) := by
  rintro ⟨z, hz⟩ ⟨z', hz'⟩ e
  exact Subtype.ext (map_inj h h0 n0 hz hz' (Quotient.exact e))

end

end PT4.LocSch
