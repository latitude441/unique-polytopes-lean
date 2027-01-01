/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LinearSize.Encoding

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE SOLUTIONS OF THE SYSTEM OF A PROGRAM ARE THE POINTS OF ITS SET. The map x |-> vals x (all names of the point x) sends the set of the program P onto the solutions of `sys P`, without repetition; it satisfies the bounds Nr of `Library/LocalStructure/Helpers.lean`; and all names of x are in a subfield L of R exactly if all x_i are in L.
HAND PROOF. s = 1/(1 + sum x_i^2) > 0, |s x_i| = |x_i|/(1 + sum x_j^2) <= 1/2 (2|x_i| <= 1 + x_i^2), sum (s x_i)^2 = s^2 (1/s - 1) = s - s^2. With U_i = s x_i/2048, Sg = s/2048: |U_i| <= 1/4096, 0 < Sg <= 1/2048, sum U_i^2 + Sg^2 = Sg/2048.
 Every squared number F (U_i, Sg, Sg - 1/4096, 1/4096, U_a + U_b, Sg + U_c) has |F| <= 3/4096 < 1/1000, so every name of a square gadget is in (0,1) and |w - 5/12| = |13 F + 3 F^2| < 14/1000; the running sums of the sphere are between 1/12 and 1/12 + 6/2048^2.
 The sums hold by the definition of the names, except four kinds, which are the steps of P (x_a + x_b = x_c gives U_c = U_a + U_b; x_a = 1 gives U_a = Sg; x_a x_b = x_c gives U_a U_b = Sg U_c) and the sphere.
 Conversely let v be a solution. By ext_of v = ev U Sg with U_i = v(X_i) - 1/3, Sg = v(S) - 1/3. The name zs = Sg is in (0,1), so Sg > 0; the last sums give the steps of P for U and the sphere sum U_i^2 + Sg^2 = Sg/2048. Put x = U/Sg. Then x is in the set of P, 1 + sum x_i^2 = 1/(2048 Sg), so s(x) = 2048 Sg and vals x = ev U Sg = v.
 Fields: x_i = (v(X_i) - 1/3)/(v(S) - 1/3); conversely s, U, Sg are in L and every name is a sum of products of them and rational numbers.
FIDELITY. These are exactly the hypotheses hv, hn, inj, all of `lay_engine` for Y = P.Sol and val y = vals y.1, the fact `sys_ok`, and the field clause.

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
Let P be a program and x a point of R^n; s = 1/(1 + x_1^2 + .. + x_n^2). The list `vals x` has the values of all unknowns of the system `sys P` for U_i = s x_i/2048 and Sg = s/2048. (`vals_sl`, `sl_vals`, `vals_inj`) x -> vals x is a bijection of the solutions of P onto the solutions of the system with all values between 0 and 1. (`sys_ok`, `vals_nr`) The system has the form and the bounds that the layout asks. (`vals_field`) All values of vals x are in a subfield L of R if and only if all x_i are in L. (`card_Nm`, `card_SmR`) The system has 52 + 13 n + A + O + Z + 25 M unknowns, and 52 + 12 n + 2 A + 2 O + Z + 26 M sums and square steps together.
-/

/-! # Linear size: bijection

An extract: this file holds only the declarations that the theorems of this repository use. -/

open PT4.Gf
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PT4.Sz

variable {P : Prog}
/-- the scale of a point -/
noncomputable def sx (x : Fin P.n → ℝ) : ℝ := 1 / (1 + ∑ i, x i ^ 2)

/-- all names of a point -/
noncomputable def vals (x : Fin P.n → ℝ) : Nm P → ℝ := ev P (fun i => sx x * x i / 2048) (sx x / 2048)

theorem nrm_pos (x : Fin P.n → ℝ) : 0 < 1 + ∑ i, x i ^ 2 := by
  have : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

theorem sx_pos (x : Fin P.n → ℝ) : 0 < sx x := by unfold sx; exact div_pos one_pos (nrm_pos x)

theorem sx_mul (x : Fin P.n → ℝ) : sx x * (1 + ∑ i, x i ^ 2) = 1 := by unfold sx; field_simp [(nrm_pos x).ne']

theorem sx_le (x : Fin P.n → ℝ) : sx x ≤ 1 := by
  have := sx_mul x; have := sx_pos x
  have : 0 ≤ ∑ i, x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  nlinarith

theorem sx_abs (x : Fin P.n → ℝ) (i : Fin P.n) : |sx x * x i| ≤ 1 / 2 := by
  have m := sx_mul x; have p := sx_pos x
  have hi : x i ^ 2 ≤ ∑ j, x j ^ 2 := Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  rw [abs_le]; constructor <;> nlinarith [sq_nonneg (x i - 1), sq_nonneg (x i + 1)]

theorem sx_sum (x : Fin P.n → ℝ) : ∑ i, (sx x * x i) ^ 2 = sx x - sx x ^ 2 := by
  have m := sx_mul x
  have : ∑ i, (sx x * x i) ^ 2 = sx x ^ 2 * ∑ i, x i ^ 2 := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [this]; linear_combination sx x * m

/-! ## Bounds -/
theorem Fq_bd {U : Fin P.n → ℝ} {Sg : ℝ} (hU : ∀ i, |U i| ≤ 1 / 4096) (h1 : 0 < Sg) (h2 : Sg ≤ 1 / 2048) (q : SqI P) : |Fq P U Sg q| ≤ 3 / 4096 := by
  rcases q with i | s | ⟨j, b⟩
  · have := hU i; simp only [Fq]; linarith
  · cases s <;> simp only [Fq] <;> rw [abs_le] <;> constructor <;> linarith
  · have a1 := abs_le.1 (hU (P.mul.get j).1); have a2 := abs_le.1 (hU (P.mul.get j).2.1); have a3 := abs_le.1 (hU (P.mul.get j).2.2)
    cases b <;> simp only [Fq] <;> rw [abs_le] <;> constructor <;> linarith

theorem sq_small {F : ℝ} (hF : |F| ≤ 3 / 4096) : F ^ 2 ≤ 9 / 16777216 := by
  have := abs_nonneg F; have e := sq_abs F; nlinarith

theorem gv_bd {F : ℝ} (hF : |F| ≤ 3 / 4096) (t : Gn) : 0 < gv F t ∧ gv F t < 1 := by
  have q := sq_small hF; have p := sq_nonneg F; have a := abs_le.1 hF
  cases t <;> simp only [gv] <;> constructor <;> linarith

theorem gv_w {F : ℝ} (hF : |F| ≤ 3 / 4096) : |gv F .w - 5 / 12| < 14 / 1000 := by
  have q := sq_small hF; have p := sq_nonneg F; have a := abs_le.1 hF
  simp only [gv]; rw [abs_lt]; constructor <;> linarith

theorem accv_bd {U : Fin P.n → ℝ} {Sg : ℝ} (h1 : 0 < Sg) (h2 : Sg ≤ 1 / 2048) (hs : ∑ i, U i ^ 2 + Sg ^ 2 = Sg / 2048) {k : ℕ} (hk : k ≤ P.n) :
    1 / 12 ≤ accv U Sg k ∧ accv U Sg k ≤ 1 / 12 + 6 / 4194304 := by
  have le : ∑ j ∈ Finset.range k, 3 * Fz U j ^ 2 ≤ ∑ j ∈ Finset.range P.n, 3 * Fz U j ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk) (fun _ _ _ => by positivity)
  have nn : 0 ≤ ∑ j ∈ Finset.range k, 3 * Fz U j ^ 2 := Finset.sum_nonneg fun _ _ => by positivity
  have tot : ∑ j ∈ Finset.range P.n, 3 * Fz U j ^ 2 = 3 * ∑ i, U i ^ 2 := by rw [← Finset.mul_sum, sum_Fz]
  have g : (Sg - 1 / 4096) ^ 2 ≤ 1 / 16777216 := by nlinarith
  have s2 := sq_nonneg Sg
  unfold accv; constructor <;> nlinarith [sq_nonneg (Sg - 1 / 4096)]

/-- the scaled values of a point -/
theorem pt_bd (x : Fin P.n → ℝ) : (∀ i, |sx x * x i / 2048| ≤ 1 / 4096) ∧ 0 < sx x / 2048 ∧ sx x / 2048 ≤ 1 / 2048 ∧
    ∑ i, (sx x * x i / 2048) ^ 2 + (sx x / 2048) ^ 2 = sx x / 2048 / 2048 := by
  have p := sx_pos x; have l := sx_le x; have s := sx_sum x
  refine ⟨fun i => ?_, by positivity, by linarith, ?_⟩
  · have := sx_abs x i; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2048)]; linarith
  · have : ∑ i, (sx x * x i / 2048) ^ 2 = (∑ i, (sx x * x i) ^ 2) / 2048 ^ 2 := by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, s]; ring

/-! ## The system is OK -/
theorem sys_ok : (sys P).Ok where
  g01 := by
    intro k
    simp only [sys]
    rcases k with c | i | b | i | ⟨q, t⟩ | ⟨i, b⟩ | ⟨j, b⟩ | ⟨j, b⟩ | j | ⟨j, t⟩
    · cases c <;> simp only [sm] <;> norm_num
    · simp only [sm]; norm_num
    · cases b <;> simp only [sm] <;> norm_num
    · simp only [sm]; norm_num
    · cases t <;> simp only [sm] <;> norm_num
    · cases b <;> simp only [sm] <;> norm_num
    · cases b <;> simp only [sm] <;> norm_num
    · cases b <;> simp only [sm] <;> norm_num
    · simp only [sm]; norm_num
    · cases t <;> simp only [sm] <;> norm_num
  um := by
    intro v _ l q
    obtain ⟨C, -⟩ := consts l
    have z8 := C .z8; simp only [cv] at z8
    have b1 := l (gS q .b1)
    simp only [sys, sm] at b1 ⊢; push_cast at b1
    linarith

/-! ## Points give solutions -/

set_option maxHeartbeats 1000000 in
theorem ev_bd {U : Fin P.n → ℝ} {Sg : ℝ} (hU : ∀ i, |U i| ≤ 1 / 4096) (h1 : 0 < Sg) (h2 : Sg ≤ 1 / 2048) (hs : ∑ i, U i ^ 2 + Sg ^ 2 = Sg / 2048)
    (hP : ∀ j, 0 < U (P.pos.get j)) (nm : Nm P) : 0 < ev P U Sg nm ∧ ev P U Sg nm < 1 := by
  have FB := Fq_bd hU h1 h2 (P := P)
  have AB := fun k (hk : k ≤ P.n) => accv_bd h1 h2 hs hk
  have g2 : (Sg - 1 / 4096) ^ 2 ≤ 1 / 16777216 := by nlinarith
  have g3 := sq_nonneg (Sg - 1 / 4096)
  rcases nm with c | i | b | ⟨i, t⟩ | ⟨q, t⟩ | i | j | j | j | ⟨j, t⟩
  · cases c <;> simp only [ev, cv] <;> norm_num
  · exact ⟨by simp only [ev]; positivity, by simp only [ev]; exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)⟩
  · have ab := AB P.n le_rfl
    cases b <;> simp only [ev] <;> constructor <;> linarith
  · have a := abs_le.1 (hU i); have ab := AB i (by omega); have q := sq_small (le_trans (hU i) (by norm_num)); have q' := sq_nonneg (U i)
    cases t <;> simp only [ev] <;> constructor <;> linarith
  · exact gv_bd (FB q) t
  · have ab := AB i (by omega); simp only [ev]; constructor <;> linarith
  · have a1 := abs_le.1 (hU (P.add.get j).1); have a2 := abs_le.1 (hU (P.add.get j).2.1); simp only [ev]; constructor <;> linarith
  · have a1 := abs_le.1 (hU (P.one.get j)); simp only [ev]; constructor <;> linarith
  · have a1 := abs_le.1 (hU (P.pos.get j)); have pp := hP j
    simp only [ev]; constructor <;> linarith
  · have a1 := abs_le.1 (hU (P.mul.get j).1); have a2 := abs_le.1 (hU (P.mul.get j).2.1); have a3 := abs_le.1 (hU (P.mul.get j).2.2)
    have r1 := gv_bd (FB (.inr (.inr (j, false)))) .r; have r2 := gv_bd (FB (.inr (.inr (j, true)))) .r
    have r3 := gv_bd (FB (.inr (.inl .s))) .r; have r4 := gv_bd (FB (.inl (P.mul.get j).1)) .r; have r5 := gv_bd (FB (.inl (P.mul.get j).2.2)) .r
    have q1 := sq_small (FB (.inr (.inr (j, false)))); have q2 := sq_small (FB (.inr (.inr (j, true))))
    have q3 := sq_small (FB (.inr (.inl .s))); have q4 := sq_small (FB (.inl (P.mul.get j).1)); have q5 := sq_small (FB (.inl (P.mul.get j).2.2))
    simp only [gv] at r1 r2 r3 r4 r5
    cases t <;> simp only [ev, gv] <;> constructor <;> linarith

theorem v11 : ((11 : Fin 12) : ℕ) = 11 := rfl

set_option maxHeartbeats 1000000 in
theorem ev_ln {U : Fin P.n → ℝ} {Sg : ℝ} (hs : ∑ i, U i ^ 2 + Sg ^ 2 = Sg / 2048)
    (hA : ∀ j, U (P.add.get j).2.2 = U (P.add.get j).1 + U (P.add.get j).2.1) (hO : ∀ j, U (P.one.get j) = Sg)
    (hM : ∀ j, U (P.mul.get j).1 * U (P.mul.get j).2.1 = Sg * U (P.mul.get j).2.2) : Ln (ev P U Sg) := by
  have tot : ∑ j ∈ Finset.range P.n, 3 * Fz U j ^ 2 = 3 * ∑ i, U i ^ 2 := by rw [← Finset.mul_sum, sum_Fz]
  have sph : accv U Sg P.n = 1 / 12 + 3 * (1 / 4096) ^ 2 := by unfold accv; rw [tot]; linear_combination 3 * hs
  rintro (c | i | b | i | ⟨q, t⟩ | ⟨i, b⟩ | ⟨j, b⟩ | ⟨j, b⟩ | j | ⟨j, t⟩)
  · cases c <;> simp only [sys, sm, ev, cv] <;> norm_num
  · simp only [sys, sm, ev, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
  · cases b
    · simp only [sys, sm, ev, cv]; push_cast; ring
    · simp only [sys, sm, ev, cv]; push_cast; ring
    · simp only [sys, sm, ev, v11]; push_cast; ring
    · simp only [sys, sm, ev, v11, Fin.val_zero]; push_cast; ring
    · simp only [sys, sm, ev, gv, Fq, cv]; push_cast; ring
    · simp only [sys, sm, ev, cv, Fin.val_zero, accv_zero]; push_cast; ring
    · simp only [sys, sm, ev, cv, Fin.val_last]; push_cast; ring
    · simp only [sys, sm, ev, gv, Fq, cv]; push_cast; rw [sph]; ring
  · simp only [sys, sm, ev, cv]; push_cast; ring
  · cases t <;> simp only [sys, sm, ev_inp] <;> simp only [ev, gv, cv, Fin.val_zero] <;> push_cast <;> ring
  · cases b
    · simp only [sys, sm, ev, gv, Fq, Fin.val_castSucc]; push_cast; ring
    · simp only [sys, sm, ev, gv, Fq, Fin.val_succ, accv_succ, cv]; push_cast; ring
  · have e := hA j
    cases b <;> simp only [sys, sm, ev, cv] <;> push_cast
    · ring
    · rw [e]; ring
  · have e := hO j
    cases b <;> simp only [sys, sm, ev, cv] <;> push_cast
    · ring
    · rw [e]; ring
  · simp only [sys, sm, ev, cv]; push_cast; ring
  · have e := hM j
    cases t <;> simp only [sys, sm, ev, gv, Fq, cv] <;> push_cast <;> first | ring1 | linear_combination (-6 : ℝ) * e | linear_combination (6 : ℝ) * e

theorem ev_sq (U : Fin P.n → ℝ) (Sg : ℝ) : Sqs (ev P U Sg) := by
  intro q
  rw [show (sys P).u q = inp P q from rfl, ev_inp]
  simp only [sys, ev, gv]; ring

theorem vals_sl {x : Fin P.n → ℝ} (hx : x ∈ P.Sol) : (sys P).Sl (vals x) := by
  obtain ⟨hU, h1, h2, hs⟩ := pt_bd x
  obtain ⟨xa, xm, xo, xp⟩ := hx
  have p0 := sx_pos x
  have hs' : ∑ i, (sx x * x i / 2048) ^ 2 + (sx x / 2048) ^ 2 = sx x / 2048 / 2048 := hs
  have L := ev_ln (P := P) (U := fun i => sx x * x i / 2048) (Sg := sx x / 2048) hs'
    (fun j => by have e := xa _ (List.get_mem _ j); (try dsimp only); rw [← e]; ring)
    (fun j => by have e := xo _ (List.get_mem _ j); (try dsimp only); rw [e]; ring)
    (fun j => by have e := xm _ (List.get_mem _ j); (try dsimp only); rw [← e]; ring)
  exact ⟨ev_bd hU h1 h2 hs' (fun j => by have := xp _ (List.get_mem _ j); (try dsimp only); positivity), L, ev_sq _ _⟩

theorem vals_nr (x : Fin P.n → ℝ) : (sys P).Nr (vals x) := by
  obtain ⟨hU, h1, h2, hs⟩ := pt_bd x
  intro q
  have FB := Fq_bd hU h1 h2 q
  refine ⟨?_, ?_⟩
  · rw [show (sys P).u q = inp P q from rfl]; unfold vals; rw [ev_inp]
    rw [show 1 / 2 + Fq P _ _ q - 1 / 2 = Fq P _ _ q by ring]; linarith
  · show |ev P _ _ (gN q .w) - 5 / 12| < 14 / 1000
    exact gv_w FB

theorem vals_inj : Function.Injective (vals : (Fin P.n → ℝ) → Nm P → ℝ) := by
  intro x x' h
  have hS := congrFun h (bN .S)
  simp only [vals, ev] at hS
  have hs : sx x = sx x' := by linarith
  have p := sx_pos x
  funext i
  have hX := congrFun h (vN i .X)
  simp only [vals, ev] at hX
  rw [hs] at hX
  have : sx x' * x i = sx x' * x' i := by linarith
  exact mul_left_cancel₀ (by rw [← hs]; exact p.ne') this

/-! ## Solutions come from points -/
theorem sl_vals {v : Nm P → ℝ} (hv : (sys P).Sl v) : ∃ x ∈ P.Sol, vals x = v := by
  have E := ext_of (P := P) hv.ln hv.sq
  set U := Uo v
  set Sg := So v
  have hl : Ln (ev P U Sg) := by rw [← E]; exact hv.ln
  have bd : ∀ nm, 0 < ev P U Sg nm ∧ ev P U Sg nm < 1 := by rw [← E]; exact hv.bd
  have s0 : 0 < Sg := by have := (bd (bN .zs)).1; simpa only [ev] using this
  have sph : ∑ i, U i ^ 2 + Sg ^ 2 = Sg / 2048 := by
    have e := hl (bS .e1b)
    simp only [sys, sm, ev, gv, Fq, cv, accv] at e; push_cast at e
    rw [← Finset.mul_sum, sum_Fz] at e
    linear_combination (-1 / 3 : ℝ) * e
  have hA : ∀ j, U (P.add.get j).2.2 = U (P.add.get j).1 + U (P.add.get j).2.1 := fun j => by
    have e := hl (qS j true); simp only [sys, sm, ev, cv] at e; push_cast at e; linarith
  have hO : ∀ j, U (P.one.get j) = Sg := fun j => by
    have e := hl (eS j true); simp only [sys, sm, ev, cv] at e; push_cast at e; linarith
  have hP : ∀ j, 0 < U (P.pos.get j) := fun j => by have := (bd (zN j)).1; simpa only [ev] using this
  have hM : ∀ j, U (P.mul.get j).1 * U (P.mul.get j).2.1 = Sg * U (P.mul.get j).2.2 := fun j => by
    have e := hl (mS j .c4); simp only [sys, sm, ev, gv, Fq] at e; push_cast at e; linear_combination (-1 / 6 : ℝ) * e
  refine ⟨fun i => U i / Sg, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro e he; obtain ⟨j, rfl⟩ := List.get_of_mem he; (try dsimp only); rw [hA j]; field_simp
  · intro e he; obtain ⟨j, rfl⟩ := List.get_of_mem he; (try dsimp only); field_simp; first | exact hM j | linear_combination hM j | linear_combination Sg * hM j
  · intro a ha; obtain ⟨j, rfl⟩ := List.get_of_mem ha; (try dsimp only); rw [hO j]; exact div_self s0.ne'
  · intro a ha; obtain ⟨j, rfl⟩ := List.get_of_mem ha; exact div_pos (hP j) s0
  · have hsum : ∑ i, (U i / Sg) ^ 2 = (∑ i, U i ^ 2) / Sg ^ 2 := by rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    have hA2 : ∑ i, U i ^ 2 = Sg / 2048 - Sg ^ 2 := by linarith
    have hs : sx (fun i => U i / Sg) = 2048 * Sg := by
      unfold sx; rw [hsum, hA2]; field_simp; ring
    have h1 : (fun i => sx (fun i => U i / Sg) * (U i / Sg) / 2048) = U := by funext i; rw [hs]; field_simp
    have h2 : sx (fun i => U i / Sg) / 2048 = Sg := by rw [hs]; ring
    unfold vals; rw [h1, h2]; exact E.symm

syntax "lmem " term : tactic

macro_rules
  | `(tactic| lmem $L) => `(tactic| repeat' (first | assumption | exact ($L).one_mem | exact ($L).zero_mem | exact ofNat_mem _ _ | apply ($L).add_mem | apply ($L).sub_mem | apply ($L).mul_mem | apply ($L).div_mem | apply ($L).pow_mem | apply ($L).neg_mem | apply ($L).inv_mem | apply_assumption))

theorem ev_mem {U : Fin P.n → ℝ} {Sg : ℝ} {L : Subfield ℝ} (hU : ∀ i, U i ∈ L) (hS : Sg ∈ L) (nm : Nm P) : ev P U Sg nm ∈ L := by
  have hF : ∀ q, Fq P U Sg q ∈ L := by
    rintro (i | s | ⟨j, b⟩)
    · exact hU i
    · cases s <;> simp only [Fq] <;> lmem L
    · cases b <;> simp only [Fq] <;> lmem L
  have hG : ∀ q t, gv (Fq P U Sg q) t ∈ L := by
    intro q t; have := hF q; cases t <;> simp only [gv] <;> lmem L
  have hA : ∀ k, accv U Sg k ∈ L := by
    intro k; unfold accv
    refine L.add_mem (by lmem L) (sum_mem fun j _ => ?_)
    unfold Fz; split_ifs <;> lmem L
  rcases nm with c | i | b | ⟨i, t⟩ | ⟨q, t⟩ | i | j | j | j | ⟨j, t⟩
  · cases c <;> simp only [ev, cv] <;> lmem L
  · simp only [ev]; lmem L
  · cases b <;> simp only [ev] <;> first | exact L.add_mem (hA _) (by lmem L) | lmem L
  · cases t <;> simp only [ev] <;> first | exact L.add_mem (L.add_mem (hA _) (by lmem L)) (by lmem L) | lmem L
  · exact hG q t
  · exact hA _
  · simp only [ev]; lmem L
  · simp only [ev]; lmem L
  · exact hU _
  · cases t <;> simp only [ev] <;> lmem L

/-- THE FIELDS: all names of x are in L exactly if all x_i are in L -/
theorem vals_field (x : Fin P.n → ℝ) (L : Subfield ℝ) : (∀ nm, vals x nm ∈ L) ↔ ∀ i, x i ∈ L := by
  constructor
  · intro h i
    have hS := h (bN .S); have hX := h (vN i .X)
    simp only [vals, ev] at hS hX
    have a : sx x / 2048 ∈ L := by have := L.sub_mem hS (show (1 / 3 : ℝ) ∈ L by lmem L); simpa using this
    have b : sx x * x i / 2048 ∈ L := by have := L.sub_mem hX (show (1 / 3 : ℝ) ∈ L by lmem L); simpa using this
    have e : x i = (sx x * x i / 2048) / (sx x / 2048) := by field_simp [(sx_pos x).ne']
    rw [e]; exact L.div_mem b a
  · intro h nm
    have hs : sx x ∈ L := by
      unfold sx; exact L.div_mem L.one_mem (L.add_mem L.one_mem (sum_mem fun i _ => L.pow_mem (h i) 2))
    exact ev_mem (fun i => by lmem L) (by lmem L) nm

/-! ## Counts -/
theorem card_Nm : Fintype.card (Nm P) = 52 + 13 * P.n + P.add.length + P.one.length + P.pos.length + 25 * P.mul.length := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_Cn, card_Bn, card_Vn, card_Gn, card_Mn, card_Sp, Fintype.card_bool]; ring

theorem card_SmR : Fintype.card (Sm P) + Fintype.card (SqI P) = 52 + 12 * P.n + 2 * P.add.length + 2 * P.one.length + P.pos.length + 26 * P.mul.length := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, card_Cs, card_Bs, card_Gs, card_Ms, card_Sp, Fintype.card_bool]; ring

end PT4.Sz
