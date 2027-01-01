/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.BasicSys.Det

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
EACH POLYNOMIAL IS REACHED. For a bounded set S and each polynomial f there is, for every large h, a finite set M of names with values in (0,1) on S such that every v that respects M is the evaluation at one point y(v), and such that the names j/9 + 2^-h f are in M.
Induction on f. Constants: 2^-h is one of the names 2^-i; multiples and unit fractions by repeated sums. Products by squares. Square of f: F = 2^-h f, B = F^2, G = 8F/3 + B/2; then 6G = 16F + 3B, and the square rule gives the value of G, so of B; 2^h B = 2^-h f^2 by h doublings.

Notes on the statements. No statement of this file is an end statement.

=== STATEMENTS
* D, K, bd_all, X, one, add, neg, frac : Let d = 2^-h. `D S h M`: all members of M have values in (0,1) on S, the eight constants j/9 are in M, and each v that respects M is on M the evaluation at one point y(v), with y(v)_i = al(d X_i)/d. `K S h f`: there is such an M that has the eight names j/9 + d f. If S is bounded, each polynomial is bounded on S (`bd_all`). `K S h` holds for X_i, for 1 (h >= 1), and with f and g also for f + g, for -f and for f/n (n >= 1), if the scaled polynomial that is named in each lemma is smaller than 1/9 on S.
* ext : Add the names of small polynomials
-/

/-! # Basic sys: clos

An extract: this file holds only the declarations that the theorems of this repository use. -/

open MvPolynomial Filter

namespace PT4.Ari

variable {s : Type*}

/-- the scale -/
def dl (h : ℕ) : ℚ := (1 / 2) ^ h

theorem dl_pos (h : ℕ) : (0 : ℝ) < (dl h : ℝ) := by unfold dl; push_cast; positivity

/-- the point that v describes -/
noncomputable def yv (h : ℕ) (v : MvPolynomial s ℚ → ℝ) : s → ℝ := fun i => al v (C (dl h) * X i) / dl h

/-- M is a set of names that are forced -/
structure D (S : Set (s → ℝ)) (h : ℕ) (M : Finset (MvPolynomial s ℚ)) : Prop where
  rg : ∀ p ∈ M, ∀ y ∈ S, 0 < ev y p ∧ ev y p < 1
  z : Nn 0 ⊆ M
  fo : ∀ v, Resp S M v → ∀ p ∈ M, v p = ev (yv h v) p

/-- v has the right value at the small polynomial F -/
def Q (h : ℕ) (v : MvPolynomial s ℚ → ℝ) (F : MvPolynomial s ℚ) : Prop := al v F = ev (yv h v) F

open scoped Classical

theorem D.union {S : Set (s → ℝ)} {h : ℕ} {M M' : Finset (MvPolynomial s ℚ)} (a : D S h M) (b : D S h M') : D S h (M ∪ M') where
  rg p hp := by rcases Finset.mem_union.1 hp with k | k; exacts [a.rg p k, b.rg p k]
  z := a.z.trans Finset.subset_union_left
  fo v R p hp := by
    rcases Finset.mem_union.1 hp with k | k
    exacts [a.fo v (R.mono Finset.subset_union_left) p k, b.fo v (R.mono Finset.subset_union_right) p k]

theorem D.q {S : Set (s → ℝ)} {h : ℕ} {M : Finset (MvPolynomial s ℚ)} (a : D S h M) {v} (R : Resp S M v) {F : MvPolynomial s ℚ} (hF : Nn F ⊆ M) : Q h v F := by
  unfold Q al; rw [a.fo v R _ (hF (nm_mem le_rfl (by omega))), ev_nm]; push_cast; ring

/-- add the names of small polynomials -/
theorem D.ext {S : Set (s → ℝ)} {h : ℕ} {M : Finset (MvPolynomial s ℚ)} (a : D S h M) (Φ : Finset (MvPolynomial s ℚ)) (sm : ∀ F ∈ Φ, ∀ y ∈ S, |ev y F| < 1 / 9)
    (q : ∀ v, Resp S (M ∪ Φ.biUnion Nn) v → ∀ F ∈ Φ, Q h v F) : D S h (M ∪ Φ.biUnion Nn) where
  rg p hp := by
    rcases Finset.mem_union.1 hp with k | k
    · exact a.rg p k
    · obtain ⟨F, hF, k⟩ := Finset.mem_biUnion.1 k
      exact fun y hy => Nn_rg (sm F hF y hy) k
  z := a.z.trans Finset.subset_union_left
  fo v R p hp := by
    rcases Finset.mem_union.1 hp with k | k
    · exact a.fo v (R.mono Finset.subset_union_left) p k
    · obtain ⟨F, hF, k⟩ := Finset.mem_biUnion.1 k
      obtain ⟨j, h1, h2, rfl⟩ := mem_Nn.1 k
      have : Nn F ⊆ M ∪ Φ.biUnion Nn := fun x hx => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨F, hF, hx⟩)
      rw [R.shift (a.z.trans Finset.subset_union_left) this h1 h2, q v R F hF, ev_nm]

theorem sub_ext {M Φ : Finset (MvPolynomial s ℚ)} {F : MvPolynomial s ℚ} (hF : F ∈ Φ) : Nn F ⊆ M ∪ Φ.biUnion Nn :=
  fun _ hx => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨F, hF, hx⟩)

theorem D.zero (S : Set (s → ℝ)) (h : ℕ) : D S h (Nn 0) where
  rg p hp y _ := Nn_rg (by simp) hp
  z := subset_rfl
  fo v R p hp := by
    obtain ⟨j, h1, h2, rfl⟩ := mem_Nn.1 hp
    rw [R.cst subset_rfl h1 h2, ev_nm, ev_zero, add_zero]

/-- the polynomial f is reached at the scale h -/
def K (S : Set (s → ℝ)) (h : ℕ) (f : MvPolynomial s ℚ) : Prop := ∃ M, D S h M ∧ Nn (C (dl h) * f) ⊆ M

/-- f is bounded on S -/
def Bd (S : Set (s → ℝ)) (f : MvPolynomial s ℚ) : Prop := ∃ B : ℝ, ∀ y ∈ S, |ev y f| ≤ B

theorem bd_all {S : Set (s → ℝ)} (hS : ∀ i, Bd S (X i)) (f : MvPolynomial s ℚ) : Bd S f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨|(a : ℝ)|, fun y _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hq
    exact ⟨a + b, fun y hy => by rw [ev_add]; exact (abs_add_le _ _).trans (add_le_add (ha y hy) (hb y hy))⟩
  | mul_X p i hp =>
    obtain ⟨a, ha⟩ := hp; obtain ⟨b, hb⟩ := hS i
    exact ⟨a * b, fun y hy => by
      rw [ev_mul, abs_mul]; exact mul_le_mul (ha y hy) (hb y hy) (abs_nonneg _) ((abs_nonneg _).trans (ha y hy))⟩

theorem small {S : Set (s → ℝ)} {f : MvPolynomial s ℚ} (b : Bd S f) {e : ℝ} (he : 0 < e) : ∀ᶠ h in atTop, ∀ y ∈ S, |ev y (C (dl h) * f)| < e := by
  obtain ⟨B, hB⟩ := b
  have t : Tendsto (fun h : ℕ => ((1 : ℝ) / 2) ^ h * (|B| + 1)) atTop (nhds (0 * (|B| + 1))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
  rw [zero_mul] at t
  filter_upwards [t.eventually_lt_const he] with h hh y hy
  rw [ev_mul, ev_C, abs_mul, abs_of_pos (dl_pos h)]
  refine lt_of_le_of_lt ?_ hh
  have : (dl h : ℝ) = (1 / 2) ^ h := by unfold dl; push_cast; ring
  rw [this]
  exact mul_le_mul_of_nonneg_left (((hB y hy).trans (le_abs_self B)).trans (by linarith)) (by positivity)

section

variable {S : Set (s → ℝ)} {h : ℕ}

theorem K.X {i : s} (sm : ∀ y ∈ S, |ev y (C (dl h) * X i)| < 1 / 9) : K S h (X i) := by
  refine ⟨Nn 0 ∪ ({C (dl h) * MvPolynomial.X i} : Finset _).biUnion Nn, (D.zero S h).ext _ (by simpa using sm) ?_, sub_ext (by simp)⟩
  intro v _ F hF
  obtain rfl := Finset.mem_singleton.1 hF
  have := (dl_pos h).ne'
  unfold Q; rw [ev_mul, ev_C, ev_X]; unfold yv; field_simp

theorem K.one (hh : 1 ≤ h) (sm : ∀ y ∈ S, |ev y (C (dl h) * 1)| < 1 / 9) : K S h 1 := by
  -- the raw names 2^-i
  let A : Finset (MvPolynomial s ℚ) := insert (C (11 / 18 : ℚ)) ((Finset.Icc 1 h).image fun i => C ((1 / 2 : ℚ) ^ i))
  have mA : ∀ k, 1 ≤ k → k ≤ h → (C ((1 / 2 : ℚ) ^ k) : MvPolynomial s ℚ) ∈ Nn 0 ∪ A := fun k h1 h2 =>
    Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨k, Finset.mem_Icc.2 ⟨h1, h2⟩, rfl⟩))
  have h' : (C (11 / 18 : ℚ) : MvPolynomial s ℚ) ∈ Nn 0 ∪ A := Finset.mem_union_right _ (Finset.mem_insert_self _ _)
  have DA : D S h (Nn 0 ∪ A) := by
    refine ⟨fun p hp y hy => ?_, Finset.subset_union_left, fun v R p hp => ?_⟩
    · rcases Finset.mem_union.1 hp with k | k
      · exact Nn_rg (by simp) k
      · rcases Finset.mem_insert.1 k with rfl | k
        · rw [ev_C]; norm_num
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 k
          rw [ev_C]; push_cast
          exact ⟨by positivity, pow_lt_one₀ (by norm_num) (by norm_num) (by have := (Finset.mem_Icc.1 hi).1; omega)⟩
    · have m0 : Nn 0 ⊆ Nn 0 ∪ A := Finset.subset_union_left
      rcases Finset.mem_union.1 hp with k | k
      · exact (D.zero S h).fo v (R.mono m0) p k
      · rcases Finset.mem_insert.1 k with rfl | k
        · have a := R.half m0 h' mA 1 le_rfl hh
          have b := R.ln _ h' _ (mA 1 le_rfl hh) _ (m0 (nm_mem le_rfl (by omega))) 1 (by omega) (fun y _ => by rw [ev_nm, ev_C, ev_C, ev_zero]; push_cast; norm_num)
          rw [a, R.cst m0 le_rfl (by omega)] at b
          rw [ev_C]; push_cast at b ⊢; linarith
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 k
          rw [Finset.mem_Icc] at hi
          rw [R.half m0 h' mA i hi.1 hi.2, ev_C]; push_cast; rfl
  refine ⟨_, DA.ext {C (dl h) * 1} (by simpa using sm) ?_, sub_ext (by simp)⟩
  intro v R F hF
  obtain rfl := Finset.mem_singleton.1 hF
  have R' := R.mono (Finset.subset_union_left (s₁ := Nn 0 ∪ A))
  have m0 := DA.z.trans (Finset.subset_union_left (s₂ := ({C (dl h) * 1} : Finset (MvPolynomial s ℚ)).biUnion Nn))
  have a := R.ln _ (m0 (nm_mem le_rfl (by omega))) _ (Finset.mem_union_left _ (mA h hh le_rfl)) _ (sub_ext (Finset.mem_singleton_self _) (nm_mem (F := C (dl h) * 1) le_rfl (by omega))) 0 (by omega)
    (fun y _ => by rw [ev_nm, ev_nm]; simp [dl])
  rw [R'.half DA.z h' mA h hh le_rfl, R.cst m0 le_rfl (by omega)] at a
  have e : ev (yv h v) (C (dl h) * 1) = (1 / 2) ^ h := by simp [dl]
  unfold Q al; rw [e]; push_cast at a; linarith

theorem K.add {f g : MvPolynomial s ℚ} (a : K S h f) (b : K S h g) (sm : ∀ y ∈ S, |ev y (C (dl h) * (f + g))| < 1 / 9) : K S h (f + g) := by
  obtain ⟨M, DM, hM⟩ := a; obtain ⟨M', DM', hM'⟩ := b
  have DD := DM.union DM'
  refine ⟨_, DD.ext {C (dl h) * (f + g)} (by simpa using sm) ?_, sub_ext (by simp)⟩
  intro v R F hF
  obtain rfl := Finset.mem_singleton.1 hF
  have R' := R.mono Finset.subset_union_left
  have u := hM.trans (Finset.subset_union_left (s₂ := M'))
  have u' := hM'.trans (Finset.subset_union_right (s₁ := M))
  have := R.al_add (DD.z.trans Finset.subset_union_left) (u.trans Finset.subset_union_left) (u'.trans Finset.subset_union_left)
    (sub_ext (F := C (dl h) * (f + g)) (Finset.mem_singleton_self _)) (fun y _ => by simp; ring)
  unfold Q; rw [this, DD.q R' u, DD.q R' u']; simp; ring

theorem K.neg {f : MvPolynomial s ℚ} (a : K S h f) (sm : ∀ y ∈ S, |ev y (C (dl h) * f)| < 1 / 9) : K S h (-f) := by
  obtain ⟨M, DM, hM⟩ := a
  refine ⟨_, DM.ext {C (dl h) * -f} (by simpa using sm) ?_, sub_ext (by simp)⟩
  intro v R F hF
  obtain rfl := Finset.mem_singleton.1 hF
  have z := DM.z.trans (Finset.subset_union_left (s₂ := ({C (dl h) * -f} : Finset (MvPolynomial s ℚ)).biUnion Nn))
  have := R.al_add z (hM.trans Finset.subset_union_left) (sub_ext (F := C (dl h) * -f) (by simp)) z (fun y _ => by simp)
  rw [R.al_zero z, DM.q (R.mono Finset.subset_union_left) hM] at this
  unfold Q; simp at this ⊢; linarith

theorem K.frac {f : MvPolynomial s ℚ} (a : K S h f) {n : ℕ} (hn : 1 ≤ n) (sm : ∀ y ∈ S, |ev y (C (dl h) * f)| < 1 / 9) : K S h (C (1 / (n : ℚ)) * f) := by
  obtain ⟨M, DM, hM⟩ := a
  set F0 := C (dl h) * (C (1 / (n : ℚ)) * f) with hF0
  have n0 : (n : ℝ) ≠ 0 := by positivity
  have n0' : (n : ℚ) ≠ 0 := by positivity
  have ee : C (n : ℚ) * F0 = C (dl h) * f := by
    rw [hF0, mul_left_comm, ← mul_assoc (C (n : ℚ)), ← C_mul, mul_one_div_cancel n0', C_1, one_mul]
  have sm' : ∀ y ∈ S, |ev y F0| * n < 1 / 9 := fun y hy => by
    have := sm y hy; rw [← ee, ev_mul, ev_C, abs_mul] at this; simpa [mul_comm] using this
  refine ⟨_, DM.ext ((Finset.range (n + 1)).image fun k : ℕ => C (k : ℚ) * F0) ?_ ?_, sub_ext (Finset.mem_image.2 ⟨1, by simp; omega, by rw [Nat.cast_one, C_1, one_mul]⟩)⟩
  · intro F hF y hy
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hF
    have hk : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [ev_mul, ev_C, abs_mul]; push_cast; rw [abs_of_nonneg (Nat.cast_nonneg k), mul_comm]
    exact (mul_le_mul_of_nonneg_left hk (abs_nonneg _)).trans_lt (sm' y hy)
  · intro v R F hF
    have z := DM.z.trans (Finset.subset_union_left (s₂ := (((Finset.range (n + 1)).image fun k : ℕ => C (k : ℚ) * F0)).biUnion Nn))
    have key := R.al_nat z (F := F0) (n := n) (fun k hk => sub_ext (Finset.mem_image.2 ⟨k, by simp; omega, rfl⟩)) hn
    have t := key n le_rfl
    rw [ee, DM.q (R.mono Finset.subset_union_left) hM, ← ee, ev_mul, ev_C] at t
    push_cast at t
    have t := mul_left_cancel₀ n0 t
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hF
    unfold Q; rw [key k (by simpa [Nat.lt_succ_iff] using hk), ev_mul (yv h v) (C (k : ℚ)) F0, ev_C, t]; push_cast; rfl

end

end PT4.Ari
