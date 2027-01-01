/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.BasicSys.Bounded

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Every basic set over Q is the solution set of a system of elementary steps on names with values in (0,1).
T = the marked coordinates (0 < y_i < 1 on S). Put t = 1/(1 + sum of y_i^2 over i not in T), u_i = y_i t for i not in T, u_i = y_i for i in T. The image S' of S is {t > 0, t^2 + sum u_i^2 = t, G_f = 0, G_f > 0}, where G_f(u,t) = t^d f(y) is a polynomial (induction on f). S' is bounded, and y_i = u_i/t. A polynomial of (u,t) is a polynomial of y divided by a power of 1 + sum y_i^2.

Notes on the statements. `basic_sys` is the end statement: S = Basic E H for any finite sets E, H of polynomials over Q in finitely many variables (S may be empty, finite, infinite, unbounded). The map Phi is a homeomorphism for the usual topologies; both directions are given by explicit formulas over Q; so y is over L iff all names are over L. `Sys.Ok` says: the integer in each sum is 0 or 1; |v p - 2/3| < 1/1000 at each solution; v p + v m = 1. Polynomial maps in BOTH directions are impossible for unbounded S.

=== STATEMENTS
* Nr, hom, deh, compact, basic_sys : Statement (2) of the unit. A basic set over Q in R^s (s a finite index set) is the set of all real points where finitely many polynomials with rational coefficients are 0 and finitely many are > 0. An elementary system on n names is a finite list of steps of two kinds: v_a + v_b = v_c + g with g an integer, and square steps (p, j, q): 2 (v_q + 3) = (v_p + 2)^2. A solution gives each name a real value strictly between 0 and 1 so that each step holds. "Good" means: each g is 0 or 1; each square step (p, j, q) also lists a name j, and v_j = 1 - v_p follows from the sums and the bounds 0 < v < 1; and at each solution v_p is within 1/1000 of 2/3. (2) Let S be any basic set over Q (it may be empty or unbounded), T as in (1). Then there is a good elementary system and a homeomorphism from S to its solution set, given by quotients of polynomials with rational coefficients; the inverse is (v_a(i) - v_o)/(v_b - v_o) for i not in T, where v_b > v_o at each solution, and the value of a name for i in T; and for each subfield L of R, a point of S has all coordinates in L exactly if all names at its image have values in L. In detail: name j has at y the value P_j(y)/(1 + the sum of y_i^2 over i not in T)^(e_j), with P_j a polynomial over Q and e_j >= 0. Auxiliary: the bounded copy of a basic set is a basic set (`compact`), by t^d f(u/t) for a suitable d (`hom`), and polynomials of the bounded copy are such quotients (`deh`).
-/

/-! # Basic sys: any

An extract: this file holds only the declarations that the theorems of this repository use. -/

open MvPolynomial

namespace PT4.Ari

variable {s : Type*}

open scoped Classical

/-- 1 + the sum of the squares of the coordinates outside T -/
noncomputable def Nr [Fintype s] (T : Finset s) (y : s → ℝ) : ℝ := 1 + ∑ i ∈ Tᶜ, y i ^ 2

theorem Nr_pos [Fintype s] (T : Finset s) (y : s → ℝ) : 0 < Nr T y := by
  have : 0 ≤ ∑ i ∈ Tᶜ, y i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  unfold Nr; linarith

/-- the bounded copy of a point -/
noncomputable def cp [Fintype s] (T : Finset s) (y : s → ℝ) : Option s → ℝ
  | none => 1 / Nr T y
  | some i => if i ∈ T then y i else y i / Nr T y

/-- the way back -/
noncomputable def un (T : Finset s) (Y : Option s → ℝ) (i : s) : ℝ := if i ∈ T then Y (some i) else Y (some i) / Y none

theorem un_cp [Fintype s] (T : Finset s) (y : s → ℝ) : un T (cp T y) = y := by
  funext i
  have := (Nr_pos T y).ne'
  by_cases hi : i ∈ T
  · simp only [un, cp, hi, ite_true]
  · simp only [un, cp, hi, ite_false]; field_simp

/-- t^d f(y) is a polynomial in the bounded coordinates -/
theorem hom (T : Finset s) (f : MvPolynomial s ℚ) : ∃ (G : MvPolynomial (Option s) ℚ) (d : ℕ), ∀ Y : Option s → ℝ, Y none ≠ 0 → ev Y G = Y none ^ d * ev (un T Y) f := by
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨C a, 0, fun Y _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨G, d, h⟩ := hp; obtain ⟨G', d', h'⟩ := hq
    exact ⟨G * X none ^ d' + G' * X none ^ d, d + d', fun Y hY => by simp only [ev_add, ev_mul, ev_pow, ev_X, h Y hY, h' Y hY]; ring⟩
  | mul_X p i hp =>
    obtain ⟨G, d, h⟩ := hp
    by_cases hi : i ∈ T
    · exact ⟨G * X (some i), d, fun Y hY => by simp only [ev_mul, ev_X, h Y hY, un, hi, ite_true]; ring⟩
    · exact ⟨G * X (some i), d + 1, fun Y hY => by simp only [ev_mul, ev_X, h Y hY, un, hi, ite_false]; field_simp; ring⟩

/-- a polynomial of the bounded copy is a polynomial of the point divided by a power of 1 + sum y_i^2 -/
theorem deh [Fintype s] (T : Finset s) (G : MvPolynomial (Option s) ℚ) : ∃ (f : MvPolynomial s ℚ) (d : ℕ), ∀ y : s → ℝ, ev (cp T y) G = ev y f / Nr T y ^ d := by
  have eN : ∀ y : s → ℝ, ev y (1 + ∑ i ∈ Tᶜ, X i ^ 2 : MvPolynomial s ℚ) = Nr T y := fun y => by simp [ev, Nr]
  induction G using MvPolynomial.induction_on with
  | C a => exact ⟨C a, 0, fun y => by simp⟩
  | add p q hp hq =>
    obtain ⟨f, d, h⟩ := hp; obtain ⟨f', d', h'⟩ := hq
    refine ⟨f * (1 + ∑ i ∈ Tᶜ, X i ^ 2) ^ d' + f' * (1 + ∑ i ∈ Tᶜ, X i ^ 2) ^ d, d + d', fun y => ?_⟩
    have := (Nr_pos T y).ne'
    rw [ev_add, ev_add, ev_mul, ev_mul, ev_pow, ev_pow, eN, h y, h' y]; field_simp; ring
  | mul_X p i hp =>
    obtain ⟨f, d, h⟩ := hp
    rcases i with _ | i
    · refine ⟨f, d + 1, fun y => ?_⟩
      have := (Nr_pos T y).ne'
      rw [ev_mul, ev_X, h y]; simp only [cp]; field_simp; ring
    · by_cases hi : i ∈ T
      · refine ⟨f * X i, d, fun y => ?_⟩
        rw [ev_mul, ev_X, h y, ev_mul, ev_X]; simp only [cp, hi, ite_true]; ring
      · refine ⟨f * X i, d + 1, fun y => ?_⟩
        have := (Nr_pos T y).ne'
        rw [ev_mul, ev_X, h y, ev_mul, ev_X]; simp only [cp, hi, ite_false]; field_simp; ring

/-- the bounded copy of a basic set is a basic set -/
theorem compact [Fintype s] (E H : Finset (MvPolynomial s ℚ)) (T : Finset s) (hT : ∀ i ∈ T, ∀ y ∈ Basic E H, 0 < y i ∧ y i < 1) :
    ∃ E' H' : Finset (MvPolynomial (Option s) ℚ), (∀ y ∈ Basic E H, cp T y ∈ Basic E' H') ∧
      ∀ Y ∈ Basic E' H', un T Y ∈ Basic E H ∧ cp T (un T Y) = Y ∧ 0 < Y none ∧ ∀ i, |Y i| ≤ 1 := by
  choose G d hG using hom (s := s) T
  let q : MvPolynomial (Option s) ℚ := X none ^ 2 + ∑ i ∈ Tᶜ, X (some i) ^ 2 + -X none
  have eq : ∀ Y : Option s → ℝ, ev Y q = Y none ^ 2 + ∑ i ∈ Tᶜ, Y (some i) ^ 2 - Y none := fun Y => by simp [q, ev, sub_eq_add_neg]
  refine ⟨insert q (E.image G), insert (X none) (H.image G), fun y hy => ?_, fun Y hY => ?_⟩
  · have p := Nr_pos T y
    have t0 : 0 < cp T y none := one_div_pos.2 p
    refine ⟨fun f hf => ?_, fun f hf => ?_⟩
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · rw [eq]
        have a : ∑ i ∈ Tᶜ, cp T y (some i) ^ 2 = (∑ i ∈ Tᶜ, y i ^ 2) / Nr T y ^ 2 := by
          rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i hi => by simp only [cp, Finset.mem_compl.1 hi, ite_false]; ring
        have b : ∑ i ∈ Tᶜ, y i ^ 2 = Nr T y - 1 := by unfold Nr; ring
        rw [a, b]; simp only [cp]; field_simp; ring
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
        rw [hG g _ t0.ne', un_cp, hy.1 g hg, mul_zero]
    · rcases Finset.mem_insert.1 hf with rfl | hf
      · rw [ev_X]; exact t0
      · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hf
        rw [hG g _ t0.ne', un_cp]; exact mul_pos (pow_pos t0 _) (hy.2 g hg)
  · have t0 : 0 < Y none := by have := hY.2 (X none) (Finset.mem_insert_self _ _); rwa [ev_X] at this
    have k := hY.1 q (Finset.mem_insert_self _ _)
    rw [eq] at k
    have m : un T Y ∈ Basic E H := by
      refine ⟨fun g hg => ?_, fun g hg => ?_⟩
      · have := hY.1 (G g) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem G hg))
        rw [hG g _ t0.ne'] at this; exact (mul_eq_zero.1 this).resolve_left (pow_pos t0 _).ne'
      · have := hY.2 (G g) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem G hg))
        rw [hG g _ t0.ne'] at this; exact (pos_iff_pos_of_mul_pos this).1 (pow_pos t0 _)
    have nr : Nr T (un T Y) = 1 / Y none := by
      have a : ∑ i ∈ Tᶜ, un T Y i ^ 2 = (∑ i ∈ Tᶜ, Y (some i) ^ 2) / Y none ^ 2 := by
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i hi => by simp only [un, Finset.mem_compl.1 hi, ite_false]; ring
      have b : ∑ i ∈ Tᶜ, Y (some i) ^ 2 = Y none - Y none ^ 2 := by linarith
      unfold Nr; rw [a, b]; field_simp; ring
    have s0 : 0 ≤ ∑ i ∈ Tᶜ, Y (some i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have t1 : Y none ≤ 1 := by nlinarith
    refine ⟨m, ?_, t0, fun i => ?_⟩
    · funext i
      rcases i with _ | i
      · simp only [cp, nr]; field_simp
      · simp only [cp, nr]
        by_cases hi : i ∈ T
        · simp [un, hi]
        · simp only [un, hi, ite_false]; field_simp
    · rcases i with _ | i
      · rw [abs_of_pos t0]; exact t1
      · by_cases hi : i ∈ T
        · have := hT i hi _ m; simp only [un, hi, ite_true] at this
          rw [abs_of_pos this.1]; exact this.2.le
        · have := Finset.single_le_sum (f := fun i => Y (some i) ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_compl.2 hi)
          exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith)

theorem ev_mem {L : Subfield ℝ} {y : s → ℝ} (h : ∀ i, y i ∈ L) (f : MvPolynomial s ℚ) : ev y f ∈ L := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [ev_C]; exact SubfieldClass.ratCast_mem L a
  | add p q hp hq => rw [ev_add]; exact L.add_mem hp hq
  | mul_X p i hp => rw [ev_mul, ev_X]; exact L.mul_mem hp (h i)

theorem ev_cont (f : MvPolynomial s ℚ) : Continuous fun y : s → ℝ => ev y f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [ev_C]; exact continuous_const
  | add p q hp hq => simp only [ev_add]; exact hp.add hq
  | mul_X p i hp => simp only [ev_mul, ev_X]; exact hp.mul (continuous_apply i)

/-- EVERY BASIC SET. Let S be the set of the real points y where finitely many polynomials over Q (in finitely many variables) are 0 and finitely many are > 0, and let T be a set of coordinates with 0 < y_i < 1 on S.
  There are a system A of elementary steps on names with values in (0,1) and a homeomorphism Phi of S onto the solutions of A such that: each name is a polynomial over Q divided by a power of
  1 + (the sum of y_i^2, i not in T); y_i = (v(a_i) - v(o))/(v(b) - v(o)) for i not in T, with v(b) > v(o); y_i = v(c_i) for i in T; and for each subfield L of R, y has all coordinates in L iff all names have their values in L. -/
theorem basic_sys [Fintype s] (E H : Finset (MvPolynomial s ℚ)) (T : Finset s) (hT : ∀ i ∈ T, ∀ y ∈ Basic E H, 0 < y i ∧ y i < 1) :
    ∃ A : Sys, A.Ok ∧ ∃ (Φ : Basic E H ≃ₜ A.Sol) (P : Fin A.n → MvPolynomial s ℚ) (e : Fin A.n → ℕ) (o b : Fin A.n) (a c : s → Fin A.n),
      (∀ y j, (Φ y).1 j = ev y.1 (P j) / Nr T y.1 ^ e j) ∧
      (∀ v : A.Sol, v.1 o < v.1 b) ∧
      (∀ (v : A.Sol) (i : s), i ∉ T → (Φ.symm v).1 i = (v.1 (a i) - v.1 o) / (v.1 b - v.1 o)) ∧
      (∀ (v : A.Sol) (i : s), i ∈ T → (Φ.symm v).1 i = v.1 (c i)) ∧
      ∀ (L : Subfield ℝ) (y : Basic E H), (∀ i, y.1 i ∈ L) ↔ ∀ j, (Φ y).1 j ∈ L := by
  obtain ⟨E', H', h1, h2⟩ := compact E H T hT
  obtain ⟨A, ok, P', o, a', c', d, dp, k1, k2, k3, k4⟩ := bounded_sys (E := E') (H := H') (fun i => ⟨1, fun Y hY => (h2 Y hY).2.2.2 i⟩) (T.image some) (fun i hi Y hY => by
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
    have := hT j hj _ (h2 Y hY).1; simpa only [un, hj, ite_true] using this)
  choose P e hP using fun j => deh T (P' j)
  have dp' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast dp
  -- the way back from the solutions
  let W : (Fin A.n → ℝ) → Option s → ℝ := fun v i => (v (a' i) - v o) / d
  let B : (Fin A.n → ℝ) → s → ℝ := fun v => un T (W v)
  have W0 : ∀ v ∈ A.Sol, v o < v (a' none) := fun v hv => by
    have : 0 < (v (a' none) - v o) / d := (h2 _ (k2 v hv).1).2.2.1
    have := (div_pos_iff_of_pos_right dp').1 this; linarith
  have Bn : ∀ v (i : s), i ∉ T → B v i = (v (a' (some i)) - v o) / (v (a' none) - v o) := fun v i hi => by
    simp only [B, W, un, hi, ite_false]; rw [div_div_div_cancel_right₀ dp'.ne']
  have Bt : ∀ v ∈ A.Sol, ∀ i ∈ T, B v i = v (c' (some i)) := fun v hv i hi => by
    rw [← (k2 v hv).2 (c' (some i)), k4 _ (Finset.mem_image_of_mem _ hi), ev_X]; simp only [B, W, un, hi, ite_true]
  let Φ : Basic E H ≃ A.Sol :=
    { toFun := fun y => ⟨fun j => ev (cp T y.1) (P' j), k1 _ (h1 _ y.2)⟩
      invFun := fun v => ⟨B v.1, (h2 _ (k2 v.1 v.2).1).1⟩
      left_inv := fun y => by
        apply Subtype.ext
        show un T (W fun j => ev (cp T y.1) (P' j)) = y.1
        have : (W fun j => ev (cp T y.1) (P' j)) = cp T y.1 := funext fun i => k3 _ (h1 _ y.2) i
        rw [this, un_cp]
      right_inv := fun v => by
        apply Subtype.ext
        funext j
        show ev (cp T (un T (W v.1))) (P' j) = v.1 j
        rw [(h2 _ (k2 v.1 v.2).1).2.1]; exact (k2 v.1 v.2).2 j }
  have f1 : ∀ y j, (Φ y).1 j = ev y.1 (P j) / Nr T y.1 ^ e j := fun y j => hP j y.1
  have cN : Continuous (Nr T) := continuous_const.add (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
  let Ψ : Basic E H ≃ₜ A.Sol :=
    { Φ with
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
        have : (fun y : Basic E H => ev (cp T y.1) (P' j)) = fun y => ev y.1 (P j) / Nr T y.1 ^ e j := funext fun y => hP j y.1
        rw [this]
        exact ((ev_cont _).comp continuous_subtype_val).div ((cN.comp continuous_subtype_val).pow _) fun y => (pow_pos (Nr_pos T _) _).ne'
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
        have q : ∀ j, Continuous fun v : A.Sol => v.1 j := fun j => (continuous_apply j).comp continuous_subtype_val
        by_cases hi : i ∈ T
        · have : (fun v : A.Sol => B v.1 i) = fun v => v.1 (c' (some i)) := funext fun v => Bt v.1 v.2 i hi
          rw [this]; exact q _
        · have : (fun v : A.Sol => B v.1 i) = fun v => (v.1 (a' (some i)) - v.1 o) / (v.1 (a' none) - v.1 o) := funext fun v => Bn v.1 i hi
          rw [this]; exact ((q _).sub (q _)).div ((q _).sub (q _)) fun v => (sub_pos.2 (W0 v.1 v.2)).ne' }
  refine ⟨A, ok, Ψ, P, e, o, a' none, fun i => a' (some i), fun i => c' (some i), f1, fun v => W0 v.1 v.2, fun v i hi => Bn v.1 i hi, fun v i hi => Bt v.1 v.2 i hi, fun L y => ⟨fun h j => ?_, fun h i => ?_⟩⟩
  · show (Φ y).1 j ∈ L
    rw [f1]
    exact L.div_mem (ev_mem h _) (L.pow_mem (L.add_mem L.one_mem (L.sum_mem fun i _ => L.pow_mem (h i) 2)) _)
  · have r : y.1 i = B (Φ y).1 i := congrFun (congrArg Subtype.val (Φ.left_inv y)).symm i
    have h : ∀ j, (Φ y).1 j ∈ L := h
    rw [r]
    by_cases hi : i ∈ T
    · rw [Bt _ (Φ y).2 i hi]; exact h _
    · rw [Bn _ i hi]; exact L.div_mem (L.sub_mem (h _) (h _)) (L.sub_mem (h _) (h _))

end PT4.Ari
