/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NumberFields.Exist
public import Library.FlagCounterexample.FacA

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Tools for equal face lattices. (1) Induction on a finitely generated cone: a property of zero sets that holds for the extreme forms and for intersections holds for all forms that are >= 0. (2) Two directions. (3) The points of a convex polygon with vertices on the parabola. (4) The value of a cap at a point of A x B is at least a mean of its values at the four corners of a grid rectangle.
(1) Let f be >= 0 on the vectors x_v, not 0, and let D vanish where f vanishes, D no multiple of f. Take v0 with f(x_v0) > 0 and make D(x_v0) = 0 by subtracting a multiple of f. D is not 0, so up to its sign D(x_v) > 0 for some v. Let t > 0 be the least quotient f/D over the v with D(x_v) > 0. Then f - tD is >= 0 and has a new zero. If D < 0 somewhere, the same for -D gives f + t'D; else D itself is >= 0 with the new zero v0. The zero set of f is the intersection of the zero sets of the two forms, both larger. Induction on the number of non-zeros.
(2) If two vectors (a,b), (a',b') of the plane are never both negative on one direction, they are proportional: otherwise solve s a + t b = -1 = s a' + t b'. So one direction is orthogonal to all of them.
(3) A side is zero at p only if p is on that side; so p is a vertex, or inside a side, or all sides are > 0. (4) la (x - c)^2 is convex and p lies above the chord.

Notes on the statements. All statements are for arbitrary finite families of real vectors and arbitrary increasing columns.

=== STATEMENTS
* cone_ind : a property of zero sets that holds for the linear forms >= 0 whose zeros span a hyperplane, and that passes to intersections, holds for all forms >= 0 on a finite family of vectors.
* pg_cases : a point of a convex polygon with vertices on the parabola is a vertex, or inside a side, or inside the polygon.
* cap_mean : The value of a cap at a point of a grid rectangle is at least a mean of its values at the four corners.
* step : One step: walk from f in the direction -D up to the first new zero
* small : Finitely many positive numbers stay >= 0 under a small change
* bracket : The grid interval of a number
* pg_chord : a point of the polygon is above a chord
-/

/-! # Classes: cone

An extract: this file holds only the declarations that the theorems of this repository use. -/

namespace PT4.Cls

export PT4.Red (T)

export PT4.Acn (mx)

end PT4.Cls

open Module PT4.Red PT4.Arith

namespace PT4.Cls

/-! ## 1. Induction on a cone -/
/-- one step: walk from f in the direction -D up to the first new zero -/
theorem step {V E : Type} [Finite V] [AddCommGroup E] [Module ℝ E] (x : V → E) (φ D : Dual ℝ E) (h : ∀ v, 0 ≤ φ (x v)) (hD : ∀ v, φ (x v) = 0 → D (x v) = 0)
    (hp : ∃ v, 0 < D (x v)) : ∃ t : ℝ, 0 < t ∧ (∀ v, 0 ≤ (φ - t • D) (x v)) ∧ ∃ v, φ (x v) ≠ 0 ∧ (φ - t • D) (x v) = 0 := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨v1, h1⟩ := hp
  obtain ⟨v, hv, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun v => 0 < D (x v)) (fun v => φ (x v) / D (x v)) ⟨v1, by simp [h1]⟩
  have hv' : 0 < D (x v) := by simpa using hv
  have pv : 0 < φ (x v) := lt_of_le_of_ne (h v) fun e => hv'.ne' (hD v e.symm)
  refine ⟨φ (x v) / D (x v), div_pos pv hv', fun u => ?_, v, pv.ne', ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rcases le_or_gt (D (x u)) 0 with k | k
    · have := mul_nonpos_of_nonneg_of_nonpos (div_pos pv hv').le k
      linarith [h u]
    · have := hmin u (by simp [k])
      rw [le_div_iff₀ k] at this
      linarith
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ hv'.ne', sub_self]

theorem cone_ind {V E : Type} [Finite V] [AddCommGroup E] [Module ℝ E] (x : V → E) (hs : ∀ D : Dual ℝ E, (∀ v, D (x v) = 0) → D = 0)
    (P : Set V → Prop) (h0 : P Set.univ) (hi : ∀ Z Z', P Z → P Z' → P (Z ∩ Z'))
    (hx : ∀ φ : Dual ℝ E, φ ≠ 0 → (∀ v, 0 ≤ φ (x v)) → (∀ D : Dual ℝ E, (∀ v, φ (x v) = 0 → D (x v) = 0) → ∃ c : ℝ, D = c • φ) → P {v | φ (x v) = 0}) :
    ∀ φ : Dual ℝ E, (∀ v, 0 ≤ φ (x v)) → P {v | φ (x v) = 0} := by
  classical
  have := Fintype.ofFinite V
  suffices H : ∀ n : ℕ, ∀ φ : Dual ℝ E, (∀ v, 0 ≤ φ (x v)) → (Finset.univ.filter fun v => φ (x v) ≠ 0).card = n → P {v | φ (x v) = 0} from
    fun φ h => H _ φ h rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro φ h hc
  by_cases hz : φ = 0
  · subst hz; simpa using h0
  by_cases hr : ∀ D : Dual ℝ E, (∀ v, φ (x v) = 0 → D (x v) = 0) → ∃ c : ℝ, D = c • φ
  · exact hx φ hz h hr
  push Not at hr
  obtain ⟨D, hD, hne⟩ := hr
  obtain ⟨v0, hv0⟩ : ∃ v, φ (x v) ≠ 0 := by
    by_contra k; push Not at k; exact hz (hs φ k)
  -- the smaller forms
  have less : ∀ ψ : Dual ℝ E, (∀ v, 0 ≤ ψ (x v)) → (∀ v, φ (x v) = 0 → ψ (x v) = 0) → (∃ v, φ (x v) ≠ 0 ∧ ψ (x v) = 0) → P {v | ψ (x v) = 0} := by
    intro ψ p1 p2 ⟨v, p3, p4⟩
    refine ih _ ?_ ψ p1 rfl
    rw [← hc]
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨v, by simp [p3], by simp [p4]⟩
    · intro u hu
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
      exact fun k => hu (p2 u k)
  -- a direction with a positive value that is 0 at v0
  obtain ⟨D, hD, hD0, hp⟩ : ∃ D : Dual ℝ E, (∀ v, φ (x v) = 0 → D (x v) = 0) ∧ D (x v0) = 0 ∧ ∃ v, 0 < D (x v) := by
    have e1 : ∀ v, φ (x v) = 0 → (D - (D (x v0) / φ (x v0)) • φ) (x v) = 0 := by
      intro v k; simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hD v k, k, mul_zero, sub_zero]
    have e2 : (D - (D (x v0) / φ (x v0)) • φ) (x v0) = 0 := by
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]; rw [div_mul_cancel₀ _ hv0, sub_self]
    obtain ⟨v, hv⟩ : ∃ v, (D - (D (x v0) / φ (x v0)) • φ) (x v) ≠ 0 := by
      by_contra k; push Not at k
      exact hne _ (sub_eq_zero.1 (hs _ k))
    rcases lt_or_gt_of_ne hv with k | k
    · refine ⟨-(D - (D (x v0) / φ (x v0)) • φ), fun u hu => ?_, ?_, v, ?_⟩
      · rw [LinearMap.neg_apply, e1 u hu, neg_zero]
      · rw [LinearMap.neg_apply, e2, neg_zero]
      · rw [LinearMap.neg_apply]; linarith
    · exact ⟨_, e1, e2, v, k⟩
  obtain ⟨t, t0, a1, v1, a2, a3⟩ := step x φ D h hD hp
  have A := less (φ - t • D) a1 (fun v k => by simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hD v k, k, mul_zero, sub_zero]) ⟨v1, a2, a3⟩
  by_cases hn : ∃ v, 0 < (-D) (x v)
  · obtain ⟨s, s0, b1, v2, b2, b3⟩ := step x φ (-D) h (fun v k => by rw [LinearMap.neg_apply, hD v k, neg_zero]) hn
    have B := less (φ - s • (-D)) b1 (fun v k => by simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul, hD v k, k, neg_zero, mul_zero, sub_zero]) ⟨v2, b2, b3⟩
    have e := hi _ _ A B
    have : {v | φ (x v) = 0} = {v | (φ - t • D) (x v) = 0} ∩ {v | (φ - s • (-D)) (x v) = 0} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.neg_apply, smul_eq_mul]
      constructor
      · intro k; rw [k, hD v k]; simp
      · rintro ⟨k1, k2⟩
        have : (s + t) * φ (x v) = 0 := by linear_combination s * k1 + t * k2
        exact (mul_eq_zero.1 this).resolve_left (by positivity)
    rw [this]; exact e
  · push Not at hn
    have nn : ∀ v, 0 ≤ D (x v) := fun v => by have := hn v; rw [LinearMap.neg_apply] at this; linarith
    have B := less D nn hD ⟨v0, hv0, hD0⟩
    have e := hi _ _ A B
    have : {v | φ (x v) = 0} = {v | (φ - t • D) (x v) = 0} ∩ {v | D (x v) = 0} := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      constructor
      · intro k; rw [k, hD v k]; simp
      · rintro ⟨k1, k2⟩; rw [k2] at k1; linarith
    rw [this]; exact e

/-! ## 2. Two directions -/
theorem two_dir {κ : Type} (S : Set κ) (a b : κ → ℝ) (h : ∀ w ∈ S, ∀ w' ∈ S, w ≠ w' → ∀ s t : ℝ, ¬ (s * a w + t * b w < 0 ∧ s * a w' + t * b w' < 0)) :
    ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ ∀ w ∈ S, s * a w + t * b w = 0 := by
  by_cases h0 : ∀ w ∈ S, a w = 0 ∧ b w = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, fun w hw => by rw [(h0 w hw).1, (h0 w hw).2]; ring⟩
  push Not at h0
  obtain ⟨w0, hw0, hne⟩ := h0
  refine ⟨b w0, -a w0, ?_, ?_⟩
  · by_contra k; push Not at k
    exact hne (neg_eq_zero.1 k.2) k.1
  · intro w hw
    by_contra hd
    by_cases e : w0 = w
    · subst e; exact hd (by ring)
    · have d0 : a w0 * b w - b w0 * a w ≠ 0 := fun k => hd (by linarith)
      apply h w0 hw0 w hw e ((b w0 - b w) / (a w0 * b w - b w0 * a w)) ((a w - a w0) / (a w0 * b w - b w0 * a w))
      have e1 : (b w0 - b w) / (a w0 * b w - b w0 * a w) * a w0 + (a w - a w0) / (a w0 * b w - b w0 * a w) * b w0 = -1 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff d0]; ring
      have e2 : (b w0 - b w) / (a w0 * b w - b w0 * a w) * a w + (a w - a w0) / (a w0 * b w - b w0 * a w) * b w = -1 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff d0]; ring
      rw [e1, e2]; norm_num

/-- finitely many positive numbers stay >= 0 under a small change -/
theorem small (n : ℕ) (u v : ℕ → ℝ) (h : ∀ t < n, 0 < u t) : ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 ≤ δ → δ ≤ ε → ∀ t < n, 0 ≤ u t + δ * v t := by
  induction n with
  | zero => exact ⟨1, one_pos, fun _ _ _ t ht => by omega⟩
  | succ n ih =>
    obtain ⟨ε, e0, he⟩ := ih fun t ht => h t (by omega)
    have p : 0 < |v n| + 1 := by positivity
    have q := h n (by omega)
    refine ⟨min ε (u n / (|v n| + 1)), lt_min e0 (div_pos q p), fun δ d0 d1 t ht => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 ht with k | k
    · exact he δ d0 (d1.trans (min_le_left _ _)) t k
    · subst k
      have := d1.trans (min_le_right _ _)
      rw [le_div_iff₀ p] at this
      have a := neg_abs_le (v t)
      have b := mul_le_mul_of_nonneg_left a d0
      linarith

/-! ## 3. The polygon -/
/-- the form of the side t at a point of the plane -/
noncomputable def sv (n : ℕ) (f : ℕ → ℝ) (t : ℕ) (p : ℝ × ℝ) : ℝ := side n f t 0 + p.1 * side n f t 1 + p.2 * side n f t 2

section

variable {n : ℕ} {f : ℕ → ℝ} {p : ℝ × ℝ}

theorem sv_reg {t : ℕ} (h : t + 1 < n) (p : ℝ × ℝ) : sv n f t p = p.2 - (f t + f (t + 1)) * p.1 + f t * f (t + 1) := by
  simp only [sv, side, h, if_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

theorem sv_cl {t : ℕ} (h : ¬ t + 1 < n) (p : ℝ × ℝ) : sv n f t p = -p.2 + (f t + f 0) * p.1 - f t * f 0 := by
  simp only [sv, side, h, if_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

theorem sv_mx (t : ℕ) (θ : ℝ) (p p' : ℝ × ℝ) : sv n f t (mx θ p p') = (1 - θ) * sv n f t p + θ * sv n f t p' := by simp only [sv, mx]; ring

/-- the numbers f 0 < .. < f (n-1) -/
def Inc1 (n : ℕ) (f : ℕ → ℝ) : Prop := ∀ a b, a < b → b < n → f a < f b

theorem sv_pt (hf : Inc1 n f) (hn : 3 ≤ n) {i t : ℕ} (hi : i < n) (ht : t < n) : 0 ≤ sv n f i (pt (f t)) ∧ (sv n f i (pt (f t)) = 0 ↔ (t = i ∨ t = i + 1 ∨ (t = 0 ∧ i + 1 = n))) := by
  have : NeZero n := ⟨by omega⟩
  have k := side_val (n := n) (by omega) hf (i : ZMod n) (t : ZMod n)
  rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt ht] at k
  have e : sv n f i (pt (f t)) = side n f i 0 + f t * side n f i 1 + f t ^ 2 * side n f i 2 := rfl
  rw [e]
  refine ⟨k.1, k.2.trans ?_⟩
  have inj : ∀ a b : ℕ, a < n → b < n → ((a : ZMod n) = b ↔ a = b) := fun a b ha hb =>
    ⟨fun h => by have := congrArg ZMod.val h; rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this, fun h => by rw [h]⟩
  rw [inj t i ht hi]
  by_cases h : i + 1 < n
  · rw [show (i : ZMod n) + 1 = ((i + 1 : ℕ) : ZMod n) by push_cast; rfl, inj t (i + 1) ht h]
    constructor
    · rintro (a | a); exacts [Or.inl a, Or.inr (Or.inl a)]
    · rintro (a | a | a); exacts [Or.inl a, Or.inr a, by omega]
  · have hl : i + 1 = n := by omega
    rw [show (i : ZMod n) + 1 = ((0 : ℕ) : ZMod n) by rw [← Nat.cast_succ, Nat.succ_eq_add_one, hl]; simp, inj t 0 ht (by omega)]
    omega

/-- the polygon -/
def PG (n : ℕ) (f : ℕ → ℝ) (p : ℝ × ℝ) : Prop := ∀ t < n, 0 ≤ sv n f t p

theorem pg_pt (hf : Inc1 n f) (hn : 3 ≤ n) {t : ℕ} (ht : t < n) : PG n f (pt (f t)) := fun _ hi => (sv_pt hf hn hi ht).1

theorem pg_mx {p p' : ℝ × ℝ} (h : PG n f p) (h' : PG n f p') {θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ ≤ 1) : PG n f (mx θ p p') := fun t ht => by
  rw [sv_mx]; exact add_nonneg (mul_nonneg (by linarith) (h t ht)) (mul_nonneg t0 (h' t ht))

theorem pg_box (hf : Inc1 n f) (hn : 3 ≤ n) (h : PG n f p) : f 0 ≤ p.1 ∧ p.1 ≤ f (n - 1) := by
  have a := h 0 (by omega)
  have b := h (n - 1) (by omega)
  have c := h (n - 2) (by omega)
  rw [sv_reg (by omega)] at a c
  rw [sv_cl (by omega)] at b
  rw [show n - 2 + 1 = n - 1 by omega] at c
  simp only [zero_add] at a
  have m1 := hf 1 (n - 1) (by omega) (by omega)
  have m2 := hf 0 (n - 2) (by omega) (by omega)
  constructor
  · by_contra k
    have := mul_pos (sub_pos.2 m1) (sub_pos.2 (not_le.1 k))
    linarith
  · by_contra k
    have := mul_pos (sub_pos.2 m2) (sub_pos.2 (not_le.1 k))
    linarith

/-- the grid interval of a number -/
theorem bracket {x : ℝ} : ∀ m : ℕ, 1 ≤ m → f 0 ≤ x → x ≤ f m → ∃ t, t < m ∧ f t ≤ x ∧ x ≤ f (t + 1) := by
  intro m
  induction m with
  | zero => intro h; omega
  | succ m ih =>
    intro _ h0 h1
    rcases Nat.eq_zero_or_pos m with k | k
    · subst k; exact ⟨0, by omega, h0, h1⟩
    · rcases le_total x (f m) with a | a
      · obtain ⟨t, b1, b2, b3⟩ := ih k h0 a
        exact ⟨t, by omega, b2, b3⟩
      · exact ⟨m, by omega, a, h1⟩

theorem mx_eq {x y : ℝ} (hxy : x < y) (h1 : x ≤ p.1) (h2 : p.1 ≤ y) (e : p.2 = (x + y) * p.1 - x * y) :
    p = pt x ∨ p = pt y ∨ ∃ θ, 0 < θ ∧ θ < 1 ∧ p = mx θ (pt x) (pt y) := by
  rcases h1.eq_or_lt with k | k
  · left; exact Prod.ext k.symm (by show p.2 = x ^ 2; rw [e, ← k]; ring)
  rcases h2.eq_or_lt with k' | k'
  · right; left; exact Prod.ext k' (by show p.2 = y ^ 2; rw [e, k']; ring)
  have d : (0 : ℝ) < y - x := by linarith
  refine Or.inr (Or.inr ⟨(p.1 - x) / (y - x), div_pos (by linarith) d, by rw [div_lt_one d]; linarith, Prod.ext ?_ ?_⟩)
  · show p.1 = (1 - (p.1 - x) / (y - x)) * x + (p.1 - x) / (y - x) * y
    field_simp; ring
  · show p.2 = (1 - (p.1 - x) / (y - x)) * x ^ 2 + (p.1 - x) / (y - x) * y ^ 2
    rw [e]; field_simp; ring

/-- a point of the polygon is a vertex, or inside a side, or inside the polygon -/
theorem pg_cases (hf : Inc1 n f) (hn : 3 ≤ n) (h : PG n f p) :
    (∃ t, t < n ∧ p = pt (f t)) ∨ (∃ t θ, t + 1 < n ∧ 0 < θ ∧ θ < 1 ∧ p = mx θ (pt (f t)) (pt (f (t + 1)))) ∨
    (∃ θ, 0 < θ ∧ θ < 1 ∧ p = mx θ (pt (f 0)) (pt (f (n - 1)))) ∨ ∀ t < n, 0 < sv n f t p := by
  obtain ⟨b0, b1⟩ := pg_box hf hn h
  by_cases hz : ∃ t < n, sv n f t p = 0
  swap
  · right; right; right
    intro t ht
    exact lt_of_le_of_ne (h t ht) fun e => hz ⟨t, ht, e.symm⟩
  obtain ⟨s, hs, e⟩ := hz
  by_cases h1 : s + 1 < n
  · rw [sv_reg h1] at e
    obtain ⟨t, ht, c1, c2⟩ := bracket (f := f) (n - 1) (by omega) b0 b1
    have c3 := h t (by omega)
    rw [sv_reg (by omega)] at c3
    have m := hf s (s + 1) (by omega) h1
    have q := mul_nonneg (sub_nonneg.2 c1) (sub_nonneg.2 c2)
    have r1 : f s ≤ p.1 := by
      by_contra k
      have := mul_pos (sub_pos.2 (not_le.1 k)) (sub_pos.2 ((not_le.1 k).trans m))
      linarith
    have r2 : p.1 ≤ f (s + 1) := by
      by_contra k
      have := mul_pos (sub_pos.2 (not_le.1 k)) (sub_pos.2 (m.trans (not_le.1 k)))
      linarith
    rcases mx_eq m r1 r2 (by linarith) with k | k | ⟨θ, k1, k2, k3⟩
    · exact Or.inl ⟨s, hs, k⟩
    · exact Or.inl ⟨s + 1, h1, k⟩
    · exact Or.inr (Or.inl ⟨s, θ, h1, k1, k2, k3⟩)
  · rw [sv_cl h1] at e
    have hs' : s = n - 1 := by omega
    subst hs'
    have m := hf 0 (n - 1) (by omega) (by omega)
    rcases mx_eq m b0 b1 (by linarith) with k | k | ⟨θ, k1, k2, k3⟩
    · exact Or.inl ⟨0, by omega, k⟩
    · exact Or.inl ⟨n - 1, by omega, k⟩
    · exact Or.inr (Or.inr (Or.inl ⟨θ, k1, k2, k3⟩))

/-- a point of the polygon is above a chord -/
theorem pg_chord (hf : Inc1 n f) (hn : 3 ≤ n) (h : PG n f p) :
    ∃ t a, t + 1 < n ∧ 0 ≤ a ∧ a ≤ 1 ∧ p.1 = (1 - a) * f t + a * f (t + 1) ∧ (1 - a) * f t ^ 2 + a * f (t + 1) ^ 2 ≤ p.2 := by
  obtain ⟨b0, b1⟩ := pg_box hf hn h
  obtain ⟨t, ht, c1, c2⟩ := bracket (f := f) (n - 1) (by omega) b0 b1
  have c3 := h t (by omega)
  rw [sv_reg (by omega)] at c3
  have d : 0 < f (t + 1) - f t := sub_pos.2 (hf t (t + 1) (by omega) (by omega))
  refine ⟨t, (p.1 - f t) / (f (t + 1) - f t), by omega, div_nonneg (by linarith) d.le, by rw [div_le_one d]; linarith, by field_simp; ring, ?_⟩
  have e : (1 - (p.1 - f t) / (f (t + 1) - f t)) * f t ^ 2 + (p.1 - f t) / (f (t + 1) - f t) * f (t + 1) ^ 2 = (f t + f (t + 1)) * p.1 - f t * f (t + 1) := by
    field_simp; ring
  rw [e]; linarith

end

/-! ## 4. The value of a cap -/
theorem cap_mean (w : Ell) {p q : ℝ × ℝ} {x0 x1 z0 z1 a b : ℝ} (hl : 0 ≤ w.la) (hm : 0 ≤ w.mu) (h1 : p.1 = (1 - a) * x0 + a * x1) (h2 : (1 - a) * x0 ^ 2 + a * x1 ^ 2 ≤ p.2)
    (h3 : q.1 = (1 - b) * z0 + b * z1) (h4 : (1 - b) * z0 ^ 2 + b * z1 ^ 2 ≤ q.2) :
    (1 - a) * (1 - b) * w.F x0 z0 + a * (1 - b) * w.F x1 z0 + (1 - a) * b * w.F x0 z1 + a * b * w.F x1 z1 ≤ T p q w.vec := by
  have e : T p q w.vec - ((1 - a) * (1 - b) * w.F x0 z0 + a * (1 - b) * w.F x1 z0 + (1 - a) * b * w.F x0 z1 + a * b * w.F x1 z1) =
      w.la * (p.2 - ((1 - a) * x0 ^ 2 + a * x1 ^ 2)) + w.mu * (q.2 - ((1 - b) * z0 ^ 2 + b * z1 ^ 2)) := by
    simp only [T, Ell.vec, Ell.F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [h1, h3]; ring
  have := mul_nonneg hl (sub_nonneg.2 h2)
  have := mul_nonneg hm (sub_nonneg.2 h4)
  linarith

end PT4.Cls
