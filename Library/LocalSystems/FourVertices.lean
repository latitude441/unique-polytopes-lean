/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Classes.Lattice
public import Library.GridLayout.Completion

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # The facets that are not facets of open cells have four vertices

HAND PROOF. The facets are given by the points q = (p,q) of Π = Π₁ × Π₂ at which no cap is negative and at which the names with the value 0 determine the form up to a factor.
Step 1 (`edge1`): if two different caps are ≤ 0 at a point inside a grid edge, then both are 0 at both ends. A hole cell of one cap is neither in the hole nor in the rim of the other. If w < 0 at the end s, then w' > 0 at s, so w' < 0 at the other end s' and w > 0 there; by (X) w' > 0 at the zero of w, so w' > 0 from
s to this zero, and there w ≤ 0 ends. Step 2 (`not_both`): two different caps are at no point of Π both negative. The values of the caps on a rectangle of the grid are bounded below by the affine functions with the values at the four corners; two affine functions that are both negative at a point of the square are both negative at a point of its
boundary (go along a direction in which none of them increases), against Step 1. Step 3: if the names with the value 0 determine the form, then q is not inside a face of dimension 2 of Π or more: there two independent directions stay in Π, and by Step 2 one of them keeps the zero caps at 0. So q is a cell, or a point inside a grid edge at which some cap c
is 0 and not constant on the edge. On an edge that joins the first and the last column (row) no cap is negative at an end, so this does not occur there. By Step 1 c is the only cap with the value 0. Three of the v_t, u_r are 0 at a point inside a grid edge. So the facet has exactly four vertices.

FIDELITY. The statement `four_vertices` is for each polytope p that is P(C) in the sense of `IsP` (with its named vertices) and each facet Z of p. Its hypotheses are (G1), (G2), all functions in C are caps, no hole cell in the first or the last column or row, and (X). Rigidity is a printed hypothesis; the proof does not need it, so it is
not a hypothesis here and the statement is stronger. (X) is `CondX`: the point (1-θ)s + θs' of the edge has the value (1-θ)w(s) + θw(s'), because each function is affine on Π. The edges between the first and the last column (row) are not in `CondX`, because no hole cell is there; so the hypothesis is not stronger than the printed one.
Two points of the proof differ from the print: Step 2 is proved with the square and not with the vertices of the polytope K, and in Step 3 the rank of the vertices on a facet is used. -/

open Module PT4.Red PT4.Arith PT4.Cls PT4.PapLay

namespace PT4.LocSys

/-- a grid with caps with the weak condition (X) for hole cells of two caps that are neighbours -/
structure GridX {κ : Type} (n m : ℕ) (f g : ℕ → ℝ) (E : κ → Ell) : Prop where
  hn : 3 ≤ n
  hm : 3 ≤ m
  hf : Inc1 n f
  hg : Inc1 m g
  pos : ∀ c, 0 < (E c).la ∧ 0 < (E c).mu
  nb0 : ∀ c c', c ≠ c' → ∀ t r, t < n → r < m → (E c).F (f t) (g r) < 0 → 0 < (E c').F (f t) (g r)
  X : ∀ c c', c ≠ c' → ∀ t r t' r', t < n → r < m → t' < n → r' < m → ((t = t' ∧ (r' = r + 1 ∨ r = r' + 1)) ∨ (r = r' ∧ (t' = t + 1 ∨ t = t' + 1))) →
    (E c).F (f t) (g r) < 0 → (E c').F (f t') (g r') < 0 → ∀ θ : ℝ, 0 < θ → θ < 1 → (1 - θ) * (E c).F (f t) (g r) + θ * (E c).F (f t') (g r') = 0 →
      0 < (1 - θ) * (E c').F (f t) (g r) + θ * (E c').F (f t') (g r')
  bdA : ∀ c r, r < m → 0 ≤ (E c).F (f 0) (g r) ∧ 0 ≤ (E c).F (f (n - 1)) (g r)
  bdB : ∀ c t, t < n → 0 ≤ (E c).F (f t) (g 0) ∧ 0 ≤ (E c).F (f t) (g (m - 1))

/-! ## 1. Two caps on a grid edge -/

theorem edge_half {W0 W1 V0 V1 θ : ℝ} (h0 : W0 < 0 → 0 < V0) (h1 : V1 < 0 → 0 < W1) (hX : W0 < 0 → V1 < 0 → ∀ η : ℝ, 0 < η → η < 1 → (1 - η) * W0 + η * W1 = 0 → 0 < (1 - η) * V0 + η * V1)
    (t0 : 0 < θ) (t1 : θ < 1) (h : (1 - θ) * W0 + θ * W1 ≤ 0) (h' : (1 - θ) * V0 + θ * V1 ≤ 0) : 0 ≤ W0 := by
  by_contra k
  have k := not_le.1 k
  have v0 := h0 k
  have v1 : V1 < 0 := by
    by_contra q
    have := mul_pos (sub_pos.2 t1) v0
    have := mul_nonneg t0.le (not_lt.1 q)
    linarith
  have w1 := h1 v1
  have d : 0 < W1 - W0 := by linarith
  have e : (1 - -W0 / (W1 - W0)) * W0 + -W0 / (W1 - W0) * W1 = 0 := by field_simp; ring
  have x := hX k v1 (-W0 / (W1 - W0)) (div_pos (by linarith) d) (by rw [div_lt_one d]; linarith) e
  set η := -W0 / (W1 - W0) with hη
  have le : θ ≤ η := by rw [hη, le_div_iff₀ d]; linarith
  have e1 : (1 - θ) * V0 + θ * V1 = (V0 + η * (V1 - V0)) + (η - θ) * (V0 - V1) := by ring
  have := mul_nonneg (sub_nonneg.2 le) (by linarith : 0 ≤ V0 - V1)
  nlinarith

/-- STEP 1. If two different caps are ≤ 0 at a point inside a grid edge, then both are 0 on the edge -/
theorem edge1 {W0 W1 V0 V1 θ : ℝ} (h0 : W0 < 0 → 0 < V0) (h1 : V1 < 0 → 0 < W1) (h0' : V0 < 0 → 0 < W0) (h1' : W1 < 0 → 0 < V1)
    (hX : W0 < 0 → V1 < 0 → ∀ η : ℝ, 0 < η → η < 1 → (1 - η) * W0 + η * W1 = 0 → 0 < (1 - η) * V0 + η * V1)
    (hX' : V0 < 0 → W1 < 0 → ∀ η : ℝ, 0 < η → η < 1 → (1 - η) * V0 + η * V1 = 0 → 0 < (1 - η) * W0 + η * W1)
    (hY : W1 < 0 → V0 < 0 → ∀ η : ℝ, 0 < η → η < 1 → (1 - η) * W1 + η * W0 = 0 → 0 < (1 - η) * V1 + η * V0)
    (hY' : V1 < 0 → W0 < 0 → ∀ η : ℝ, 0 < η → η < 1 → (1 - η) * V1 + η * V0 = 0 → 0 < (1 - η) * W1 + η * W0)
    (t0 : 0 < θ) (t1 : θ < 1) (h : (1 - θ) * W0 + θ * W1 ≤ 0) (h' : (1 - θ) * V0 + θ * V1 ≤ 0) : (W0 = 0 ∧ W1 = 0) ∧ V0 = 0 ∧ V1 = 0 := by
  have a := edge_half h0 h1 hX t0 t1 h h'
  have b := edge_half h0' h1' hX' t0 t1 h' h
  have c := edge_half (θ := 1 - θ) h1' h0' hY (by linarith) (by linarith) (by linarith) (by linarith)
  have d := edge_half (θ := 1 - θ) h1 h0 hY' (by linarith) (by linarith) (by linarith) (by linarith)
  have z : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b → (1 - θ) * a + θ * b ≤ 0 → a = 0 ∧ b = 0 := fun {a b} ha hb h => by
    have h1 := mul_nonneg (by linarith : 0 ≤ 1 - θ) ha
    have h2 := mul_nonneg t0.le hb
    exact ⟨(mul_eq_zero.1 (le_antisymm (by linarith) h1)).resolve_left (by linarith), (mul_eq_zero.1 (le_antisymm (by linarith) h2)).resolve_left t0.ne'⟩
  exact ⟨z a c h, z b d h'⟩

/-! ## 2. Two affine functions on the unit square -/

theorem run {a s : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (hs : s ≠ 0) : ∃ l : ℝ, 0 ≤ l ∧ (a + l * s = 0 ∨ a + l * s = 1) ∧ ∀ k, 0 ≤ k → k ≤ l → 0 ≤ a + k * s ∧ a + k * s ≤ 1 := by
  rcases lt_or_gt_of_ne hs with h | h
  · refine ⟨a / -s, div_nonneg a0 (by linarith), Or.inl (by field_simp; ring), fun k k0 k1 => ?_⟩
    rw [le_div_iff₀ (by linarith)] at k1
    exact ⟨by linarith, by nlinarith⟩
  · refine ⟨(1 - a) / s, div_nonneg (by linarith) h.le, Or.inr (by field_simp; ring), fun k k0 k1 => ?_⟩
    rw [le_div_iff₀ h] at k1
    exact ⟨by nlinarith, by linarith⟩

theorem square_neg {w0 w1 w2 v0 v1 v2 : ℝ} (bd : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 → 0 ≤ b → b ≤ 1 → (a = 0 ∨ a = 1 ∨ b = 0 ∨ b = 1) → ¬ (w0 + a * w1 + b * w2 < 0 ∧ v0 + a * v1 + b * v2 < 0))
    {a b : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) : ¬ (w0 + a * w1 + b * w2 < 0 ∧ v0 + a * v1 + b * v2 < 0) := by
  rintro ⟨hw, hv⟩
  obtain ⟨s, t, st, sw, sv⟩ : ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ s * w1 + t * w2 ≤ 0 ∧ s * v1 + t * v2 ≤ 0 := by
    by_cases q : v1 = 0 ∧ v2 = 0
    · rcases le_total w1 0 with k | k
      · exact ⟨1, 0, Or.inl one_ne_zero, by linarith, by rw [q.1, q.2]; simp⟩
      · exact ⟨-1, 0, Or.inl (by norm_num), by linarith, by rw [q.1, q.2]; simp⟩
    · have q' : v2 ≠ 0 ∨ v1 ≠ 0 := by by_contra k; push Not at k; exact q ⟨k.2, k.1⟩
      rcases le_total (v2 * w1 - v1 * w2) 0 with k | k
      · exact ⟨v2, -v1, q'.imp id neg_ne_zero.2, by linarith, by linarith⟩
      · exact ⟨-v2, v1, q'.imp neg_ne_zero.2 id, by linarith, by linarith⟩
  have fin : ∀ l : ℝ, 0 ≤ l → 0 ≤ a + l * s → a + l * s ≤ 1 → 0 ≤ b + l * t → b + l * t ≤ 1 → (a + l * s = 0 ∨ a + l * s = 1 ∨ b + l * t = 0 ∨ b + l * t = 1) → False := fun l l0 h1 h2 h3 h4 h5 => by
    refine bd _ _ h1 h2 h3 h4 h5 ⟨?_, ?_⟩
    · have := mul_nonpos_of_nonneg_of_nonpos l0 sw; linarith
    · have := mul_nonpos_of_nonneg_of_nonpos l0 sv; linarith
  by_cases hs : s = 0
  · obtain ⟨l, l0, e, k⟩ := run b0 b1 (st.resolve_left (not_not.2 hs))
    have := k l l0 le_rfl
    exact fin l l0 (by rw [hs]; linarith) (by rw [hs]; linarith) this.1 this.2 (Or.inr (Or.inr e))
  by_cases ht : t = 0
  · obtain ⟨l, l0, e, k⟩ := run a0 a1 hs
    have := k l l0 le_rfl
    exact fin l l0 this.1 this.2 (by rw [ht]; linarith) (by rw [ht]; linarith) (e.imp id Or.inl)
  obtain ⟨l, l0, e, k⟩ := run a0 a1 hs
  obtain ⟨l', l0', e', k'⟩ := run b0 b1 ht
  rcases le_total l l' with q | q
  · have x := k l l0 le_rfl; have y := k' l l0 q
    exact fin l l0 x.1 x.2 y.1 y.2 (e.imp id Or.inl)
  · have x := k l' l0' q; have y := k' l' l0' le_rfl
    exact fin l' l0' x.1 x.2 y.1 y.2 (Or.inr (Or.inr e'))

section

variable {κ : Type} {n m : ℕ} {f g : ℕ → ℝ} {E : κ → Ell} {p q : ℝ × ℝ}

/-- Step 1 for a grid -/
theorem GridX.edge (G : GridX n m f g E) {c c' : κ} (hc : c ≠ c') {t r t' r' : ℕ} (ht : t < n) (hr : r < m) (ht' : t' < n) (hr' : r' < m)
    (h : (t = t' ∧ (r' = r + 1 ∨ r = r' + 1)) ∨ (r = r' ∧ (t' = t + 1 ∨ t = t' + 1))) {θ : ℝ} (t0 : 0 < θ) (t1 : θ < 1)
    (h1 : (1 - θ) * (E c).F (f t) (g r) + θ * (E c).F (f t') (g r') ≤ 0) (h2 : (1 - θ) * (E c').F (f t) (g r) + θ * (E c').F (f t') (g r') ≤ 0) :
    ((E c).F (f t) (g r) = 0 ∧ (E c).F (f t') (g r') = 0) ∧ (E c').F (f t) (g r) = 0 ∧ (E c').F (f t') (g r') = 0 := by
  have h' : (t' = t ∧ (r = r' + 1 ∨ r' = r + 1)) ∨ (r' = r ∧ (t = t' + 1 ∨ t' = t + 1)) := by omega
  exact edge1 (G.nb0 c c' hc t r ht hr) (G.nb0 c' c hc.symm t' r' ht' hr') (G.nb0 c' c hc.symm t r ht hr) (G.nb0 c c' hc t' r' ht' hr')
    (G.X c c' hc t r t' r' ht hr ht' hr' h) (G.X c' c hc.symm t r t' r' ht hr ht' hr' h) (G.X c c' hc t' r' t r ht' hr' ht hr h') (G.X c' c hc.symm t' r' t r ht' hr' ht hr h') t0 t1 h1 h2

/-- the same with θ in [0,1]: the two caps are not both negative on a grid edge -/
theorem GridX.edge' (G : GridX n m f g E) {c c' : κ} (hc : c ≠ c') {t r t' r' : ℕ} (ht : t < n) (hr : r < m) (ht' : t' < n) (hr' : r' < m)
    (h : (t = t' ∧ (r' = r + 1 ∨ r = r' + 1)) ∨ (r = r' ∧ (t' = t + 1 ∨ t = t' + 1))) {θ : ℝ} (t0 : 0 ≤ θ) (t1 : θ ≤ 1) :
    ¬ ((1 - θ) * (E c).F (f t) (g r) + θ * (E c).F (f t') (g r') < 0 ∧ (1 - θ) * (E c').F (f t) (g r) + θ * (E c').F (f t') (g r') < 0) := by
  rintro ⟨h1, h2⟩
  rcases t0.eq_or_lt with rfl | t0
  · have := G.nb0 c c' hc t r ht hr (by linarith); linarith
  rcases t1.eq_or_lt with rfl | t1
  · have := G.nb0 c c' hc t' r' ht' hr' (by linarith); linarith
  obtain ⟨⟨a, b⟩, -⟩ := G.edge hc ht hr ht' hr' h t0 t1 h1.le h2.le
  rw [a, b] at h1; linarith

/-- STEP 2. Two different caps are not both negative at a point of Π -/
theorem not_both (G : GridX n m f g E) (hp : PG n f p) (hq : PG m g q) {c c' : κ} (hc : c ≠ c') : ¬ (T p q (E c).vec < 0 ∧ T p q (E c').vec < 0) := by
  rintro ⟨h, h'⟩
  obtain ⟨t, a, ht, a0, a1, a2, a3⟩ := pg_chord G.hf G.hn hp
  obtain ⟨r, b, hr, b0, b1, b2, b3⟩ := pg_chord G.hg G.hm hq
  have M := (cap_mean (E c) (G.pos c).1.le (G.pos c).2.le a2 a3 b2 b3).trans_lt h
  have M' := (cap_mean (E c') (G.pos c').1.le (G.pos c').2.le a2 a3 b2 b3).trans_lt h'
  have s := F_sep (E c) (f t) (f (t + 1)) (g r) (g (r + 1))
  have s' := F_sep (E c') (f t) (f (t + 1)) (g r) (g (r + 1))
  refine square_neg (w0 := (E c).F (f t) (g r)) (w1 := (E c).F (f (t + 1)) (g r) - (E c).F (f t) (g r)) (w2 := (E c).F (f t) (g (r + 1)) - (E c).F (f t) (g r))
    (v0 := (E c').F (f t) (g r)) (v1 := (E c').F (f (t + 1)) (g r) - (E c').F (f t) (g r)) (v2 := (E c').F (f t) (g (r + 1)) - (E c').F (f t) (g r)) ?_ a0 a1 b0 b1
    ⟨by linear_combination M - a * b * s, by linear_combination M' - a * b * s'⟩
  rintro x y x0 x1 y0 y1 (rfl | rfl | rfl | rfl) ⟨k, k'⟩
  · exact G.edge' hc (t := t) (r := r) (t' := t) (r' := r + 1) (by omega) (by omega) (by omega) hr (by omega) y0 y1 ⟨by linarith, by linarith⟩
  · exact G.edge' hc (t := t + 1) (r := r) (t' := t + 1) (r' := r + 1) (by omega) (by omega) (by omega) hr (by omega) y0 y1
      ⟨by linear_combination k + y * s, by linear_combination k' + y * s'⟩
  · exact G.edge' hc (t := t) (r := r) (t' := t + 1) (r' := r) (by omega) (by omega) (by omega) (by omega) (by omega) x0 x1 ⟨by linarith, by linarith⟩
  · exact G.edge' hc (t := t) (r := r + 1) (t' := t + 1) (r' := r + 1) (by omega) (by omega) (by omega) (by omega) (by omega) x0 x1
      ⟨by linear_combination k + x * s, by linear_combination k' + x * s'⟩

/-! ## 3. The points with a full set of zeros -/

theorem norm_form [NeZero n] [NeZero m] (G : GridX n m f g E) {φ : Dual ℝ (Fin 5 → ℝ)} (h0 : φ ≠ 0) (h : ∀ v, 0 ≤ φ (gvec n m f g E v)) :
    ∃ (c : ℝ) (p q : ℝ × ℝ), 0 < c ∧ φ = c • TL p q := by
  have A := pos_of_sides (a0 := φ (Pi.single 0 1)) (a1 := φ (Pi.single 1 1)) (a2 := φ (Pi.single 2 1)) G.hf G.hn fun t ht => by
    have := h (.inl (t : ZMod n))
    rw [dual5] at this
    simp only [gvec, ZMod.val_natCast_of_lt ht, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
    linarith
  have B := pos_of_sides (a0 := φ (Pi.single 0 1)) (a1 := φ (Pi.single 3 1)) (a2 := φ (Pi.single 4 1)) G.hg G.hm fun t ht => by
    have := h (.inr (.inl (t : ZMod m)))
    rw [dual5] at this
    simp only [gvec, ZMod.val_natCast_of_lt ht, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this
    linarith
  have p0 : 0 < φ (Pi.single 0 1) := by
    refine lt_of_le_of_ne A.1 fun e => h0 (LinearMap.ext fun x => ?_)
    rw [dual5, ← e, (A.2 e.symm).1, (A.2 e.symm).2, (B.2 e.symm).1, (B.2 e.symm).2, LinearMap.zero_apply]; ring
  refine ⟨φ (Pi.single 0 1), (φ (Pi.single 1 1) / φ (Pi.single 0 1), φ (Pi.single 2 1) / φ (Pi.single 0 1)), (φ (Pi.single 3 1) / φ (Pi.single 0 1), φ (Pi.single 4 1) / φ (Pi.single 0 1)), p0, LinearMap.ext fun x => ?_⟩
  rw [dual5, LinearMap.smul_apply, TL_apply, smul_eq_mul]
  simp only [T]
  field_simp

/-- two directions that stay in A x B: one of them keeps all caps that are zero -/
theorem dirs (G : GridX n m f g E) {a b a' b' : ℝ × ℝ}
    (h : ∀ s t : ℝ, ∃ ε : ℝ, 0 < ε ∧ PG n f (p + ε • (s • a + t • a')) ∧ PG m g (q + ε • (s • b + t • b'))) :
    ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ ∀ c, T p q (E c).vec = 0 → Dl (s • a + t • a') (s • b + t • b') (E c).vec = 0 := by
  obtain ⟨s, t, h1, h2⟩ := two_dir {c | T p q (E c).vec = 0} (fun c => Dl a b (E c).vec) (fun c => Dl a' b' (E c).vec) (by
    intro w hw w' hw' hne s t ⟨k, k'⟩
    obtain ⟨ε, e0, hp, hq⟩ := h s t
    refine not_both G hp hq hne ⟨?_, ?_⟩
    · have e : T (p + ε • (s • a + t • a')) (q + ε • (s • b + t • b')) (E w).vec = T p q (E w).vec + ε * (s * Dl a b (E w).vec + t * Dl a' b' (E w).vec) := by
        simp only [T, Dl_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have hw0 : T p q (E w).vec = 0 := hw
      rw [e, hw0, zero_add]; exact mul_neg_of_pos_of_neg e0 k
    · have e : T (p + ε • (s • a + t • a')) (q + ε • (s • b + t • b')) (E w').vec = T p q (E w').vec + ε * (s * Dl a b (E w').vec + t * Dl a' b' (E w').vec) := by
        simp only [T, Dl_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have hw0 : T p q (E w').vec = 0 := hw'
      rw [e, hw0, zero_add]; exact mul_neg_of_pos_of_neg e0 k')
  refine ⟨s, t, h1, fun c hc => ?_⟩
  have := h2 c hc
  simp only [Dl_apply, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at this ⊢
  linarith

/-- p is not inside A -/
theorem no_innerA (G : GridX n m f g E) (hq : PG m g q) (hr : Rk n m f g E p q) (h : ∀ t < n, 0 < sv n f t p) [NeZero n] : False := by
  obtain ⟨s, t, h1, h2⟩ := dirs (p := p) (q := q) (a := (1, 0)) (b := 0) (a' := (0, 1)) (b' := 0) G (fun s t => by
    obtain ⟨ε, e0, he⟩ := inner_dir h (s • ((1, 0) : ℝ × ℝ) + t • ((0, 1) : ℝ × ℝ))
    exact ⟨ε, e0, he, by simpa using hq⟩)
  have := (hr.dir (a := s • ((1, 0) : ℝ × ℝ) + t • ((0, 1) : ℝ × ℝ)) (b := s • (0 : ℝ × ℝ) + t • (0 : ℝ × ℝ)) (by
    rintro (i | j | c) hv
    · rw [T_A] at hv; exact absurd hv (h _ (ZMod.val_lt i)).ne'
    · rw [Dl_B]; simp
    · exact h2 c hv)).1
  have e1 := congrArg Prod.fst this
  have e2 := congrArg Prod.snd this
  simp at e1 e2
  rcases h1 with k | k
  · exact k e1
  · exact k e2

theorem no_innerB (G : GridX n m f g E) (hp : PG n f p) (hr : Rk n m f g E p q) (h : ∀ t < m, 0 < sv m g t q) [NeZero m] : False := by
  obtain ⟨s, t, h1, h2⟩ := dirs (p := p) (q := q) (a := 0) (b := (1, 0)) (a' := 0) (b' := (0, 1)) G (fun s t => by
    obtain ⟨ε, e0, he⟩ := inner_dir h (s • ((1, 0) : ℝ × ℝ) + t • ((0, 1) : ℝ × ℝ))
    exact ⟨ε, e0, by simpa using hp, he⟩)
  have := (hr.dir (a := s • (0 : ℝ × ℝ) + t • (0 : ℝ × ℝ)) (b := s • ((1, 0) : ℝ × ℝ) + t • ((0, 1) : ℝ × ℝ)) (by
    rintro (i | j | c) hv
    · rw [Dl_A]; simp
    · rw [T_B] at hv; exact absurd hv (h _ (ZMod.val_lt j)).ne'
    · exact h2 c hv)).2
  have e1 := congrArg Prod.fst this
  have e2 := congrArg Prod.snd this
  simp at e1 e2
  rcases h1 with k | k
  · exact k e1
  · exact k e2

theorem no_segs (G : GridX n m f g E) (hr : Rk n m f g E p q) {P Q P' Q' : ℝ × ℝ} {θ η : ℝ} (S : Seg n f p P Q θ) (S' : Seg m g q P' Q' η) [NeZero n] [NeZero m] : False := by
  obtain ⟨s, t, h1, h2⟩ := dirs (p := p) (q := q) (a := Q - P) (b := 0) (a' := 0) (b' := Q' - P') G (fun s t => by
    obtain ⟨ε, e0, he⟩ := S.move s
    obtain ⟨ε', e0', he'⟩ := S'.move t
    refine ⟨min ε ε', lt_min e0 e0', ?_, ?_⟩
    · have := he (min ε ε') (lt_min e0 e0').le (min_le_left _ _)
      simpa using this
    · have := he' (min ε ε') (lt_min e0 e0').le (min_le_right _ _)
      simpa using this)
  obtain ⟨e1, e2⟩ := hr.dir (a := s • (Q - P) + t • (0 : ℝ × ℝ)) (b := s • (0 : ℝ × ℝ) + t • (Q' - P')) (by
    rintro (i | j | c) hv
    · rw [T_A] at hv
      rw [Dl_A]
      have := S.side (ZMod.val_lt i) hv
      simp only [smul_zero, add_zero, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination s * this
    · rw [T_B] at hv
      rw [Dl_B]
      have := S'.side (ZMod.val_lt j) hv
      simp only [smul_zero, zero_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      linear_combination t * this
    · exact h2 c hv)
  rw [smul_zero, add_zero, smul_eq_zero] at e1
  rw [smul_zero, zero_add, smul_eq_zero] at e2
  rcases h1 with k | k
  · exact S.ne (sub_eq_zero.1 (e1.resolve_left k)).symm
  · exact S'.ne (sub_eq_zero.1 (e2.resolve_left k)).symm

/-- STEP 3. The points at which the zeros determine the form are open cells or points inside a grid edge at which a cap is zero and not constant -/
theorem extreme [NeZero n] [NeZero m] (G : GridX n m f g E) (hp : PG n f p) (hq : PG m g q) (hr : Rk n m f g E p q) :
    (∃ t r, t < n ∧ r < m ∧ p = pt (f t) ∧ q = pt (g r)) ∨
    (∃ t r θ c, t < n ∧ r + 1 < m ∧ 0 < θ ∧ θ < 1 ∧ p = pt (f t) ∧ q = mx θ (pt (g r)) (pt (g (r + 1))) ∧
      (1 - θ) * (E c).F (f t) (g r) + θ * (E c).F (f t) (g (r + 1)) = 0 ∧ (E c).F (f t) (g r) ≠ (E c).F (f t) (g (r + 1))) ∨
    ∃ t r θ c, t + 1 < n ∧ r < m ∧ 0 < θ ∧ θ < 1 ∧ p = mx θ (pt (f t)) (pt (f (t + 1))) ∧ q = pt (g r) ∧
      (1 - θ) * (E c).F (f t) (g r) + θ * (E c).F (f (t + 1)) (g r) = 0 ∧ (E c).F (f t) (g r) ≠ (E c).F (f (t + 1)) (g r) := by
  have l1 : n - 1 < n := by have := G.hn; omega
  have l2 : m - 1 < m := by have := G.hm; omega
  have n0 : 0 < n := by omega
  have m0 : 0 < m := by omega
  -- a closing side of A gives a cap with two values >= 0 and mean 0
  have two : ∀ {a b θ : ℝ}, 0 < θ → θ < 1 → 0 ≤ a → 0 ≤ b → (1 - θ) * a + θ * b = 0 → a = b := by
    intro a b θ t0 t1 ha hb h
    have h1 := mul_nonneg (by linarith : 0 ≤ 1 - θ) ha
    have h2 := mul_nonneg t0.le hb
    have a0 : a = 0 := (mul_eq_zero.1 (le_antisymm (by linarith) h1)).resolve_left (by linarith)
    have b0 : b = 0 := (mul_eq_zero.1 (le_antisymm (by linarith) h2)).resolve_left t0.ne'
    rw [a0, b0]
  have segs : ∀ {t θ}, t + 1 < n → 0 < θ → θ < 1 → p = mx θ (pt (f t)) (pt (f (t + 1))) → Seg n f p (pt (f t)) (pt (f (t + 1))) θ := fun ht t0 t1 e =>
    ⟨pg_pt G.hf G.hn (by omega), pg_pt G.hf G.hn ht, pt_ne (G.hf _ _ (by omega) ht).ne, t0, t1, e⟩
  have segc : ∀ {θ}, 0 < θ → θ < 1 → p = mx θ (pt (f 0)) (pt (f (n - 1))) → Seg n f p (pt (f 0)) (pt (f (n - 1))) θ := fun t0 t1 e =>
    ⟨pg_pt G.hf G.hn n0, pg_pt G.hf G.hn l1, pt_ne (G.hf _ _ (by have := G.hn; omega) l1).ne, t0, t1, e⟩
  have segs' : ∀ {t θ}, t + 1 < m → 0 < θ → θ < 1 → q = mx θ (pt (g t)) (pt (g (t + 1))) → Seg m g q (pt (g t)) (pt (g (t + 1))) θ := fun ht t0 t1 e =>
    ⟨pg_pt G.hg G.hm (by omega), pg_pt G.hg G.hm ht, pt_ne (G.hg _ _ (by omega) ht).ne, t0, t1, e⟩
  have segc' : ∀ {θ}, 0 < θ → θ < 1 → q = mx θ (pt (g 0)) (pt (g (m - 1))) → Seg m g q (pt (g 0)) (pt (g (m - 1))) θ := fun t0 t1 e =>
    ⟨pg_pt G.hg G.hm m0, pg_pt G.hg G.hm l2, pt_ne (G.hg _ _ (by have := G.hm; omega) l2).ne, t0, t1, e⟩
  rcases pg_cases G.hf G.hn hp with ⟨t, ht, ep⟩ | ⟨t, θ, ht, t0, t1, ep⟩ | ⟨θ, t0, t1, ep⟩ | h
  · rcases pg_cases G.hg G.hm hq with ⟨r, hr', eq⟩ | ⟨r, η, hr', s0, s1, eq⟩ | ⟨η, s0, s1, eq⟩ | h'
    · exact Or.inl ⟨t, r, ht, hr', ep, eq⟩
    · obtain ⟨c, c1, c2⟩ := segB hr (segs' hr' s0 s1 eq)
      rw [ep, T_vec, T_vec] at c1 c2
      exact Or.inr (Or.inl ⟨t, r, η, c, ht, hr', s0, s1, ep, eq, c1, c2⟩)
    · obtain ⟨c, c1, c2⟩ := segB hr (segc' s0 s1 eq)
      rw [ep, T_vec, T_vec] at c1 c2
      exact absurd (two s0 s1 (G.bdB c t ht).1 (G.bdB c t ht).2 c1) c2
    · exact (no_innerB G hp hr h').elim
  · rcases pg_cases G.hg G.hm hq with ⟨r, hr', eq⟩ | ⟨r, η, hr', s0, s1, eq⟩ | ⟨η, s0, s1, eq⟩ | h'
    · obtain ⟨c, c1, c2⟩ := segA hr (segs ht t0 t1 ep)
      rw [eq, T_vec, T_vec] at c1 c2
      exact Or.inr (Or.inr ⟨t, r, θ, c, ht, hr', t0, t1, ep, eq, c1, c2⟩)
    · exact (no_segs G hr (segs ht t0 t1 ep) (segs' hr' s0 s1 eq)).elim
    · exact (no_segs G hr (segs ht t0 t1 ep) (segc' s0 s1 eq)).elim
    · exact (no_innerB G hp hr h').elim
  · rcases pg_cases G.hg G.hm hq with ⟨r, hr', eq⟩ | ⟨r, η, hr', s0, s1, eq⟩ | ⟨η, s0, s1, eq⟩ | h'
    · obtain ⟨c, c1, c2⟩ := segA hr (segc t0 t1 ep)
      rw [eq, T_vec, T_vec] at c1 c2
      exact absurd (two t0 t1 (G.bdA c r hr').1 (G.bdA c r hr').2 c1) c2
    · exact (no_segs G hr (segc t0 t1 ep) (segs' hr' s0 s1 eq)).elim
    · exact (no_segs G hr (segc t0 t1 ep) (segc' s0 s1 eq)).elim
    · exact (no_innerB G hp hr h').elim
  · exact (no_innerA G hq hr h).elim

end

/-! ## 4. The names of P(C) -/

section
variable {n m : ℕ} {x z : ℕ → ℝ} {C : Finset Ell}

/-- the printed names and the names of the sides -/
noncomputable def nm (n m : ℕ) (C : Finset Ell) [NeZero n] [NeZero m] : Name n m C → ZMod n ⊕ ZMod m ⊕ {w : Ell // w ∈ C}
  | .inl t => .inl ((t : ℕ) : ZMod n)
  | .inr (.inl r) => .inr (.inl ((r : ℕ) : ZMod m))
  | .inr (.inr w) => .inr (.inr w)

theorem nm_surj [NeZero n] [NeZero m] : Function.Surjective (nm n m C) := by
  rintro (t | r | w)
  · exact ⟨.inl ⟨t.val, ZMod.val_lt t⟩, by simp [nm]⟩
  · exact ⟨.inr (.inl ⟨r.val, ZMod.val_lt r⟩), by simp [nm]⟩
  · exact ⟨.inr (.inr w), rfl⟩

/-- the vector of a name is the vector of its function -/
theorem ev_gvec [NeZero n] [NeZero m] (i : Name n m C) (y s : ℝ) : ev (gvec n m x z (fun w : {w : Ell // w ∈ C} => w.1) (nm n m C i)) y s = fun_ n m x z C i y s := by
  have side : ∀ (n : ℕ) (f : ℕ → ℝ) (t : ℕ), t < n → ∀ y : ℝ, PT4.Arith.side n f t 0 + PT4.Arith.side n f t 1 * y + PT4.Arith.side n f t 2 * y ^ 2 = vfun n f t y := by
    intro n f t ht y
    by_cases h : t + 1 < n
    · simp only [PT4.Arith.side, vfun, h, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    · have e : n - 1 = t := by omega
      simp only [PT4.Arith.side, vfun, h, ite_false, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  rcases i with t | r | w
  · show _ = vfun n x t y
    rw [← side _ _ _ t.isLt]; simp only [nm, gvec, ev, ZMod.val_natCast_of_lt t.isLt, Matrix.cons_val]; ring
  · show _ = vfun m z r s
    rw [← side _ _ _ r.isLt]; simp only [nm, gvec, ev, ZMod.val_natCast_of_lt r.isLt, Matrix.cons_val]; ring
  · show _ = w.1.F y s
    simp only [nm, gvec, ev, Ell.vec, Ell.F, Matrix.cons_val]; ring

theorem ev_T (e : Fin 5 → ℝ) (y s : ℝ) : ev e y s = T (pt y) (pt s) e := by simp only [ev, T, pt]; ring

/-- the zero set of the form of a facet determines the form -/
theorem facet_rank {V : Type} [Finite V] {v : V → Fin 5 → ℝ} (sp : ∀ D : Dual ℝ (Fin 5 → ℝ), (∀ i, D (v i) = 0) → D = 0) {φ : Dual ℝ (Fin 5 → ℝ)} (h : ∀ i, 0 ≤ φ (v i)) (h0 : φ ≠ 0)
    (mx' : ∀ ψ : Dual ℝ (Fin 5 → ℝ), (∀ i, 0 ≤ ψ (v i)) → (∀ i, φ (v i) = 0 → ψ (v i) = 0) → (∀ i, ψ (v i) = 0 → φ (v i) = 0) ∨ ∀ i, ψ (v i) = 0)
    (D : Dual ℝ (Fin 5 → ℝ)) (hD : ∀ i, φ (v i) = 0 → D (v i) = 0) : ∃ c : ℝ, D = c • φ := by
  obtain ⟨i1, hi1⟩ : ∃ i, φ (v i) ≠ 0 := by by_contra k; push Not at k; exact h0 (sp φ k)
  have : Nonempty {i // φ (v i) ≠ 0} := ⟨⟨i1, hi1⟩⟩
  obtain ⟨⟨i0, hi0⟩, hm⟩ := Finite.exists_min fun i : {i // φ (v i) ≠ 0} => D (v i.1) / φ (v i.1)
  refine ⟨D (v i0) / φ (v i0), sub_eq_zero.1 (sp _ ?_)⟩
  have val : ∀ i, (D - (D (v i0) / φ (v i0)) • φ) (v i) = D (v i) - D (v i0) / φ (v i0) * φ (v i) := fun i => by simp
  refine (mx' _ (fun i => ?_) fun i hi => ?_).resolve_left fun k => hi0 (k i0 ?_)
  · rw [val]
    by_cases hi : φ (v i) = 0
    · rw [hi, hD i hi]; simp
    · have := hm ⟨i, hi⟩
      rw [le_div_iff₀ (lt_of_le_of_ne (h i) (Ne.symm hi))] at this
      simp only at this; linarith
  · rw [val, hi, hD i hi]; simp
  · rw [val, div_mul_cancel₀ _ hi0, sub_self]

/-- (X) for a set C of caps: if the ends s = (t,r), s' = (t',r') of a grid edge are in the holes of two different caps w, w', then w' > 0 at the point of this edge where w = 0 -/
def CondX (n m : ℕ) (x z : ℕ → ℝ) (C : Finset Ell) : Prop :=
  ∀ w ∈ C, ∀ w' ∈ C, w ≠ w' → ∀ t r t' r', t < n → r < m → t' < n → r' < m → ((t = t' ∧ (r' = r + 1 ∨ r = r' + 1)) ∨ (r = r' ∧ (t' = t + 1 ∨ t = t' + 1))) →
    w.F (x t) (z r) < 0 → w'.F (x t') (z r') < 0 → ∀ θ : ℝ, 0 < θ → θ < 1 → (1 - θ) * w.F (x t) (z r) + θ * w.F (x t') (z r') = 0 →
      0 < (1 - θ) * w'.F (x t) (z r) + θ * w'.F (x t') (z r')

/-- no hole cell is in the first or the last column or row -/
def NoBorder (n m : ℕ) (x z : ℕ → ℝ) (C : Finset Ell) : Prop :=
  ∀ w ∈ C, ∀ t < n, ∀ r < m, w.F (x t) (z r) < 0 → t ≠ 0 ∧ t ≠ n - 1 ∧ r ≠ 0 ∧ r ≠ m - 1

theorem gridX_of (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (caps : ∀ w ∈ C, IsCap w)
    (h1 : G1 n m x z C) (h2 : G2 n m x z C) (hb : NoBorder n m x z C) (hX : CondX n m x z C) (hn : 0 < n) (hm : 0 < m) :
    GridX n m x z (fun w : {w : Ell // w ∈ C} => w.1) where
  hn := by obtain ⟨a, b, c, h, h', h'', -⟩ := h2.1 0 hm; omega
  hm := by obtain ⟨a, b, c, h, h', h'', -⟩ := h2.2 0 hn; omega
  hf := hx
  hg := hz
  pos c := ⟨(caps c.1 c.2).1, (caps c.1 c.2).2.1⟩
  nb0 c c' hc t r ht hr h := by
    have hne : c.1 ≠ c'.1 := fun e => hc (Subtype.ext e)
    rcases lt_trichotomy (c'.1.F (x t) (z r)) 0 with k | k | k
    · exact absurd ⟨h, k⟩ (h1.2.1 c.1 c.2 c'.1 c'.2 hne t ht r hr)
    · exact absurd (h1.2.2 c'.1 c'.2 t ht r hr k c.1 c.2) (not_le.2 h)
    · exact k
  X c c' hc := hX c.1 c.2 c'.1 c'.2 fun e => hc (Subtype.ext e)
  bdA c r hr := ⟨not_lt.1 fun h => (hb c.1 c.2 0 hn r hr h).1 rfl, not_lt.1 fun h => (hb c.1 c.2 (n - 1) (by omega) r hr h).2.1 rfl⟩
  bdB c t ht := ⟨not_lt.1 fun h => (hb c.1 c.2 t ht 0 hm h).2.2.1 rfl, not_lt.1 fun h => (hb c.1 c.2 t ht (m - 1) (by omega) h).2.2.2 rfl⟩

/-- LEMMA. Each facet of P(C) that is not the facet of an open cell has exactly four vertices.
Printed words: "Let C satisfy (G1) and (G2), let all caps in C be rigid, and let no hole cell be in the first or the last column or row. Suppose also: (X) if the ends s, s' of a grid edge are in the holes of two different caps w, w', then w' > 0 at the point of this edge where w = 0. Then each facet of P(C) that is not the facet of an open
cell has exactly four vertices."
HAND PROOF. See the heading. FIDELITY. See the heading. The columns and rows are increasing numbers, as in the definition of P(C). -/
theorem four_vertices (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (caps : ∀ w ∈ C, IsCap w)
    (h1 : G1 n m x z C) (h2 : G2 n m x z C) (hb : NoBorder n m x z C) (hX : CondX n m x z C) (hn : 0 < n) (hm : 0 < m)
    {p : Name n m C → Fin 4 → ℝ} (hp : IsP n m x z C p) {Z : Set (Name n m C)} (hZ : IsFacet p Z) :
    (∃ t < n, ∃ r < m, Opn x z C t r ∧ Z = {i | fun_ n m x z C i (x t) (z r) = 0}) ∨ Z.ncard = 4 := by
  have G := gridX_of hx hz caps h1 h2 hb hX hn hm
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero m := ⟨hm.ne'⟩
  have n3 := G.hn; have m3 := G.hm
  set E : {w : Ell // w ∈ C} → Ell := fun w => w.1 with hE
  obtain ⟨Θ, hΘ⟩ := hp.bij
  choose e he k hk using hΘ
  have ee : ∀ i, e i = gvec n m x z E (nm n m C i) := fun i => ev_inj fun y s => by rw [he, ev_gvec]
  -- forms ≥ 0 are faces
  have toF : ∀ ψ : Dual ℝ (Fin 5 → ℝ), (∀ i, 0 ≤ ψ (e i)) → PU6.IsFace p {i | ψ (e i) = 0} := fun ψ hψ => by
    refine (face_form _).2 ⟨ψ ∘ₗ Θ.symm.toLinearMap, ?_⟩
    have v : ∀ i, ψ (e i) = k i * (ψ ∘ₗ Θ.symm.toLinearMap) (1, p i) := fun i => by
      show _ = k i * ψ (Θ.symm (1, p i))
      rw [← smul_eq_mul, ← map_smul, ← map_smul, ← (hk i).2, LinearEquiv.symm_apply_apply]
    refine ⟨fun i => nonneg_of_mul_nonneg_right (by rw [← v]; exact hψ i) (hk i).1, ?_⟩
    ext i; simp only [Set.mem_ofPred_eq]; rw [v]
    exact ⟨fun q => (mul_eq_zero.1 q).resolve_left (hk i).1.ne', fun q => by rw [q, mul_zero]⟩
  obtain ⟨φ', φ0, rfl⟩ := (face_form Z).1 hZ.1
  obtain ⟨φ, hφ⟩ : ∃ φ : Dual ℝ (Fin 5 → ℝ), φ = φ' ∘ₗ Θ.toLinearMap := ⟨_, rfl⟩
  have val : ∀ i, φ (e i) = k i * φ' (1, p i) := fun i => by rw [hφ]; show φ' (Θ (e i)) = _; rw [(hk i).2, map_smul, smul_eq_mul]
  have nn : ∀ i, 0 ≤ φ (e i) := fun i => by rw [val]; exact mul_nonneg (hk i).1.le (φ0 i)
  have zz : ∀ i, φ' (1, p i) = 0 ↔ φ (e i) = 0 := fun i => by rw [val]; exact ⟨fun q => by rw [q, mul_zero], fun q => (mul_eq_zero.1 q).resolve_left (hk i).1.ne'⟩
  have eZ : {i | φ' (1, p i) = 0} = {i | φ (e i) = 0} := Set.ext fun i => zz i
  rw [eZ] at hZ ⊢
  have φne : φ ≠ 0 := fun q => hZ.2.1 (Set.eq_univ_of_forall fun i => by rw [q]; rfl)
  have all : ∀ {P : (Fin 5 → ℝ) → Prop}, (∀ i, P (e i)) → ∀ v, P (gvec n m x z E v) := fun {P} h v => by obtain ⟨i, rfl⟩ := nm_surj v; rw [← ee]; exact h i
  have sp : ∀ D : Dual ℝ (Fin 5 → ℝ), (∀ i, D (e i) = 0) → D = 0 := fun D hD => by
    by_contra q
    have hD' := all (P := fun u => D u = 0) hD
    obtain ⟨c, p1, q1, c0, e1⟩ := norm_form G q fun v => (hD' v).ge
    obtain ⟨c', p', q', c0', e'⟩ := norm_form G (φ := -D) (neg_ne_zero.2 q) fun v => by rw [LinearMap.neg_apply, hD' v, neg_zero]
    have x1 := LinearMap.congr_fun e1 (Pi.single 0 1)
    have x' := LinearMap.congr_fun e' (Pi.single 0 1)
    rw [LinearMap.smul_apply, TL_apply] at x1 x'
    rw [LinearMap.neg_apply] at x'
    simp [T] at x1 x'
    linarith
  have rk := facet_rank sp nn φne fun ψ hψ hs => by
    rcases hZ.2.2 _ (toF ψ hψ) (fun i hi => hs i hi) with q | q
    · left; intro i hi
      have : i ∈ {i | ψ (e i) = 0} := hi
      rw [q] at this; exact this
    · right; intro i
      have : i ∈ {i | ψ (e i) = 0} := by rw [q]; trivial
      exact this
  obtain ⟨c, a, b, c0, eφ⟩ := norm_form G φne (all (P := fun u => 0 ≤ φ u) nn)
  have vT : ∀ i, φ (e i) = c * T a b (e i) := fun i => by rw [eφ]; rfl
  have zT : ∀ i, φ (e i) = 0 ↔ T a b (e i) = 0 := fun i => by rw [vT]; exact ⟨fun q => (mul_eq_zero.1 q).resolve_left c0.ne', fun q => by rw [q, mul_zero]⟩
  have nT : ∀ i, 0 ≤ T a b (e i) := fun i => nonneg_of_mul_nonneg_right (by rw [← vT]; exact nn i) c0
  have hR : Rk n m x z E a b := fun D hD => by
    obtain ⟨d, hd⟩ := rk D fun i hi => by rw [ee]; exact hD _ (by rw [← ee]; exact (zT i).1 hi)
    exact ⟨d * c, by rw [hd, eφ, smul_smul]⟩
  have nT' := all (P := fun u => 0 ≤ T a b u) nT
  have ha : PG n x a := fun t ht => by have := nT' (.inl (t : ZMod n)); rwa [T_A, ZMod.val_natCast_of_lt ht] at this
  have hb' : PG m z b := fun t ht => by have := nT' (.inr (.inl (t : ZMod m))); rwa [T_B, ZMod.val_natCast_of_lt ht] at this
  have sum0 : ∀ {u v η : ℝ}, 0 < η → η < 1 → 0 ≤ u → 0 ≤ v → ((1 - η) * u + η * v = 0 ↔ u = 0 ∧ v = 0) := by
    intro u v η t0 t1 hu hv
    have h1 := mul_nonneg (by linarith : 0 ≤ 1 - η) hu
    have h2 := mul_nonneg t0.le hv
    refine ⟨fun h => ⟨(mul_eq_zero.1 (le_antisymm (by linarith) h1)).resolve_left (by linarith), (mul_eq_zero.1 (le_antisymm (by linarith) h2)).resolve_left t0.ne'⟩, ?_⟩
    rintro ⟨rfl, rfl⟩; ring
  have TA : ∀ i : Fin n, T a b (e (.inl i)) = sv n x i a := fun i => by rw [ee]; show T a b (gvec n m x z E (.inl ((i : ℕ) : ZMod n))) = _; rw [T_A, ZMod.val_natCast_of_lt i.isLt]
  have TB : ∀ i : Fin m, T a b (e (.inr (.inl i))) = sv m z i b := fun i => by rw [ee]; show T a b (gvec n m x z E (.inr (.inl ((i : ℕ) : ZMod m)))) = _; rw [T_B, ZMod.val_natCast_of_lt i.isLt]
  have TC : ∀ w : {w : Ell // w ∈ C}, T a b (e (.inr (.inr w))) = T a b (E w).vec := fun w => by rw [ee]; rfl
  rcases extreme G ha hb' hR with ⟨t, r, ht, hr, ea, eb⟩ | ⟨t, r, θ, w, ht, hr, t0, t1, ea, eb, w0, w1⟩ | ⟨t, r, θ, w, ht, hr, t0, t1, ea, eb, w0, w1⟩
  · left
    have ev' : ∀ i, T a b (e i) = fun_ n m x z C i (x t) (z r) := fun i => by rw [ea, eb, ← ev_T, he]
    refine ⟨t, ht, r, hr, fun w hw => ?_, Set.ext fun i => by simp only [Set.mem_ofPred_eq]; rw [zT, ev']⟩
    have := nT (.inr (.inr ⟨w, hw⟩)); rw [ev'] at this; exact this
  · right
    have capv : ∀ w : {w : Ell // w ∈ C}, T a b (E w).vec = (1 - θ) * (E w).F (x t) (z r) + θ * (E w).F (x t) (z (r + 1)) := fun w => by
      rw [ea, eb, ← T_vec, ← T_vec]; simp only [T, mx]; ring
    have onlyw : ∀ w', T a b (E w').vec = 0 → w' = w := fun w' h => by
      by_contra q
      rw [capv] at h
      obtain ⟨-, u, v⟩ := G.edge q ht (by omega : r < m) ht hr (by omega) t0 t1 h.le w0.le
      exact w1 (u.trans v.symm)
    obtain ⟨i1, hi1⟩ : ∃ i : Fin n, (i : ℕ) = t := ⟨⟨t, ht⟩, rfl⟩
    obtain ⟨i2, hi2⟩ : ∃ i : Fin n, (t = 0 ∧ (i : ℕ) = n - 1) ∨ (0 < t ∧ (i : ℕ) + 1 = t) := by
      rcases Nat.eq_zero_or_pos t with q | q
      · exact ⟨⟨n - 1, by omega⟩, Or.inl ⟨q, rfl⟩⟩
      · exact ⟨⟨t - 1, by omega⟩, Or.inr ⟨q, by simp only; omega⟩⟩
    obtain ⟨j1, hj1⟩ : ∃ i : Fin m, (i : ℕ) = r := ⟨⟨r, by omega⟩, rfl⟩
    have i12 : i1 ≠ i2 := fun q => by have := congrArg Fin.val q; omega
    have eq : {i | φ (e i) = 0} = {Sum.inl i1, Sum.inl i2, Sum.inr (Sum.inl j1), Sum.inr (Sum.inr w)} := by
      ext i
      simp only [Set.mem_ofPred_eq, zT, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases i with i | i | w'
      · rw [TA, ea, (sv_pt G.hf G.hn i.isLt ht).2]
        simp only [Sum.inl.injEq, reduceCtorEq, or_false, Fin.ext_iff]
        have := i.isLt
        omega
      · rw [TB, eb, sv_mx, sum0 t0 t1 (sv_pt G.hg G.hm i.isLt (by omega)).1 (sv_pt G.hg G.hm i.isLt hr).1, (sv_pt G.hg G.hm i.isLt (by omega)).2, (sv_pt G.hg G.hm i.isLt hr).2]
        simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, or_false, false_or, Fin.ext_iff]
        have := i.isLt
        clear hi2 hi1 i12
        constructor
        · rintro ⟨u, v⟩
          simp only [false_and, or_false] at v
          omega
        · intro u; exact ⟨by omega, by omega⟩
      · rw [TC]
        simp only [Sum.inr.injEq, reduceCtorEq, false_or]
        exact ⟨onlyw w', fun q => by rw [q, capv]; exact w0⟩
    rw [eq, Set.ncard_insert_of_notMem (by simp [i12]), Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by simp)]
  · right
    have capv : ∀ w : {w : Ell // w ∈ C}, T a b (E w).vec = (1 - θ) * (E w).F (x t) (z r) + θ * (E w).F (x (t + 1)) (z r) := fun w => by
      rw [ea, eb, ← T_vec, ← T_vec]; simp only [T, mx]; ring
    have onlyw : ∀ w', T a b (E w').vec = 0 → w' = w := fun w' h => by
      by_contra q
      rw [capv] at h
      obtain ⟨-, u, v⟩ := G.edge q (by omega : t < n) hr ht hr (by omega) t0 t1 h.le w0.le
      exact w1 (u.trans v.symm)
    obtain ⟨i1, hi1⟩ : ∃ i : Fin m, (i : ℕ) = r := ⟨⟨r, hr⟩, rfl⟩
    obtain ⟨i2, hi2⟩ : ∃ i : Fin m, (r = 0 ∧ (i : ℕ) = m - 1) ∨ (0 < r ∧ (i : ℕ) + 1 = r) := by
      rcases Nat.eq_zero_or_pos r with q | q
      · exact ⟨⟨m - 1, by omega⟩, Or.inl ⟨q, rfl⟩⟩
      · exact ⟨⟨r - 1, by omega⟩, Or.inr ⟨q, by simp only; omega⟩⟩
    obtain ⟨j1, hj1⟩ : ∃ i : Fin n, (i : ℕ) = t := ⟨⟨t, by omega⟩, rfl⟩
    have i12 : i1 ≠ i2 := fun q => by have := congrArg Fin.val q; omega
    have eq : {i | φ (e i) = 0} = {Sum.inl j1, Sum.inr (Sum.inl i1), Sum.inr (Sum.inl i2), Sum.inr (Sum.inr w)} := by
      ext i
      simp only [Set.mem_ofPred_eq, zT, Set.mem_insert_iff, Set.mem_singleton_iff]
      rcases i with i | i | w'
      · rw [TA, ea, sv_mx, sum0 t0 t1 (sv_pt G.hf G.hn i.isLt (by omega)).1 (sv_pt G.hf G.hn i.isLt ht).1, (sv_pt G.hf G.hn i.isLt (by omega)).2, (sv_pt G.hf G.hn i.isLt ht).2]
        simp only [Sum.inl.injEq, reduceCtorEq, or_false, Fin.ext_iff]
        have := i.isLt
        clear hi2 hi1 i12
        constructor
        · rintro ⟨u, v⟩
          simp only [false_and, or_false] at v
          omega
        · intro u; exact ⟨by omega, by omega⟩
      · rw [TB, eb, (sv_pt G.hg G.hm i.isLt hr).2]
        simp only [Sum.inr.injEq, Sum.inl.injEq, reduceCtorEq, or_false, false_or, Fin.ext_iff]
        have := i.isLt
        omega
      · rw [TC]
        simp only [Sum.inr.injEq, reduceCtorEq, false_or]
        exact ⟨onlyw w', fun q => by rw [q, capv]; exact w0⟩
    rw [eq, Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simp [i12]), Set.ncard_pair (by simp)]

end

end PT4.LocSys
