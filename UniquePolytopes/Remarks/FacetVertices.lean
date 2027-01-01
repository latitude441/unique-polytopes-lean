/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Statements
public import UniquePolytopes.Remarks.FacetPoints

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 12, (12.7): from a facet of P(a,b) to its point, and the vertices on the facet

HAND PROOF. Put `N = 17a + 101` and `M = 14b + 101`. The columns of `P(a,b)` are `0, …, N` and the rows are `0, …, M` (`col_nat`). So the vertices `v_t` and `u_r` belong to the functions `(x-t)(x-t-1)` for `t < N`, `x(N-x)` for `t = N`, and the same functions of `z`.
`P(a,b)` comes with a linear bijection `Θ` from the space of the functions to `ℝ × ℝ⁴` that carries the function of each vertex `y` to a positive multiple of `(1, P y)` (Lemma 8.1). Let `Φ` be a facet. It is the zero set of an affine function `b + ⟨a, ·⟩` that is non-negative at
all vertices. Its composition `ψ` with `Θ` is a linear form on the functions, it is non-negative at the function of each vertex, and it is 0 exactly for the vertices on `Φ`. It is not 0, because `Φ` does not contain all vertices. By `facet_points` we have `ψ(1) > 0`, and there is a point
`q = (y,y')` with `ψ(F) = ψ(1) F̃(q)` for each `F`. So `F̃(q)` has the same signs as `ψ(F)`: `Φ` belongs to `q`.
Now let `q` be any point to which `Φ` belongs. Then `ṽ_t(y) ≥ 0` for all `t ≤ N`, and it is 0 exactly if `v_t` is on `Φ`. By `plane_count` the number of these `t` is 2 if `y` is a vertex of `𝒜`, 1 if `y` is inside a side of `𝒜`, and 0 if not. The same argument gives the rows.

FIDELITY. Printed: "Now let Φ be a facet of P(a,b), and let ψ be its form ... Hence we can assume ψ(1) = 1, and Φ belongs to a point q = (y,y') ... Hence (12.7): the facet Φ contains two of the vertices v_t if y is a vertex of 𝒜, one if y is inside a side of 𝒜, and none if not. The
same holds for y', ℬ and the vertices u_r." Lean (`facet_vertices`): `P` is any polytope `P(a,b)` made as in the paper (`IsPab`), and `Z` is the set of the vertices of a facet of `P`, a maximal proper face. (1) There is a point `q` to which `Z` belongs; this is the relation `BelongsTo`: for each vertex the
number `F̃(q)` of its function `F` is non-negative, and it is 0 exactly if the vertex is on `Z`. (2) For each such point the numbers of the `v_t` and of the `u_r` on `Z` are 2, 1 or 0 in the three printed cases. The vertices of the polygon `𝒜` are the points `(k,k²)` with `k ≤ N`; "inside a side" is `InsideSide`, the
open segment between two consecutive vertices or between the first and the last one. The proof uses only that `Z` is a face and does not contain all vertices. `a = b = 0` is allowed. No hypothesis.

Reader verdict (the Lean statements were read without the printed text, and then compared with it): `facet_vertices` SAME.
-/

namespace UniquePolytopes.Text

open Module PT4.Arith PT4.PapForm PL.U3

/-- the function of the vertex `y` of `P(a,b)`, as the vector of its coefficients of `1, x, x², z, z²` -/
noncomputable abbrev fnP (a b : ℕ) (y : NmP a b) : Fin 5 → ℝ := vec8 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) y

/-- the set `Z` of vertices of `P(a,b)` belongs to the point `q = (y,y')`: `F̃(q) ≥ 0` for the function `F` of each vertex, and `F̃(q) = 0` exactly for the vertices in `Z` -/
def BelongsTo (a b : ℕ) (Z : Set (NmP a b)) (q : (ℝ × ℝ) × (ℝ × ℝ)) : Prop := ∀ y, 0 ≤ tilde (fnP a b y) q ∧ (tilde (fnP a b y) q = 0 ↔ y ∈ Z)

/-- without further columns, the column number `t` is `t` -/
theorem col_nat (N1 : ℕ) (t : ℕ) (ht : t < nn N1 ∅) : col N1 ∅ t = t := by
  have g := PT4.Acn.good0 N1
  induction t with
  | zero => rw [PT4.PapForm.col_zero g]; simp
  | succ t ih =>
    have e := ih (by omega)
    have lt := col_mono g (Nat.lt_succ_self t) ht
    simp only [nn, Finset.card_empty] at ht
    obtain ⟨s, hs, es⟩ := col_surj g (x := ((t + 1 : ℕ) : ℝ)) (Or.inr ⟨t + 1, by omega, rfl⟩)
    have h1 : t < s := by
      rw [← col_lt_iff g (by simp only [nn, Finset.card_empty]; omega) hs, e, es]; push_cast; linarith
    have h2 : col N1 ∅ (t + 1) ≤ col N1 ∅ s := by
      rcases Nat.lt_or_ge (t + 1) s with h | h
      · exact (col_mono g h hs).le
      · rw [show s = t + 1 by omega]
    rw [es] at h2
    rcases col_mem g (t := t + 1) (by simp only [nn, Finset.card_empty]; omega) with b | ⟨k, -, b⟩
    · simp at b
    · rw [b] at lt h2 ⊢
      rw [e] at lt
      have a1 : t < k := by exact_mod_cast lt
      have a2 : k ≤ t + 1 := by exact_mod_cast h2
      rw [show k = t + 1 by omega]

/-- the number of the columns -/
theorem nn_val (a : ℕ) : nn (17 * a + 1) ∅ = 17 * a + 102 := by simp only [nn, Finset.card_empty]

theorem fnP_v (a b : ℕ) (t : ZMod (nn (17 * a + 1) ∅)) : fnP a b (.inl t) = vVec (17 * a + 101) t.val := by
  have ht : t.val < nn (17 * a + 1) ∅ := ZMod.val_lt t
  have hn := nn_val a
  simp only [fnP, vec8, side, vVec]
  by_cases h : t.val < 17 * a + 101
  · rw [ite_eq_left (show t.val + 1 < nn (17 * a + 1) ∅ by omega), ite_eq_left h, col_nat _ _ ht, col_nat _ _ (by omega)]
    ext k; fin_cases k <;> simp <;> ring
  · rw [ite_eq_right (show ¬ t.val + 1 < nn (17 * a + 1) ∅ by omega), ite_eq_right h, col_nat _ _ ht, col_nat _ 0 (by omega), show t.val = 17 * a + 101 by omega]
    ext k; fin_cases k <;> simp

theorem fnP_u (a b : ℕ) (r : ZMod (mm (14 * b + 1))) : fnP a b (.inr (.inl r)) = uVec (14 * b + 101) r.val := by
  have hr : r.val < mm (14 * b + 1) := ZMod.val_lt r
  simp only [mm] at hr
  simp only [fnP, vec8, side, uVec, row]
  by_cases h : r.val < 14 * b + 101
  · rw [ite_eq_left (show r.val + 1 < mm (14 * b + 1) by simp only [mm]; omega), ite_eq_left h]
    ext k; fin_cases k <;> simp <;> ring
  · rw [ite_eq_right (show ¬ r.val + 1 < mm (14 * b + 1) by simp only [mm]; omega), ite_eq_right h, show r.val = 14 * b + 101 by omega]
    ext k; fin_cases k <;> simp

theorem tilde_v (N t : ℕ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : tilde (vVec N t) q = tl N t q.1 := by
  unfold tilde vVec tl; split_ifs <;> simp <;> ring

theorem tilde_u (M r : ℕ) (q : (ℝ × ℝ) × (ℝ × ℝ)) : tilde (uVec M r) q = tl M r q.2 := by
  unfold tilde uVec tl; split_ifs <;> simp <;> ring

/-- counting names is counting numbers -/
theorem ncard_val {n N : ℕ} [NeZero n] (hn : n = N + 1) (p : ℕ → Prop) : {t : ZMod n | p t.val}.ncard = {t : ℕ | t ≤ N ∧ p t}.ncard := by
  have e : {t : ℕ | t ≤ N ∧ p t} = ZMod.val '' {t : ZMod n | p t.val} := by
    ext t
    constructor
    · rintro ⟨h1, h2⟩
      have h3 : ((t : ℕ) : ZMod n).val = t := ZMod.val_natCast_of_lt (by omega)
      exact ⟨(t : ZMod n), by show p _; rw [h3]; exact h2, h3⟩
    · rintro ⟨s, h, rfl⟩
      exact ⟨by have := ZMod.val_lt s; omega, h⟩
  rw [e, Set.ncard_image_of_injective _ (ZMod.val_injective n)]

/-- **(12.7).** Each facet `Z` of `P(a,b)` belongs to a point `q = (y,y')`. For each such point, `Z` contains two of the vertices `v_t` if `y` is a vertex of the polygon `𝒜`, one if `y` is inside a side of `𝒜`, and none if not. The same is true for `y'`, `ℬ` and the
vertices `u_r`. -/
theorem facet_vertices (a b : ℕ) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) {Z : Set (NmP a b)} (hZ : PT4Fin.IsFacet P Z) :
    (∃ q, BelongsTo a b Z q) ∧ ∀ q, BelongsTo a b Z q →
      ((IsVert (17 * a + 101) q.1 → {t | (.inl t : NmP a b) ∈ Z}.ncard = 2) ∧ (InsideSide (17 * a + 101) q.1 → {t | (.inl t : NmP a b) ∈ Z}.ncard = 1) ∧
        (¬ IsVert (17 * a + 101) q.1 → ¬ InsideSide (17 * a + 101) q.1 → {t | (.inl t : NmP a b) ∈ Z}.ncard = 0)) ∧
      ((IsVert (14 * b + 101) q.2 → {r | (.inr (.inl r) : NmP a b) ∈ Z}.ncard = 2) ∧ (InsideSide (14 * b + 101) q.2 → {r | (.inr (.inl r) : NmP a b) ∈ Z}.ncard = 1) ∧
        (¬ IsVert (14 * b + 101) q.2 → ¬ InsideSide (14 * b + 101) q.2 → {r | (.inr (.inl r) : NmP a b) ∈ Z}.ncard = 0)) := by
  constructor
  · obtain ⟨⟨β, α, h1, h2⟩, hne, -⟩ := hZ
    obtain ⟨-, ⟨Θ, l, hl⟩, -⟩ := hP.isModel
    let φ : (ℝ × (Fin 4 → ℝ)) →ₗ[ℝ] ℝ := β • LinearMap.fst ℝ ℝ _ + (∑ k, α k • LinearMap.proj k) ∘ₗ LinearMap.snd ℝ ℝ (Fin 4 → ℝ)
    let ψ : Dual ℝ (Fin 5 → ℝ) := φ ∘ₗ Θ.toLinearMap
    have ev : ∀ y, ψ (fnP a b y) = l y * (β + ∑ k, α k * P y k) := fun y => by
      show φ (Θ (fnP a b y)) = _
      rw [(hl y).2, map_smul, smul_eq_mul]
      simp [φ]
    have nn0 : ∀ y, 0 ≤ ψ (fnP a b y) := fun y => by rw [ev]; exact mul_nonneg (hl y).1.le (h1 y)
    have z0 : ∀ y, ψ (fnP a b y) = 0 ↔ y ∈ Z := fun y => by
      rw [ev, mul_eq_zero, or_iff_right (hl y).1.ne', h2]; rfl
    have n0 : ψ ≠ 0 := fun h => hne (Set.eq_univ_of_forall fun y => (z0 y).1 (by rw [h]; rfl))
    have hv : ∀ t ≤ 17 * a + 101, 0 ≤ ψ (vVec (17 * a + 101) t) := fun t ht => by
      have := nn0 (.inl (t : ZMod (nn (17 * a + 1) ∅)))
      rwa [fnP_v, ZMod.val_natCast_of_lt (by rw [nn_val]; omega)] at this
    have hu : ∀ r ≤ 14 * b + 101, 0 ≤ ψ (uVec (14 * b + 101) r) := fun r hr => by
      have := nn0 (.inr (.inl (r : ZMod (mm (14 * b + 1)))))
      rwa [fnP_u, ZMod.val_natCast_of_lt (by simp only [mm]; omega)] at this
    obtain ⟨pos, q, ⟨hq, -⟩, -⟩ := facet_points (by omega) (by omega) ψ n0 hv hu
    refine ⟨q, fun y => ⟨?_, ?_⟩⟩
    · have := nn0 y
      rw [hq] at this
      exact nonneg_of_mul_nonneg_right this pos
    · rw [← z0 y, hq (fnP a b y), mul_eq_zero, or_iff_right pos.ne']
  · intro q hq
    have ev : {t | (.inl t : NmP a b) ∈ Z}.ncard = {t : ℕ | t ≤ 17 * a + 101 ∧ tl (17 * a + 101) t q.1 = 0}.ncard := by
      rw [← ncard_val (n := nn (17 * a + 1) ∅) (nn_val a) fun t => tl (17 * a + 101) t q.1 = 0]
      congr 1; ext t
      show _ ↔ _ = 0
      rw [← tilde_v, ← fnP_v a b t]; exact (hq (.inl t)).2.symm
    have eu : {r | (.inr (.inl r) : NmP a b) ∈ Z}.ncard = {r : ℕ | r ≤ 14 * b + 101 ∧ tl (14 * b + 101) r q.2 = 0}.ncard := by
      rw [← ncard_val (n := mm (14 * b + 1)) (by simp only [mm]) fun r => tl (14 * b + 101) r q.2 = 0]
      congr 1; ext r
      show _ ↔ _ = 0
      rw [← tilde_u, ← fnP_u a b r]; exact (hq (.inr (.inl r))).2.symm
    have pv : ∀ t ≤ 17 * a + 101, 0 ≤ tl (17 * a + 101) t q.1 := fun t ht => by
      have := (hq (.inl (t : ZMod (nn (17 * a + 1) ∅)))).1
      rwa [fnP_v, ZMod.val_natCast_of_lt (by rw [nn_val]; omega), tilde_v] at this
    have pu : ∀ r ≤ 14 * b + 101, 0 ≤ tl (14 * b + 101) r q.2 := fun r hr => by
      have := (hq (.inr (.inl (r : ZMod (mm (14 * b + 1)))))).1
      rwa [fnP_u, ZMod.val_natCast_of_lt (by simp only [mm]; omega), tilde_u] at this
    obtain ⟨c1, c2, c3⟩ := plane_count (by omega) q.1 pv
    obtain ⟨d1, d2, d3⟩ := plane_count (by omega) q.2 pu
    rw [ev, eu]
    exact ⟨⟨c1, c2, fun h h' => by rw [c3 h h', Set.ncard_empty]⟩, d1, d2, fun h h' => by rw [d3 h h', Set.ncard_empty]⟩

end UniquePolytopes.Text
