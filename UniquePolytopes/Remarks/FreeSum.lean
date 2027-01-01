/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FinitelyManyFacets.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Section 1, the idea: the facets of the free sum of two arbitrary polygons with a common interior point.

HAND PROOF. *Forms of one polygon.* Let `g` be an affine function that is not negative on the vertices of the polygon `A` and positive at the interior point `o`. Suppose that `g(A_i) = 0`. The sides at `A_i`
are the zero sets of `f_i` (zero at `A_{i-1}, A_i`) and `f_{i+1}` (zero at `A_i, A_{i+1}`). The vectors `A_{i-1}-A_i`, `A_{i+1}-A_i` are a basis of the plane, and `A_k = A_i + x(A_{i-1}-A_i) + y(A_{i+1}-A_i)` with
`x, y ≥ 0`, by the signs of `f_{i+1}` and `f_i`. So `g(A_k) = x g(A_{i-1}) + y g(A_{i+1})`. Not both factors are 0, because `g(o) > 0`. If `g(A_{i-1}) > 0`, then `g(A_k) = 0` gives `x = 0`, so `f_{i+1}(A_k) = 0` and
`k` is `i` or `i+1`. If `g(A_{i+1}) > 0`, then `k` is `i-1` or `i`. So the zeros of `g` on the vertices are in one side.
*An interior point.* If `g ≥ 0` on the polygon and `g(o) = 0`, then `g = 0` on it: for a vertex `y`, the point `o - ε(y-o)` is in the polygon for a small `ε > 0`, and `g` has the value `-ε g(y)` there.
*Free sum.* Scale the forms of the sides of `A` and `B` to the value 1 at `o`. As the planes are complementary, there is one affine function `G_{t,r}` that agrees with `f_t` on `A` and with `h_r` on `B`. Its zeros are the
vertices of the sides `t` and `r`. So `conv(e ∪ f)` is a face. If a face is not the whole polytope, its form is positive at `o` (else it is 0 on `A` and on `B`), so its vertices are in one side of `A` and one side of `B`. So the
facets are exactly these faces. `G_{t±1,r}` and `G_{t,r±1}` are 0 at three of the four vertices and positive at the last, so the four vertices are independent. Two different cells have three common vertices if and only if one index
agrees and the other differs by 1. The sum of the `G_{t,r}` that are 0 at a vertex is 0 at this vertex only, so the `n + m` points are the vertices of the polytope.

FIDELITY. Printed: "Let $A$ and $B$ be two $n$-gons in complementary planes of $\RR^4$ that have an interior point $o$ in common. The facets of the \emph{free sum} $\conv(A\cup B)$ are the $n^2$ tetrahedra $\conv(e\cup f)$, where $e$ is a
side of $A$ and $f$ is a side of $B$. They form a square grid on a torus."
Lean (`free_sum_facets_general`): `A` is any polygon with `n ≥ 3` vertices and `B` any polygon with `m ≥ 3` vertices (the paper has `m = n`), each given by its vertices in cyclic order (`IsGon`: the points span a plane, and for
each `t` a line of this plane contains `A_{t-1}, A_t` and has all other vertices strictly on one side; so the sides are the segments `[A_{t-1}, A_t]`). The directions of the two planes are complementary, and `o` is in the relative
interior of both polygons. Then: the `n + m` points are the vertices of a 4-polytope; its facets are exactly the sets `cellOf t r` of the four end points of the side `t` of `A` and the side `r` of `B`; different cells give different
facets (so there are `n m`, that is `n²`); the four points of a cell are affinely independent (a tetrahedron); and two different facets have three common vertices, a triangle, if and only if the cells are neighbours in the grid with
indices modulo `n` and modulo `m` (the square grid on a torus). Facets are given by their vertex sets. As printed, and also for `m ≠ n`.

Fidelity (verdict of a reader who did not write the file): `free_sum_facets_general` STRONGER: an `n`-gon and an `m`-gon for all `n, m ≥ 3`; the printed case is `n = m`.
-/

namespace UniquePolytopes.Text
open Module PT4Fin

/-- the points `A_t`, in cyclic order, are the vertices of a convex `n`-gon in a plane of `ℝ^d`; its sides are the segments `[A_{t-1}, A_t]` -/
structure IsGon {d n : ℕ} (A : ZMod n → Fin d → ℝ) : Prop where
  three : 3 ≤ n
  plane : finrank ℝ (vectorSpan ℝ (Set.range A)) = 2
  side : ∀ t : ZMod n, ∃ f : (Fin d → ℝ) →ᵃ[ℝ] ℝ, ∀ i, 0 ≤ f (A i) ∧ (f (A i) = 0 ↔ i = t - 1 ∨ i = t)

/-- the vertices of the tetrahedron `conv(e ∪ f)` for the side `e = [A_{t-1}, A_t]` and the side `f = [B_{r-1}, B_r]` -/
def cellOf {n m : ℕ} (t : ZMod n) (r : ZMod m) : Set (ZMod n ⊕ ZMod m) := {.inl (t - 1), .inl t, .inr (r - 1), .inr r}

theorem small_ne {n : ℕ} (hn : 3 ≤ n) : (1 : ZMod n) ≠ 0 ∧ (2 : ZMod n) ≠ 0 := by
  constructor
  · have : ((1 : ℕ) : ZMod n) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
    simpa using this
  · have : ((2 : ℕ) : ZMod n) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun h => by have := Nat.le_of_dvd (by norm_num) h; omega
    simpa using this

/-- an affine function that is not negative on a set and 0 at a relative interior point is 0 on the set -/
theorem zero_of_interior {d : ℕ} {S : Set (Fin d → ℝ)} {o : Fin d → ℝ} (ho : o ∈ intrinsicInterior ℝ (convexHull ℝ S)) (g : (Fin d → ℝ) →ᵃ[ℝ] ℝ)
    (hg : ∀ y ∈ S, 0 ≤ g y) (h0 : g o = 0) : ∀ y ∈ S, g y = 0 := by
  intro y hy
  have hull : ∀ z ∈ convexHull ℝ S, 0 ≤ g z := fun z hz => by
    have cv : Convex ℝ {z | 0 ≤ g z} := (convex_Ici (0 : ℝ)).affine_preimage g
    exact convexHull_min (t := {z | 0 ≤ g z}) hg cv hz
  rw [mem_intrinsicInterior] at ho
  obtain ⟨o', ho', e⟩ := ho
  have : Nonempty (affineSpan ℝ (convexHull ℝ S)) := ⟨o'⟩
  let y' : affineSpan ℝ (convexHull ℝ S) := ⟨y, subset_affineSpan ℝ _ (subset_convexHull ℝ _ hy)⟩
  have cont : Continuous fun c : ℝ => (AffineMap.lineMap o' y' c : affineSpan ℝ (convexHull ℝ S)) := AffineMap.lineMap_continuous
  have nb : ∀ᶠ c : ℝ in nhds 0, AffineMap.lineMap o' y' c ∈ interior ((↑) ⁻¹' convexHull ℝ S : Set (affineSpan ℝ (convexHull ℝ S))) := by
    refine cont.continuousAt.eventually_mem ?_
    simp only [AffineMap.lineMap_apply_zero]
    exact isOpen_interior.mem_nhds ho'
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 nb
  have h1 := interior_subset (hb (y := -(ε / 2)) (by rw [dist_zero_right, norm_neg, Real.norm_of_nonneg (by linarith)]; linarith))
  have h2 := hull _ h1
  have h3 : ((AffineMap.lineMap o' y' (-(ε / 2)) : affineSpan ℝ (convexHull ℝ S)) : Fin d → ℝ) = AffineMap.lineMap o y (-(ε / 2)) := by
    rw [← e]; simp [AffineMap.lineMap_apply, y']
  rw [h3, AffineMap.apply_lineMap, h0, AffineMap.lineMap_apply] at h2
  simp only [vsub_eq_sub, sub_zero, smul_eq_mul, vadd_eq_add, add_zero] at h2
  have := hg y hy
  nlinarith

/-- the zeros of a form on the vertices of a polygon are in one side -/
theorem IsGon.zeros {d n : ℕ} {A : ZMod n → Fin d → ℝ} (hA : IsGon A) (g : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (hg : ∀ i, 0 ≤ g (A i)) (hne : ∃ i, g (A i) ≠ 0) :
    ∃ t : ZMod n, ∀ i, g (A i) = 0 → i = t - 1 ∨ i = t := by
  obtain ⟨n1, n2⟩ := small_ne hA.three
  by_cases hz : ∃ i, g (A i) = 0
  swap
  · exact ⟨0, fun i hi => absurd ⟨i, hi⟩ hz⟩
  obtain ⟨i, hi⟩ := hz
  obtain ⟨f, hf⟩ := hA.side i
  obtain ⟨f', hf'⟩ := hA.side (i + 1)
  have fi : f (A i) = 0 := (hf i).2.2 (.inr rfl)
  have fi' : f' (A i) = 0 := (hf' i).2.2 (.inl (by ring))
  have fm : f (A (i - 1)) = 0 := (hf _).2.2 (.inl rfl)
  have fp : f' (A (i + 1)) = 0 := (hf' _).2.2 (.inr rfl)
  have fp0 : 0 < f (A (i + 1)) := lt_of_le_of_ne (hf _).1 fun h => by
    rcases (hf _).2.1 h.symm with h | h
    · exact n2 (by linear_combination h)
    · exact n1 (by linear_combination h)
  have fm0 : 0 < f' (A (i - 1)) := lt_of_le_of_ne (hf' _).1 fun h => by
    rcases (hf' _).2.1 h.symm with h | h
    · exact n1 (by linear_combination -h)
    · exact n2 (by linear_combination -h)
  -- the two vectors at `A i` are a basis of the plane
  have lin : ∀ (h : (Fin d → ℝ) →ᵃ[ℝ] ℝ) (y : Fin d → ℝ), h.linear (y - A i) = h y - h (A i) := fun h y => by
    have := h.linear_apply_vsub y (A i); simpa using this
  have li : LinearIndependent ℝ ![A (i - 1) - A i, A (i + 1) - A i] := by
    rw [LinearIndependent.pair_iff]
    intro s t h
    have h1 := congrArg f.linear h
    have h2 := congrArg f'.linear h
    rw [map_add, map_smul, map_smul, lin, lin, fi, fm, map_zero, smul_eq_mul, smul_eq_mul] at h1
    rw [map_add, map_smul, map_smul, lin, lin, fi', fp, map_zero, smul_eq_mul, smul_eq_mul] at h2
    constructor
    · have : s * f' (A (i - 1)) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right fm0.ne'
    · have : t * f (A (i + 1)) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right fp0.ne'
  have sp : Submodule.span ℝ {A (i - 1) - A i, A (i + 1) - A i} = vectorSpan ℝ (Set.range A) := by
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rw [Submodule.span_le]
      rintro _ (rfl | rfl) <;> exact vsub_mem_vectorSpan ℝ ⟨_, rfl⟩ ⟨_, rfl⟩
    · rw [hA.plane]
      have := finrank_span_eq_card li
      rw [Fintype.card_fin, Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.singleton_union] at this
      exact this.ge
  have co : ∀ k, ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ g (A k) = x * g (A (i - 1)) + y * g (A (i + 1)) ∧ f' (A k) = x * f' (A (i - 1)) ∧ f (A k) = y * f (A (i + 1)) := fun k => by
    have hm : A k - A i ∈ vectorSpan ℝ (Set.range A) := vsub_mem_vectorSpan ℝ ⟨_, rfl⟩ ⟨_, rfl⟩
    rw [← sp, Submodule.mem_span_pair] at hm
    obtain ⟨x, y, h⟩ := hm
    have e : ∀ h' : (Fin d → ℝ) →ᵃ[ℝ] ℝ, h' (A i) = 0 → h' (A k) = x * h' (A (i - 1)) + y * h' (A (i + 1)) := fun h' h0 => by
      have := congrArg h'.linear h
      rw [map_add, map_smul, map_smul, lin, lin, lin, h0, smul_eq_mul, smul_eq_mul] at this
      linarith
    have e1 := e f fi
    have e2 := e f' fi'
    rw [fm, mul_zero, zero_add] at e1
    rw [fp, mul_zero, add_zero] at e2
    exact ⟨x, y, nonneg_of_mul_nonneg_left (e2 ▸ (hf' k).1) fm0, nonneg_of_mul_nonneg_left (e1 ▸ (hf k).1) fp0, e g hi, e2, e1⟩
  rcases (hg (i - 1)).eq_or_lt with hp | hp
  · rcases (hg (i + 1)).eq_or_lt with hq | hq
    · obtain ⟨k, hk⟩ := hne
      obtain ⟨x, y, -, -, h, -⟩ := co k
      exact absurd (by rw [h, ← hp, ← hq]; ring) hk
    · refine ⟨i, fun k hk => ?_⟩
      obtain ⟨x, y, -, -, h, -, h'⟩ := co k
      rw [hk, ← hp, mul_zero, zero_add] at h
      have : y = 0 := (mul_eq_zero.1 h.symm).resolve_right hq.ne'
      exact (hf k).2.1 (by rw [h', this, zero_mul])
  · refine ⟨i + 1, fun k hk => ?_⟩
    obtain ⟨x, y, hx, hy, h, h', -⟩ := co k
    have h1 := mul_nonneg hx hp.le
    have h2 := mul_nonneg hy (hg (i + 1))
    have : x = 0 := (mul_eq_zero.1 (by linarith : x * g (A (i - 1)) = 0)).resolve_right hp.ne'
    exact (hf' k).2.1 (by rw [h', this, zero_mul])

/-- the form of a side, with the value 1 at the interior point -/
theorem IsGon.form {d n : ℕ} {A : ZMod n → Fin d → ℝ} (hA : IsGon A) {o : Fin d → ℝ} (ho : o ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range A))) (t : ZMod n) :
    ∃ f : (Fin d → ℝ) →ᵃ[ℝ] ℝ, f o = 1 ∧ ∀ i, 0 ≤ f (A i) ∧ (f (A i) = 0 ↔ i = t - 1 ∨ i = t) := by
  obtain ⟨n1, n2⟩ := small_ne hA.three
  obtain ⟨f, hf⟩ := hA.side t
  have h0 : 0 ≤ f o := convexHull_min (t := {z | 0 ≤ f z}) (by rintro _ ⟨i, rfl⟩; exact (hf i).1) ((convex_Ici (0 : ℝ)).affine_preimage f) (intrinsicInterior_subset ho)
  have h1 : 0 < f o := lt_of_le_of_ne h0 fun h => by
    have := zero_of_interior ho f (by rintro _ ⟨i, rfl⟩; exact (hf i).1) h.symm (A (t + 1)) ⟨_, rfl⟩
    rcases (hf _).2.1 this with h | h
    · exact n2 (by linear_combination h)
    · exact n1 (by linear_combination h)
  refine ⟨(f o)⁻¹ • f, by simp [h1.ne'], fun i => ?_⟩
  rw [AffineMap.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact ⟨mul_nonneg (inv_nonneg.2 h0) (hf i).1, by rw [mul_eq_zero, or_iff_right (inv_ne_zero h1.ne'), (hf i).2]⟩

/-- The facets of the free sum of two polygons in complementary planes of `ℝ⁴` with a common interior point are the tetrahedra `conv(e ∪ f)`, and they form a square grid on a torus. -/
theorem free_sum_facets_general {n m : ℕ} {A : ZMod n → Fin 4 → ℝ} {B : ZMod m → Fin 4 → ℝ} (hA : IsGon A) (hB : IsGon B)
    (hc : IsCompl (vectorSpan ℝ (Set.range A)) (vectorSpan ℝ (Set.range B))) {o : Fin 4 → ℝ}
    (oA : o ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range A))) (oB : o ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range B))) :
    PU6.IsPolytope (Sum.elim A B) ∧
    (∀ Z : Set (ZMod n ⊕ ZMod m), PT4Fin.IsFacet (Sum.elim A B) Z ↔ ∃ t r, Z = cellOf t r) ∧
    Function.Injective (fun c : ZMod n × ZMod m => cellOf c.1 c.2) ∧
    (∀ (t : ZMod n) (r : ZMod m), AffineIndependent ℝ ![A (t - 1), A t, B (r - 1), B r]) ∧
    ∀ c c' : ZMod n × ZMod m, c ≠ c' → ((cellOf c.1 c.2 ∩ cellOf c'.1 c'.2).ncard = 3 ↔
      (c.1 = c'.1 ∧ (c'.2 = c.2 + 1 ∨ c.2 = c'.2 + 1)) ∨ (c.2 = c'.2 ∧ (c'.1 = c.1 + 1 ∨ c.1 = c'.1 + 1))) := by
  classical
  obtain ⟨n1, n2⟩ := small_ne hA.three
  obtain ⟨m1, m2⟩ := small_ne hB.three
  have : NeZero n := ⟨by have := hA.three; omega⟩
  have : NeZero m := ⟨by have := hB.three; omega⟩
  have ml : ∀ (t : ZMod n) (r : ZMod m) i, (.inl i : ZMod n ⊕ ZMod m) ∈ cellOf t r ↔ i = t - 1 ∨ i = t := fun t r i => by simp [cellOf]
  have mr : ∀ (t : ZMod n) (r : ZMod m) j, (.inr j : ZMod n ⊕ ZMod m) ∈ cellOf t r ↔ j = r - 1 ∨ j = r := fun t r j => by simp [cellOf]
  have two : ∀ {n : ℕ}, (2 : ZMod n) ≠ 0 → ∀ t t' : ZMod n, (t - 1 = t' - 1 ∨ t - 1 = t') → (t = t' - 1 ∨ t = t') → t = t' := fun n2 t t' h h' => by
    rcases h' with h' | h'
    · rcases h with h | h
      · linear_combination h
      · exact absurd (by linear_combination h' - h) n2
    · exact h'
  have sub : ∀ (t : ZMod n) (r : ZMod m) t' r', cellOf t r ⊆ cellOf t' r' → t = t' ∧ r = r' := fun t r t' r' h =>
    ⟨two n2 _ _ ((ml _ r' _).1 (h ((ml t r _).2 (.inl rfl)))) ((ml _ r' _).1 (h ((ml t r _).2 (.inr rfl)))),
      two m2 _ _ ((mr t' _ _).1 (h ((mr t r _).2 (.inl rfl)))) ((mr t' _ _).1 (h ((mr t r _).2 (.inr rfl))))⟩
  have dirA : ∀ i, A i - o ∈ vectorSpan ℝ (Set.range A) := fun i => by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ ⟨i, rfl⟩) (convexHull_subset_affineSpan _ (intrinsicInterior_subset oA))
  have dirB : ∀ i, B i - o ∈ vectorSpan ℝ (Set.range B) := fun i => by
    rw [← direction_affineSpan]
    exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ ⟨i, rfl⟩) (convexHull_subset_affineSpan _ (intrinsicInterior_subset oB))
  have lin : ∀ (h : (Fin 4 → ℝ) →ᵃ[ℝ] ℝ) (y : Fin 4 → ℝ), h.linear (y - o) = h y - h o := fun h y => by
    have := h.linear_apply_vsub y o; simpa using this
  -- the form of a cell
  have cell : ∀ (t : ZMod n) (r : ZMod m), ∃ g : Dual ℝ (Eh 4), (∀ i, 0 ≤ g (1, Sum.elim A B i)) ∧ ∀ i, g (1, Sum.elim A B i) = 0 ↔ i ∈ cellOf t r := fun t r => by
    obtain ⟨f, f1, hf⟩ := hA.form oA t
    obtain ⟨h, h1, hh⟩ := hB.form oB r
    let ψ : (Fin 4 → ℝ) →ₗ[ℝ] ℝ := LinearMap.ofIsCompl hc (f.linear.comp (Submodule.subtype _)) (h.linear.comp (Submodule.subtype _))
    have pA : ∀ i, ψ (A i - o) = f (A i) - 1 := fun i => by
      have : ψ ((⟨A i - o, dirA i⟩ : vectorSpan ℝ (Set.range A)) : Fin 4 → ℝ) = _ := LinearMap.ofIsCompl_apply_left hc _
      rw [← f1, ← lin]; exact this
    have pB : ∀ i, ψ (B i - o) = h (B i) - 1 := fun i => by
      have : ψ ((⟨B i - o, dirB i⟩ : vectorSpan ℝ (Set.range B)) : Fin 4 → ℝ) = _ := LinearMap.ofIsCompl_apply_right hc _
      rw [← h1, ← lin]; exact this
    let g : Dual ℝ (Eh 4) := (1 - ψ o) • LinearMap.fst ℝ ℝ (Fin 4 → ℝ) + ψ.comp (LinearMap.snd ℝ ℝ (Fin 4 → ℝ))
    have gv : ∀ y, g (1, y) = 1 + ψ (y - o) := fun y => by
      rw [map_sub]; simp only [g, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply, LinearMap.comp_apply, LinearMap.snd_apply, smul_eq_mul]; ring
    have gA : ∀ i, g (1, A i) = f (A i) := fun i => by rw [gv, pA]; ring
    have gB : ∀ i, g (1, B i) = h (B i) := fun i => by rw [gv, pB]; ring
    refine ⟨g, ?_, ?_⟩
    · rintro (i | j)
      · exact (gA i).symm ▸ (hf i).1
      · exact (gB j).symm ▸ (hh j).1
    · rintro (i | j)
      · rw [ml]; show g (1, A i) = 0 ↔ _; rw [gA]; exact (hf i).2
      · rw [mr]; show g (1, B j) = 0 ↔ _; rw [gB]; exact (hh j).2
  have face : ∀ (t : ZMod n) (r : ZMod m), PU6.IsFace (Sum.elim A B) (cellOf t r) := fun t r => by
    obtain ⟨g, h1, h2⟩ := cell t r
    exact (face_iff _ _).2 ⟨g, h1, by ext i; exact (h2 i).symm⟩
  have cover : ∀ Z, PU6.IsFace (Sum.elim A B) Z → Z ≠ Set.univ → ∃ t r, Z ⊆ cellOf t r := by
    intro Z hZ hne
    obtain ⟨f, h1, rfl⟩ := (face_iff _ _).1 hZ
    let g : (Fin 4 → ℝ) →ᵃ[ℝ] ℝ := (f.comp (LinearMap.inr ℝ ℝ (Fin 4 → ℝ))).toAffineMap + AffineMap.const ℝ (Fin 4 → ℝ) (f (1, 0))
    have gv : ∀ y, g y = f (1, y) := fun y => by
      have : ((1, y) : Eh 4) = (0, y) + (1, 0) := by simp
      rw [this, map_add]; rfl
    have gA : ∀ i, 0 ≤ g (A i) := fun i => by rw [gv]; exact h1 (.inl i)
    have gB : ∀ i, 0 ≤ g (B i) := fun i => by rw [gv]; exact h1 (.inr i)
    have go : g o ≠ 0 := fun h0 => hne <| Set.eq_univ_of_forall <| by
      rintro (i | j)
      · show f (1, A i) = 0; rw [← gv]; exact zero_of_interior oA g (by rintro _ ⟨i, rfl⟩; exact gA i) h0 _ ⟨i, rfl⟩
      · show f (1, B j) = 0; rw [← gv]; exact zero_of_interior oB g (by rintro _ ⟨i, rfl⟩; exact gB i) h0 _ ⟨j, rfl⟩
    have neX : ∀ {k : ℕ} (X : ZMod k → Fin 4 → ℝ), o ∈ intrinsicInterior ℝ (convexHull ℝ (Set.range X)) → ∃ i, g (X i) ≠ 0 := fun X oX => by
      by_contra hc
      push Not at hc
      have cv : Convex ℝ {z | g z = 0} := (convex_singleton (0 : ℝ)).affine_preimage g
      exact go (convexHull_min (by rintro _ ⟨i, rfl⟩; exact hc i) cv (intrinsicInterior_subset oX))
    obtain ⟨t, ht⟩ := hA.zeros g gA (neX A oA)
    obtain ⟨r, hr⟩ := hB.zeros g gB (neX B oB)
    refine ⟨t, r, ?_⟩
    rintro (i | j) h
    · exact (ml _ _ _).2 (ht i (by rw [gv]; exact h))
    · exact (mr _ _ _).2 (hr j (by rw [gv]; exact h))
  have nu : ∀ (t : ZMod n) (r : ZMod m), cellOf t r ≠ Set.univ := fun t r h => by
    rcases (ml t r (t + 1)).1 (h ▸ Set.mem_univ _) with e | e
    · exact n2 (by linear_combination e)
    · exact n1 (by linear_combination e)
  refine ⟨⟨?_, ?_⟩, fun Z => ⟨fun h => ?_, ?_⟩, fun c c' h => ?_, fun t r => ?_, fun c c' hcc => ?_⟩
  · -- the points span
    have ne : (affineSpan ℝ (Set.range (Sum.elim A B)) : Set (Fin 4 → ℝ)).Nonempty := ⟨A 0, subset_affineSpan ℝ _ ⟨.inl 0, rfl⟩⟩
    rw [← AffineSubspace.direction_eq_top_iff_of_nonempty ne, direction_affineSpan, eq_top_iff, ← hc.sup_eq_top]
    exact sup_le (vectorSpan_mono ℝ (by rintro _ ⟨i, rfl⟩; exact ⟨.inl i, rfl⟩)) (vectorSpan_mono ℝ (by rintro _ ⟨i, rfl⟩; exact ⟨.inr i, rfl⟩))
  · -- each point is a vertex
    choose g g1 g2 using cell
    refine convexIndependent_of_faces _ ?_
    rintro (i | j)
    · refine (face_iff _ _).2 ⟨∑ r : ZMod m, (g i r + g (i + 1) r), fun k => ?_, ?_⟩
      · rw [LinearMap.sum_apply]; exact Finset.sum_nonneg fun r _ => add_nonneg (g1 _ _ _) (g1 _ _ _)
      · ext k
        rw [Set.mem_singleton_iff, Set.mem_ofPred_eq, LinearMap.sum_apply]
        simp only [LinearMap.add_apply]
        rw [Finset.sum_eq_zero_iff_of_nonneg fun r _ => add_nonneg (g1 _ _ _) (g1 _ _ _)]
        constructor
        · rintro rfl r -
          rw [(g2 _ _ _).2 ((ml _ _ _).2 (.inr rfl)), (g2 _ _ _).2 ((ml _ _ _).2 (.inl (by ring))), add_zero]
        · intro h
          have h' : ∀ r, k ∈ cellOf i r ∧ k ∈ cellOf (i + 1) r := fun r => by
            have := h r (Finset.mem_univ _)
            have a1 := g1 i r k
            have a2 := g1 (i + 1) r k
            exact ⟨(g2 _ _ _).1 (by linarith), (g2 _ _ _).1 (by linarith)⟩
          rcases k with k | k
          · have a1 := (ml _ _ _).1 (h' 0).1
            have a2 := (ml _ _ _).1 (h' 0).2
            congr 1
            rcases a1 with a1 | a1
            · rcases a2 with a2 | a2
              · rw [a2]; ring
              · exact absurd (by linear_combination a1 - a2) n2
            · exact a1
          · have a1 := (mr _ _ _).1 (h' (k - 1)).1
            rcases a1 with a1 | a1
            · exact absurd (by linear_combination a1) m2
            · exact absurd (by linear_combination a1) m1
    · refine (face_iff _ _).2 ⟨∑ t : ZMod n, (g t j + g t (j + 1)), fun k => ?_, ?_⟩
      · rw [LinearMap.sum_apply]; exact Finset.sum_nonneg fun r _ => add_nonneg (g1 _ _ _) (g1 _ _ _)
      · ext k
        rw [Set.mem_singleton_iff, Set.mem_ofPred_eq, LinearMap.sum_apply]
        simp only [LinearMap.add_apply]
        rw [Finset.sum_eq_zero_iff_of_nonneg fun r _ => add_nonneg (g1 _ _ _) (g1 _ _ _)]
        constructor
        · rintro rfl r -
          rw [(g2 _ _ _).2 ((mr _ _ _).2 (.inr rfl)), (g2 _ _ _).2 ((mr _ _ _).2 (.inl (by ring))), add_zero]
        · intro h
          have h' : ∀ t, k ∈ cellOf t j ∧ k ∈ cellOf t (j + 1) := fun t => by
            have := h t (Finset.mem_univ _)
            have a1 := g1 t j k
            have a2 := g1 t (j + 1) k
            exact ⟨(g2 _ _ _).1 (by linarith), (g2 _ _ _).1 (by linarith)⟩
          rcases k with k | k
          · have a1 := (ml _ _ _).1 (h' (k - 1)).1
            rcases a1 with a1 | a1
            · exact absurd (by linear_combination a1) n2
            · exact absurd (by linear_combination a1) n1
          · have a1 := (mr _ _ _).1 (h' 0).1
            have a2 := (mr _ _ _).1 (h' 0).2
            congr 1
            rcases a1 with a1 | a1
            · rcases a2 with a2 | a2
              · rw [a2]; ring
              · exact absurd (by linear_combination a1 - a2) m2
            · exact a1
  · obtain ⟨t, r, hs⟩ := cover Z h.1 h.2.1
    exact ⟨t, r, ((h.2.2 _ (face t r) hs).resolve_right (nu t r)).symm⟩
  · rintro ⟨t, r, rfl⟩
    refine ⟨face t r, nu t r, fun Z' hZ' hs => ?_⟩
    by_cases hu : Z' = Set.univ
    · exact .inr hu
    · obtain ⟨t', r', h'⟩ := cover Z' hZ' hu
      obtain ⟨rfl, rfl⟩ := sub _ _ _ _ (hs.trans h')
      exact .inl (Set.Subset.antisymm h' hs)
  · obtain ⟨h1, h2⟩ := sub _ _ _ _ (le_of_eq h)
    exact Prod.ext h1 h2
  · -- independence, by the forms of the neighbouring cells
    rw [affineIndependent_iff]
    intro s w h0 h1
    set c : Fin 4 → ℝ := fun e => if e ∈ s then w e else 0
    set q : Fin 4 → Fin 4 → ℝ := ![A (t - 1), A t, B (r - 1), B r]
    have key : ∀ g : Dual ℝ (Eh 4), ∑ e, c e * g (1, q e) = 0 := fun g => by
      have e1 : ∑ e ∈ s, w e • ((1, q e) : Eh 4) = 0 := by
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_sum]; simpa using h0
        · rw [Prod.snd_sum]; simpa using h1
      have := congrArg g e1
      rw [map_sum, map_zero] at this
      simp only [map_smul, smul_eq_mul] at this
      rw [← this]
      simp only [c, ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
    have use : ∀ (t' : ZMod n) (r' : ZMod m) (e : Fin 4) (nm : Fin 4 → ZMod n ⊕ ZMod m), (∀ e, q e = Sum.elim A B (nm e)) → (∀ e', e' ≠ e → nm e' ∈ cellOf t' r') →
        nm e ∉ cellOf t' r' → c e = 0 := fun t' r' e nm hq hin hout => by
      obtain ⟨g, -, g2⟩ := cell t' r'
      have := key g
      rw [Finset.sum_eq_single e (fun e' _ he' => by rw [hq, (g2 _).2 (hin e' he'), mul_zero]) (fun h => absurd (Finset.mem_univ _) h)] at this
      exact (mul_eq_zero.1 this).resolve_right fun h => hout ((g2 _).1 (by rw [← hq]; exact h))
    let nm : Fin 4 → ZMod n ⊕ ZMod m := ![.inl (t - 1), .inl t, .inr (r - 1), .inr r]
    have hq : ∀ e, q e = Sum.elim A B (nm e) := fun e => by fin_cases e <;> rfl
    have c0 : c 0 = 0 := use (t + 1) r 0 nm hq (fun e he => by fin_cases e <;> simp [nm, ml, mr] at he ⊢) fun h => by
      rcases (ml _ _ _).1 h with h | h
      · exact n1 (by linear_combination -h)
      · exact n2 (by linear_combination -h)
    have c1 : c 1 = 0 := use (t - 1) r 1 nm hq (fun e he => by fin_cases e <;> simp [nm, ml, mr] at he ⊢) fun h => by
      rcases (ml _ _ _).1 h with h | h
      · exact n2 (by linear_combination h)
      · exact n1 (by linear_combination h)
    have c2 : c 2 = 0 := use t (r + 1) 2 nm hq (fun e he => by fin_cases e <;> simp [nm, ml, mr] at he ⊢) fun h => by
      rcases (mr _ _ _).1 h with h | h
      · exact m1 (by linear_combination -h)
      · exact m2 (by linear_combination -h)
    have c3 : c 3 = 0 := use t (r - 1) 3 nm hq (fun e he => by fin_cases e <;> simp [nm, ml, mr] at he ⊢) fun h => by
      rcases (mr _ _ _).1 h with h | h
      · exact m2 (by linear_combination h)
      · exact m1 (by linear_combination h)
    intro e he
    have : c e = w e := ite_eq_left he
    rw [← this]
    fin_cases e
    exacts [c0, c1, c2, c3]
  · -- common triangles
    obtain ⟨t, r⟩ := c
    obtain ⟨t', r'⟩ := c'
    -- the common ends of two sides
    have com : ∀ {n : ℕ}, (1 : ZMod n) ≠ 0 → (2 : ZMod n) ≠ 0 → ∀ t t' : ZMod n, ∃ F : Finset (ZMod n), (∀ i, i ∈ F ↔ (i = t - 1 ∨ i = t) ∧ (i = t' - 1 ∨ i = t')) ∧
        (t = t' → F.card = 2) ∧ (t ≠ t' → (F.card = 1 ↔ (t' = t + 1 ∨ t = t' + 1)) ∧ F.card ≤ 1) := by
      intro n n1 n2 t t'
      refine ⟨({t - 1, t} : Finset (ZMod n)) ∩ {t' - 1, t'}, fun i => by simp, ?_, fun h => ?_⟩
      · rintro rfl
        rw [Finset.inter_self, Finset.card_pair]
        intro h; exact n1 (by linear_combination -h)
      · have le1 : (({t - 1, t} : Finset (ZMod n)) ∩ {t' - 1, t'}).card ≤ 1 := by
          rw [Finset.card_le_one]
          intro a ha b hb
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha hb
          obtain ⟨a1, a2⟩ := ha
          obtain ⟨b1, b2⟩ := hb
          rcases a1 with rfl | rfl <;> rcases b1 with rfl | rfl
          · rfl
          · exact absurd (two n2 _ _ a2 b2) h
          · exact absurd (two n2 _ _ b2 a2) h
          · rfl
        refine ⟨?_, le1⟩
        constructor
        · intro hc
          obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc
          have ha' : a ∈ (({t - 1, t} : Finset (ZMod n)) ∩ {t' - 1, t'}) := by rw [ha]; exact Finset.mem_singleton_self a
          simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton] at ha'
          obtain ⟨a1, a2⟩ := ha'
          rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2
          · exact absurd (by linear_combination a2 - a1) h
          · right; linear_combination a2 - a1
          · left; linear_combination a1 - a2
          · exact absurd (a1.symm.trans a2) h
        · intro hc
          refine le_antisymm le1 (Finset.card_pos.2 ?_)
          rcases hc with hc | hc
          · exact ⟨t, by simp [hc]⟩
          · exact ⟨t', by simp [hc]⟩
    obtain ⟨F, F1, F2, F3⟩ := com n1 n2 t t'
    obtain ⟨G, G1, G2, G3⟩ := com m1 m2 r r'
    have e : cellOf t r ∩ cellOf t' r' = ((F.disjSum G : Finset (ZMod n ⊕ ZMod m)) : Set (ZMod n ⊕ ZMod m)) := by
      ext (i | j)
      · rw [Set.mem_inter_iff, ml, ml, Finset.mem_coe, Finset.inl_mem_disjSum, F1]
      · rw [Set.mem_inter_iff, mr, mr, Finset.mem_coe, Finset.inr_mem_disjSum, G1]
    show (cellOf t r ∩ cellOf t' r').ncard = 3 ↔ (t = t' ∧ (r' = r + 1 ∨ r = r' + 1)) ∨ (r = r' ∧ (t' = t + 1 ∨ t = t' + 1))
    rw [e, Set.ncard_coe_finset, Finset.card_disjSum]
    by_cases ht : t = t'
    · have hr : r ≠ r' := fun h => hcc (Prod.ext ht h)
      rw [F2 ht, ← (G3 hr).1]
      constructor
      · intro h; exact .inl ⟨ht, by omega⟩
      · rintro (⟨-, h⟩ | ⟨h, -⟩)
        · omega
        · exact absurd h hr
    · by_cases hr : r = r'
      · rw [G2 hr, ← (F3 ht).1]
        constructor
        · intro h; exact .inr ⟨hr, by omega⟩
        · rintro (⟨h, -⟩ | ⟨-, h⟩)
          · exact absurd h ht
          · omega
      · have h1 := (F3 ht).2
        have h2 := (G3 hr).2
        constructor
        · intro h; omega
        · rintro (⟨h, -⟩ | ⟨h, -⟩)
          · exact absurd h ht
          · exact absurd h hr

end UniquePolytopes.Text
#print axioms UniquePolytopes.Text.free_sum_facets_general
