/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Solution
public import Library.LinkedCaps.Main
public import Library.Caps.CountCore

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

set_option linter.unusedSectionVars false

/-!
# Projectively unique polytopes that are not pyramids, in each dimension `d >= 4`

HAND PROOF. Vectors: a `d`-polytope with vertices `p_i` is given by `x_i = (1, p_i)` in a space `E` of dimension `d + 1`, and positive factors do not matter.
SPLITTING. Let `x` be such a family and `v` a name. The split family in `E x R` has `(x_v, 1)` and `(x_v, -1)` in place of `x_v`, and `(x_u, 0)` for `u /= v`. It is a polytope with one
dimension and one vertex more (`HPoly_spl`), and it is not a pyramid if `x` is not (`Np_spl`: the vectors without any one of them span).
RIGID VERTEX (`Rig x v`). If a linear map `f` satisfies `f(x_v) in R x_v` and `f(x_u) = r_u x_u + c_u x_v` for all `u /= v`, then all `r_u` are equal.
(1) `rig_of_far`. `v` is rigid if there is a vertex `w /= v` such that no proper face contains `v` and `w`. Let `L` be a form with `L(x_v) = 0` that is positive at the other vertices,
and `H = L o (f - r_w)^2`. Then `H(x_u) = (r_u - r_w)^2 L(x_u) >= 0` and `H(x_v) = H(x_w) = 0`. So `H = 0` at all vertices, and `r_u = r_w`.
(2) `HPU_spl`. If `x` is projectively unique and `v` is rigid, then the split family is projectively unique. Let `x'` be a realization in `F`, with `a, b` for the two new vertices. For a form
`H >= 0` on `x` the forms `H - H(x_v) t` and `H + H(x_v) t` are `>= 0` on the split family and are 0 at the first, or the second, new vertex. So `F/a`, with `b` in the place of `v`, and
`F/b`, with `a` in the place of `v`, are realizations of `x`: there are linear bijections `g : E -> F/a` and `h : E -> F/b` with `x'_u = k_u g(x_u)` and `x'_u = m_u h(x_u)`. Let `s` be a linear
section of `F -> F/a`. The map `f = h^(-1) o (F -> F/b) o s o g` satisfies the assumption of `Rig` with `r_u = m_u / k_u`. So `m_u / k_u = q` for all `u /= v`. Then a multiple of `a` that depends
linearly on `y` corrects `s o g` to a linear map `G0 : E -> F` with `G0(x_u) = x'_u / k_u` and `G0(x_v) = b / k_v + (q / m_v) a`. The map `G(y, t) = G0(y) + t ((q / m_v) a - b / k_v)` takes
the split family to positive multiples of `x'`, and it is injective.
(3) `Rig_spl`. If `x` is not a pyramid and `v` is rigid, then the first new vertex is rigid in the split family: the quotient by it is `x` with `2 x_v` for the other new vertex, so (Rig x v) gives
one factor for all `u /= v`; these vectors span `E`, so the factor at `x_v` is the same. So the splitting can be repeated.
(4) THE START. In `P_{n,T}` no proper face contains `v_0` and `v_2` (`far`). Let `H >= 0` on the vertices with `H(v_0) = H(v_2) = 0`. The recurrence gives `v_3 + (1 + 2c) v_1 = v_0 + (1 + 2c) v_2`
(sums of the vectors `(1, .)`), so `H(v_1) = 0`, and `H` is 0 on the plane of the first polygon. In particular it is 0 at the centre, so the values at the vertices `u_r` of the second polygon sum to 0. They
are `>= 0`, so all are 0. No vertex can be left out of a spanning set (`np`). With `N = 8n + |T|` (Theorem 3.4) and `d - 4` splittings we get each number of vertices `N >= 384 + (d - 4)`.

PRINTED TEXT.
Proposition 7.1:
Let $d\ge4$.
(a) For each $N\ge384+(d-4)$ there is a projectively unique $d$-polytope with exactly $N$ vertices that is not a pyramid. Hence there are infinitely many combinatorial types of such polytopes.
(b) Let $\varepsilon>0$. For all sufficiently large $N$ there are at least $N^{(1-\varepsilon)N}$ projectively unique $d$-polytopes with exactly $N$ vertices that are not pyramids, no two of them combinatorially equivalent.

STATEMENTS.
* `non_pyramids` : the first sentence of part (a).
* `non_pyramids_infinite` : the second sentence of part (a).
The definitions are those of `UniquePolytopes.Challenge`. `IsPyramid` says that a facet contains all vertices except one.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed statement.
* `non_pyramids` : SAME, for the first sentence of part (a). STRONGER than the first sentence of Theorem 1.1.
* `non_pyramids_infinite` : SAME, for the second sentence of part (a). STRONGER than the second sentence of Theorem 1.1.
-/

namespace UniquePolytopes.Strength.Split

open Module PU6

/-! ### 1. The splitting of a vertex, in homogeneous form -/

section split

variable {ι E : Type} [AddCommGroup E] [Module ℝ E]

/-- the vertex `v` is replaced by two vertices `(x v, 1)` and `(x v, -1)`; all other vertices stay in the hyperplane `t = 0` -/
def spl [DecidableEq ι] (x : ι → E) (v : ι) : Option ι → E × ℝ
  | none => (x v, -1)
  | some i => (x i, if i = v then 1 else 0)

/-- `v` is rigid in `x`: a linear map that is, modulo `x v`, a multiplication on each of the other vectors, is one multiplication -/
def Rig (x : ι → E) (v : ι) : Prop :=
  ∀ (φ : E →ₗ[ℝ] E) (r : ι → ℝ), (∃ c : ℝ, φ (x v) = c • x v) → (∀ u, u ≠ v → ∃ c : ℝ, φ (x u) = r u • x u + c • x v) →
    ∀ u u', u ≠ v → u' ≠ v → r u = r u'

/-- `x` is not a pyramid: the vectors without any one of them span -/
def Np (x : ι → E) : Prop := ∀ i, Submodule.span ℝ (x '' {j | j ≠ i}) = ⊤

/-- no proper face contains both `v` and `w` -/
theorem rig_of_far {x : ι → E} (h : HPoly x) {v w : ι} (hw : w ≠ v)
    (far : ∀ H : Dual ℝ E, (∀ i, 0 ≤ H (x i)) → H (x v) = 0 → H (x w) = 0 → ∀ i, H (x i) = 0) : Rig x v := by
  obtain ⟨-, -, h3⟩ := h
  obtain ⟨L, l0, l1⟩ := h3 v
  intro φ r ⟨cv, hv⟩ hu
  have key : ∀ u, u ≠ v → r u = r w := by
    choose! c hc using hu
    let ψ : E →ₗ[ℝ] E := φ - r w • LinearMap.id
    have pv : ψ (x v) = (cv - r w) • x v := by simp [ψ, hv, sub_smul]
    have pu : ∀ u, u ≠ v → ψ (x u) = (r u - r w) • x u + c u • x v := fun u h => by
      simp only [ψ, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, hc u h]; module
    let H : Dual ℝ E := L ∘ₗ ψ ∘ₗ ψ
    have Hv : H (x v) = 0 := by simp [H, pv, l0]
    have Hu : ∀ u, u ≠ v → H (x u) = (r u - r w) ^ 2 * L (x u) := fun u h => by
      simp only [H, LinearMap.comp_apply, pu u h, map_add, map_smul, pv, l0, smul_eq_mul, mul_zero, add_zero]; ring
    intro u hu
    have := far H (fun i => by
      by_cases hi : i = v
      · rw [hi, Hv]
      · rw [Hu i hi]; exact mul_nonneg (sq_nonneg _) (l1 i hi).le) Hv (by rw [Hu w hw]; ring) u
    rw [Hu u hu] at this
    have := (mul_eq_zero.1 this).resolve_right (l1 u hu).ne'
    exact sub_eq_zero.1 (pow_eq_zero_iff (two_ne_zero)|>.1 this)
  intro u u' h h'
  rw [key u h, key u' h']

variable [DecidableEq ι]

theorem spl_some_ne (x : ι → E) {v i : ι} (h : i ≠ v) : spl x v (some i) = (x i, 0) := by simp [spl, h]
theorem spl_some (x : ι → E) (v : ι) : spl x v (some v) = (x v, 1) := by simp [spl]
theorem spl_none (x : ι → E) (v : ι) : spl x v none = (x v, -1) := rfl

theorem HPoly_spl {x : ι → E} (h : HPoly x) (v : ι) : HPoly (spl x v) := by
  obtain ⟨h1, ⟨l, h2⟩, h3⟩ := h
  refine ⟨?_, ⟨l ∘ₗ LinearMap.fst ℝ E ℝ, ?_⟩, ?_⟩
  · set S := Submodule.span ℝ (Set.range (spl x v))
    have m : ∀ i, spl x v i ∈ S := fun i => Submodule.subset_span ⟨i, rfl⟩
    have a1 : ((0, 1) : E × ℝ) ∈ S := by
      have := S.smul_mem (1 / 2 : ℝ) (S.sub_mem (m (some v)) (m none))
      rw [spl_some, spl_none] at this
      convert this using 1
      ext <;> norm_num
    have a2 : ∀ i, ((x i, 0) : E × ℝ) ∈ S := fun i => by
      by_cases hi : i = v
      · have := S.sub_mem (m (some v)) a1
        rw [spl_some] at this
        rw [hi]; simpa using this
      · rw [← spl_some_ne x hi]; exact m _
    rw [eq_top_iff]
    rintro ⟨y, t⟩ -
    have a3 : ((y, 0) : E × ℝ) ∈ S := by
      have hy : y ∈ Submodule.span ℝ (Set.range x) := by rw [h1]; trivial
      have : Submodule.span ℝ (Set.range x) ≤ S.comap (LinearMap.inl ℝ E ℝ) := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact a2 i)
      exact this hy
    have := S.add_mem a3 (S.smul_mem t a1)
    simpa using this
  · rintro (_ | i)
    · simpa [spl] using h2 v
    · simpa [spl] using h2 i
  · rintro (_ | i)
    · refine ⟨l ∘ₗ LinearMap.fst ℝ E ℝ + l (x v) • LinearMap.snd ℝ E ℝ, by simp [spl], ?_⟩
      rintro (_ | j) hj
      · exact absurd rfl hj
      · by_cases hjv : j = v
        · rw [hjv, spl_some]; simpa using add_pos (h2 v) (h2 v)
        · rw [spl_some_ne x hjv]; simpa using h2 j
    · by_cases hi : i = v
      · subst hi
        refine ⟨l ∘ₗ LinearMap.fst ℝ E ℝ - l (x i) • LinearMap.snd ℝ E ℝ, by simp [spl], ?_⟩
        rintro (_ | j) hj
        · simpa [spl] using add_pos (h2 i) (h2 i)
        · have hji : j ≠ i := fun h => hj (by rw [h])
          rw [spl_some_ne x hji]; simpa using h2 j
      · obtain ⟨H, a, b⟩ := h3 i
        refine ⟨H ∘ₗ LinearMap.fst ℝ E ℝ, by simpa [spl] using a, ?_⟩
        rintro (_ | j) hj
        · simpa [spl] using b v (Ne.symm hi)
        · simpa [spl] using b j fun h => hj (by rw [h])

theorem Np_spl {x : ι → E} (h : Np x) (v : ι) : Np (spl x v) := by
  have lift : ∀ (S : Submodule ℝ (E × ℝ)) (i : ι), (∀ j, j ≠ i → ((x j, 0) : E × ℝ) ∈ S) → ∀ y, ((y, 0) : E × ℝ) ∈ S := by
    intro S i hS y
    have hy : y ∈ Submodule.span ℝ (x '' {j | j ≠ i}) := by rw [h i]; trivial
    have : Submodule.span ℝ (x '' {j | j ≠ i}) ≤ S.comap (LinearMap.inl ℝ E ℝ) := Submodule.span_le.2 (by rintro _ ⟨j, hj, rfl⟩; exact hS j hj)
    exact this hy
  have fin : ∀ S : Submodule ℝ (E × ℝ), (∀ y, ((y, 0) : E × ℝ) ∈ S) → ∀ s : ℝ, s ≠ 0 → (∃ y, ((y, s) : E × ℝ) ∈ S) → S = ⊤ := by
    intro S h0 s hs ⟨y, hy⟩
    rw [eq_top_iff]
    rintro ⟨z, t⟩ -
    have := S.add_mem (h0 (z - (t / s) • y)) (S.smul_mem (t / s) hy)
    have e : ((z - (t / s) • y, 0) : E × ℝ) + (t / s) • (y, s) = (z, t) := by ext <;> simp [div_mul_cancel₀ t hs]
    rwa [e] at this
  rintro (_ | i)
  · have m : ∀ j, spl x v (some j) ∈ Submodule.span ℝ (spl x v '' {j | j ≠ none}) := fun j => Submodule.subset_span ⟨some j, by simp, rfl⟩
    refine fin _ (lift _ v fun j hj => ?_) 1 one_ne_zero ⟨x v, by rw [← spl_some]; exact m v⟩
    rw [← spl_some_ne x hj]; exact m j
  · have m : ∀ j, j ≠ some i → spl x v j ∈ Submodule.span ℝ (spl x v '' {j | j ≠ some i}) := fun j hj => Submodule.subset_span ⟨j, hj, rfl⟩
    refine fin _ ?_ (-1) (by norm_num) ⟨x v, m none (by simp)⟩
    by_cases hi : i = v
    · subst hi
      refine lift _ i fun j hj => ?_
      rw [← spl_some_ne x hj]; exact m _ (by simpa using hj)
    · refine lift _ i fun j hj => ?_
      by_cases hjv : j = v
      · subst hjv
        have := Submodule.smul_mem _ (1 / 2 : ℝ) (Submodule.add_mem _ (m none (by simp)) (m (some j) (by simpa using hj)))
        rw [spl_some, spl_none] at this
        convert this using 1
        ext
        · simp only [Prod.smul_fst, Prod.fst_add]; module
        · simp
      · rw [← spl_some_ne x hjv]; exact m _ (by simpa using hj)

theorem Rig_spl {x : ι → E} (h : HPoly x) (hn : Np x) {v : ι} (hr : Rig x v) : Rig (spl x v) (some v) := by
  obtain ⟨-, ⟨l, h2⟩, -⟩ := h
  have xv : x v ≠ 0 := fun e => by have := h2 v; rw [e, map_zero] at this; exact lt_irrefl _ this
  intro Φ r ⟨c0, hc0⟩ hu
  let π : E × ℝ →ₗ[ℝ] E := LinearMap.fst ℝ E ℝ - (LinearMap.toSpanSingleton ℝ E (x v)) ∘ₗ LinearMap.snd ℝ E ℝ
  have hπ : ∀ p, π p = p.1 - p.2 • x v := fun p => by simp [π]
  let φ : E →ₗ[ℝ] E := π ∘ₗ Φ ∘ₗ LinearMap.inl ℝ E ℝ
  have f1 : ∀ i, i ≠ v → φ (x i) = r (some i) • x i := by
    intro i hi
    obtain ⟨c, hc⟩ := hu (some i) (by simpa using hi)
    rw [spl_some_ne x hi, spl_some] at hc
    show π (Φ (x i, 0)) = _
    rw [hc, hπ]; simp
  have f2 : φ (x v) = r none • x v := by
    obtain ⟨c, hc⟩ := hu none (by simp)
    rw [spl_none, spl_some] at hc
    rw [spl_some] at hc0
    have e : ((x v, 0) : E × ℝ) = (1 / 2 : ℝ) • ((x v, 1) + (x v, -1)) := by
      ext
      · simp only [Prod.smul_fst, Prod.fst_add]; module
      · simp
    show π (Φ (x v, 0)) = _
    rw [e, map_smul, map_add, hc0, hc, hπ]
    simp only [Prod.smul_fst, Prod.fst_add, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    module
  have g1 : ∀ u u', u ≠ v → u' ≠ v → r (some u) = r (some u') := hr φ (fun i => r (some i)) ⟨_, f2⟩ fun u hu => ⟨0, by rw [f1 u hu, zero_smul, add_zero]⟩
  have g2 : ∀ u, u ≠ v → r none = r (some u) := by
    intro u hu
    have : (⊤ : Submodule ℝ E) ≤ LinearMap.ker (φ - r (some u) • LinearMap.id) := by
      rw [← hn v]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, hj, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker]
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
      rw [f1 j hj, g1 j u hj hu, sub_self]
    have := this (Submodule.mem_top (x := x v))
    rw [LinearMap.mem_ker] at this
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at this
    rw [f2, ← sub_smul] at this
    exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right xv)
  rintro (_ | u) (_ | u') hu hu'
  · rfl
  · exact g2 u' (by simpa using hu')
  · exact (g2 u (by simpa using hu)).symm
  · exact g1 u u' (by simpa using hu) (by simpa using hu')

/-- the quotient by one of the two new vertices is a realization of the old polytope -/
theorem quot_step [FiniteDimensional ℝ E] {x : ι → E} (h : HPU x) {F : Type} [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (hd : finrank ℝ F = finrank ℝ E + 1) {a : F} (ha : a ≠ 0) (y : ι → F)
    (ht : ∀ H : Dual ℝ E, (∀ i, 0 ≤ H (x i)) → ∃ H' : Dual ℝ F, H' a = 0 ∧ ∀ i, 0 ≤ H' (y i) ∧ (H' (y i) = 0 ↔ H (x i) = 0)) :
    ∃ (g : E ≃ₗ[ℝ] (F ⧸ Submodule.span ℝ {a})) (k : ι → ℝ), ∀ i, 0 < k i ∧ (Submodule.span ℝ {a}).mkQ (y i) = k i • g (x i) := by
  refine h (F ⧸ Submodule.span ℝ {a}) ?_ (fun i => (Submodule.span ℝ {a}).mkQ (y i)) ?_
  · have := Submodule.finrank_quotient_add_finrank (Submodule.span ℝ {a})
    rw [finrank_span_singleton ha] at this; omega
  · intro H hH
    obtain ⟨H', h1, h2⟩ := ht H hH
    refine ⟨(Submodule.span ℝ {a}).liftQ H' (by rw [Submodule.span_le, Set.singleton_subset_iff]; exact h1), fun i => ?_⟩
    simpa using h2 i

theorem HPU_spl [FiniteDimensional ℝ E] {x : ι → E} (hp : HPoly x) (h : HPU x) {v : ι} (hr : Rig x v) : HPU (spl x v) := by
  intro F _ _ _ hd x' hF
  have hd' : finrank ℝ F = finrank ℝ E + 1 := by rw [hd, finrank_prod, finrank_self]
  obtain ⟨-, ⟨l, hl⟩, -⟩ := hp
  -- the vectors are not zero
  have ne : ∀ i, x' i ≠ 0 := by
    obtain ⟨H', h'⟩ := hF (l ∘ₗ LinearMap.fst ℝ E ℝ) (by rintro (_ | i); exacts [by simpa [spl] using (hl v).le, by simpa [spl] using (hl i).le])
    intro i e
    have := (h' i).2.1 (by rw [e, map_zero])
    rcases i with _ | i
    · have q := hl v; simp [spl] at this; exact q.ne' this
    · have q := hl i; simp [spl] at this; exact q.ne' this
  set a := x' (some v) with ha
  set b := x' none with hb
  obtain ⟨g, k, hg⟩ := quot_step h hd' (ne (some v)) (fun i => if i = v then b else x' (some i)) (by
    intro H hH
    obtain ⟨H', h'⟩ := hF (H ∘ₗ LinearMap.fst ℝ E ℝ - H (x v) • LinearMap.snd ℝ E ℝ) (by
      rintro (_ | i)
      · have := hH v; simp [spl]; linarith
      · by_cases hi : i = v
        · simp [spl, hi]
        · simpa [spl, hi] using hH i)
    refine ⟨H', (h' (some v)).2.2 (by simp [spl]), fun i => ?_⟩
    by_cases hi : i = v
    · subst hi
      have := h' none
      simp only [ite_true]
      refine ⟨this.1, this.2.trans ?_⟩
      simp only [spl, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul]
      constructor <;> intro q <;> linarith
    · have := h' (some i)
      simp only [hi, ite_false]
      refine ⟨this.1, this.2.trans ?_⟩
      simp [spl, hi])
  obtain ⟨f, m, hf⟩ := quot_step h hd' (ne none) (fun i => x' (some i)) (by
    intro H hH
    obtain ⟨H', h'⟩ := hF (H ∘ₗ LinearMap.fst ℝ E ℝ + H (x v) • LinearMap.snd ℝ E ℝ) (by
      rintro (_ | i)
      · simp [spl]
      · by_cases hi : i = v
        · have := hH v; simp [spl, hi]; linarith
        · simpa [spl, hi] using hH i)
    refine ⟨H', (h' none).2.2 (by simp [spl]), fun i => ?_⟩
    have := h' (some i)
    refine ⟨this.1, this.2.trans ?_⟩
    by_cases hi : i = v
    · subst hi
      simp only [spl, ite_true, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.smul_apply, LinearMap.snd_apply, smul_eq_mul]
      constructor <;> intro q <;> linarith
    · simp [spl, hi])
  -- a linear section of the first quotient
  obtain ⟨s, hs⟩ := (Submodule.span ℝ {a}).mkQ.exists_rightInverse_of_surjective (Submodule.range_mkQ _)
  have hs' : ∀ y : F, ∃ c : ℝ, s ((Submodule.span ℝ {a}).mkQ y) = y + c • a := by
    intro y
    have : s ((Submodule.span ℝ {a}).mkQ y) - y ∈ Submodule.span ℝ {a} := by
      refine (Submodule.Quotient.mk_eq_zero _).1 ?_
      show (Submodule.span ℝ {a}).mkQ (s ((Submodule.span ℝ {a}).mkQ y) - y) = 0
      rw [map_sub, sub_eq_zero]
      exact LinearMap.congr_fun hs _
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 this
    exact ⟨c, by rw [hc]; abel⟩
  have ks : ∀ i, k i ≠ 0 := fun i => (hg i).1.ne'
  have ms : ∀ i, m i ≠ 0 := fun i => (hf i).1.ne'
  have g1 : ∀ u, u ≠ v → ∃ c : ℝ, s (g (x u)) = (k u)⁻¹ • (x' (some u) + c • a) := by
    intro u hu
    obtain ⟨c, hc⟩ := hs' (x' (some u))
    refine ⟨c, ?_⟩
    have := (hg u).2
    simp only [hu, ite_false] at this
    rw [← hc, this, map_smul, smul_smul, inv_mul_cancel₀ (ks u), one_smul]
  obtain ⟨cv, g2⟩ : ∃ c : ℝ, s (g (x v)) = (k v)⁻¹ • (b + c • a) := by
    obtain ⟨c, hc⟩ := hs' b
    refine ⟨c, ?_⟩
    have := (hg v).2
    simp only [ite_true] at this
    rw [← hc, this, map_smul, smul_smul, inv_mul_cancel₀ (ks v), one_smul]
  have hbb : (Submodule.span ℝ {b}).mkQ b = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact Submodule.mem_span_singleton_self b
  let φ : E →ₗ[ℝ] E := f.symm.toLinearMap ∘ₗ (Submodule.span ℝ {b}).mkQ ∘ₗ s ∘ₗ g.toLinearMap
  have p1 : ∀ i, f.symm ((Submodule.span ℝ {b}).mkQ (x' (some i))) = m i • x i := fun i => by
    rw [(hf i).2, map_smul, LinearEquiv.symm_apply_apply]
  choose! c g1 using g1
  have φu : ∀ u, u ≠ v → φ (x u) = (m u / k u) • x u + ((k u)⁻¹ * c u * m v) • x v := by
    intro u hu
    show f.symm ((Submodule.span ℝ {b}).mkQ (s (g (x u)))) = _
    rw [g1 u hu, map_smul, map_add, map_smul, map_smul, map_add, map_smul, p1, ha, p1]
    module
  have φv : φ (x v) = ((k v)⁻¹ * cv * m v) • x v := by
    show f.symm ((Submodule.span ℝ {b}).mkQ (s (g (x v)))) = _
    rw [g2, map_smul, map_add, map_smul, hbb, zero_add, map_smul, map_smul, ha, p1]
    module
  have hq := hr φ (fun u => m u / k u) ⟨_, φv⟩ fun u hu => ⟨_, φu u hu⟩
  obtain ⟨q, q0, hq⟩ : ∃ q : ℝ, 0 < q ∧ ∀ u, u ≠ v → m u / k u = q := by
    by_cases hx : ∃ u, u ≠ v
    · obtain ⟨u, hu⟩ := hx
      exact ⟨m u / k u, div_pos (hf u).1 (hg u).1, fun u' hu' => hq u' u hu' hu⟩
    · exact ⟨1, one_pos, fun u hu => absurd ⟨u, hu⟩ hx⟩
  -- the corrected map
  let ξ : Dual ℝ E := (l (x v))⁻¹ • l
  have hξ : ξ (x v) = 1 := by simp [ξ, (hl v).ne']
  let p : Dual ℝ E := (m v)⁻¹ • (ξ ∘ₗ (φ - q • LinearMap.id))
  let G0 : E →ₗ[ℝ] F := s ∘ₗ g.toLinearMap - (LinearMap.toSpanSingleton ℝ F a) ∘ₗ p
  have hG0 : ∀ y, G0 y = s (g y) - p y • a := fun y => by simp [G0]
  have pu : ∀ u, u ≠ v → p (x u) = (k u)⁻¹ * c u := by
    intro u hu
    simp only [p, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, φu u hu, hq u hu, map_sub, map_add, map_smul, hξ, smul_eq_mul]
    have := ms v; field_simp; ring
  have pv : p (x v) = (k v)⁻¹ * cv - q / m v := by
    simp only [p, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply, φv, map_sub, map_smul, hξ, smul_eq_mul]
    have := ms v; have := ks v; field_simp
  have Gu : ∀ u, u ≠ v → G0 (x u) = (k u)⁻¹ • x' (some u) := by
    intro u hu; rw [hG0, g1 u hu, pu u hu]; module
  have Gv : G0 (x v) = (k v)⁻¹ • b + (q / m v) • a := by rw [hG0, g2, pv]; module
  let G : E × ℝ →ₗ[ℝ] F := G0.coprod (LinearMap.toSpanSingleton ℝ F ((q / m v) • a - (k v)⁻¹ • b))
  have hG : ∀ y t, G (y, t) = G0 y + t • ((q / m v) • a - (k v)⁻¹ • b) := fun y t => by simp [G]
  have haa : (Submodule.span ℝ {a}).mkQ a = 0 := by
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]; exact Submodule.mem_span_singleton_self a
  have qa : q / m v ≠ 0 := div_ne_zero q0.ne' (ms v)
  have inj : Function.Injective G := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨y, t⟩ hyt
    rw [hG, hG0] at hyt
    have h1 := congrArg (Submodule.span ℝ {a}).mkQ hyt
    have h2 : (Submodule.span ℝ {a}).mkQ (s (g y)) = g y := LinearMap.congr_fun hs _
    have h3 : (Submodule.span ℝ {a}).mkQ b = k v • g (x v) := by have := (hg v).2; simpa only [ite_true] using this
    rw [map_add, map_sub, map_smul, map_smul, map_sub, map_smul, map_smul, h2, h3, haa, map_zero, smul_zero, smul_zero, sub_zero, zero_sub, smul_smul, inv_mul_cancel₀ (ks v),
      one_smul, smul_neg, ← sub_eq_add_neg, sub_eq_zero, ← map_smul] at h1
    have h4 : y = t • x v := g.injective h1
    rw [← hG0, h4, map_smul, Gv, ← smul_add] at hyt
    have h5 : (t * (2 * (q / m v))) • a = 0 := by rw [← hyt]; module
    have h6 : t = 0 := (mul_eq_zero.1 ((smul_eq_zero.1 h5).resolve_right (ne _))).resolve_right (mul_ne_zero two_ne_zero qa)
    rw [h4, h6, zero_smul]; rfl
  have sur : Function.Surjective G := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd.symm).1 inj
  refine ⟨LinearEquiv.ofBijective G ⟨inj, sur⟩, fun i => match i with | none => k v / 2 | some i => if i = v then m v / (2 * q) else k i, ?_⟩
  rintro (_ | i)
  · refine ⟨half_pos (hg v).1, ?_⟩
    show b = (k v / 2) • G (x v, -1)
    rw [hG, Gv]
    have e : (k v)⁻¹ • b + (q / m v) • a + (-1 : ℝ) • ((q / m v) • a - (k v)⁻¹ • b) = (2 * (k v)⁻¹) • b := by module
    rw [e, smul_smul, show k v / 2 * (2 * (k v)⁻¹) = 1 by have := ks v; field_simp, one_smul]
  · by_cases hi : i = v
    · subst hi
      simp only [ite_true]
      refine ⟨div_pos (hf i).1 (mul_pos two_pos q0), ?_⟩
      show a = (m i / (2 * q)) • G (spl x i (some i))
      rw [spl_some, hG, Gv]
      have e : (k i)⁻¹ • b + (q / m i) • a + (1 : ℝ) • ((q / m i) • a - (k i)⁻¹ • b) = (2 * (q / m i)) • a := by module
      rw [e, smul_smul, show m i / (2 * q) * (2 * (q / m i)) = 1 by have := ms i; field_simp, one_smul]
    · simp only [hi, ite_false]
      refine ⟨(hg i).1, ?_⟩
      show x' (some i) = k i • G (spl x v (some i))
      rw [spl_some_ne x hi, hG, Gu i hi, zero_smul, add_zero, smul_smul, mul_inv_cancel₀ (ks i), one_smul]

end split

/-! ### 2. The polytopes `P_{n,T}` -/

section family

open PT4.Lnk
open PT4.Cap (E5 Cl VE UE ang th level_pos)

variable {n : ℕ} [NeZero n] {κ : Type}

theorem ang_nat (t : ZMod n) (e : ℕ) (f : ℝ) : Real.cos (ang (t + (e : ZMod n)) + f) = Real.cos (ang t + e * th n + f) ∧
    Real.sin (ang (t + (e : ZMod n)) + f) = Real.sin (ang t + e * th n + f) := by
  obtain ⟨m, hm⟩ := PT4.Cap.Ker.ang_add t (e : ℤ)
  push_cast at hm
  rw [hm, show ang t + e * th n + m * (2 * Real.pi) + f = ang t + e * th n + f + m * (2 * Real.pi) by ring]
  exact ⟨Real.cos_add_int_mul_two_pi _ _, Real.sin_add_int_mul_two_pi _ _⟩

/-- a linear form at the vertices of the two polygons -/
theorem form_val (f : Dual ℝ E5) (i : ZMod n) :
    f (VE i) = Real.cos (ang i + th n / 2) * f (Pi.single 0 1) + Real.sin (ang i + th n / 2) * f (Pi.single 1 1) + Real.cos (th n / 2) * f (Pi.single 4 1) ∧
    f (UE i) = Real.cos (ang i + th n / 2) * f (Pi.single 2 1) + Real.sin (ang i + th n / 2) * f (Pi.single 3 1) + Real.cos (th n / 2) * f (Pi.single 4 1) := by
  have fx : ∀ x : E5, f x = x 0 * f (Pi.single 0 1) + x 1 * f (Pi.single 1 1) + x 2 * f (Pi.single 2 1) + x 3 * f (Pi.single 3 1) + x 4 * f (Pi.single 4 1) := by
    intro x
    have hx : x = x 0 • (Pi.single 0 1 : E5) + x 1 • (Pi.single 1 1 : E5) + x 2 • (Pi.single 2 1 : E5) + x 3 • (Pi.single 3 1 : E5) + x 4 • (Pi.single 4 1 : E5) := by
      funext k
      fin_cases k <;> simp
    conv_lhs => rw [hx]
    simp only [map_add, map_smul, smul_eq_mul]
  constructor
  · rw [fx]; simp [VE]
  · rw [fx]; simp [UE]

/-- a form that is 0 at three vertices of each polygon is 0 -/
theorem form_zero (hn : 42 ≤ n) (f : Dual ℝ E5) (i j : ZMod n) (h : ∀ e : ℕ, e < 3 → f (VE (i + (e : ZMod n))) = 0 ∧ f (UE (j + (e : ZMod n))) = 0) : f = 0 := by
  have hC2 := (level_pos (n := n) (by omega)).2.2.2.2
  have d : ∀ (t : ZMod n) (a b : ℕ), a < b → b < 42 → t + (a : ZMod n) ≠ t + (b : ZMod n) := fun t a b h h' e => PT4.Lnk.Ker.small_ne hn a b h h' (add_left_cancel e)
  have ev : ∀ e : ℕ, e < 3 → f (Pi.single 0 1) * Real.cos (ang (i + (e : ZMod n)) + th n / 2) + f (Pi.single 1 1) * Real.sin (ang (i + (e : ZMod n)) + th n / 2)
      = -(Real.cos (th n / 2) * f (Pi.single 4 1)) := fun e he => by
    have := (h e he).1; rw [(form_val f _).1] at this; linear_combination this
  have eu : ∀ e : ℕ, e < 3 → f (Pi.single 2 1) * Real.cos (ang (j + (e : ZMod n)) + th n / 2) + f (Pi.single 3 1) * Real.sin (ang (j + (e : ZMod n)) + th n / 2)
      = -(Real.cos (th n / 2) * f (Pi.single 4 1)) := fun e he => by
    have := (h e he).2; rw [(form_val f _).2] at this; linear_combination this
  obtain ⟨f0, f1⟩ := PT4.Cap.Ker.circle3 _ _ _ (d i 0 1 (by norm_num) (by norm_num)) (d i 0 2 (by norm_num) (by norm_num)) (d i 1 2 (by norm_num) (by norm_num)) _ _ _ _
    (ev 0 (by norm_num)) (ev 1 (by norm_num)) (ev 2 (by norm_num))
  obtain ⟨f2, f3⟩ := PT4.Cap.Ker.circle3 _ _ _ (d j 0 1 (by norm_num) (by norm_num)) (d j 0 2 (by norm_num) (by norm_num)) (d j 1 2 (by norm_num) (by norm_num)) _ _ _ _
    (eu 0 (by norm_num)) (eu 1 (by norm_num)) (eu 2 (by norm_num))
  have f4 : f (Pi.single 4 1) = 0 := by
    have := ev 0 (by norm_num)
    rw [f0, f1] at this
    have h' : Real.cos (th n / 2) * f (Pi.single 4 1) = 0 := by linear_combination this
    exact (mul_eq_zero.1 h').resolve_left hC2.ne'
  refine LinearMap.pi_ext' fun k => LinearMap.ext_ring ?_
  fin_cases k
  exacts [f0, f1, f2, f3, f4]

/-- four consecutive vertices of a polygon: the diagonals of a trapezoid -/
theorem trap (f : Dual ℝ E5) (i : ZMod n) :
    f (VE (i + ((3 : ℕ) : ZMod n))) + (1 + 2 * Real.cos (th n)) * f (VE (i + ((1 : ℕ) : ZMod n))) = f (VE (i + ((0 : ℕ) : ZMod n))) + (1 + 2 * Real.cos (th n)) * f (VE (i + ((2 : ℕ) : ZMod n))) ∧
    f (UE (i + ((3 : ℕ) : ZMod n))) + (1 + 2 * Real.cos (th n)) * f (UE (i + ((1 : ℕ) : ZMod n))) = f (UE (i + ((0 : ℕ) : ZMod n))) + (1 + 2 * Real.cos (th n)) * f (UE (i + ((2 : ℕ) : ZMod n))) := by
  have key : ∀ A B C : ℝ,
      (Real.cos (ang (i + ((3 : ℕ) : ZMod n)) + th n / 2) * A + Real.sin (ang (i + ((3 : ℕ) : ZMod n)) + th n / 2) * B + C) + (1 + 2 * Real.cos (th n)) *
        (Real.cos (ang (i + ((1 : ℕ) : ZMod n)) + th n / 2) * A + Real.sin (ang (i + ((1 : ℕ) : ZMod n)) + th n / 2) * B + C) =
      (Real.cos (ang (i + ((0 : ℕ) : ZMod n)) + th n / 2) * A + Real.sin (ang (i + ((0 : ℕ) : ZMod n)) + th n / 2) * B + C) + (1 + 2 * Real.cos (th n)) *
        (Real.cos (ang (i + ((2 : ℕ) : ZMod n)) + th n / 2) * A + Real.sin (ang (i + ((2 : ℕ) : ZMod n)) + th n / 2) * B + C) := by
    intro A B C
    simp only [(ang_nat i _ _).1, (ang_nat i _ _).2]
    set u := ang i + th n / 2 + th n + th n / 2
    set w := th n / 2
    have hw : th n = 2 * w := by simp only [w]; ring
    rw [show ang i + ((3 : ℕ) : ℝ) * th n + w = u + 3 * w by simp only [u, w]; push_cast; ring, show ang i + ((1 : ℕ) : ℝ) * th n + w = u - w by simp only [u, w]; push_cast; ring,
      show ang i + ((0 : ℕ) : ℝ) * th n + w = u - 3 * w by simp only [u, w]; push_cast; ring, show ang i + ((2 : ℕ) : ℝ) * th n + w = u + w by simp only [u, w]; push_cast; ring, hw]
    simp only [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub, Real.sin_three_mul, Real.cos_two_mul]
    have := Real.sin_sq_add_cos_sq w
    linear_combination (8 * A * Real.sin u * Real.sin w - 8 * B * Real.cos u * Real.sin w) * this
  simp only [(form_val f _).1, (form_val f _).2]
  exact ⟨key _ _ _, key _ _ _⟩

theorem np (hn : 42 ≤ n) (z : κ → Cl n) : Np (vx z) := by
  intro a
  by_contra hne
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  have h0 : ∀ b, b ≠ a → f (vx z b) = 0 := fun b hb => hle (Submodule.subset_span ⟨b, hb, rfl⟩)
  have sm : ∀ (t : ZMod n) (e : ℕ), 0 < e → e < 42 → t + (e : ZMod n) ≠ t := fun t e h h' q => PT4.Lnk.Ker.small_ne hn 0 e h h' (by
    have : (e : ZMod n) = 0 := by simpa using q
    rw [this]; simp)
  apply hf
  rcases a with (i | j) | c
  · refine form_zero hn f (i + ((1 : ℕ) : ZMod n)) 0 fun e he => ⟨?_, h0 (.inl (.inr _)) (by simp)⟩
    have := h0 (.inl (.inl (i + ((1 + e : ℕ) : ZMod n)))) (by simpa using sm i (1 + e) (by omega) (by omega))
    rw [add_assoc, ← Nat.cast_add]; exact this
  · refine form_zero hn f 0 (j + ((1 : ℕ) : ZMod n)) fun e he => ⟨h0 (.inl (.inl _)) (by simp), ?_⟩
    have := h0 (.inl (.inr (j + ((1 + e : ℕ) : ZMod n)))) (by simpa using sm j (1 + e) (by omega) (by omega))
    rw [add_assoc, ← Nat.cast_add]; exact this
  · exact form_zero hn f 0 0 fun e _ => ⟨h0 (.inl (.inl _)) (by simp), h0 (.inl (.inr _)) (by simp)⟩

theorem far (hn : 42 ≤ n) (z : κ → Cl n) (H : Dual ℝ E5) (hH : ∀ a, 0 ≤ H (vx z a)) (h0 : H (vx z (.inl (.inl 0))) = 0)
    (h2 : H (vx z (.inl (.inl (2 : ℕ)))) = 0) (a) : H (vx z a) = 0 := by
  have hc := (level_pos (n := n) (by omega)).2.2.2.1
  have hC2 := (level_pos (n := n) (by omega)).2.2.2.2
  have a0 : H (VE (0 + ((0 : ℕ) : ZMod n))) = 0 := by have : H (VE (0 : ZMod n)) = 0 := h0; simpa using this
  have a2 : H (VE (0 + ((2 : ℕ) : ZMod n))) = 0 := by have : H (VE ((2 : ℕ) : ZMod n)) = 0 := h2; simpa using this
  have a1 : H (VE (0 + ((1 : ℕ) : ZMod n))) = 0 := by
    have t := (trap H (0 : ZMod n)).1
    rw [a0, a2] at t
    have p1 : 0 ≤ H (VE (0 + ((1 : ℕ) : ZMod n))) := hH (.inl (.inl _))
    have p3 : 0 ≤ H (VE (0 + ((3 : ℕ) : ZMod n))) := hH (.inl (.inl _))
    nlinarith
  -- the other polygon: the values sum to 0
  have ev : ∀ e : ℕ, e < 3 → H (Pi.single 0 1) * Real.cos (ang ((0 : ZMod n) + (e : ZMod n)) + th n / 2) + H (Pi.single 1 1) * Real.sin (ang ((0 : ZMod n) + (e : ZMod n)) + th n / 2)
      = -(Real.cos (th n / 2) * H (Pi.single 4 1)) := fun e he => by
    have : H (VE ((0 : ZMod n) + (e : ZMod n))) = 0 := by interval_cases e <;> assumption
    rw [(form_val H _).1] at this; linear_combination this
  have d : ∀ (t : ZMod n) (a b : ℕ), a < b → b < 42 → t + (a : ZMod n) ≠ t + (b : ZMod n) := fun t a b h h' e => PT4.Lnk.Ker.small_ne hn a b h h' (add_left_cancel e)
  obtain ⟨f0, f1⟩ := PT4.Cap.Ker.circle3 _ _ _ (d 0 0 1 (by norm_num) (by norm_num)) (d 0 0 2 (by norm_num) (by norm_num)) (d 0 1 2 (by norm_num) (by norm_num)) _ _ _ _
    (ev 0 (by norm_num)) (ev 1 (by norm_num)) (ev 2 (by norm_num))
  have f4 : H (Pi.single 4 1) = 0 := by
    have := ev 0 (by norm_num)
    rw [f0, f1] at this
    have h' : Real.cos (th n / 2) * H (Pi.single 4 1) = 0 := by linear_combination this
    exact (mul_eq_zero.1 h').resolve_left hC2.ne'
  have rec3 : ∀ j : ZMod n, H (UE (j + ((1 : ℕ) : ZMod n) + ((1 : ℕ) : ZMod n))) + H (UE j) = 2 * Real.cos (th n) * H (UE (j + ((1 : ℕ) : ZMod n))) := by
    intro j
    have e2 : j + ((1 : ℕ) : ZMod n) + ((1 : ℕ) : ZMod n) = j + ((2 : ℕ) : ZMod n) := by push_cast; ring
    have e0 : UE j = UE (j + ((0 : ℕ) : ZMod n)) := by simp
    rw [e2, e0]
    simp only [(form_val H _).2, f4, (ang_nat j _ _).1, (ang_nat j _ _).2]
    have tri : ∀ u t A B C : ℝ, Real.cos (u + t) * A + Real.sin (u + t) * B + C * 0 + (Real.cos (u - t) * A + Real.sin (u - t) * B + C * 0) =
        2 * Real.cos t * (Real.cos u * A + Real.sin u * B + C * 0) := fun u t A B C => by
      rw [Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]; ring
    have := tri (ang j + th n + th n / 2) (th n) (H (Pi.single 2 1)) (H (Pi.single 3 1)) (Real.cos (th n / 2))
    rw [show ang j + ((2 : ℕ) : ℝ) * th n + th n / 2 = ang j + th n + th n / 2 + th n by push_cast; ring, show ang j + ((0 : ℕ) : ℝ) * th n + th n / 2 = ang j + th n + th n / 2 - th n by push_cast; ring,
      show ang j + ((1 : ℕ) : ℝ) * th n + th n / 2 = ang j + th n + th n / 2 by push_cast; ring]
    exact this
  have sh : ∀ g : ZMod n → ℝ, ∑ j, g (j + ((1 : ℕ) : ZMod n)) = ∑ j, g j := fun g => Equiv.sum_comp (Equiv.addRight ((1 : ℕ) : ZMod n)) g
  have s0 : ∑ j : ZMod n, H (UE j) = 0 := by
    have := Finset.sum_congr rfl fun (j : ZMod n) (_ : j ∈ Finset.univ) => rec3 j
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, sh fun j => H (UE (j + ((1 : ℕ) : ZMod n))), sh fun j => H (UE j)] at this
    have c1 : Real.cos (th n) < 1 := by
      have p := PT4.Cap.Level.th_pos (n := n)
      have q := PT4.Cap.Level.n_th (n := n)
      rw [← Real.cos_zero]
      refine Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ?_ p
      have : (42 : ℝ) ≤ n := by exact_mod_cast hn
      have := Real.pi_pos
      nlinarith
    have : (1 - Real.cos (th n)) * ∑ j : ZMod n, H (UE j) = 0 := by linear_combination this / 2
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  have u0 : ∀ j : ZMod n, H (UE j) = 0 := fun j => (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hH (.inl (.inr j))).1 s0 j (Finset.mem_univ j)
  have : H = 0 := form_zero hn H 0 0 fun e he => ⟨by interval_cases e <;> assumption, u0 _⟩
  rw [this, LinearMap.zero_apply]

/-- the homogeneous statement in dimension `4 + r` -/
theorem homog_all (r N : ℕ) (hN : 384 ≤ N) : ∃ (ι E : Type) (_ : Fintype ι) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : FiniteDimensional ℝ E)
    (x : ι → E), Fintype.card ι = N + r ∧ finrank ℝ E = 4 + r + 1 ∧ PU6.HPoly x ∧ PU6.HPU x ∧ Np x ∧ ∃ v, Rig x v := by
  classical
  induction r with
  | zero =>
    obtain ⟨n, k, h1, h2, h3, h4⟩ := pick N hN
    have : NeZero n := ⟨by omega⟩
    obtain ⟨T, hT, hc⟩ := exists_T (n := n) k h3
    have hg := good_of_allowed hT
    have hp := hpoly (by omega) (unit5 h2) _ hg
    refine ⟨Vx n T, E5, inferInstance, inferInstance, inferInstance, inferInstance, vx _, ?_, by simp, hp, hpu (by omega) (unit5 h2) _ hg, np (by omega) _,
      .inl (.inl 0), rig_of_far hp (w := .inl (.inl ((2 : ℕ) : ZMod n))) ?_ fun H a b c => far (by omega) _ H a b c⟩
    · rw [card_Vx, Fintype.card_coe]; omega
    · intro e
      have e' : ((2 : ℕ) : ZMod n) = 0 := by simpa using e
      exact PT4.Lnk.Ker.small_ne (n := n) (by omega) 0 2 (by norm_num) (by norm_num) (by rw [e']; simp)
  | succ r ih =>
    obtain ⟨ι, E, i1, i2, i3, i4, x, h1, h2, h3, h4, h5, v, h6⟩ := ih
    refine ⟨Option ι, E × ℝ, inferInstance, inferInstance, inferInstance, inferInstance, spl x v, ?_, ?_, HPoly_spl h3 v, HPU_spl h3 h4 h6, Np_spl h5 v, some v, Rig_spl h3 h5 h6⟩
    · rw [Fintype.card_option, h1]; ring
    · rw [Module.finrank_prod, Module.finrank_self, h2]; ring

end family

end UniquePolytopes.Strength.Split

namespace UniquePolytopes.Strength

open Module UniquePolytopes.Challenge

/-- **No pyramids.** Let `d ≥ 4`. For each `N ≥ 384 + (d - 4)` there is a projectively unique `d`-polytope with exactly `N` vertices that is not a pyramid. -/
theorem non_pyramids (d : ℕ) (hd : 4 ≤ d) (N : ℕ) (hN : 384 + (d - 4) ≤ N) :
    ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ IsPyramid v := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨ι, E, i1, i2, i3, i4, x, h1, h2, h3, h4, h5, -⟩ := Split.homog_all r (N - r) (by omega)
  let s : Fin N ≃ ι := (finCongr (by rw [h1]; omega)).trans (Fintype.equivFin ι).symm
  obtain ⟨v, Θ, t, ht, hv, hu⟩ := PT4.Cap.Cnt.affine_of_homog' h2 (x ∘ s) (PU6.HPoly_equiv x s h3) (PU6.HPU_equiv x s h4)
  refine ⟨v, hv, hu, ?_⟩
  rintro ⟨F, i, hF⟩
  have hd := F.2.2
  rw [hF] at hd
  have : Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin (4 + r) → ℝ))) '' {j | j ≠ i}) = ⊤ := by
    have h6 : (⊤ : Submodule ℝ E) ≤ (Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin (4 + r) → ℝ))) '' {j | j ≠ i})).map Θ.toLinearMap := by
      rw [← h5 (s i)]
      refine Submodule.span_le.2 ?_
      rintro _ ⟨j, hj, rfl⟩
      obtain ⟨j', rfl⟩ := s.surjective j
      have hj' : j' ≠ i := fun e => hj (by rw [e])
      have := (ht j').2
      simp only [Function.comp_apply] at this
      rw [SetLike.mem_coe, this]
      exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem (Submodule.subset_span ⟨j', hj', rfl⟩))
    rw [eq_top_iff]
    intro p _
    obtain ⟨q, hq, e⟩ := h6 (Submodule.mem_top (x := Θ p))
    rwa [← Θ.injective e]
  rw [this, finrank_top, finrank_prod, finrank_self, finrank_fin_fun] at hd
  omega

/-- so there are infinitely many types in each dimension -/
theorem non_pyramids_infinite (d : ℕ) (hd : 4 ≤ d) : InfinitelyManyTypes (d := d) fun v => ProjectivelyUnique v ∧ ¬ IsPyramid v := by
  choose v hv using fun t : ℕ => non_pyramids d hd (384 + (d - 4) + t) (by omega)
  refine ⟨fun t => Fin (384 + (d - 4) + t), fun t => inferInstance, v, hv, fun s t hst => ?_⟩
  rintro ⟨σ, -⟩
  have := Fintype.card_congr σ
  rw [Fintype.card_fin, Fintype.card_fin] at this
  omega

end UniquePolytopes.Strength

#print axioms UniquePolytopes.Strength.non_pyramids
#print axioms UniquePolytopes.Strength.non_pyramids_infinite
