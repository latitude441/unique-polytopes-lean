/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.RationalVertexNumbers
public import UniquePolytopes.UsualForms

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Theorem 1.1 and Section 14 as they are printed

This file writes Theorem 1.1 and the statements of Section 14 of the paper again in Lean, in the words of the paper: a polytope is a set, a function is a function, and the tables are the printed ones. It proves each of them from the theorems of `Library/Rational/`. Those theorems use other terms (lists of vertices, vectors of integers) and in some places say less than the print.

CREDIT. The integer grid, the quadratic functions with a centre, the five special functions and the main steps of the reconstruction are due to A. S. Ziegler, *Infinitely many projectively unique polytopes in every dimension at least four*, preprint, version 1, 27 December 2026, doi:10.5281/zenodo.25697872, Sections 2 and 3. There the points of the grid are the vertices. Here, as in Section 14 of the paper, the functions are the vertices and the points of the grid are linear forms.

HAND PROOF. (`first_sentence`, `second_sentence`) Take the list of vertices that `RatPU.rational_every_vertex_number_all_dim` gives, and let P be its convex hull. The list is convexly independent, so its points are the extreme points of P. An isomorphism from the face lattice of P to that of a polytope Q gives a bijection of the vertices that keeps the faces. A projective map induces this bijection, and it maps the hull of each set of vertices onto the hull of the image of this set. So it maps P onto Q and induces the given isomorphism. Polytopes with different numbers of vertices have different face lattices.
(`count`, `lemma_14_2`) A function in the space F is the vector of its five coefficients, and the value at a site and the end forms are scalar products with integer vectors. With these words the printed definition of an admissible set gives `RatPU.Adm` for the full set S(K) (`adm_of`; that S(K) meets each column and row follows from (S1) and (S2)), and `RatPU.Adm` for any set of sites gives the printed definition (`of_adm`). The basic functions are the vectors in `RatPU.sel` (`basic_eq`). Then the lemmas on `RatPU.sel` give both statements.
(`theorem_14_3`) Multiply each function in G by a positive number so that its coefficients are integers. The signs, the zeros and the condition on proportional functions do not change. `RatPU.partA_proved` fixes the forms up to a linear bijection and positive factors. A form that is positive at all functions in G gives a rational chart of the space F, and in this chart the functions are positive multiples of vectors (1, v). The points v are the vertices of the polytope. The linear bijection of the statement is this chart.
(`lemma_14_4`, `eq_14_1`, `eq_14_3`) Write out both sides. (`eq_14_5`) If 5 <= |2x-a| or 5 <= |2z-b|, one square is at least 25; each of the four cases of the parities of a and b gives a positive number.
(`prop_14_5_a`, `prop_14_5_b`) The finite checks of `Library/Rational/SmallNumbers.lean` are for a list of sites. The kernel checks that each other site of the rectangle has a negative basic function, so the list is the full set S(K). It also checks that the printed centres and functions are those of `Library/Rational/Tables.lean`.
(`prop_14_5_c`) The printed rule b(a) = b(a-9) for a >= 135 and the 132 printed numbers give the function of `Library/Rational/LargeNumbers.lean`, by induction. Then use `RatPU.fam_adm`, `count` and `RatPU.Os_card`.
(`eq_14_9`, `eq_14_10`, `table_14_1`) The first two are `RatPU.lft_of` and `RatPU.rgt_of`. For the table, put the contacts into the functions and use (14.3).

STATEMENTS. Each statement is a definition of type `Prop`, and the theorem with the small first letter proves it.
* `FirstSentence`, `SecondSentence` : the two sentences of Theorem 1.1. A polytope is the convex hull of a finite set with affine span R^d, a vertex is an extreme point, the face lattice is the set of all faces ordered by inclusion, and a projective map comes from a linear bijection of R^(d+1), is defined at all points of P and maps P onto Q.
* `Section14.Admissible` : Definition 14.1. `Section14.Count` : an admissible set has m + n + 10 + |K| basic functions.
* `Section14.Lemma_14_2`, `Section14.Theorem_14_3`, `Section14.Lemma_14_4`, `Section14.Prop_14_5_a`, `Section14.Prop_14_5_b`, `Section14.Prop_14_5_c` : the numbered statements. `Section14.b58_exists` : there is a function b as in the last row of Table 14.2.
* `Section14.Eq_14_1`, `Section14.Eq_14_3`, `Section14.Eq_14_5`, `Section14.Eq_14_9`, `Section14.Eq_14_10`, `Section14.Table_14_1` : the formulas with these numbers, and Table 14.1. Formulas (14.2) and (14.4) are the definitions that `Section14.basic` and `Section14.w` print.

FIDELITY. An AI system wrote the statements of this file from the printed text, and the same system wrote the proofs. It wrote the statement of Theorem 1.1 before it had read the Lean statements of `Library/Rational/`. For Section 14 it had read the Lean definitions first. Each of 24 planted changes of a printed number, sign, range or hypothesis stopped the proof. This test finds a statement that is false; it does not find a statement that says less than the print. Separate AI readers of two model families compared the statements of Section 14 in this file with the print, without their names and without the proofs, among altered statements. Both said that they are the printed ones, with one exception: one family found that `eq_14_3` is formula (14.3) for integers a, b, A, B, L only; `eq_14_3_real` in `AsPrintedForms.lean` has all real numbers. No separate reader has compared the statement of Theorem 1.1 in this file with the print.
The formulas (14.6), (14.7) and (14.8), which are steps in the proof of Theorem 14.3, are in `AsPrintedForms.lean`. Not stated: the other steps of the printed proofs.
The numbers of Tables 14.2 to 14.4 were taken from the source of the paper by a script.
-/

set_option linter.deprecated false


namespace UniquePolytopes.AsPrinted

/-- A `d`-polytope in `ℝ^d`: the convex hull of a finite set, of dimension `d`. -/
def IsPolytope {d : ℕ} (P : Set (Fin d → ℝ)) : Prop :=
  (∃ s : Finset (Fin d → ℝ), P = convexHull ℝ (s : Set (Fin d → ℝ))) ∧ affineSpan ℝ P = ⊤

/-- The vertices of `P`. -/
def Vertices {d : ℕ} (P : Set (Fin d → ℝ)) : Set (Fin d → ℝ) := P.extremePoints ℝ

/-- A face: the empty set, or the points of `P` at which a linear function is maximal
(the function `0` gives `P` itself). -/
def IsFace {d : ℕ} (P F : Set (Fin d → ℝ)) : Prop :=
  F = ∅ ∨ ∃ l : (Fin d → ℝ) →ₗ[ℝ] ℝ, F = {x | x ∈ P ∧ ∀ y ∈ P, l y ≤ l x}

/-- The face lattice, ordered by inclusion. -/
abbrev FaceLattice {d : ℕ} (P : Set (Fin d → ℝ)) : Type := {F : Set (Fin d → ℝ) // IsFace P F}

/-- The vector `(1,x)` of `ℝ^(d+1)`. -/
def lift {d : ℕ} (x : Fin d → ℝ) : Fin (d + 1) → ℝ := Fin.cons 1 x

/-- The value at `x` of the map that the linear bijection `L` of `ℝ^(d+1)` induces. -/
noncomputable def projMap {d : ℕ} (L : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] (Fin (d + 1) → ℝ)) (x : Fin d → ℝ) :
    Fin d → ℝ := fun i => L (lift x) i.succ / L (lift x) 0

/-- Every isomorphism from the face lattice of `P` to that of a `d`-polytope `Q` is induced by a projective map
that is defined at all points of `P` and maps `P` onto `Q`. -/
def ProjectivelyUnique {d : ℕ} (P : Set (Fin d → ℝ)) : Prop :=
  ∀ Q : Set (Fin d → ℝ), IsPolytope Q → ∀ φ : FaceLattice P ≃o FaceLattice Q,
    ∃ L : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] (Fin (d + 1) → ℝ),
      (∀ x ∈ P, L (lift x) 0 ≠ 0) ∧ projMap L '' P = Q ∧
      ∀ F : FaceLattice P, projMap L '' (F : Set (Fin d → ℝ)) = (φ F : Set (Fin d → ℝ))

/-- Theorem 1.1, first sentence. -/
def FirstSentence : Prop :=
  ∀ d N : ℕ, 4 ≤ d → 105 + (d - 4) ≤ N →
    ∃ P : Set (Fin d → ℝ), IsPolytope P ∧ ProjectivelyUnique P ∧ (Vertices P).ncard = N ∧
      ∀ v ∈ Vertices P, ∀ i, ∃ q : ℚ, v i = (q : ℝ)

/-- Theorem 1.1, second sentence: infinitely many types, as a sequence of polytopes of pairwise different types. -/
def SecondSentence : Prop :=
  ∀ d : ℕ, 4 ≤ d →
    ∃ P : ℕ → Set (Fin d → ℝ), (∀ k, IsPolytope (P k) ∧ ProjectivelyUnique (P k)) ∧
      ∀ j k, j ≠ k → IsEmpty (FaceLattice (P j) ≃o FaceLattice (P k))

end UniquePolytopes.AsPrinted

/-! ## The printed Theorem 1.1 follows from `RationalVertexNumbers.lean` and `Library/Rational/` -/

namespace UniquePolytopes.AsPrinted
open UniquePolytopes.Challenge (IsCombIso IsProjIso)
open UniquePolytopes.UsualForms (pm hull_sub)

theorem isFace_exposed {d : ℕ} (P F : Set (Fin d → ℝ)) : IsFace P F ↔ IsExposed ℝ P F := by
  constructor
  · rintro (rfl | ⟨l, rfl⟩)
    · exact fun h => absurd h Set.not_nonempty_empty
    · exact fun _ => ⟨LinearMap.toContinuousLinearMap l, rfl⟩
  · intro h
    rcases F.eq_empty_or_nonempty with h0 | h0
    · exact Or.inl h0
    · obtain ⟨l, hl⟩ := h h0
      exact Or.inr ⟨l.toLinearMap, hl⟩

/-- the two forms of the face lattice are the same ordered set -/
def faceEquiv {d : ℕ} (P : Set (Fin d → ℝ)) : FaceLattice P ≃o {F : Set (Fin d → ℝ) // IsExposed ℝ P F} where
  toFun F := ⟨F.1, (isFace_exposed P F.1).1 F.2⟩
  invFun F := ⟨F.1, (isFace_exposed P F.1).2 F.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem poly_of_list {d : ℕ} {ι : Type} [Fintype ι] (p : ι → Fin d → ℝ) (h : UniquePolytopes.Challenge.IsPolytope p) :
    IsPolytope (convexHull ℝ (Set.range p)) :=
  ⟨⟨(Set.finite_range p).toFinset, by rw [Set.Finite.coe_toFinset]⟩, by rw [affineSpan_convexHull]; exact h.1⟩

theorem vertices_of_list {d : ℕ} {ι : Type} [Finite ι] (p : ι → Fin d → ℝ) (h : ConvexIndependent ℝ p) :
    Vertices (convexHull ℝ (Set.range p)) = Set.range p := by
  have h0 : Vertices (convexHull ℝ (Set.range p)) ⊆ Set.range p := extremePoints_convexHull_subset
  refine Set.Subset.antisymm h0 ?_
  have h' : ConvexIndependent ℝ (Subtype.val : Set.range p → Fin d → ℝ) := h.range
  have hS := Set.finite_range p
  have hK : convexHull ℝ (Vertices (convexHull ℝ (Set.range p))) = convexHull ℝ (Set.range p) := by
    have h1 := closure_convexHull_extremePoints (hS.isCompact_convexHull ℝ) (convex_convexHull ℝ (Set.range p))
    change closure (convexHull ℝ (Vertices (convexHull ℝ (Set.range p)))) = _ at h1
    rwa [((hS.subset h0).isClosed_convexHull ℝ).closure_eq] at h1
  rintro _ ⟨i, rfl⟩
  by_contra hn
  refine convexIndependent_set_iff_notMem_convexHull_sdiff.1 h' (p i) ⟨i, rfl⟩ ?_
  have h3 : p i ∈ convexHull ℝ (Vertices (convexHull ℝ (Set.range p))) := by rw [hK]; exact subset_convexHull ℝ _ ⟨i, rfl⟩
  have h4 : Vertices (convexHull ℝ (Set.range p)) ⊆ Set.range p \ {p i} := fun x hx => ⟨h0 hx, fun hxi => hn (by rw [← Set.mem_singleton_iff.1 hxi]; exact hx)⟩
  exact convexHull_mono h4 h3

/-- a projective isomorphism takes the hull of each set of vertices onto the hull of the corresponding vertices -/
theorem image_hull {ι κ : Type} {d : ℕ} {v : ι → Fin d → ℝ} {w : κ → Fin d → ℝ} {σ : ι ≃ κ}
    (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (ℝ × (Fin d → ℝ))) (k : ι → ℝ)
    (h : ∀ i, 0 < k i ∧ g (1, v i) = k i • ((1, w (σ i)) : (ℝ × (Fin d → ℝ)))) (Z : Set ι) :
    pm g '' convexHull ℝ (v '' Z) = convexHull ℝ (w '' (σ '' Z)) := by
  have hZ : IsProjIso (fun i : Z => v i) (fun j : (σ '' Z : Set κ) => w j) (σ.image Z) := ⟨g, fun i => k i, fun i => h i⟩
  have r1 : Set.range (fun i : Z => v i) = v '' Z := (Set.image_eq_range v Z).symm
  have r2 : Set.range (fun j : (σ '' Z : Set κ) => w j) = w '' (σ '' Z) := (Set.image_eq_range w _).symm
  rw [← r1, ← r2]
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    exact (hull_sub (σ := σ.image Z) g (fun i : Z => k i) (fun i => h i) x hx).2
  · intro y hy
    have hs : ∀ j : (σ '' Z : Set κ), 0 < (k (σ.symm j))⁻¹ ∧
        g.symm (1, w j) = (k (σ.symm j))⁻¹ • ((1, v ((σ.image Z).symm j)) : (ℝ × (Fin d → ℝ))) := fun j => by
      have e0 : ((σ.image Z).symm j : ι) = σ.symm j := by
        apply σ.injective
        rw [Equiv.apply_symm_apply]
        exact congrArg Subtype.val ((σ.image Z).apply_symm_apply j)
      refine ⟨inv_pos.2 (h _).1, ?_⟩
      have h1 := (h (σ.symm j)).2
      rw [Equiv.apply_symm_apply] at h1
      rw [e0, LinearEquiv.symm_apply_eq, map_smul, h1, smul_smul, inv_mul_cancel₀ (h _).1.ne', one_smul]
    obtain ⟨a, b⟩ := hull_sub (v := fun j : (σ '' Z : Set κ) => w j) (w := fun i : Z => v i) (σ := (σ.image Z).symm) g.symm (fun j => (k (σ.symm j))⁻¹) hs y hy
    refine ⟨_, b, ?_⟩
    have e : ((1, pm g.symm y) : (ℝ × (Fin d → ℝ))) = (g.symm (1, y)).1⁻¹ • g.symm (1, y) := by
      ext1
      · simp [a.ne']
      · rfl
    unfold pm at e ⊢
    rw [e, map_smul, LinearEquiv.apply_symm_apply]
    simp [smul_smul, a.ne']

/-- `(t, x) ↦ (t, x)` from `ℝ × ℝ^d` to `ℝ^(d+1)` -/
def consE (d : ℕ) : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] (Fin (d + 1) → ℝ) where
  toFun p := Fin.cons p.1 p.2
  invFun q := (q 0, fun i => q i.succ)
  map_add' p q := by funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
  map_smul' c p := by funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
  left_inv p := by simp
  right_inv q := by funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem unique_of_list {d : ℕ} {ι : Type} [Fintype ι] (p : ι → Fin d → ℝ) (h : UniquePolytopes.Challenge.IsPolytope p)
    (hu : UniquePolytopes.Challenge.ProjectivelyUnique p) : ProjectivelyUnique (convexHull ℝ (Set.range p)) := by
  intro Q hQ φ
  obtain ⟨⟨s, hs⟩, hQ2⟩ := hQ
  obtain ⟨κ, fκ, w, hw, rfl⟩ := PU8.Lib.exists_list (Q := Q) ⟨⟨s, s.finite_toSet, hs⟩, hQ2⟩
  let ψ := ((PU8.Lib.faceIso p h.2).trans (((faceEquiv _).symm.trans φ).trans (faceEquiv _))).trans (PU8.Lib.faceIso w hw.2).symm
  obtain ⟨σ, hσ, himg⟩ := PU8.Lib.perm_of_iso h.2 hw.2 ψ
  obtain ⟨g, k, hg⟩ := hu κ w hw σ hσ
  let L : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] (Fin (d + 1) → ℝ) := ((consE d).symm.trans g).trans (consE d)
  have hL : ∀ x, L (lift x) = consE d (g (1, x)) := fun x => by
    show consE d (g ((consE d).symm (lift x))) = _
    congr 2
  have hL0 : ∀ x, L (lift x) 0 = (g (1, x)).1 := fun x => by rw [hL]; rfl
  have hpm : projMap L = pm g := by
    funext x i
    unfold projMap
    rw [hL0, hL]
    show (g (1, x)).2 i / (g (1, x)).1 = _
    simp [pm, div_eq_inv_mul]
  have hall := image_hull g k hg
  refine ⟨L, fun x hx => ?_, ?_, fun F => ?_⟩
  · rw [hL0]; exact (hull_sub g k hg x hx).1.ne'
  · rw [hpm, ← Set.image_univ, hall, Set.image_univ, σ.range_eq_univ, Set.image_univ]
  · obtain ⟨Z, hZ⟩ := (PU8.Lib.faceIso p h.2).surjective (faceEquiv _ F)
    have e1 : (F : Set (Fin d → ℝ)) = convexHull ℝ (p '' Z.1) := (congrArg Subtype.val hZ).symm
    have e2 : PU8.Lib.faceIso w hw.2 (ψ Z) = faceEquiv _ (φ F) := by
      show PU8.Lib.faceIso w hw.2 ((PU8.Lib.faceIso w hw.2).symm (faceEquiv _ (φ ((faceEquiv _).symm (PU8.Lib.faceIso p h.2 Z))))) = _
      rw [OrderIso.apply_symm_apply, hZ, OrderIso.symm_apply_apply]
    have e3 : (φ F : Set (Fin d → ℝ)) = convexHull ℝ (w '' (ψ Z).1) := (congrArg Subtype.val e2).symm
    rw [hpm, e1, e3, himg, hall]

theorem first_sentence : FirstSentence := by
  intro d N hd hN
  obtain ⟨p, hq, hp, hu⟩ := RatPU.rational_every_vertex_number_all_dim d hd N hN
  have hv := vertices_of_list p hp.2
  refine ⟨_, poly_of_list p hp, unique_of_list p hp hu, ?_, ?_⟩
  · rw [hv, ← Set.image_univ, Set.ncard_image_of_injective _ hp.2.injective, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
  · rw [hv]
    rintro _ ⟨i, rfl⟩ k
    exact hq i k

theorem second_sentence : SecondSentence := by
  intro d hd
  choose p hq hp hu using fun k : ℕ => RatPU.rational_every_vertex_number_all_dim d hd (105 + (d - 4) + k) (by omega)
  refine ⟨fun k => convexHull ℝ (Set.range (p k)), fun k => ⟨poly_of_list _ (hp k), unique_of_list _ (hp k) (hu k)⟩, fun j k hjk => ⟨fun φ => hjk ?_⟩⟩
  obtain ⟨σ, -⟩ := (UniquePolytopes.UsualForms.combEquiv_iff (hp j) (hp k)).2 ⟨((faceEquiv _).symm.trans φ).trans (faceEquiv _)⟩
  have := Fintype.card_congr σ
  simp only [Fintype.card_fin] at this
  omega

end UniquePolytopes.AsPrinted


/-! ## Section 14 in the paper's own terms -/

namespace UniquePolytopes.AsPrinted.Section14

/-- The space `𝓕`: `F` is the function `F 0 + F 1 x + F 2 x² + F 3 z + F 4 z²`. -/
abbrev Fn := Fin 5 → ℝ
def ev (F : Fn) (x z : ℝ) : ℝ := F 0 + F 1 * x + F 2 * x ^ 2 + F 3 * z + F 4 * z ^ 2
/-- the end forms (14.1), as differences of `F` across the ends of the grid -/
def rhoM (F : Fn) : ℝ := ev F (-1) 0 - ev F 0 0
def rhoP (m : ℤ) (F : Fn) : ℝ := ev F (m + 1) 0 - ev F m 0
def sigM (F : Fn) : ℝ := ev F 0 (-1) - ev F 0 0
def sigP (n : ℤ) (F : Fn) : ℝ := ev F 0 (n + 1) - ev F 0 n

def r (t : ℤ) : ℤ := if Odd t then 1 else 2
def R (t : ℤ) : ℤ := r t + 2
def Dl (t : ℤ) : ℤ := R t ^ 2 - r t ^ 2
/-- (14.4) -/
def w (c : ℤ × ℤ) (x z : ℝ) : ℝ :=
  Dl c.2 * ((2 * x - c.1) ^ 2 - (r c.1 : ℝ) ^ 2) + Dl c.1 * ((2 * z - c.2) ^ 2 - (r c.2 : ℝ) ^ 2) - Dl c.1 * Dl c.2
/-- Table 14.1: the functions `w₁, …, w₅` -/
def q (a b A B L : ℤ) (x z : ℝ) : ℝ := A * (2 * x - a) ^ 2 + B * (2 * z - b) ^ 2 - L
def ws (m n : ℤ) : Fin 5 → ℝ → ℝ → ℝ :=
  ![q 1 (-1) 5 1 126, q (2 * m - 2) (-1) 5 4 504, q (-1) 17 1 5 126, q (-1) (2 * n - 2) 4 5 504, q (2 * m + 1) (2 * n + 1) 1 1 130]
/-- Table 14.1: the contacts -/
def contacts (m n : ℤ) : Fin 5 → Fin 4 → ℤ × ℤ :=
  ![![(0, 5), (1, 5), (2, 4), (3, 0)], ![(m, 5), (m - 2, 5), (m - 4, 4), (m - 6, 0)], ![(5, 8), (5, 9), (4, 10), (0, 11)],
    ![(5, n), (5, n - 2), (4, n - 4), (0, n - 6)], ![(m - 1, n - 5), (m - 3, n - 4), (m - 4, n - 3), (m - 5, n - 1)]]
def IsCentre (m n : ℤ) (c : ℤ × ℤ) : Prop := 3 ≤ c.1 ∧ c.1 ≤ 2 * m - 3 ∧ 3 ≤ c.2 ∧ c.2 ≤ 2 * n - 3
/-- the set `S(𝓚)` -/
def S (m n : ℤ) (K : Finset (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {s | (0 ≤ s.1 ∧ s.1 ≤ m ∧ 0 ≤ s.2 ∧ s.2 ≤ n) ∧ (∀ c ∈ K, 0 ≤ w c s.1 s.2) ∧ ∀ i, 0 ≤ ws m n i s.1 s.2}
/-- the four corners `(|2x-a|, |2z-b|) = (u, v)`; at least three of them are in `T`, that is, all but at most one -/
def ThreeCorners (T : Set (ℤ × ℤ)) (c : ℤ × ℤ) (u v : ℤ) : Prop :=
  ∃ s₀ : ℤ × ℤ, ∀ s : ℤ × ℤ, |2 * s.1 - c.1| = u → |2 * s.2 - c.2| = v → s ≠ s₀ → s ∈ T
/-- Definition 14.1 -/
structure Admissible (m n : ℤ) (K : Finset (ℤ × ℤ)) : Prop where
  hm : 11 ≤ m
  hn : 11 ≤ n
  centres : ∀ c ∈ K, IsCentre m n c
  S1a : ∀ a, 3 ≤ a → a ≤ 2 * m - 3 → ∃ b, (a, b) ∈ K
  S1b : ∀ b, 3 ≤ b → b ≤ 2 * n - 3 → ∃ a, (a, b) ∈ K
  S2 : ∀ c ∈ K, ThreeCorners (S m n K) c (r c.1) (R c.2) ∧ ThreeCorners (S m n K) c (R c.1) (r c.2)
  S3 : ∀ i j, contacts m n i j ∈ S m n K
/-- the basic functions of `𝓚` -/
def basic (m n : ℤ) (K : Finset (ℤ × ℤ)) : Set Fn :=
  {F | (∀ x z, ev F x z = 1) ∨ (∃ s : ℤ, -1 ≤ s ∧ s ≤ m ∧ ∀ x z, ev F x z = (x - s) * (x - s - 1)) ∨
    (∃ s : ℤ, -1 ≤ s ∧ s ≤ n ∧ ∀ x z, ev F x z = (z - s) * (z - s - 1)) ∨ (∃ c ∈ K, ∀ x z, ev F x z = w c x z) ∨
    ∃ i, ∀ x z, ev F x z = ws m n i x z}
/-- the set `E(𝓚)` of linear forms, as functions on `𝓕` -/
def E (m n : ℤ) (K : Finset (ℤ × ℤ)) : Set (Fn → ℝ) :=
  {e | (∃ s ∈ S m n K, e = fun F => ev F s.1 s.2) ∨ e = rhoM ∨ e = rhoP m ∨ e = sigM ∨ e = sigP n}
def Extreme (m n : ℤ) (K : Finset (ℤ × ℤ)) (F : Fn) : Prop :=
  F ≠ 0 ∧ (∀ e ∈ E m n K, 0 ≤ e F) ∧ ∀ G : Fn, (∀ e ∈ E m n K, e F = 0 → e G = 0) ↔ ∃ c : ℝ, G = c • F
def Proportional (F G : Fn) : Prop := ∃ c : ℝ, c ≠ 0 ∧ G = c • F
def NoTwoProportional (A : Set Fn) : Prop := ∀ F ∈ A, ∀ G ∈ A, F ≠ G → ¬ Proportional F G

/-- the count after Definition 14.1 -/
def Count : Prop := ∀ (m n : ℤ) (K : Finset (ℤ × ℤ)), Admissible m n K → ((basic m n K).ncard : ℤ) = m + n + 10 + K.card
/-- Lemma 14.2 -/
def Lemma_14_2 : Prop := ∀ (m n : ℤ) (K : Finset (ℤ × ℤ)), Admissible m n K →
  (∀ F ∈ basic m n K, Extreme m n K F) ∧ NoTwoProportional (basic m n K)
/-- Theorem 14.3 -/
def Theorem_14_3 : Prop := ∀ (m n : ℤ) (K : Finset (ℤ × ℤ)), Admissible m n K → ∀ G : Finset Fn,
  (∀ F ∈ G, ∀ i, ∃ t : ℚ, F i = (t : ℝ)) → basic m n K ⊆ G → (∀ F ∈ G, Extreme m n K F) → NoTwoProportional (G : Set Fn) →
  ∃ (e : Fn ≃ₗ[ℝ] (Fin 5 → ℝ)) (P : Set (Fin 4 → ℝ)), IsPolytope P ∧ ProjectivelyUnique P ∧ (Vertices P).ncard = G.card ∧
    (∀ v ∈ Vertices P, ∀ i, ∃ t : ℚ, v i = (t : ℝ)) ∧
    ∃ p : Fn → Fin 4 → ℝ, Set.BijOn p G (Vertices P) ∧ ∀ F ∈ G, ∃ c : ℝ, 0 < c ∧ e F = c • lift (p F)
/-- Lemma 14.4 -/
def Lemma_14_4 : Prop := ∀ (m n : ℤ) (F : Fn), let v := fun i j => ev F (contacts m n i j).1 (contacts m n i j).2
  2 * sigM F = -v 0 0 + 3 * v 0 1 - 3 * v 0 2 + v 0 3 ∧ 2 * rhoM F = -v 2 0 + 3 * v 2 1 - 3 * v 2 2 + v 2 3 ∧
  2 * rhoP m F = 3 * v 4 0 - 8 * v 4 1 + 6 * v 4 2 - v 4 3 ∧ 2 * sigP n F = -v 4 0 + 6 * v 4 1 - 8 * v 4 2 + 3 * v 4 3

/-! ### Tables 14.2, 14.3 and 14.4, copied from the LaTeX source by a script -/
def row25 : List ℤ := [34, 35, 26, 25, 7, 13, 31, 39, 40, 3, 27, 19, 18, 9, 8, 32, 44, 23, 42, 14, 29, 16, 6, 36, 4, 45, 46, 21, 20, 10, 41, 12, 28, 47, 5, 43, 30, 17, 11, 37, 38, 24, 15, 22, 33]
def row32 : List ℤ := [48, 36, 25, 11, 27, 46, 34, 51, 22, 6, 20, 57, 42, 59, 14, 32, 4, 30, 18, 39, 9, 37, 55, 3, 44, 31, 10, 17, 56, 49, 43, 24, 35, 8, 33, 61, 26, 19, 13, 54, 40, 52, 5, 21, 60, 29, 15, 7, 58, 47, 23, 45, 12, 53, 38, 28, 16, 41, 50]
def row58 : List ℤ := [87, 77, 39, 48, 59, 29, 68, 98, 4, 89, 79, 38, 113, 13, 22, 69, 103, 50, 94, 3, 85, 31, 112, 12, 75, 21, 41, 100, 66, 86, 51, 111, 5, 30, 14, 40, 101, 76, 92, 49, 67, 58, 23, 110, 7, 32, 83, 99, 43, 74, 62, 16, 109, 52, 25, 90, 6, 34, 81, 72, 63, 108, 15, 24, 97, 53, 36, 88, 78, 64, 106, 10, 20, 97, 45, 33, 54, 84, 73, 107, 8, 17, 96, 42, 27, 55, 82, 70, 105, 5, 18, 95, 44, 28, 56, 80, 65, 104, 9, 19, 91, 37, 46, 113, 80, 60, 102, 71, 26, 11, 93, 47, 35, 111, 61, 102, 76, 20, 5, 85, 46, 35, 111, 57, 66, 75, 15, 24, 88, 44, 33, 97]
def add25p0 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (348, -52, 2, -15, 3),
  (-60, 5, 5, 2, 2),
  (650, -25, 5, -51, 1),
  (456, -2, 2, -118, 7),
  (584, -12, 4, -150, 9),
  (584, -66, 3, -30, 1),
  (4736, -132, 7, -532, 17),
  (150, 1, 1, -123, 21),
  (710, -3, 1, -202, 14),
  (1020, -1, 1, -290, 20),
  (1386, 1, 1, -393, 27),
  (5760, 1, 1, -680, 20),
  (1152, -3, 1, -136, 4),
  (3040, 7, 7, -255, 5),
  (988, 1, 1, -90, 2),
  (8930, -1, 17, -774, 16),
  (186, -24, 4, -25, 1),
  (270, -120, 20, -21, 1),
  (-60, -4, 8, -3, 3),
  (-60, 5, 5, -3, 3)]
def add25p1 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (3380, -235, 5, -51, 1),
  (6870, -576, 12, 1, 1),
  (2500, -225, 5, 1, 1),
  (650, -51, 1, -25, 5),
  (2435, -204, 4, -12, 9),
  (710, -51, 1, -138, 36),
  (1125, -46, 1, -110, 5),
  (4250, -51, 1, -660, 30),
  (314, -46, 2, -15, 1),
  (238, -23, 1, -30, 2),
  (2435, -12, 9, -204, 4),
  (6080, -21, 21, -510, 10),
  (4750, -15, 15, -402, 8),
  (316, -16, 4, -35, 1),
  (440, -80, 20, -39, 1),
  (824, -290, 74, -51, 1),
  (700, -240, 20, 1, 1),
  (988, -90, 2, 1, 1),
  (8930, -774, 16, -1, 17),
  (4750, -402, 8, -15, 15)]
def add25p2 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (3040, -255, 5, 7, 7),
  (6080, -510, 10, -21, 21),
  (2757, -230, 5, -22, 1),
  (764, -45, 1, -46, 2),
  (1138, -90, 2, -23, 1),
  (4508, -51, 1, -306, 6),
  (260, -120, 15, -12, 1),
  (126, -46, 8, -17, 1),
  (588, -293, 49, -40, 2),
  (190, -80, 10, -13, 1),
  (1014, -214, 32, -197, 13),
  (1696, -20, 1, -212, 7),
  (1578, -40, 2, -129, 3),
  (4844, -480, 12, -15, 1),
  (1232, -120, 3, -12, 1),
  (504, -40, 1, -36, 3),
  (326, -33, 1, -22, 2),
  (460, -34, 1, -60, 5),
  (848, -36, 1, -180, 15),
  (8019, -690, 15, -20, 1)]
def add25p3 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (568, -66, 2, -11, 1),
  (5586, -491, 13, -88, 2),
  (10340, -1080, 30, -51, 1),
  (110, -48, 6, -9, 1),
  (856, -80, 4, -43, 1),
  (3380, -51, 1, -235, 5),
  (676, -104, 4, -5, 1),
  (1900, -152, 4, -43, 1),
  (8704, -32, 1, -736, 16),
  (2320, -29, 1, -184, 4),
  (3584, -76, 2, -387, 13),
  (3220, -72, 2, -367, 13),
  (966, -37, 1, -87, 3),
  (1084, -35, 1, -112, 4),
  (4508, -306, 6, -51, 1),
  (1960, -84, 2, -273, 17),
  (3240, -276, 6, -17, 1),
  (6870, 1, 1, -576, 12),
  (1526, -111, 3, -45, 1),
  (3780, -360, 10, -47, 1)]
def add25p4 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (6608, -33, 1, -552, 12),
  (8148, -72, 2, -715, 17),
  (1274, -39, 1, -120, 4),
  (2500, 1, 1, -225, 5),
  (202, -6, 2, -51, 3),
  (198, -1, 1, -51, 3),
  (186, -25, 1, -24, 4),
  (192, -27, 1, -16, 4),
  (2555, -220, 5, -24, 1),
  (775, -120, 5, -16, 1),
  (-10, 1, 1, -3, 1),
  (676, -5, 1, -104, 4),
  (270, -64, 4, -9, 1),
  (357, -22, 1, -70, 5),
  (645, -110, 5, -14, 1),
  (526, -80, 4, -23, 1),
  (374, -15, 1, -72, 4),
  (130, -17, 1, -32, 4),
  (140, -48, 4, -3, 1),
  (1195, -44, 1, -120, 5)]
def add25p5 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (1004, -120, 4, -21, 1),
  (455, -24, 1, -80, 5),
  (634, -31, 1, -80, 4),
  (1666, -160, 4, -17, 1),
  (1296, -160, 5, -10, 1),
  (1780, -26, 1, -180, 5),
  (280, -56, 4, -19, 1),
  (652, -90, 5, -32, 1),
  (2020, -19, 1, -176, 4),
  (1868, -21, 1, -168, 4),
  (1284, -112, 4, -45, 1),
  (1160, -130, 5, -36, 1),
  (372, -32, 1, -50, 5),
  (1900, -43, 1, -152, 4),
  (1352, -18, 1, -160, 5),
  (1472, -170, 5, -12, 1),
  (2100, -168, 4, -37, 1),
  (474, -40, 4, -39, 1),
  (1624, -11, 1, -160, 4)]
def add25 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := add25p0 ++ add25p1 ++ add25p2 ++ add25p3 ++ add25p4 ++ add25p5
def add32p0 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (4320, -295, 5, 1, 1),
  (1187, -36, 1, -102, 3),
  (3172, -224, 4, -13, 1),
  (5070, -325, 5, 7, 7),
  (1257, -108, 3, -34, 1),
  (3414, -232, 4, -15, 1),
  (2526, -171, 3, -28, 2),
  (3633, -480, 16, -14, 1),
  (8256, -760, 20, -65, 1),
  (22134, -101, 17, -2526, 72),
  (11490, -744, 12, 1, 1),
  (10140, -650, 10, -21, 21),
  (1686, -112, 2, -39, 3),
  (120, -14, 1, -62, 11),
  (168, -23, 1, -48, 12),
  (13566, 1, 1, -1512, 42),
  (3876, -4, 1, -432, 12),
  (2730, -360, 12, -13, 1),
  (1056, -65, 1, -25, 5),
  (4059, -260, 4, -12, 9)]
def add32p1 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (1026, -65, 1, -18, 6),
  (15132, -998, 16, -1, 17),
  (7956, -514, 8, -15, 15),
  (1716, -118, 2, 1, 1),
  (4920, -480, 12, -23, 1),
  (78, -10, 2, -17, 1),
  (5070, 7, 7, -325, 5),
  (16494, -611, 17, -1794, 72),
  (408, -40, 2, -51, 3),
  (294, -31, 1, -27, 3),
  (3360, -520, 20, 1, 1),
  (3738, -232, 4, -39, 1),
  (2464, -59, 1, -160, 4),
  (2814, -116, 2, -117, 3),
  (3402, -177, 3, -80, 2),
  (1002, -57, 1, -56, 4),
  (1842, -116, 2, -45, 3),
  (1650, -43, 1, -240, 12),
  (1000, -34, 1, -120, 5),
  (1470, -35, 1, -194, 8)]
def add32p2 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (1050, -39, 1, -104, 4),
  (1812, -37, 1, -231, 9),
  (4612, -23, 1, -600, 20),
  (1216, -20, 1, -150, 5),
  (564, -19, 1, -62, 2),
  (466, -80, 4, -17, 1),
  (390, -57, 3, -32, 2),
  (6, 1, 1, -15, 3),
  (246, -129, 23, -28, 2),
  (80, -30, 6, -15, 1),
  (512, -6, 1, -78, 3),
  (414, -38, 2, -31, 1),
  (394, -24, 2, -63, 3),
  (640, -29, 1, -180, 18),
  (39606, -103, 17, -3378, 72),
  (2652, -8, 1, -230, 5),
  (4278, -7, 1, -370, 8),
  (1056, -25, 5, -65, 1),
  (15132, -1, 17, -998, 16),
  (1716, 1, 1, -118, 2)]
def add32p3 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (7350, -390, 6, -65, 1),
  (5676, -305, 5, -65, 1),
  (2812, -53, 1, -184, 4),
  (10374, -116, 2, -673, 13),
  (2814, -59, 1, -153, 3),
  (7168, -61, 1, -500, 10),
  (19776, -65, 1, -1500, 30),
  (1860, -43, 1, -106, 2),
  (24150, 1, 1, -2016, 42),
  (10350, -3, 1, -864, 18),
  (1290, -96, 2, -103, 17),
  (1170, -9, 1, -136, 4),
  (2652, -7, 1, -309, 9),
  (2844, -25, 1, -360, 12),
  (300, -25, 1, -60, 6),
  (744, -40, 4, -51, 1),
  (3156, -159, 3, -92, 2),
  (6744, -768, 24, -50, 1),
  (1026, -18, 6, -65, 1),
  (10140, -21, 21, -650, 10)]
def add32p4 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (4059, -12, 9, -260, 4),
  (7956, -15, 15, -514, 8),
  (192, -18, 3, -26, 1),
  (84, -17, 1, -15, 3),
  (4008, -51, 1, -232, 4),
  (1620, -86, 2, -53, 1),
  (12252, -100, 2, -757, 13),
  (3762, -384, 12, -53, 1),
  (11028, -642, 72, -815, 17),
  (798, -87, 9, -49, 1),
  (1570, -23, 1, -152, 4),
  (1110, -69, 3, -76, 2),
  (2450, -240, 6, -15, 1),
  (395, -36, 1, -40, 5),
  (9675, -960, 24, -20, 1),
  (465, -34, 1, -92, 11),
  (1510, -60, 2, -447, 45),
  (72, -12, 1, -30, 5),
  (60, -24, 4, -11, 1),
  (340, -19, 1, -64, 4)]
def add32p5 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (322, -36, 2, -45, 3),
  (224, -78, 16, -45, 3),
  (-60, 5, 5, 2, 2),
  (-60, 5, 5, -3, 3),
  (-60, -4, 8, -3, 3),
  (7350, -65, 1, -390, 6),
  (5676, -65, 1, -305, 5),
  (600, -40, 5, -46, 1),
  (676, -66, 8, -47, 1),
  (6006, -29, 1, -528, 12),
  (1248, -96, 3, -44, 1),
  (1704, -32, 1, -132, 3),
  (374, -72, 4, -15, 1),
  (248, -48, 4, -21, 1),
  (9606, -29, 1, -672, 12),
  (3414, -15, 1, -232, 4),
  (4320, 1, 1, -295, 5),
  (11490, 1, 1, -744, 12),
  (4880, -27, 1, -336, 6),
  (1842, -45, 3, -116, 2)]
def add32p6 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (3204, -49, 1, -177, 3),
  (12744, -96, 2, -777, 13),
  (4146, -47, 1, -240, 4),
  (428, -21, 1, -72, 4),
  (966, -120, 4, -17, 1),
  (436, -13, 1, -80, 4),
  (672, -104, 4, -3, 1),
  (4077, -42, 1, -270, 5),
  (1120, -59, 1, -64, 4),
  (508, -11, 1, -88, 4),
  (2250, -57, 1, -152, 4),
  (4014, -240, 4, -41, 1),
  (3780, -171, 3, -104, 2),
  (2508, -192, 4, -29, 1),
  (2220, -184, 4, -21, 1),
  (1352, -18, 1, -160, 5),
  (1580, -170, 5, -24, 1),
  (716, -100, 5, -30, 1),
  (2056, -43, 1, -160, 4),
  (3416, -216, 4, -45, 1)]
def add32p7 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := [
  (5188, -576, 18, -49, 1),
  (1812, -58, 1, -140, 5)]
def add32 : List (ℤ × ℤ × ℤ × ℤ × ℤ) := add32p0 ++ add32p1 ++ add32p2 ++ add32p3 ++ add32p4 ++ add32p5 ++ add32p6 ++ add32p7
/-- the centres `(a, b(a))`, `a = 3, 4, …`, of a row of Table 14.2 -/
def centresOf (l : List ℤ) : Finset (ℤ × ℤ) := (l.zipIdx.map fun p => ((p.2 : ℤ) + 3, p.1)).toFinset
def fn (f : ℤ × ℤ × ℤ × ℤ × ℤ) : Fn := ![f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2]
/-- the third row of Table 14.2: `b(a)` is the printed number for `3 ≤ a ≤ 134`, and `b(a) = b(a-9)` for `a ≥ 135` -/
def IsB58 (b : ℤ → ℤ) : Prop := (∀ i : ℕ, i < 132 → b (i + 3) = row58.getD i 0) ∧ ∀ a, 135 ≤ a → b a = b (a - 9)
/-- `𝓚_{m,j}` -/
def Kmj (b : ℤ → ℤ) (m : ℤ) (j : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc 3 (2 * m - 3)).image (fun a => (a, b a)) ∪ (([(20, 59), (60, 43)] : List (ℤ × ℤ)).take j).toFinset
def Prop_14_5_a : Prop := Admissible 25 25 (centresOf row25) ∧ (centresOf row25).card = 45 ∧ (basic 25 25 (centresOf row25)).ncard = 105 ∧
  add25.length = 119 ∧ (∀ f ∈ add25, Extreme 25 25 (centresOf row25) (fn f)) ∧
  (basic 25 25 (centresOf row25) ∪ fn '' {f | f ∈ add25}).ncard = 224 ∧ NoTwoProportional (basic 25 25 (centresOf row25) ∪ fn '' {f | f ∈ add25})
def Prop_14_5_b : Prop := Admissible 32 32 (centresOf row32) ∧ (centresOf row32).card = 59 ∧ (basic 32 32 (centresOf row32)).ncard = 133 ∧
  add32.length = 142 ∧ (∀ f ∈ add32, Extreme 32 32 (centresOf row32) (fn f)) ∧
  (basic 32 32 (centresOf row32) ∪ fn '' {f | f ∈ add32}).ncard = 275 ∧ NoTwoProportional (basic 32 32 (centresOf row32) ∪ fn '' {f | f ∈ add32})
def Prop_14_5_c : Prop := ∀ b, IsB58 b → ∀ (m : ℤ) (j : ℕ), 71 ≤ m → j ≤ 2 →
  Admissible m 58 (Kmj b m j) ∧ ((basic m 58 (Kmj b m j)).ncard : ℤ) = 3 * m + 63 + j

/-! ## They follow from the theorems of `Library/Rational/` -/
open RatPU (toR site Um Up Vm Vp pts Hf Kf ord spec sel Adm Rigid DualData Z5 rr dl mixed X1 X2 Y1 Y2 Zf Three req yS yUm yUp yVm yVp dotF dotF_toR dotF_apply)

theorem ev_site (F : Fn) (s : ℤ × ℤ) : ev F s.1 s.2 = F ⬝ᵥ toR (site s) := by rw [yS]; rfl
theorem rM (F : Fn) : rhoM F = F ⬝ᵥ toR Um := by rw [yUm]; simp only [rhoM, ev]; ring
theorem rP (m : ℤ) (F : Fn) : rhoP m F = F ⬝ᵥ toR (Up m) := by rw [yUp]; simp only [rhoP, ev]; ring
theorem sM (F : Fn) : sigM F = F ⬝ᵥ toR Vm := by rw [yVm]; simp only [sigM, ev]; ring
theorem sP (n : ℤ) (F : Fn) : sigP n F = F ⬝ᵥ toR (Vp n) := by rw [yVp]; simp only [sigP, ev]; ring

/-- `E(𝓚)` is the set of the forms `F ↦ F ⬝ᵥ x`, `x ∈ pts` -/
theorem E_all {m n : ℤ} {K : Finset (ℤ × ℤ)} {P : (Fn → ℝ) → Prop} :
    (∀ e ∈ E m n K, P e) ↔ ∀ x ∈ pts m n (S m n K), P fun F => F ⬝ᵥ toR x := by
  have a1 : (rhoM : Fn → ℝ) = fun F => F ⬝ᵥ toR Um := funext rM
  have a2 : (rhoP m : Fn → ℝ) = fun F => F ⬝ᵥ toR (Up m) := funext (rP m)
  have a3 : (sigM : Fn → ℝ) = fun F => F ⬝ᵥ toR Vm := funext sM
  have a4 : (sigP n : Fn → ℝ) = fun F => F ⬝ᵥ toR (Vp n) := funext (sP n)
  constructor
  · rintro h x (⟨s, hs, rfl⟩ | hx)
    · have := h _ (Or.inl ⟨s, hs, rfl⟩)
      simpa only [ev_site] using this
    · rcases hx with rfl | rfl | rfl | rfl
      · rw [← a1]; exact h _ (Or.inr (Or.inl rfl))
      · rw [← a2]; exact h _ (Or.inr (Or.inr (Or.inl rfl)))
      · rw [← a3]; exact h _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · rw [← a4]; exact h _ (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · rintro h e (⟨s, hs, rfl⟩ | rfl | rfl | rfl | rfl)
    · simp only [ev_site]; exact h _ (RatPU.mS hs)
    · rw [a1]; exact h _ RatPU.mUm
    · rw [a2]; exact h _ RatPU.mUp
    · rw [a3]; exact h _ RatPU.mVm
    · rw [a4]; exact h _ RatPU.mVp

theorem r_eq (t : ℤ) : r t = rr t := by
  unfold r rr
  split_ifs with h
  · rw [Int.odd_iff] at h; omega
  · rw [Int.not_odd_iff_even, Int.even_iff] at h; omega
theorem Dl_eq (t : ℤ) : Dl t = dl t := by unfold Dl R dl; rw [r_eq]

theorem dot_cast (f x : Z5) : toR f ⬝ᵥ toR x = ((f ⬝ᵥ x : ℤ) : ℝ) := by rw [← dotF_apply, dotF_toR]

theorem w_eq (c s : ℤ × ℤ) : w c s.1 s.2 = ((ord c ⬝ᵥ site s : ℤ) : ℝ) := by
  unfold ord; rw [RatPU.ev_mixed]; unfold w; rw [r_eq, r_eq, Dl_eq, Dl_eq]; push_cast; ring

def sp5 (m n : ℤ) : Fin 5 → Z5 := ![X1, X2 m, Y1, Y2 n, Zf m n]
theorem spec_iff {m n : ℤ} {f : Z5} : f ∈ spec m n ↔ ∃ i, f = sp5 m n i := by
  simp [spec, sp5, Fin.exists_fin_succ]
theorem ev_mix (a b A B L : ℤ) (x z : ℝ) : ev (toR (mixed a b A B L)) x z = q a b A B L x z := by
  simp [ev, toR, mixed, q]; ring
theorem ev_ord (c : ℤ × ℤ) (x z : ℝ) : ev (toR (ord c)) x z = w c x z := by
  unfold ord; rw [ev_mix]; unfold w q; rw [r_eq, r_eq, Dl_eq, Dl_eq]; push_cast; ring
theorem ev_sp (m n : ℤ) (i : Fin 5) (x z : ℝ) : ev (toR (sp5 m n i)) x z = ws m n i x z := by
  fin_cases i <;> exact ev_mix _ _ _ _ _ _ _
theorem ev_H (s : ℤ) (x z : ℝ) : ev (toR (Hf s)) x z = (x - s) * (x - s - 1) := by simp [ev, toR, Hf]; ring
theorem ev_K (s : ℤ) (x z : ℝ) : ev (toR (Kf s)) x z = (z - s) * (z - s - 1) := by simp [ev, toR, Kf]; ring
theorem ev_1 (x z : ℝ) : ev (toR RatPU.ht) x z = 1 := by simp [ev, toR, RatPU.ht]
theorem ws_eq (m n : ℤ) (i : Fin 5) (s : ℤ × ℤ) : ws m n i s.1 s.2 = ((sp5 m n i ⬝ᵥ site s : ℤ) : ℝ) := by
  rw [← ev_sp, ev_site, dot_cast]

theorem ev_inj {F G : Fn} (h : ∀ x z, ev F x z = ev G x z) : F = G := by
  have h0 := h 0 0; have h1 := h 1 0; have h2 := h (-1) 0; have h3 := h 0 1; have h4 := h 0 (-1)
  simp only [ev] at h0 h1 h2 h3 h4
  funext i; fin_cases i <;> simp <;> linarith

/-- the basic functions are the selected forms -/
theorem basic_eq (m n : ℤ) (K : Finset (ℤ × ℤ)) : basic m n K = toR '' sel m n K := by
  ext F
  constructor
  · rintro (h | ⟨s, h1, h2, h⟩ | ⟨s, h1, h2, h⟩ | ⟨c, hc, h⟩ | ⟨i, h⟩)
    · exact ⟨RatPU.ht, Or.inl (Or.inl (Or.inl (Or.inl rfl))), ev_inj fun x z => by rw [ev_1, h]⟩
    · exact ⟨Hf s, RatPU.Hf_mem h1 h2, ev_inj fun x z => by rw [ev_H, h]⟩
    · exact ⟨Kf s, RatPU.Kf_mem h1 h2, ev_inj fun x z => by rw [ev_K, h]⟩
    · exact ⟨ord c, RatPU.ord_mem hc, ev_inj fun x z => by rw [ev_ord, h]⟩
    · exact ⟨sp5 m n i, RatPU.spec_mem (spec_iff.2 ⟨i, rfl⟩), ev_inj fun x z => by rw [ev_sp, h]⟩
  · rintro ⟨f, hf, rfl⟩
    rcases RatPU.kinds hf with rfl | ⟨s, h1, h2, rfl⟩ | ⟨s, h1, h2, rfl⟩ | ⟨c, hc, rfl⟩ | hs
    · exact Or.inl ev_1
    · exact Or.inr (Or.inl ⟨s, h1, h2, ev_H s⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨s, h1, h2, ev_K s⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hc, ev_ord c⟩)))
    · obtain ⟨i, rfl⟩ := spec_iff.1 hs
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, ev_sp m n i⟩)))

theorem rr_mod (t : ℤ) : rr t = 1 ∧ t % 2 = 1 ∨ rr t = 2 ∧ t % 2 = 0 := RatPU.rr_cases t

/-- all but at most one corner in the two notations -/
theorem three_of {T : Set (ℤ × ℤ)} {c : ℤ × ℤ} {i k : ℤ} (hi : i = 0 ∨ i = 2) (hk : k = 0 ∨ k = 2)
    (h : ThreeCorners T c (rr c.1 + i) (rr c.2 + k)) : Three T c.1 c.2 (rr c.1 + i) (rr c.2 + k) := by
  obtain ⟨s₀, h⟩ := h
  have hr1 := rr_mod c.1
  have hr2 := rr_mod c.2
  have mem : ∀ σ τ : ℤ, (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) → ((c.1 + σ * (rr c.1 + i)) / 2, (c.2 + τ * (rr c.2 + k)) / 2) ≠ s₀ →
      ((c.1 + σ * (rr c.1 + i)) / 2, (c.2 + τ * (rr c.2 + k)) / 2) ∈ T := by
    intro σ τ hσ hτ hne
    have e1 := RatPU.half c.1 σ i hσ hi
    have e2 := RatPU.half c.2 τ k hτ hk
    refine h _ ?_ ?_ hne
    · show |2 * ((c.1 + σ * (rr c.1 + i)) / 2) - c.1| = _
      rw [e1]
      rcases hσ with rfl | rfl
      · rw [one_mul, abs_of_nonneg (by omega)]
      · rw [neg_one_mul, abs_neg, abs_of_nonneg (by omega)]
    · show |2 * ((c.2 + τ * (rr c.2 + k)) / 2) - c.2| = _
      rw [e2]
      rcases hτ with rfl | rfl
      · rw [one_mul, abs_of_nonneg (by omega)]
      · rw [neg_one_mul, abs_neg, abs_of_nonneg (by omega)]
  by_cases hex : ∃ σ τ : ℤ, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧ ((c.1 + σ * (rr c.1 + i)) / 2, (c.2 + τ * (rr c.2 + k)) / 2) = s₀
  · obtain ⟨σ, τ, hσ, hτ, e⟩ := hex
    refine ⟨σ, τ, hσ, hτ, fun σ' τ' h1 h2 hne => mem σ' τ' h1 h2 fun e' => hne ?_⟩
    have e3 := e'.trans e.symm
    rw [Prod.mk.injEq] at e3
    have a1 := RatPU.half c.1 σ i hσ hi
    have a2 := RatPU.half c.2 τ k hτ hk
    have a3 := RatPU.half c.1 σ' i h1 hi
    have a4 := RatPU.half c.2 τ' k h2 hk
    rw [e3.1] at a3
    rw [e3.2] at a4
    have b1 : σ' = σ := by
      rcases hσ with rfl | rfl <;> rcases h1 with rfl | rfl <;> omega
    have b2 : τ' = τ := by
      rcases hτ with rfl | rfl <;> rcases h2 with rfl | rfl <;> omega
    rw [b1, b2]
  · push Not at hex
    exact ⟨1, 1, Or.inl rfl, Or.inl rfl, fun σ' τ' h1 h2 _ => mem σ' τ' h1 h2 (hex σ' τ' h1 h2)⟩

theorem corners_of {T T' : Set (ℤ × ℤ)} (hT : T ⊆ T') {c : ℤ × ℤ} {i k : ℤ} (hi : i = 0 ∨ i = 2) (hk : k = 0 ∨ k = 2)
    (h : Three T c.1 c.2 (rr c.1 + i) (rr c.2 + k)) : ThreeCorners T' c (rr c.1 + i) (rr c.2 + k) := by
  obtain ⟨σ, τ, hσ, hτ, h⟩ := h
  have hr1 := rr_mod c.1
  have hr2 := rr_mod c.2
  refine ⟨((c.1 + σ * (rr c.1 + i)) / 2, (c.2 + τ * (rr c.2 + k)) / 2), fun s h1 h2 hne => hT ?_⟩
  obtain ⟨σ', h3, h4⟩ : ∃ σ' : ℤ, (σ' = 1 ∨ σ' = -1) ∧ s.1 = (c.1 + σ' * (rr c.1 + i)) / 2 := by
    rcases abs_eq (by omega : (0 : ℤ) ≤ rr c.1 + i) |>.1 h1 with e | e
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  obtain ⟨τ', h5, h6⟩ : ∃ τ' : ℤ, (τ' = 1 ∨ τ' = -1) ∧ s.2 = (c.2 + τ' * (rr c.2 + k)) / 2 := by
    rcases abs_eq (by omega : (0 : ℤ) ≤ rr c.2 + k) |>.1 h2 with e | e
    · exact ⟨1, Or.inl rfl, by omega⟩
    · exact ⟨-1, Or.inr rfl, by omega⟩
  have hs : s = ((c.1 + σ' * (rr c.1 + i)) / 2, (c.2 + τ' * (rr c.2 + k)) / 2) := Prod.ext h4 h6
  rw [hs]
  refine h σ' τ' h3 h5 fun e => hne ?_
  rw [Prod.mk.injEq] at e
  rw [hs, e.1, e.2]

theorem S_nnO {m n : ℤ} {K : Finset (ℤ × ℤ)} {s : ℤ × ℤ} (h : s ∈ S m n K) : (∀ c ∈ K, 0 ≤ ord c ⬝ᵥ site s) ∧ ∀ f ∈ spec m n, 0 ≤ f ⬝ᵥ site s := by
  refine ⟨fun c hc => ?_, fun f hf => ?_⟩
  · have := h.2.1 c hc; rw [w_eq] at this; exact_mod_cast this
  · obtain ⟨i, rfl⟩ := spec_iff.1 hf
    have := h.2.2 i; rw [ws_eq] at this; exact_mod_cast this

theorem S_of {m n : ℤ} {K : Finset (ℤ × ℤ)} {s : ℤ × ℤ} (hb : 0 ≤ s.1 ∧ s.1 ≤ m ∧ 0 ≤ s.2 ∧ s.2 ≤ n) (h1 : ∀ c ∈ K, 0 ≤ ord c ⬝ᵥ site s)
    (h2 : ∀ f ∈ spec m n, 0 ≤ f ⬝ᵥ site s) : s ∈ S m n K :=
  ⟨hb, fun c hc => by rw [w_eq]; exact_mod_cast h1 c hc, fun i => by rw [ws_eq]; exact_mod_cast h2 _ (spec_iff.2 ⟨i, rfl⟩)⟩

theorem req_iff {m n : ℤ} {P : ℤ × ℤ → Prop} : (∀ s ∈ req m n, P s) ↔ ∀ i j, P (contacts m n i j) := by
  simp [req, contacts, Fin.forall_fin_succ, and_assoc]

/-- the printed definition gives the one of the library, for the full set `S(𝓚)` -/
theorem adm_of {m n : ℤ} {K : Finset (ℤ × ℤ)} (h : Admissible m n K) : Adm m n K (S m n K) := by
  have t1 : ∀ c ∈ K, Three (S m n K) c.1 c.2 (rr c.1 + 0) (rr c.2 + 2) := fun c hc =>
    three_of (Or.inl rfl) (Or.inr rfl) (by have := (h.S2 c hc).1; rw [R, r_eq, r_eq] at this; rwa [add_zero])
  have t2 : ∀ c ∈ K, Three (S m n K) c.1 c.2 (rr c.1 + 2) (rr c.2 + 0) := fun c hc =>
    three_of (Or.inr rfl) (Or.inl rfl) (by have := (h.S2 c hc).2; rw [R, r_eq, r_eq] at this; rwa [add_zero])
  have hm := h.hm
  have hn := h.hn
  refine ⟨hm, hn, fun s hs => hs.1, fun x h1 h2 => ?_, fun z h1 h2 => ?_, h.centres, h.S1a, h.S1b,
    fun c hc => by have := t1 c hc; rwa [add_zero] at this, fun c hc => by have := t2 c hc; rwa [add_zero (rr c.2)] at this,
    req_iff.2 h.S3, fun c hc s hs => (S_nnO hs).1 c hc, fun f hf s hs => (S_nnO hs).2 f hf⟩
  · obtain ⟨a, σ, e, a1, a2, hσ, he, rfl⟩ := RatPU.pick hm h1 h2
    obtain ⟨b, hb⟩ := h.S1a a a1 a2
    rcases he with rfl | rfl
    · exact RatPU.three_col (t1 _ hb) hσ
    · exact RatPU.three_col (t2 _ hb) hσ
  · obtain ⟨b, τ, e, b1, b2, hτ, he, rfl⟩ := RatPU.pick hn h1 h2
    obtain ⟨a, ha⟩ := h.S1b b b1 b2
    rcases he with rfl | rfl
    · exact RatPU.three_row (t2 _ ha) hτ
    · exact RatPU.three_row (t1 _ ha) hτ

/-- the definition of the library, for any set of sites, gives the printed one -/
theorem of_adm {m n : ℤ} {K : Finset (ℤ × ℤ)} {T : Set (ℤ × ℤ)} (h : Adm m n K T) : Admissible m n K := by
  have hT : T ⊆ S m n K := fun s hs => S_of (h.box s hs) (fun c hc => h.nnO c hc s hs) fun f hf => h.nnS f hf s hs
  refine ⟨h.hm, h.hn, h.cen, h.cenA, h.cenB, fun c hc => ⟨?_, ?_⟩, req_iff.1 fun s hs => hT (h.sp s hs)⟩
  · have := corners_of hT (i := 0) (k := 2) (Or.inl rfl) (Or.inr rfl) (by rw [add_zero]; exact h.rect1 c hc)
    rw [R, r_eq, r_eq]; rwa [add_zero] at this
  · have := corners_of hT (i := 2) (k := 0) (Or.inr rfl) (Or.inl rfl) (by rw [add_zero]; exact h.rect2 c hc)
    rw [R, r_eq, r_eq]; rwa [add_zero (rr c.2)] at this

theorem extreme_iff {m n : ℤ} {K : Finset (ℤ × ℤ)} {F : Fn} : Extreme m n K F ↔ F ≠ 0 ∧ (∀ x ∈ pts m n (S m n K), 0 ≤ F ⬝ᵥ toR x) ∧
    ∀ y : Fn, (∀ x ∈ pts m n (S m n K), F ⬝ᵥ toR x = 0 → y ⬝ᵥ toR x = 0) → ∃ c : ℝ, y = c • F := by
  unfold Extreme
  rw [E_all (P := fun e => 0 ≤ e F)]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun y => ?_))
  rw [E_all (P := fun e => e F = 0 → e y = 0)]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rintro ⟨c, rfl⟩ x hx h0
  have h0' : F ⬝ᵥ toR x = 0 := h0
  show (c • F) ⬝ᵥ toR x = 0
  rw [smul_dotProduct, h0', smul_zero]

theorem toR_inj : Function.Injective toR := fun f g h => funext fun i => by
  have := congrFun h i; simpa [toR] using this

theorem extreme_int {m n : ℤ} {K : Finset (ℤ × ℤ)} {f : Z5} (h1 : ∀ x ∈ pts m n (S m n K), 0 ≤ f ⬝ᵥ x) (h2 : ∃ x ∈ pts m n (S m n K), 0 < f ⬝ᵥ x)
    (h3 : ∀ y : Fin 5 → ℝ, (∀ x ∈ pts m n (S m n K), f ⬝ᵥ x = 0 → y ⬝ᵥ toR x = 0) → ∃ c : ℝ, y = c • toR f) : Extreme m n K (toR f) := by
  refine extreme_iff.2 ⟨fun h0 => ?_, fun x hx => by rw [dot_cast]; exact_mod_cast h1 x hx, fun y hy => h3 y fun x hx h0 => hy x hx (by rw [dot_cast, h0, Int.cast_zero])⟩
  obtain ⟨x, -, hx⟩ := h2
  have := dot_cast f x
  rw [h0, zero_dotProduct] at this
  have h4 : f ⬝ᵥ x = 0 := by exact_mod_cast this.symm
  omega

theorem lemma_14_2 : Lemma_14_2 := by
  intro m n K h
  have hA := adm_of h
  rw [basic_eq]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    exact extreme_int (RatPU.sel_nonneg hA hf) (RatPU.sel_pos hA hf) (RatPU.sel_rank hA hf)
  · rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ hne ⟨c, -, e⟩
    exact hne (congrArg toR (RatPU.sel_indep hA hf hg (RatPU.cross e)).symm)

theorem count : Count := by
  intro m n K h
  rw [basic_eq, Set.ncard_image_of_injective _ toR_inj, ← RatPU.selF_coe, Set.ncard_coe_finset]
  exact RatPU.selF_card (adm_of h)

theorem lemma_14_4 : Lemma_14_4 := by
  intro m n F
  simp only [contacts, sigM, rhoM, rhoP, sigP, ev, Matrix.cons_val]
  push_cast
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- a function with rational coefficients is a positive multiple of an integer one, with the factor 1 if it is an integer one -/
theorem scale (F : Fn) (h : ∀ i, ∃ t : ℚ, F i = (t : ℝ)) : ∃ (f : Z5) (s : ℝ), 0 < s ∧ toR f = s • F ∧ ((∃ g, F = toR g) → s = 1) := by
  by_cases hg : ∃ g, F = toR g
  · obtain ⟨g, rfl⟩ := hg
    exact ⟨g, 1, one_pos, (one_smul _ _).symm, fun _ => rfl⟩
  · choose t ht using h
    have hd : ∀ i, (t i).den ∣ ∏ j, (t j).den := fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    choose u hu using hd
    refine ⟨fun i => (t i).num * u i, ((∏ j, (t j).den : ℕ) : ℝ), ?_, funext fun i => ?_, fun h => absurd h hg⟩
    · exact_mod_cast Finset.prod_pos fun j _ => (t j).pos
    · rw [Pi.smul_apply, smul_eq_mul, ht i, hu i]
      have h1 : ((t i : ℚ) : ℝ) * ((t i).den : ℝ) = (t i).num := by exact_mod_cast Rat.mul_den_eq_num (t i)
      simp only [toR]
      push_cast
      rw [← h1]; ring

theorem theorem_14_3 : Theorem_14_3 := by
  classical
  intro m n K hK G hq hb hE hN
  have hA := adm_of hK
  choose! f s hs hf h1 using fun F (hF : F ∈ G) => scale F (hq F hF)
  have hfi : ∀ F ∈ G, ∀ F' ∈ G, ∀ c : ℝ, toR (f F') = c • toR (f F) → F' = F := by
    intro F hF F' hF' c e
    by_contra hne
    have h0 := (hs F' hF').ne'
    have e2 : F' = ((s F')⁻¹ * (c * s F)) • F := by
      rw [mul_smul, mul_smul, ← hf F hF, ← e, hf F' hF', smul_smul, inv_mul_cancel₀ h0, one_smul]
    refine hN F hF F' hF' (Ne.symm hne) ⟨_, fun hc => ?_, e2⟩
    rw [hc, zero_smul] at e2
    exact (hE F' hF').1 e2
  let H : Finset Z5 := G.image f
  have hsub : sel m n K ⊆ (H : Set Z5) := fun g hg => by
    have hgG : toR g ∈ G := hb (by rw [basic_eq]; exact ⟨g, hg, rfl⟩)
    have e := hf _ hgG
    rw [h1 _ hgG ⟨g, rfl⟩, one_smul] at e
    exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨_, hgG, toR_inj e⟩)
  have dotS : ∀ F ∈ G, ∀ x, ((f F ⬝ᵥ x : ℤ) : ℝ) = s F * (F ⬝ᵥ toR x) := fun F hF x => by
    rw [← dot_cast, hf F hF, smul_dotProduct, smul_eq_mul]
  have hD : DualData (pts m n (S m n K)) (sel m n K) H := by
    refine ⟨fun g hg => hsub hg, ?_, ?_, ?_, ?_, RatPU.sel_span hA hsub⟩
    · intro h hh x hx
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hh
      have := mul_nonneg (hs F hF).le ((extreme_iff.1 (hE F hF)).2.1 x hx)
      rw [← dotS F hF] at this
      exact_mod_cast this
    · intro h hh
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hh
      by_contra hcon
      push Not at hcon
      obtain ⟨hF0, hFn, hFr⟩ := extreme_iff.1 (hE F hF)
      have hz : ∀ x ∈ pts m n (S m n K), F ⬝ᵥ toR x = 0 := fun x hx => by
        have a := hcon x hx
        have b : s F * (F ⬝ᵥ toR x) ≤ 0 := by rw [← dotS F hF]; exact_mod_cast a
        have c := hFn x hx
        have d := hs F hF
        nlinarith [mul_nonneg d.le c, (mul_eq_zero.1 (le_antisymm b (mul_nonneg d.le c))).resolve_left d.ne']
      have hm := hA.hm
      have hn := hA.hn
      have a1 := hz _ RatPU.mUm; rw [yUm] at a1
      have a2 := hz _ RatPU.mUp; rw [yUp] at a2
      have a3 := hz _ RatPU.mVm; rw [yVm] at a3
      have a4 := hz _ RatPU.mVp; rw [yVp] at a4
      have a5 := hz _ (RatPU.mS (hA.sp (0, 5) (by simp [req]))); rw [yS] at a5
      have hm' : (11 : ℝ) ≤ m := by exact_mod_cast hm
      have hn' : (11 : ℝ) ≤ n := by exact_mod_cast hn
      have b2 : F 2 = 0 := by
        have : F 2 * (2 * m + 2) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right (by linarith)
      have b4 : F 4 = 0 := by
        have : F 4 * (2 * n + 2) = 0 := by linarith
        exact (mul_eq_zero.1 this).resolve_right (by linarith)
      have b1 : F 1 = 0 := by linarith
      have b3 : F 3 = 0 := by linarith
      rw [b1, b2, b3, b4] at a5
      have b0 : F 0 = 0 := by linarith
      exact hF0 (funext fun i => by fin_cases i <;> assumption)
    · intro h hh y hy
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hh
      obtain ⟨c, hc⟩ := (extreme_iff.1 (hE F hF)).2.2 y fun x hx h0 => hy x hx (by
        have := dotS F hF x
        rw [h0, mul_zero] at this
        exact_mod_cast this)
      exact ⟨c * (s F)⁻¹, by rw [hc, hf F hF, smul_smul, mul_assoc, inv_mul_cancel₀ (hs F hF).ne', mul_one]⟩
    · intro h hh h' hh' c e
      obtain ⟨F, hF, rfl⟩ := Finset.mem_image.1 hh
      obtain ⟨F', hF', rfl⟩ := Finset.mem_image.1 hh'
      rw [hfi F hF F' hF' c e]
  have hR := RatPU.partA_proved m n K _ hA
  obtain ⟨L, hL⟩ := RatPU.level_exists hD
  obtain ⟨j, hj⟩ : ∃ j, L j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h2 := hL _ (hsub (Or.inl (Or.inl (Or.inl (Or.inl rfl))) : RatPU.ht ∈ _))
    rw [show L = 0 from funext hcon, dotProduct_zero] at h2
    exact lt_irrefl _ h2
  obtain ⟨e, he⟩ := RatPU.chart_exists L j hj
  have finj : ∀ F ∈ G, ∀ F' ∈ G, f F = f F' → F = F' := fun F hF F' hF' h => hfi F' hF' F hF 1 (by rw [one_smul, h])
  let σ : G ≃ H := Equiv.ofBijective (fun F => ⟨f F.1, Finset.mem_image_of_mem f F.2⟩)
    ⟨fun F F' h => Subtype.ext (finj _ F.2 _ F'.2 (congrArg Subtype.val h)), fun h => by
      obtain ⟨F, hF, e⟩ := Finset.mem_image.1 h.2
      exact ⟨⟨F, hF⟩, Subtype.ext e⟩⟩
  have a1 := PU6.HPoly_equiv _ σ (RatPU.HPoly_map _ e (RatPU.homog_poly hD))
  have a2 := PU6.HPU_equiv _ σ (RatPU.HPU_map _ e (RatPU.homog_unique hR hD))
  set x : G → ℝ × (Fin 4 → ℝ) := (fun h : H => e (toR h.1)) ∘ σ with hx
  have hxF : ∀ F : G, x F = e (toR (f F.1)) := fun F => rfl
  have a3 : ∀ F, 0 < (x F).1 := fun F => by
    rw [hxF, he]
    show 0 < dotF L (toR (f F.1))
    rw [dotF_toR]; exact_mod_cast hL _ (Finset.mem_image_of_mem f F.2)
  obtain ⟨c1, c2⟩ := RatPU.affine_direct x a1 a2 a3
  set v : G → Fin 4 → ℝ := fun i => (1 / (x i).1) • (x i).2 with hv
  have hV := vertices_of_list v c1.2
  refine ⟨e.trans (consE 4), convexHull ℝ (Set.range v), poly_of_list v c1, unique_of_list v c1 c2, ?_, ?_, fun F => if hF : F ∈ G then v ⟨F, hF⟩ else 0, ?_, ?_⟩
  · rw [hV, ← Set.image_univ, Set.ncard_image_of_injective _ c1.2.injective, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_coe]
  · rw [hV]
    rintro _ ⟨F, rfl⟩ i
    refine RatPU.IsQ.quot (a := (x F).1) (b := (x F).2 i) ?_ ?_
    · rw [hxF, he]; show RatPU.IsQ (dotF L (toR (f F.1))); rw [dotF_toR]; exact RatPU.IsQ.int _
    · rw [hxF, he]; exact RatPU.IsQ.int _
  · rw [hV]
    refine ⟨fun F hF => ?_, fun F hF F' hF' h => ?_, ?_⟩
    · have hF' : F ∈ G := hF
      simp only [hF', dif_pos]; exact ⟨_, rfl⟩
    · have a : F ∈ G := hF
      have b : F' ∈ G := hF'
      simp only [a, b, dif_pos] at h
      exact congrArg Subtype.val (c1.2.injective h)
    · rintro _ ⟨F, rfl⟩
      exact ⟨F.1, F.2, by simp only [F.2, dif_pos]⟩
  · intro F hF
    have p1 := a3 ⟨F, hF⟩
    have p2 := hs F hF
    refine ⟨(s F)⁻¹ * (x ⟨F, hF⟩).1, mul_pos (inv_pos.2 p2) p1, ?_⟩
    have e1 : e F = (s F)⁻¹ • x ⟨F, hF⟩ := by
      rw [hxF, hf F hF, map_smul, smul_smul, inv_mul_cancel₀ p2.ne', one_smul]
    have e2 : x ⟨F, hF⟩ = (x ⟨F, hF⟩).1 • ((1, v ⟨F, hF⟩) : ℝ × (Fin 4 → ℝ)) := by
      ext1
      · simp
      · simp only [hv, Prod.smul_snd, smul_smul]
        rw [mul_one_div_cancel p1.ne', one_smul]
    simp only [hF, dif_pos]
    show consE 4 (e F) = _
    rw [e1, mul_smul, map_smul]
    congr 1
    conv_lhs => rw [e2]
    rw [map_smul]; rfl

/-! ### Proposition 14.5 -/
/-- every site of the rectangle that is not listed has a negative selected form -/
def fullB (m n : ℕ) (O : List (ℤ × ℤ)) (T : RatPU.Rows) : Bool :=
  (List.range (m + 1)).all fun x => (List.range (n + 1)).all fun z =>
    RatPU.memB T x z || (RatPU.mx m n O).any fun t => decide (RatPU.mv t x z < 0)

theorem full {m n : ℕ} {O : List (ℤ × ℤ)} {T : RatPU.Rows} (h : fullB m n O T = true) (hA : Adm m n O.toFinset (RatPU.Sof T)) :
    S m n O.toFinset = RatPU.Sof T := by
  refine Set.Subset.antisymm (fun s hs => ?_) fun s hs => S_of (hA.box s hs) (fun c hc => hA.nnO c hc s hs) fun f hf => hA.nnS f hf s hs
  obtain ⟨b1, b2, b3, b4⟩ := hs.1
  simp only [fullB, List.all_eq_true, List.mem_range, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at h
  have e1 : ((s.1.toNat : ℕ) : ℤ) = s.1 := Int.toNat_of_nonneg b1
  have e2 : ((s.2.toNat : ℕ) : ℤ) = s.2 := Int.toNat_of_nonneg b3
  have := h s.1.toNat (by omega) s.2.toNat (by omega)
  rw [e1, e2] at this
  rcases this with h0 | ⟨t, ht, h0⟩
  · exact h0
  · exfalso
    rw [← RatPU.mv_eq] at h0
    rcases List.mem_append.1 ht with ht | ht
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ht
      exact absurd ((S_nnO hs).1 c (List.mem_toFinset.2 hc)) (not_le.2 h0)
    · have : RatPU.mxZ t ∈ spec (m : ℤ) n := by
        simp only [RatPU.specM, List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl <;> simp [spec, RatPU.mxZ, X1, X2, Y1, Y2, Zf]
      exact absurd ((S_nnO hs).2 _ this) (not_le.2 h0)

theorem fn_eq (f : ℤ × ℤ × ℤ × ℤ × ℤ) : fn f = toR (RatPU.toZ f) := by
  funext i; fin_cases i <;> rfl

theorem finite_part {m n : ℕ} {O : List (ℤ × ℤ)} {T : RatPU.Rows} {L : List RatPU.Cert} (h1 : RatPU.admB m n O T = true)
    (h2 : L.all (RatPU.okF m n T) = true) (h3 : RatPU.npB m n O L = true) (h4 : fullB m n O T = true) :
    Admissible m n O.toFinset ∧ (∀ f ∈ L.map Prod.fst, Extreme m n O.toFinset (fn f)) ∧
      (basic m n O.toFinset ∪ fn '' {f | f ∈ L.map Prod.fst}).ncard = m + n + 10 + O.length + L.length ∧
      NoTwoProportional (basic m n O.toFinset ∪ fn '' {f | f ∈ L.map Prod.fst}) := by
  classical
  have hA := RatPU.admB_spec h1
  have hS := full h4 hA
  have hc := RatPU.selF_card hA
  have hAd := of_adm hA
  rw [List.all_eq_true] at h2
  have h3' := h3
  simp only [RatPU.npB, Bool.and_eq_true, decide_eq_true_eq] at h3'
  have PZ : ((L.map Prod.fst).map RatPU.toZ).Pairwise fun f g => ¬ ∀ i j : Fin 5, f i * g j = f j * g i :=
    List.pairwise_map.2 ((RatPU.pwB_spec h3'.1.2).imp fun h => RatPU.npF_spec h)
  have ND : ((L.map Prod.fst).map RatPU.toZ).Nodup := PZ.imp fun h e => h (by subst e; intro i j; ring)
  have ok : ∀ f ∈ L.map Prod.fst, RatPU.Fine m n T f := fun f hf => by
    obtain ⟨c, hcL, rfl⟩ := List.mem_map.1 hf
    exact RatPU.okF_spec (h2 c hcL)
  have np : ∀ f ∈ L.map Prod.fst, ∀ g ∈ sel m n O.toFinset, ¬ ∀ i j : Fin 5, g i * RatPU.toZ f j = g j * RatPU.toZ f i := fun f hf g hg =>
    RatPU.np_sel h3 hf (ok f hf).1 (ok f hf).2.1 hg
  have hU : basic m n O.toFinset ∪ fn '' {f | f ∈ L.map Prod.fst} =
      toR '' ((RatPU.selF m n O.toFinset ∪ ((L.map Prod.fst).map RatPU.toZ).toFinset : Finset Z5) : Set Z5) := by
    rw [basic_eq, Finset.coe_union, Set.image_union, RatPU.selF_coe]
    congr 1
    ext F
    simp only [Set.mem_image, Set.mem_setOf_eq, List.coe_toFinset, List.mem_map]
    constructor
    · rintro ⟨g, ⟨c, hc, rfl⟩, rfl⟩; exact ⟨_, ⟨_, ⟨c, hc, rfl⟩, rfl⟩, (fn_eq _).symm⟩
    · rintro ⟨_, ⟨_, ⟨c, hc, rfl⟩, rfl⟩, rfl⟩; exact ⟨_, ⟨c, hc, rfl⟩, fn_eq _⟩
  refine ⟨hAd, fun f hf => ?_, ?_, ?_⟩
  · rw [fn_eq]
    obtain ⟨-, -, a, b, c⟩ := ok f hf
    exact extreme_int (by rw [hS]; exact a) (by rw [hS]; exact b) (by rw [hS]; exact c)
  · rw [hU, Set.ncard_image_of_injective _ toR_inj, Set.ncard_coe_finset]
    have dj : Disjoint (RatPU.selF m n O.toFinset) ((L.map Prod.fst).map RatPU.toZ).toFinset := by
      rw [Finset.disjoint_left]
      intro f hf hf'
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hf')
      exact np t ht _ (RatPU.mem_selF.1 hf) fun i j => by ring
    rw [Finset.card_union_of_disjoint dj, List.toFinset_card_of_nodup ND, List.length_map, List.length_map]
    rw [List.toFinset_card_of_nodup h3'.1.1] at hc
    omega
  · rw [hU]
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ hne ⟨c, -, e⟩
    have E := RatPU.cross e
    have hne' : f ≠ g := fun h => hne (by rw [h])
    rw [Finset.mem_coe, Finset.mem_union, RatPU.mem_selF, List.mem_toFinset] at hf hg
    rcases hf with h | h <;> rcases hg with h' | h'
    · exact hne' (RatPU.sel_indep hA h h' E).symm
    · obtain ⟨t', ht', rfl⟩ := List.mem_map.1 h'
      exact np t' ht' f h (RatPU.cross_symm E)
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 h
      exact np t ht g h' E
    · exact RatPU.pw_all PZ _ h' _ h (Ne.symm hne') E

theorem full25 : fullB 25 25 RatPU.O25 RatPU.R25 = true := by decide +kernel
theorem full32 : fullB 32 32 RatPU.O32 RatPU.R32 = true := by decide +kernel
theorem c25 : centresOf row25 = RatPU.O25.toFinset := by decide +kernel
theorem c32 : centresOf row32 = RatPU.O32.toFinset := by decide +kernel
theorem t25 : add25 = RatPU.L25.map Prod.fst := by decide +kernel
theorem t32 : add32 = RatPU.L32.map Prod.fst := by decide +kernel

theorem prop_14_5_a : Prop_14_5_a := by
  obtain ⟨a, b, c, d⟩ := finite_part RatPU.a25 RatPU.f25 RatPU.p25 full25
  have hc : (centresOf row25).card = 45 := by decide +kernel
  have hl : add25.length = 119 := by decide +kernel
  unfold Prop_14_5_a
  rw [← t25, ← c25] at b c d
  rw [← c25] at a
  refine ⟨a, hc, ?_, hl, b, ?_, d⟩
  · have := count _ _ _ a; rw [hc] at this; push_cast at this; exact_mod_cast this
  · refine Eq.trans c ?_
    decide +kernel

theorem prop_14_5_b : Prop_14_5_b := by
  obtain ⟨a, b, c, d⟩ := finite_part RatPU.a32 RatPU.f32 RatPU.p32 full32
  have hc : (centresOf row32).card = 59 := by decide +kernel
  have hl : add32.length = 142 := by decide +kernel
  unfold Prop_14_5_b
  rw [← t32, ← c32] at b c d
  rw [← c32] at a
  refine ⟨a, hc, ?_, hl, b, ?_, d⟩
  · have := count _ _ _ a; rw [hc] at this; push_cast at this; exact_mod_cast this
  · refine Eq.trans c ?_
    decide +kernel

theorem row58_eq : row58 = RatPU.tabB := by decide +kernel

theorem b58 {b : ℤ → ℤ} (h : IsB58 b) (a : ℤ) (ha : 3 ≤ a) : b a = RatPU.bb a := by
  have small : ∀ a, 3 ≤ a → a < 135 → b a = RatPU.bb a := fun a h1 h2 => by
    have := h.1 (a - 3).toNat (by omega)
    rw [show (((a - 3).toNat : ℕ) : ℤ) + 3 = a by omega] at this
    rw [this, row58_eq]
    unfold RatPU.bb RatPU.ixB
    congr 2
    split_ifs <;> omega
  have big : ∀ k : ℕ, ∀ a : ℤ, 3 ≤ a → a < 135 + 9 * (k : ℤ) → b a = RatPU.bb a := by
    intro k
    induction k with
    | zero => intro a h1 h2; exact small a h1 (by push_cast at h2; omega)
    | succ k ih =>
      intro a h1 h2
      by_cases h3 : a < 135
      · exact small a h1 h3
      · push_cast at h2
        rw [h.2 a (by omega), ih (a - 9) (by omega) (by omega)]
        exact RatPU.bb_per (by omega) (by omega) (by omega)
  exact big a.toNat a ha (by omega)

theorem prop_14_5_c : Prop_14_5_c := by
  intro b hb m j hm hj
  have hK : Kmj b m j = RatPU.Os m j := by
    unfold Kmj RatPU.Os
    congr 1
    · exact Finset.image_congr fun a ha => by rw [b58 hb a (Finset.mem_Icc.1 (Finset.mem_coe.1 ha)).1]
    · interval_cases j <;> decide
  rw [hK]
  have hA := of_adm (RatPU.fam_adm hm j)
  refine ⟨hA, ?_⟩
  rw [count _ _ _ hA, RatPU.Os_card hm hj]
  ring

theorem b58_exists : ∃ b, IsB58 b := by
  have h : ∀ i : ℕ, i < 132 → RatPU.bb (i + 3) = row58.getD i 0 := by decide +kernel
  exact ⟨RatPU.bb, h, fun a ha => RatPU.bb_per (by omega) (by omega) (by omega)⟩


/-! ### The numbered formulas and Table 14.1 -/
def Eq_14_1 : Prop := ∀ (m n : ℤ) (F : Fn), (rhoM F = F 2 - F 1 ∧ rhoP m F = (2 * m + 1) * F 2 + F 1 ∧ sigM F = F 4 - F 3 ∧ sigP n F = (2 * n + 1) * F 4 + F 3) ∧
  ∀ t : ℝ, rhoM F = ev F (-1) t - ev F 0 t ∧ rhoP m F = ev F (m + 1) t - ev F m t ∧ sigM F = ev F t (-1) - ev F t 0 ∧ sigP n F = ev F t (n + 1) - ev F t n
def Eq_14_3 : Prop := ∀ (m n a b A B L : ℤ) (F : Fn), (∀ x z, ev F x z = q a b A B L x z) →
  rhoM F = 4 * A * (1 + a) ∧ rhoP m F = 4 * A * (2 * m + 1 - a) ∧ sigM F = 4 * B * (1 + b) ∧ sigP n F = 4 * B * (2 * n + 1 - b)
def Eq_14_5 : Prop := ∀ (c : ℤ × ℤ) (x z : ℤ), 5 ≤ |2 * x - c.1| ∨ 5 ≤ |2 * z - c.2| → 0 < w c x z
def Eq_14_9 : Prop := ∀ (m x z : ℤ), 71 ≤ m → 0 ≤ x → x ≤ m → 0 ≤ z → z ≤ 58 → 6 ≤ x → 0 ≤ ws m 58 0 x z ∧ 0 ≤ ws m 58 2 x z ∧ 0 ≤ ws m 58 3 x z
def Eq_14_10 : Prop := ∀ (m x z : ℤ), 71 ≤ m → 0 ≤ x → x ≤ m → 0 ≤ z → z ≤ 58 → x ≤ m - 7 ∨ (6 ≤ z ∧ z ≤ 52) → 0 ≤ ws m 58 1 x z ∧ 0 ≤ ws m 58 4 x z
/-- Table 14.1: zero at the contacts, and zero at exactly the listed end forms, positive at the others -/
def Table_14_1 : Prop := ∀ m n : ℤ, 11 ≤ m → 11 ≤ n → (∀ i j, ws m n i (contacts m n i j).1 (contacts m n i j).2 = 0) ∧
  ∀ (i : Fin 5) (F : Fn), (∀ x z, ev F x z = ws m n i x z) →
    (if i = 2 ∨ i = 3 then rhoM F = 0 else 0 < rhoM F) ∧ (if i = 4 then rhoP m F = 0 else 0 < rhoP m F) ∧
    (if i = 0 ∨ i = 1 then sigM F = 0 else 0 < sigM F) ∧ (if i = 4 then sigP n F = 0 else 0 < sigP n F)

theorem eq_14_1 : Eq_14_1 := by
  intro m n F
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun t => ⟨?_, ?_, ?_, ?_⟩⟩ <;> simp only [rhoM, rhoP, sigM, sigP, ev] <;> ring
theorem eq_14_3 : Eq_14_3 := by
  intro m n a b A B L F h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [rhoM, rhoP, sigM, sigP, h, q] <;> ring
theorem eq_14_5 : Eq_14_5 := by
  intro c x z h
  have key : 0 < Dl c.2 * ((2 * x - c.1) ^ 2 - r c.1 ^ 2) + Dl c.1 * ((2 * z - c.2) ^ 2 - r c.2 ^ 2) - Dl c.1 * Dl c.2 := by
    have h1 := sq_nonneg (2 * x - c.1)
    have h2 := sq_nonneg (2 * z - c.2)
    have h3 : 25 ≤ (2 * x - c.1) ^ 2 ∨ 25 ≤ (2 * z - c.2) ^ 2 := h.imp
      (fun h => by have := sq_abs (2 * x - c.1); nlinarith) (fun h => by have := sq_abs (2 * z - c.2); nlinarith)
    unfold Dl R r
    split_ifs <;> rcases h3 with h3 | h3 <;> norm_num <;> linarith
  unfold w
  exact_mod_cast key
theorem eq_14_9 : Eq_14_9 := by
  intro m x z _ _ _ _ _ h
  obtain ⟨a, b, c⟩ := RatPU.lft_of (s := (x, z)) (by simp only; omega)
  exact ⟨by rw [ws_eq m 58 0 (x, z)]; exact_mod_cast a, by rw [ws_eq m 58 2 (x, z)]; exact_mod_cast b, by rw [ws_eq m 58 3 (x, z)]; exact_mod_cast c⟩
theorem eq_14_10 : Eq_14_10 := by
  intro m x z _ _ _ _ _ h
  obtain ⟨a, b⟩ := RatPU.rgt_of (m := m) (s := (x, z)) (by simp only; omega)
  exact ⟨by rw [ws_eq m 58 1 (x, z)]; exact_mod_cast a, by rw [ws_eq m 58 4 (x, z)]; exact_mod_cast b⟩
theorem table_14_1 : Table_14_1 := by
  intro m n hm hn
  have hm' : (11 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (11 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨fun i j => ?_, fun i F h => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [ws, contacts, q] <;> ring
  · fin_cases i <;> simp [ws] at h <;> obtain ⟨a, b, c, d⟩ := eq_14_3 m n _ _ _ _ _ F h <;> rw [a, b, c, d] <;> norm_num <;>
      (try constructor) <;> (try constructor) <;> linarith

end UniquePolytopes.AsPrinted.Section14
