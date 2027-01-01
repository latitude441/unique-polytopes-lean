/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Restriction.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
(1) `Reg.continuous`, `Reg.mem`, `Biregular.homeo`: a quotient of polynomials without zeros of the denominator is continuous, and over the rational numbers its value at a point with coordinates in a field L is in L. So w ↦ Θ(cl w) is continuous on the realizations, and it factors through the quotient; the inverse is y ↦ cl (W y) with W continuous.
(2) `Biregular.fields`: both maps are given by such quotients. So a class has a member with all coordinates in L exactly if the point of S has all coordinates in L.
(3) `isolate`, `basic_points`: let x_0, .., x_(k-1) be points of ℝ^ν with real algebraic coordinates. S = {(i, x_i)} in ℝ^(1+ν) is a basic set. With l_i over ℚ, l_i(i') = 1 if i = i' and 0 if not, m_(i,n) = the minimal polynomial of x_(i,n), and rational lo < x_(i,n) < hi such that x_(i,n) is the only root of m_(i,n) in (lo, hi), S is given by  Π(t - i) = 0,  l_i(t) m_(i,n)(z_n) = 0,  Σ_i l_i(t)(z_n - lo_(i,n)) > 0,  Σ_i l_i(t)(hi_(i,n) - z_n) > 0.
(4) `proj_comb'`: rename the vertices by the bijection; a projective map that keeps the names carries faces to faces.
(5) `card_of_list`: a list of k realizations that meets each class exactly once gives a bijection from k numbers to the classes.

Notes on the statements. `Biregular Θ` is a hypothesis of (1) and (2); this file does not prove it for a polytope.

=== STATEMENTS
* continuous, mem, homeo, fields, basic_points : Words. A 4-polytope is given by the finite list of its vertices in R^4: points in convex position, affine span R^4, each vertex listed once; the vertices have names. A face is the set of the vertices at which an affine form that is >= 0 on all of them is 0. A realization of v is a 4-polytope with the same names and the same faces (sets of names). Two realizations are in one CLASS if a projective map that is defined on the whole first polytope carries each vertex to the vertex with the same name; reflections are allowed. M(v) is the set of the classes with the quotient topology of the space of ALL realizations. A class is OVER a subfield L of R if it has a member with all coordinates in L. A basic set over Q in R^nu is the set of the real points at which finitely many polynomials with rational coefficients are 0 and finitely many are > 0. Tools: a quotient of polynomials over Q without zeros of the denominator is continuous (`Reg.continuous`) and has values in L at points over L (`Reg.mem`).
* isolate : a real algebraic number is the only root of its minimal polynomial between two rational numbers
* proj_comb' : a projective map between two polytopes is an isomorphism of the face lattices, for each bijection of the vertices
-/

/-! # Universal: imp

An extract: this file holds only the declarations that the theorems of this repository use. -/

open MvPolynomial

namespace PT4.G

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

/-! ## 1. Regular functions -/
theorem reg_coord {Y ν : Type} (co : Y → ν → ℝ) (n : ν) : Reg co fun x => co x n := ⟨X n, 1, fun x => by simp⟩

theorem reg_const {Y ν : Type} (co : Y → ν → ℝ) (q : ℚ) : Reg co fun _ => (q : ℝ) := ⟨C q, 1, fun x => by simp⟩

theorem aeval_cont {ν : Type} (p : MvPolynomial ν ℚ) : Continuous fun x : ν → ℝ => aeval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p n hp => simp only [map_mul, aeval_X]; exact hp.mul (continuous_apply n)

theorem Reg.continuous {Y ν : Type} [TopologicalSpace Y] {co : Y → ν → ℝ} (hco : Continuous co) {f : Y → ℝ} (h : Reg co f) : Continuous f := by
  obtain ⟨p, q, h⟩ := h
  have e : f = fun x => aeval (co x) p / aeval (co x) q := funext fun x => (h x).2
  rw [e]
  exact ((aeval_cont p).comp hco).div ((aeval_cont q).comp hco) fun x => (h x).1

/-- a regular function takes values in L at the points over L -/
theorem Reg.mem {Y ν : Type} {co : Y → ν → ℝ} {f : Y → ℝ} (h : Reg co f) (L : Subfield ℝ) {x : Y} (hx : ∀ n, co x n ∈ L) : f x ∈ L := by
  obtain ⟨p, q, h⟩ := h
  have e : ∀ p : MvPolynomial ν ℚ, aeval (co x) p ∈ L := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simpa using L.add_mem hp hq
    | mul_X p n hp => simpa using L.mul_mem hp (hx n)
  rw [(h x).2]; exact L.div_mem (e p) (e q)

/-! ## 2. Maps that are regular in both directions -/
/-- biregular implies homeomorphism -/
theorem Biregular.homeo {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} {Θ : Cls v ≃ S} (h : Biregular Θ) : Homeo Θ := by
  obtain ⟨h1, W, h2, h3⟩ := h
  constructor
  · have hc : Continuous (coord (v := v)) := continuous_pi fun p => (continuous_apply p.2).comp ((continuous_apply p.1).comp continuous_subtype_val)
    have h4 : Continuous fun w : Real v => Θ (cl w) := Continuous.subtype_mk (continuous_pi fun n => (h1 n).continuous hc) _
    have h5 : ⇑Θ = Quotient.lift (s := setoid v) (fun w : Real v => Θ (cl w)) fun a b h => congrArg Θ (cl_eq.2 h) :=
      funext fun c => by obtain ⟨w, rfl⟩ := cl_surj c; rfl
    rw [h5]; exact h4.quotient_lift _
  · have h4 : Continuous W := Continuous.subtype_mk (continuous_pi fun x => continuous_pi fun i => (h3 x i).continuous continuous_subtype_val) _
    exact (continuous_quot_mk.comp h4).congr h2

/-- biregular implies the field statement -/
theorem Biregular.fields {V ν : Type} {d : ℕ} {v : V → Fin d → ℝ} {S : Set (ν → ℝ)} {Θ : Cls v ≃ S} (h : Biregular Θ) (c : Cls v) (L : Subfield ℝ) :
    Over c L ↔ ∀ n, (Θ c).1 n ∈ L := by
  obtain ⟨h1, W, h2, h3⟩ := h
  constructor
  · rintro ⟨w, rfl, hw⟩ n; exact (h1 n).mem L fun p => hw p.1 p.2
  · intro hc; exact ⟨W (Θ c), by rw [h2, Θ.symm_apply_apply], fun x i => (h3 x i).mem L hc⟩

/-! ## 3. A finite list of algebraic points is a basic set -/
/-- the points (i, x i) -/
def pts {k : ℕ} {ν : Type} (x : Fin k → ν → ℝ) (i : Fin k) : Option ν → ℝ := fun o => o.elim ((i : ℕ) : ℝ) (x i)

theorem pts_inj {k : ℕ} {ν : Type} (x : Fin k → ν → ℝ) : Function.Injective (pts x) := fun i j h => by
  have := congrFun h none
  exact Fin.ext (by simpa [pts] using this)

/-- a real algebraic number is the only root of its minimal polynomial between two rational numbers -/
theorem isolate {a : ℝ} (ha : IsAlgebraic ℚ a) : ∃ (m : Polynomial ℚ) (lo hi : ℚ), (lo : ℝ) < a ∧ a < hi ∧ Polynomial.aeval a m = 0 ∧
    ∀ b : ℝ, (lo : ℝ) < b → b < hi → Polynomial.aeval b m = 0 → b = a := by
  obtain ⟨m, hm, h0⟩ := ha
  have hf : (m.rootSet ℝ \ {a}).Finite := (m.rootSet_finite ℝ).subset Set.sdiff_subset
  have ho : IsOpen (m.rootSet ℝ \ {a})ᶜ := hf.isClosed.isOpen_compl
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho a (by simp)
  obtain ⟨lo, h1, h2⟩ := exists_rat_btwn (show a - ε < a by linarith)
  obtain ⟨hi, h3, h4⟩ := exists_rat_btwn (show a < a + ε by linarith)
  refine ⟨m, lo, hi, h2, h3, h0, fun b hb1 hb2 hb3 => ?_⟩
  by_contra hne
  have h5 : b ∈ Metric.ball a ε := by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith
  exact hb h5 ⟨(Polynomial.mem_rootSet).2 ⟨hm, hb3⟩, hne⟩

theorem basic_points {k : ℕ} {ν : Type} [Finite ν] (x : Fin k → ν → ℝ) (hx : ∀ i n, IsAlgebraic ℚ (x i n)) : Basic (Set.range (pts x)) := by
  classical
  have := Fintype.ofFinite ν
  choose m lo hi h1 h2 h3 h4 using fun i n => isolate (hx i n)
  let nd : Fin k → ℚ := fun i => ((i : ℕ) : ℚ)
  have hnd : Set.InjOn nd (Finset.univ : Finset (Fin k)) := fun i _ j _ h => Fin.ext (by simpa [nd] using h)
  let l : Fin k → MvPolynomial (Option ν) ℚ := fun i => Polynomial.aeval (X none) (Lagrange.basis Finset.univ nd i)
  have hl : ∀ (z : Option ν → ℝ) (i j : Fin k), z none = ((j : ℕ) : ℝ) → aeval z (l i) = if i = j then 1 else 0 := by
    intro z i j hz
    have e1 : aeval z (l i) = Polynomial.aeval (aeval z (X none : MvPolynomial (Option ν) ℚ)) (Lagrange.basis Finset.univ nd i) :=
      (Polynomial.aeval_algHom_apply (aeval z) (X none) _).symm
    have e2 : aeval z (X none : MvPolynomial (Option ν) ℚ) = algebraMap ℚ ℝ (nd j) := by rw [aeval_X, hz]; simp [nd]
    rw [e1, e2, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval]
    split_ifs with h
    · subst h; rw [Lagrange.eval_basis_self hnd (Finset.mem_univ _), map_one]
    · rw [Lagrange.eval_basis_of_ne h (Finset.mem_univ _), map_zero]
  let E : Finset (MvPolynomial (Option ν) ℚ) := insert (∏ i : Fin k, (X none - C (nd i)))
    (Finset.univ.image fun p : Fin k × ν => l p.1 * Polynomial.aeval (X (some p.2)) (m p.1 p.2))
  let P : Finset (MvPolynomial (Option ν) ℚ) := (Finset.univ.image fun n : ν => ∑ i, l i * (X (some n) - C (lo i n))) ∪
    Finset.univ.image fun n : ν => ∑ i, l i * (C (hi i n) - X (some n))
  have hm : ∀ (z : Option ν → ℝ) i n, aeval z (Polynomial.aeval (X (some n)) (m i n) : MvPolynomial (Option ν) ℚ) = Polynomial.aeval (z (some n)) (m i n) := by
    intro z i n
    rw [← Polynomial.aeval_algHom_apply (aeval z) (X (some n)), aeval_X]
  refine ⟨E, P, ?_⟩
  ext z
  constructor
  · rintro ⟨j, rfl⟩
    have hz : pts x j none = ((j : ℕ) : ℝ) := rfl
    have hs : ∀ n, pts x j (some n) = x j n := fun n => rfl
    constructor
    · intro f hf
      rcases Finset.mem_insert.1 hf with rfl | hf
      · rw [map_prod]
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hz, nd])
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hf
        rw [map_mul, hm, hl _ _ j hz, hs]
        split_ifs with h
        · rw [h, h3, mul_zero]
        · rw [zero_mul]
    · intro f hf
      rcases Finset.mem_union.1 hf with hf | hf <;> obtain ⟨n, -, rfl⟩ := Finset.mem_image.1 hf <;>
        simp only [map_sum, map_mul, map_sub, aeval_X, hl _ _ j hz, hs, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      · simpa using h1 j n
      · simpa using h2 j n
  · rintro ⟨hE, hP⟩
    have h5 := hE _ (Finset.mem_insert_self _ _)
    rw [map_prod, Finset.prod_eq_zero_iff] at h5
    obtain ⟨j, -, h5⟩ := h5
    have hz : z none = ((j : ℕ) : ℝ) := by simpa [nd, sub_eq_zero] using h5
    refine ⟨j, funext fun o => ?_⟩
    cases o with
    | none => exact hz.symm
    | some n =>
      have a1 := hE _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun p : Fin k × ν => l p.1 * Polynomial.aeval (X (some p.2)) (m p.1 p.2)) (Finset.mem_univ (j, n))))
      have a2 := hP _ (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun n : ν => ∑ i, l i * (X (some n) - C (lo i n))) (Finset.mem_univ n)))
      have a3 := hP _ (Finset.mem_union_right _ (Finset.mem_image_of_mem (fun n : ν => ∑ i, l i * (C (hi i n) - X (some n))) (Finset.mem_univ n)))
      simp only [map_sum, map_mul, map_sub, aeval_X, hl _ _ j hz, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hm] at a1 a2 a3
      refine (h4 j n _ (by simpa using a2) (by simpa using a3) a1).symm

/-! ## 5. Without names -/
/-- a projective map between two polytopes is an isomorphism of the face lattices, for each bijection of the vertices -/
theorem proj_comb' {V W : Type} {d : ℕ} {v : V → Fin d → ℝ} {w : W → Fin d → ℝ} {σ : V ≃ W} (h : IsProjIso v w σ) : IsCombIso v w σ := by
  have h1 : IsProjIso v (fun x => w (σ x)) (Equiv.refl V) := h
  intro Z
  rw [proj_comb h1 Z, face_rename]; simp

theorem card_of_list {V : Type} {d k : ℕ} {v : V → Fin d → ℝ} (Q : Fin k → Real v) (h : ∀ c, ∃! j, cl (Q j) = c) : Nat.card (Cls v) = k := by
  have hb : Function.Bijective fun j => cl (Q j) := ⟨fun i j hij => (h (cl (Q j))).unique hij rfl, fun c => (h c).exists⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_eq_fintype_card, Fintype.card_fin]

end PT4.G
