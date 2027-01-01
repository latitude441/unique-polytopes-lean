/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Solution
public import Library.NumberFields.Columns

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Definitions 3.3, 10.1 and 12.1 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization". For each definition this file states the printed words and proves that the formal definition that the other modules use says the same.

definition_3_3. P is defined as the convex hull of the points v_t, u_r and the caps in C. The numbers: there are at most 2n points v_t, u_r. The caps come in six kinds with at most n caps each (one cap for each cell of a residue) and one cap for each cell in T, so there are at most 6n + |T| of them (ncard_kind). By Theorem 3.4 the extreme points of the convex hull are exactly these points, and there are 8n + |T| of them. So both bounds are equalities.

points_formal. The other modules use the set of the points v_t, u_r and of the caps of C, written as one union. Both sets are defined by the same formulas, so the two terms are equal by definition (rfl).

definition_10_1. The formal definition numbers the columns by 0, 1, .. in their order and the rows by 0, .., M, and it gives a cap by the five numbers lambda, mu, c, c', rho. We go through the conditions. The columns with their numbers are the set {0, .., N} together with Y. Two caps have the same function if and only if they have the same five numbers (F_inj). So "different caps" means the same. The hole and the rim are the sets of the cells where the function is negative and where it is 0. A function of F is a sum of two polynomials of degree at most 2, one in x and one in z, and its six coefficients give the formal rigidity. In (A4) the neighbours in the cyclic order of the columns are the columns with the numbers t and t + 1 modulo the number of the columns (next_iff). An affine function on R^2 is given by its three coefficients (aff_of, toAff). So each printed condition holds if and only if the formal one holds.

caps_by_numbers. Each printed cap is the function of a list of five numbers. A finite set of functions comes from a finite set of lists.

definition_12_1. The formal definition says: for some list of facet forms there is a polynomial h as printed. The forms of a facet are unique up to a positive factor (facetForms_unique), because a facet spans a hyperplane. If the forms are replaced by positive multiples, a polynomial h for the first list gives a polynomial for the second list by the substitution of the scaled variables, and equivalence of complex systems does not change (isolatedWith_scale). So the condition is the same for every list of facet forms.

=== STATEMENTS
* P (definition) : P n T is the convex hull of the points v_t, u_r and the caps in C.
  Reader verdict: SAME.
* IsolatedWith (definition) : IsolatedWith v b a is the condition of Definition 12.1 for the vertices v and the facet forms (b, a).
  Reader verdict: SAME. For d = 4; the definition is given for each dimension d and for one list of facet forms.
* definition_3_3 : Let n >= 42 be prime to 5 and T a set of cells as in Section 3. Then P_{n,T} is the convex hull of the points v_t, u_r and the caps in C, the points v_t and u_r are 2n points, there are 6n + |T| caps, and the extreme points of P_{n,T} are exactly these points.
  Reader verdict: STRONGER. It also says that the extreme points are exactly these points.
* points_formal : For n not 0 and each finite set T of cells the set of the points v_t, u_r and the caps in C, with the definitions of `Challenge.lean`, is equal to the set `PL.U1.Points T` that the library uses.
  Reader verdict: SAME, as a link between the two forms of the definition; the paper has no such claim.
* definition_10_1 : Let N_1, M_1 be natural numbers, Y a finite set of real numbers and C_1 a finite set of caps, given by their five numbers. The formal definition of an arithmetic system holds for these data if and only if the printed conditions hold for N_1, M_1, Y and the set of the functions of the caps: N_1, M_1 >= 1, Y is a finite set in (0, N_1) without integers, C_1 is a finite set of caps, and (A1), (A2), (A3), (A4).
  Reader verdict: SAME.
* caps_by_numbers : Each finite set of caps in the sense of the paper, that is of functions lambda (x - c)^2 + mu (z - c')^2 - rho with lambda, mu, rho > 0, is the set of the functions of a finite set of caps given by five numbers.
  Reader verdict: SAME, as a link between the two forms of the definition; the paper has no such claim.
* definition_12_1 : Let v be the family of the vertices of a polytope. The definition "isolated over C" in the words of the paper and the formal definition agree for v. There is a list of facet forms of v, and for each list of facet forms the definition is the same as the printed condition for this list.
  Reader verdict: STRONGER. It is the printed definition for d-polytopes, not only for d = 4, and it says that the choice of the facet forms has no effect.
* facetForms_unique : Let v be the family of the vertices of a d-polytope, and let two lists of facet forms of v be given. Then each form of the second list is a positive multiple of the form of the same facet in the first list. (Section 2: "It is unique up to a positive factor.")
  Reader verdict: STRONGER. The same statement for every dimension d.

Differences from the printed text. (1) Definition 3.3 prints only the convex hull. The numbers 2n and 6n + |T| in it are statements; they are proved here for n >= 42 prime to 5 with the help of the vertex count of Theorem 3.4. (2) In Definition 10.1 a cap is a function, and the formal definition gives it by five numbers; the two theorems together cover every printed system. (3) In (A4) the words "the vertices of a convex polygon in the cyclic order of the columns" are made exact: for each two neighbours some affine function is 0 at these two points and positive at all other points. (4) The affine functions f_w and the polynomials g_w depend on w, as printed. (5) Definition 12.1 is printed for 4-polytopes. The formal definition is the same condition in each dimension. (6) The paper fixes one form a_F for each facet F; the last clause shows that the choice has no effect.
-/

namespace UniquePolytopes.PrintedDefinitions

open UniquePolytopes.Challenge

/-! ## Definition 3.3 -/

/-- **Definition 3.3.** `P_{n,T}` is the convex hull of the points `v_t`, `u_r` and the caps in `𝒞`. -/
noncomputable def P (n : ℕ) (T : Finset (ZMod n × ZMod n)) : Set (Fin 4 → ℝ) :=
  convexHull ℝ (Set.range (fun t : ZMod n => pair (vertex t) 0) ∪ Set.range (fun r : ZMod n => pair 0 (vertex r)) ∪ caps T)

theorem points_eq {n : ℕ} (T : Finset (ZMod n × ZMod n)) :
    points T = Set.range (fun t : ZMod n => pair (vertex t) 0) ∪ Set.range (fun r : ZMod n => pair 0 (vertex r)) ∪ caps T := by
  ext x
  constructor
  · rintro (⟨t, rfl⟩ | ⟨r, rfl⟩ | h)
    · exact Or.inl (Or.inl ⟨t, rfl⟩)
    · exact Or.inl (Or.inr ⟨r, rfl⟩)
    · exact Or.inr h
  · rintro ((⟨t, rfl⟩ | ⟨r, rfl⟩) | h)
    · exact Or.inl ⟨t, rfl⟩
    · exact Or.inr (Or.inl ⟨r, rfl⟩)
    · exact Or.inr (Or.inr h)

/-- The set of the points that the other modules use is the same set. -/
theorem points_formal {n : ℕ} [NeZero n] (T : Finset (ZMod n × ZMod n)) : points T = PL.U1.Points T := rfl

/-- A set of caps of one kind, one cap for each cell of the residue `ρ`, has at most `n` elements. -/
theorem ncard_kind {n : ℕ} [NeZero n] (f : ZMod n → ZMod n → Fin 4 → ℝ) (ρ : ZMod n) :
    ({w | ∃ i j : ZMod n, i - 5 * j = ρ ∧ w = f i j} : Set (Fin 4 → ℝ)).Finite ∧ {w | ∃ i j : ZMod n, i - 5 * j = ρ ∧ w = f i j}.ncard ≤ n := by
  have h : {w | ∃ i j : ZMod n, i - 5 * j = ρ ∧ w = f i j} = Set.range fun j : ZMod n => f (ρ + 5 * j) j := by
    ext w; constructor
    · rintro ⟨i, j, h, rfl⟩; exact ⟨j, by change f (ρ + 5 * j) j = _; rw [← h, sub_add_cancel]⟩
    · rintro ⟨j, rfl⟩; exact ⟨_, j, by ring, rfl⟩
  rw [h]
  refine ⟨Set.finite_range _, ?_⟩
  rw [← Nat.card_coe_set_eq]
  exact (Finite.card_range_le _).trans (by simp)

/-- The numbers in Definition 3.3: there are `2 n` points `v_t`, `u_r`, and `6 n + |T|` caps. -/
theorem definition_3_3 {n : ℕ} (hn : 42 ≤ n) (h5 : n.Coprime 5) (T : Finset (ZMod n × ZMod n)) (hT : Allowed T) :
    P n T = convexHull ℝ (points T) ∧
    (Set.range (fun t : ZMod n => pair (vertex t) 0) ∪ Set.range (fun r : ZMod n => pair 0 (vertex r))).ncard = 2 * n ∧
    (caps T).ncard = 6 * n + T.card ∧ (P n T).extremePoints ℝ = points T := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨h1, h2, -⟩ := UniquePolytopes.Solution.theorem_3_4 n hn h5 T hT
  have hP : P n T = convexHull ℝ (points T) := by rw [P, points_eq]
  have a1 : (Set.range (fun t : ZMod n => pair (vertex t) 0) ∪ Set.range (fun r : ZMod n => pair 0 (vertex r))).ncard ≤ 2 * n := by
    refine (Set.ncard_union_le _ _).trans ?_
    have b1 : (Set.range (fun t : ZMod n => pair (vertex t) 0)).ncard ≤ n := by
      rw [← Nat.card_coe_set_eq]; exact (Finite.card_range_le _).trans (by simp)
    have b2 : (Set.range (fun r : ZMod n => pair 0 (vertex r))).ncard ≤ n := by
      rw [← Nat.card_coe_set_eq]; exact (Finite.card_range_le _).trans (by simp)
    omega
  have a2 : (caps T).ncard ≤ 6 * n + T.card := by
    have e : caps T = {w | ∃ i j : ZMod n, i - 5 * j = 0 ∧ w = capX i j} ∪ {w | ∃ i j : ZMod n, i - 5 * j = 8 ∧ w = capX' i j} ∪
        {w | ∃ i j : ZMod n, i - 5 * j = 19 ∧ w = capD i j} ∪ {w | ∃ i j : ZMod n, i - 5 * j = 22 ∧ w = capD i j} ∪
        {w | ∃ i j : ZMod n, i - 5 * j = 16 ∧ w = capD' i j} ∪ {w | ∃ i j : ZMod n, i - 5 * j = 31 ∧ w = capD' i j} ∪
        ((fun s : ZMod n × ZMod n => capO s.1 s.2) '' (T : Set (ZMod n × ZMod n))) := by
      ext w; constructor
      · rintro ⟨i, j, h | h | ⟨h | h, e⟩ | ⟨h | h, e⟩ | h⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, j, h⟩)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, j, h⟩)))))
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨i, j, h, e⟩))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨i, j, h, e⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨i, j, h, e⟩))
        · exact Or.inl (Or.inr ⟨i, j, h, e⟩)
        · exact Or.inr ⟨(i, j), h.1, h.2.symm⟩
      · rintro ((((((⟨i, j, h⟩ | ⟨i, j, h⟩) | ⟨i, j, h, e⟩) | ⟨i, j, h, e⟩) | ⟨i, j, h, e⟩) | ⟨i, j, h, e⟩) | ⟨⟨i, j⟩, h, e⟩)
        · exact ⟨i, j, Or.inl h⟩
        · exact ⟨i, j, Or.inr (Or.inl h)⟩
        · exact ⟨i, j, Or.inr (Or.inr (Or.inl ⟨Or.inl h, e⟩))⟩
        · exact ⟨i, j, Or.inr (Or.inr (Or.inl ⟨Or.inr h, e⟩))⟩
        · exact ⟨i, j, Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inl h, e⟩)))⟩
        · exact ⟨i, j, Or.inr (Or.inr (Or.inr (Or.inl ⟨Or.inr h, e⟩)))⟩
        · exact ⟨i, j, Or.inr (Or.inr (Or.inr (Or.inr ⟨h, e.symm⟩)))⟩
    rw [e]
    have c7 : ((fun s : ZMod n × ZMod n => capO s.1 s.2) '' (T : Set (ZMod n × ZMod n))).ncard ≤ T.card := by
      refine (Set.ncard_image_le T.finite_toSet).trans ?_
      rw [Set.ncard_coe_finset]
    have k1 := (ncard_kind (n := n) capX 0).2
    have k2 := (ncard_kind (n := n) capX' 8).2
    have k3 := (ncard_kind (n := n) capD 19).2
    have k4 := (ncard_kind (n := n) capD 22).2
    have k5 := (ncard_kind (n := n) capD' 16).2
    have k6 := (ncard_kind (n := n) capD' 31).2
    refine (Set.ncard_union_le _ _).trans ?_
    refine (Nat.add_le_add ((Set.ncard_union_le _ _).trans (Nat.add_le_add ((Set.ncard_union_le _ _).trans (Nat.add_le_add
      ((Set.ncard_union_le _ _).trans (Nat.add_le_add ((Set.ncard_union_le _ _).trans (Nat.add_le_add (Set.ncard_union_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)) c7).trans ?_
    omega
  have a3 : (points T).ncard ≤ (Set.range (fun t : ZMod n => pair (vertex t) 0) ∪ Set.range (fun r : ZMod n => pair 0 (vertex r))).ncard + (caps T).ncard := by
    rw [points_eq]; exact Set.ncard_union_le _ _
  exact ⟨hP, by omega, by omega, by rw [hP]; exact h1⟩

/-! ## Definition 10.1 -/

/-- A cap is a function `λ (x - c)² + μ (z - c')² - ρ` with `λ, μ, ρ > 0`. -/
def IsCap (w : ℝ → ℝ → ℝ) : Prop :=
  ∃ l m r c c' : ℝ, 0 < l ∧ 0 < m ∧ 0 < r ∧ ∀ x z, w x z = l * (x - c) ^ 2 + m * (z - c') ^ 2 - r

/-- The space `ℱ` of the functions `f(x) + g(z)`, where `f` and `g` are polynomials of degree at most `2`. -/
def InF (F : ℝ → ℝ → ℝ) : Prop := ∃ f g : Polynomial ℝ, f.natDegree ≤ 2 ∧ g.natDegree ≤ 2 ∧ ∀ x z, F x z = f.eval x + g.eval z

/-- The columns: the numbers in `{0, 1, .., N₁ + 100} ∪ Y`. -/
def columns (N₁ : ℕ) (Y : Set ℝ) : Set ℝ := {x | ∃ k : ℕ, k ≤ N₁ + 100 ∧ x = k} ∪ Y

/-- The rows: the numbers `0, 1, .., M₁ + 100`. -/
def rows (M₁ : ℕ) : Set ℝ := {z | ∃ k : ℕ, k ≤ M₁ + 100 ∧ z = k}

/-- The hole of `w`: the cells with `w < 0`. -/
def hole (S R : Set ℝ) (w : ℝ → ℝ → ℝ) : Set (ℝ × ℝ) := {p | p.1 ∈ S ∧ p.2 ∈ R ∧ w p.1 p.2 < 0}

/-- The rim of `w`: the cells with `w = 0`. -/
def rim (S R : Set ℝ) (w : ℝ → ℝ → ℝ) : Set (ℝ × ℝ) := {p | p.1 ∈ S ∧ p.2 ∈ R ∧ w p.1 p.2 = 0}

/-- `x'` comes after `x` in the cyclic order of `S`: it is the next larger element, or `x` is the last element and `x'` is the first. -/
def Next (S : Set ℝ) (x x' : S) : Prop := (x < x' ∧ ∀ y : S, ¬ (x < y ∧ y < x')) ∨ ((∀ y : S, y ≤ x) ∧ ∀ y : S, x' ≤ y)

/-- The points `α_x` are the vertices of a convex polygon in the cyclic order of `S`: for neighbours `x, x'` some affine function is `≥ 0` at all
points, and it is `0` exactly at `α_x` and `α_{x'}`. So the segment from `α_x` to `α_{x'}` is a side. -/
def IsPolygon (S : Set ℝ) (α : S → ℝ × ℝ) : Prop :=
  ∀ x x' : S, Next S x x' → ∃ f : (ℝ × ℝ) →ᵃ[ℝ] ℝ, ∀ y : S, 0 ≤ f (α y) ∧ (f (α y) = 0 ↔ y = x ∨ y = x')

/-- **Definition 10.1**, in the words of the paper: an arithmetic system. -/
structure ArithmeticSystem (N₁ M₁ : ℕ) (Y : Set ℝ) (C₁ : Set (ℝ → ℝ → ℝ)) : Prop where
  one_le : 1 ≤ N₁ ∧ 1 ≤ M₁
  finite_Y : Y.Finite
  mem_Y : ∀ y ∈ Y, 0 < y ∧ y < N₁ ∧ ∀ k : ℤ, y ≠ k
  finite_C : C₁.Finite
  cap : ∀ w ∈ C₁, IsCap w
  A1 : ∀ w ∈ C₁, ∀ x z : ℝ, (N₁ : ℝ) ≤ x ∨ (M₁ : ℝ) ≤ z → 0 < w x z
  A2 : (∀ w ∈ C₁, (hole (columns N₁ Y) (rows M₁) w).Nonempty) ∧
    (∀ w ∈ C₁, ∀ w' ∈ C₁, w ≠ w' → Disjoint (hole (columns N₁ Y) (rows M₁) w) (hole (columns N₁ Y) (rows M₁) w')) ∧
    ∀ w ∈ C₁, ∀ w' ∈ C₁, Disjoint (rim (columns N₁ Y) (rows M₁) w) (hole (columns N₁ Y) (rows M₁) w')
  A3 : ∀ w ∈ C₁, ∀ F, InF F → (∀ p ∈ rim (columns N₁ Y) (rows M₁) w, F p.1 p.2 = 0) → ∃ k : ℝ, ∀ x z, F x z = k * w x z
  A4 : ∀ α : columns N₁ Y → ℝ × ℝ, IsPolygon (columns N₁ Y) α →
    (∀ x : columns N₁ Y, ∀ k : ℕ, (x : ℝ) = k → α x = ((k : ℝ), (k : ℝ) ^ 2)) →
    (∀ w ∈ C₁, ∃ (f : (ℝ × ℝ) →ᵃ[ℝ] ℝ) (g : Polynomial ℝ), g.natDegree ≤ 2 ∧
      (∀ x : columns N₁ Y, ∀ z ∈ rows M₁, w x z = 0 → f (α x) + g.eval z = 0) ∧ ∃ x : columns N₁ Y, ∃ z ∈ rows M₁, f (α x) + g.eval z ≠ 0) →
    ∀ x : columns N₁ Y, (x : ℝ) ∈ Y → α x = ((x : ℝ), (x : ℝ) ^ 2)

open PT4.Arith (Ell aff nn mm col Good Cols col_mem col_surj col_mono col_inj col_lt_iff)
open PT4.PapLay (ev)

theorem quad (f : Polynomial ℝ) (hf : f.natDegree ≤ 2) (x : ℝ) : f.eval x = f.coeff 0 + f.coeff 1 * x + f.coeff 2 * x ^ 2 := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf)]
  simp [Finset.sum_range_succ]

/-- The polynomial `a + b X + c X²`. -/
noncomputable def poly (a b c : ℝ) : Polynomial ℝ := Polynomial.C a + Polynomial.C b * Polynomial.X + Polynomial.C c * Polynomial.X ^ 2

theorem poly_deg (a b c : ℝ) : (poly a b c).natDegree ≤ 2 := by unfold poly; compute_degree

theorem poly_eval (a b c x : ℝ) : (poly a b c).eval x = a + b * x + c * x ^ 2 := by simp [poly]

theorem aff_of (f : (ℝ × ℝ) →ᵃ[ℝ] ℝ) : ∃ e : Fin 3 → ℝ, ∀ p, f p = aff e p := by
  refine ⟨![f 0, f.linear (1, 0), f.linear (0, 1)], fun p => ?_⟩
  have h1 : f p = f.linear p + f 0 := by
    have := f.map_vadd 0 p
    simpa using this
  have h2 : p = p.1 • ((1, 0) : ℝ × ℝ) + p.2 • ((0, 1) : ℝ × ℝ) := by ext <;> simp
  rw [h1]
  conv_lhs => rw [h2, map_add, map_smul, map_smul]
  simp only [aff, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The affine function with the coefficients `e`. -/
noncomputable def toAff (e : Fin 3 → ℝ) : (ℝ × ℝ) →ᵃ[ℝ] ℝ :=
  (e 1 • LinearMap.fst ℝ ℝ ℝ + e 2 • LinearMap.snd ℝ ℝ ℝ).toAffineMap + AffineMap.const ℝ (ℝ × ℝ) (e 0)

theorem toAff_apply (e : Fin 3 → ℝ) (p : ℝ × ℝ) : toAff e p = aff e p := by
  simp [toAff, aff]; ring

theorem F_inj {w w' : Ell} (h : w.F = w'.F) (hw : 0 < w.la ∧ 0 < w.mu) : w = w' := by
  have e : ∀ x z, w.F x z = w'.F x z := fun x z => by rw [h]
  have e1 := e 0 0; have e2 := e 1 0; have e3 := e (-1) 0; have e4 := e 0 1; have e5 := e 0 (-1)
  obtain ⟨la, mu, rho, c, d⟩ := w
  obtain ⟨la', mu', rho', c', d'⟩ := w'
  simp only [Ell.F] at e1 e2 e3 e4 e5 hw
  have a1 : la = la' := by linarith
  have a2 : mu = mu' := by linarith
  subst a1; subst a2
  have a3 : c = c' := mul_left_cancel₀ hw.1.ne' (by linarith)
  have a4 : d = d' := mul_left_cancel₀ hw.2.ne' (by linarith)
  subst a3; subst a4
  have a5 : rho = rho' := by linarith
  rw [a5]

section
variable {N₁ M₁ : ℕ} {Y : Finset ℝ}

theorem mem_columns {x : ℝ} : x ∈ columns N₁ (Y : Set ℝ) ↔ x ∈ Cols (N₁ + 100) Y := or_comm

theorem col_columns (hY : Good N₁ Y) {t : ℕ} (h : t < nn N₁ Y) : col N₁ Y t ∈ columns N₁ (Y : Set ℝ) := mem_columns.2 (col_mem hY h)

theorem ex_col (hY : Good N₁ Y) {x : ℝ} (h : x ∈ columns N₁ (Y : Set ℝ)) : ∃ t, t < nn N₁ Y ∧ col N₁ Y t = x := col_surj hY (mem_columns.1 h)

theorem ex_row {z : ℝ} : z ∈ rows M₁ ↔ ∃ r < mm M₁, PT4.PapLay.row r = z :=
  ⟨fun ⟨k, h1, h2⟩ => ⟨k, by simp only [mm]; omega, h2.symm⟩, fun ⟨k, h1, h2⟩ => ⟨k, by simp only [mm] at h1; omega, h2.symm⟩⟩

/-- The neighbours in the cyclic order of the columns are the columns with the numbers `t` and `t + 1` modulo the number of the columns. -/
theorem next_iff (hY : Good N₁ Y) (x x' : columns N₁ (Y : Set ℝ)) :
    Next _ x x' ↔ ∃ t < nn N₁ Y, col N₁ Y t = x ∧ col N₁ Y ((t + 1) % nn N₁ Y) = x' := by
  have hn : 0 < nn N₁ Y := by simp only [nn]; omega
  obtain ⟨t, ht, hx⟩ := ex_col hY x.2
  obtain ⟨t', ht', hx'⟩ := ex_col hY x'.2
  have key : ∀ {a b : columns N₁ (Y : Set ℝ)} {s s' : ℕ}, s < nn N₁ Y → s' < nn N₁ Y → col N₁ Y s = a → col N₁ Y s' = b → (a < b ↔ s < s') := by
    intro a b s s' h1 h2 h3 h4
    rw [← Subtype.coe_lt_coe, ← h3, ← h4]; exact col_lt_iff hY h1 h2
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have h3 := (key ht ht' hx hx').1 h1
      have h4 : t' = t + 1 := by
        by_contra hne
        have h5 : t + 1 < nn N₁ Y := by omega
        exact h2 ⟨_, col_columns hY h5⟩ ⟨(key ht h5 hx rfl).2 (by omega), (key h5 ht' rfl hx').2 (by omega)⟩
      exact ⟨t, ht, hx, by rw [Nat.mod_eq_of_lt (h4 ▸ ht'), ← h4]; exact hx'⟩
    · have h3 : t + 1 = nn N₁ Y := by
        by_contra hne
        have h5 : t + 1 < nn N₁ Y := by omega
        exact absurd ((key ht h5 hx rfl).2 (Nat.lt_succ_self t)) (not_lt.2 (h1 ⟨_, col_columns hY h5⟩))
      have h4 : t' = 0 := by
        by_contra hne
        exact absurd ((key hn ht' (a := ⟨_, col_columns hY hn⟩) rfl hx').2 (by omega)) (not_lt.2 (h2 ⟨_, col_columns hY hn⟩))
      exact ⟨t, ht, hx, by rw [h3, Nat.mod_self, ← h4]; exact hx'⟩
  · rintro ⟨s, hs, h1, h2⟩
    rcases Nat.lt_or_ge (s + 1) (nn N₁ Y) with h | h
    · rw [Nat.mod_eq_of_lt h] at h2
      refine Or.inl ⟨(key hs h h1 h2).2 (Nat.lt_succ_self s), fun y hy => ?_⟩
      obtain ⟨u, hu, hy'⟩ := ex_col hY y.2
      have h3 := (key hs hu h1 hy').1 hy.1
      have h4 := (key hu h hy' h2).1 hy.2
      omega
    · have h3 : s + 1 = nn N₁ Y := by omega
      rw [h3, Nat.mod_self] at h2
      refine Or.inr ⟨fun y => ?_, fun y => ?_⟩ <;> obtain ⟨u, hu, hy'⟩ := ex_col hY y.2
      · exact not_lt.1 fun h4 => by have := (key hs hu h1 hy').1 h4; omega
      · exact not_lt.1 fun h4 => by have := (key hu hn hy' h2).1 h4; omega

theorem polygon_iff (hY : Good N₁ Y) (α : ℝ → ℝ × ℝ) :
    IsPolygon (columns N₁ (Y : Set ℝ)) (fun x => α x) ↔ PT4.PapLay.ConvexPolygon (nn N₁ Y) fun t => α (col N₁ Y t) := by
  have hn : 0 < nn N₁ Y := by simp only [nn]; omega
  constructor
  · intro h t ht
    have ht1 : (t + 1) % nn N₁ Y < nn N₁ Y := Nat.mod_lt _ hn
    obtain ⟨f, hf⟩ := h ⟨_, col_columns hY ht⟩ ⟨_, col_columns hY ht1⟩ ((next_iff hY _ _).2 ⟨t, ht, rfl, rfl⟩)
    obtain ⟨e, he⟩ := aff_of f
    refine ⟨e 0, e 1, e 2, fun s hs => ?_⟩
    have h1 := hf ⟨_, col_columns hY hs⟩
    rw [he] at h1
    refine ⟨h1.1, h1.2.trans ?_⟩
    rw [Subtype.mk.injEq, Subtype.mk.injEq]
    exact or_congr ⟨col_inj hY hs ht, fun e => by rw [e]⟩ ⟨col_inj hY hs ht1, fun e => by rw [e]⟩
  · intro h x x' hx
    obtain ⟨t, ht, h1, h2⟩ := (next_iff hY _ _).1 hx
    have ht1 : (t + 1) % nn N₁ Y < nn N₁ Y := Nat.mod_lt _ hn
    obtain ⟨a, b, c, hf⟩ := h t ht
    refine ⟨toAff ![a, b, c], fun y => ?_⟩
    obtain ⟨s, hs, hy⟩ := ex_col hY y.2
    have h3 : 0 ≤ aff ![a, b, c] (α (col N₁ Y s)) ∧ (aff ![a, b, c] (α (col N₁ Y s)) = 0 ↔ s = t ∨ s = (t + 1) % nn N₁ Y) := hf s hs
    rw [hy] at h3
    rw [toAff_apply]
    refine ⟨h3.1, h3.2.trans ?_⟩
    rw [← Subtype.coe_inj, ← Subtype.coe_inj, ← hy, ← h1, ← h2]
    exact or_congr ⟨fun e => by rw [e], col_inj hY hs ht⟩ ⟨fun e => by rw [e], col_inj hY hs ht1⟩

end

/-- **Definition 10.1: the two forms agree.** The formal definition `PT4.PapLay.System` numbers the columns and the rows, and it lists the caps by
their five numbers. It holds if and only if the printed conditions hold for the set of the cap functions. -/
theorem definition_10_1 (N₁ M₁ : ℕ) (Y : Finset ℝ) (C₁ : Finset Ell) (hC : ∀ w ∈ C₁, PT4.PapLay.IsCap w) :
    PT4.PapLay.System N₁ M₁ Y C₁ ↔ ArithmeticSystem N₁ M₁ (Y : Set ℝ) (Ell.F '' (C₁ : Set Ell)) := by
  constructor
  · intro H
    have hY : Good N₁ Y := H.hY
    refine ⟨⟨H.hN, H.hM⟩, Y.finite_toSet, H.hY, C₁.finite_toSet.image _, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨a, b, c⟩ := H.caps w hw
      exact ⟨w.la, w.mu, w.rho, w.c, w.d, a, b, c, fun _ _ => rfl⟩
    · rintro _ ⟨w, hw, rfl⟩; exact H.A1 w hw
    · rintro _ ⟨w, hw, rfl⟩
      obtain ⟨t, ht, r, hr, h⟩ := H.A2hole w hw
      exact ⟨(_, _), col_columns hY ht, ex_row.2 ⟨r, hr, rfl⟩, h⟩
    · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ hne
      rw [Set.disjoint_left]
      rintro ⟨x, z⟩ ⟨h1, h2, h3⟩ ⟨-, -, h4⟩
      obtain ⟨t, ht, rfl⟩ := ex_col hY h1
      obtain ⟨r, hr, rfl⟩ := ex_row.1 h2
      exact H.A2disj w hw w' hw' (fun e => hne (by rw [e])) t ht r hr ⟨h3, h4⟩
    · rintro _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩
      rw [Set.disjoint_left]
      rintro ⟨x, z⟩ ⟨h1, h2, h3⟩ ⟨-, -, h4⟩
      obtain ⟨t, ht, rfl⟩ := ex_col hY h1
      obtain ⟨r, hr, rfl⟩ := ex_row.1 h2
      exact H.A2rim w hw w' hw' t ht r hr h3 h4
    · rintro _ ⟨w, hw, rfl⟩ F ⟨f, g, hf, hg, hF⟩ h
      have e : ∀ x z, F x z = ev ![f.coeff 0 + g.coeff 0, f.coeff 1, f.coeff 2, g.coeff 1, g.coeff 2] x z := fun x z => by
        rw [hF, quad f hf, quad g hg]; simp [ev]; ring
      obtain ⟨k, hk⟩ := H.A3 w hw ![f.coeff 0 + g.coeff 0, f.coeff 1, f.coeff 2, g.coeff 1, g.coeff 2] fun t ht r hr h0 => by
        rw [← e]; exact h (_, _) ⟨col_columns hY ht, ex_row.2 ⟨r, hr, rfl⟩, h0⟩
      exact ⟨k, fun x z => by rw [e, hk]⟩
    · intro α h1 h2 h3 x hx
      classical
      let β : ℝ → ℝ × ℝ := fun x => if h : x ∈ columns N₁ (Y : Set ℝ) then α ⟨x, h⟩ else 0
      have hβ : ∀ x : columns N₁ (Y : Set ℝ), β x = α x := fun x => by simp [β, x.2]
      have h4 := H.A4 β ((polygon_iff hY β).1 (by simpa only [hβ] using h1)) (fun k hk => ?_) (fun w hw => ?_) x hx
      · rw [← hβ]; exact h4
      · have hm : (k : ℝ) ∈ columns N₁ (Y : Set ℝ) := Or.inl ⟨k, hk, rfl⟩
        exact (hβ ⟨_, hm⟩).trans (h2 ⟨_, hm⟩ k rfl)
      · obtain ⟨f, g, hg, h5, x', z', hz', h6⟩ := h3 _ ⟨w, hw, rfl⟩
        obtain ⟨e, he⟩ := aff_of f
        refine ⟨e, ![g.coeff 0, g.coeff 1, g.coeff 2], fun t ht r hr h0 => ?_, ?_⟩
        · have h7 := h5 ⟨_, col_columns hY ht⟩ _ (ex_row.2 ⟨r, hr, rfl⟩) h0
          rw [he, quad g hg, ← hβ] at h7; exact h7
        · obtain ⟨t, ht, h8⟩ := ex_col hY x'.2
          obtain ⟨r, hr, rfl⟩ := ex_row.1 hz'
          refine ⟨t, ht, r, hr, ?_⟩
          rw [he, quad g hg, ← hβ] at h6
          rw [h8]; exact h6
  · intro H
    have hY : Good N₁ Y := H.mem_Y
    refine ⟨H.one_le.1, H.one_le.2, H.mem_Y, hC, fun w hw => H.A1 _ ⟨w, hw, rfl⟩, fun w hw => ?_, fun w hw w' hw' hne t ht r hr h => ?_,
      fun w hw w' hw' t ht r hr h h' => ?_, fun w hw e h => ?_, fun α h1 h2 h3 y hy => ?_⟩
    · obtain ⟨⟨x, z⟩, h1, h2, h3⟩ := H.A2.1 _ ⟨w, hw, rfl⟩
      obtain ⟨t, ht, rfl⟩ := ex_col hY h1
      obtain ⟨r, hr, rfl⟩ := ex_row.1 h2
      exact ⟨t, ht, r, hr, h3⟩
    · have h1 := Set.disjoint_left.1 (H.A2.2.1 _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩ fun e => hne (F_inj e ⟨(hC w hw).1, (hC w hw).2.1⟩))
      exact @h1 (_, _) ⟨col_columns hY ht, ex_row.2 ⟨r, hr, rfl⟩, h.1⟩ ⟨col_columns hY ht, ex_row.2 ⟨r, hr, rfl⟩, h.2⟩
    · have h1 := Set.disjoint_left.1 (H.A2.2.2 _ ⟨w, hw, rfl⟩ _ ⟨w', hw', rfl⟩)
      exact @h1 (_, _) ⟨col_columns hY ht, ex_row.2 ⟨r, hr, rfl⟩, h⟩ ⟨col_columns hY ht, ex_row.2 ⟨r, hr, rfl⟩, h'⟩
    · refine H.A3 _ ⟨w, hw, rfl⟩ (ev e) ⟨poly (e 0) (e 1) (e 2), poly 0 (e 3) (e 4), poly_deg _ _ _, poly_deg _ _ _, fun x z => ?_⟩ ?_
      · rw [poly_eval, poly_eval]; simp only [ev]; ring
      · rintro ⟨x, z⟩ ⟨a1, a2, a3⟩
        obtain ⟨t, ht, rfl⟩ := ex_col hY a1
        obtain ⟨r, hr, rfl⟩ := ex_row.1 a2
        exact h t ht r hr a3
    · refine H.A4 (fun x => α x) ((polygon_iff hY α).2 h1) (fun x k hk => ?_) ?_ ⟨y, Or.inr hy⟩ hy
      · have hk' : k ≤ N₁ + 100 := by
          rcases x.2 with ⟨j, hj, e⟩ | h
          · rw [hk] at e; have := Nat.cast_injective (R := ℝ) e; omega
          · exact absurd hk ((hY _ h).2.2 k)
        change α x = _
        rw [hk]; exact h2 k hk'
      · rintro _ ⟨w, hw, rfl⟩
        obtain ⟨f, g, h4, t, ht, r, hr, h5⟩ := h3 w hw
        refine ⟨toAff f, poly (g 0) (g 1) (g 2), poly_deg _ _ _, fun x z hz h0 => ?_, ⟨_, col_columns hY ht⟩, _, ex_row.2 ⟨r, hr, rfl⟩, ?_⟩
        · obtain ⟨s, hs, hx⟩ := ex_col hY x.2
          obtain ⟨q, hq, rfl⟩ := ex_row.1 hz
          rw [toAff_apply, poly_eval, ← hx]
          exact h4 s hs q hq (by rw [hx]; exact h0)
        · rw [toAff_apply, poly_eval]; exact h5

/-- A set of caps in the sense of the paper is the set of the functions of a finite list of caps by numbers. So `definition_10_1` covers every printed system. -/
theorem caps_by_numbers {C₁ : Set (ℝ → ℝ → ℝ)} (hf : C₁.Finite) (hC : ∀ w ∈ C₁, IsCap w) :
    ∃ C : Finset Ell, (∀ w ∈ C, PT4.PapLay.IsCap w) ∧ Ell.F '' (C : Set Ell) = C₁ := by
  classical
  have h : ∀ w : C₁, ∃ e : Ell, PT4.PapLay.IsCap e ∧ e.F = w.1 := fun w => by
    obtain ⟨l, m, r, c, c', h1, h2, h3, h4⟩ := hC w.1 w.2
    exact ⟨⟨l, m, r, c, c'⟩, ⟨h1, h2, h3⟩, by funext x z; rw [h4]; rfl⟩
  choose e h1 h2 using h
  have := hf.fintype
  refine ⟨Finset.univ.image e, fun w hw => ?_, ?_⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hw; exact h1 i
  · ext w; constructor
    · rintro ⟨_, h3, rfl⟩
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 h3)
      rw [h2]; exact i.2
    · intro hw; exact ⟨e ⟨w, hw⟩, by simp, h2 ⟨w, hw⟩⟩

/-! ## Definition 12.1 -/

open MvPolynomial in
/-- Isolated over `ℂ`, for given facet forms: the condition that Definition 12.1 prints. -/
def IsolatedWith {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (b : Facet v → ℝ) (a : Facet v → Fin d → ℝ) : Prop :=
  ∃ h : MvPolynomial ((ι ⊕ Facet v) × Fin (d + 1)) ℂ,
    eval (coordinates (vertexVector v) fun F => formVector (b F) (a F)) h ≠ 0 ∧
      ∀ (x' : ι → Fin (d + 1) → ℂ) (a' : Facet v → Fin (d + 1) → ℂ), (∀ F i, i ∈ F.1 → a' F ⬝ᵥ x' i = 0) →
        eval (coordinates x' a') h ≠ 0 → SystemEquiv (vertexVector v) (fun F => formVector (b F) (a F)) x' a'

open MvPolynomial in
theorem isolatedWith_scale {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) {b b' : Facet v → ℝ} {a a' : Facet v → Fin d → ℝ} (k : Facet v → ℝ) (hk : ∀ F, k F ≠ 0)
    (hb : ∀ F, b' F = k F * b F) (ha : ∀ F, a' F = k F • a F) (h : IsolatedWith v b a) : IsolatedWith v b' a' := by
  obtain ⟨p, h1, h2⟩ := h
  -- the change of the coordinates of the forms by the factors
  let τ : (ι ⊕ Facet v) × Fin (d + 1) → MvPolynomial ((ι ⊕ Facet v) × Fin (d + 1)) ℂ := fun s =>
    C (Sum.elim (fun _ => 1) (fun F => ((k F : ℂ))⁻¹) s.1) * X s
  have hform : ∀ F, formVector (b' F) (a' F) = (k F : ℂ) • formVector (b F) (a F) := fun F => by
    rw [hb, ha]; funext j; refine Fin.cases ?_ (fun j => ?_) j <;> simp [formVector]
  have ev : ∀ (x' : ι → Fin (d + 1) → ℂ) (c : Facet v → Fin (d + 1) → ℂ),
      eval (coordinates x' c) (aeval τ p) = eval (coordinates x' fun F => ((k F : ℂ))⁻¹ • c F) p := fun x' c => by
    have e1 : (eval (coordinates x' c)).comp (aeval τ).toRingHom = eval (coordinates x' fun F => ((k F : ℂ))⁻¹ • c F) := by
      refine MvPolynomial.ringHom_ext (fun z => by simp) fun s => ?_
      obtain ⟨i | F, j⟩ := s <;> simp [τ, coordinates]
    exact RingHom.congr_fun e1 p
  have hk' : ∀ F, (k F : ℂ) ≠ 0 := fun F => by exact_mod_cast hk F
  refine ⟨aeval τ p, ?_, fun x' c hinc hne => ?_⟩
  · rw [ev]
    have : (fun F => ((k F : ℂ))⁻¹ • formVector (b' F) (a' F)) = fun F => formVector (b F) (a F) := by
      funext F; rw [hform, smul_smul, inv_mul_cancel₀ (hk' F), one_smul]
    rw [this]; exact h1
  · rw [ev] at hne
    obtain ⟨g, r, s, h3, h4⟩ := h2 x' _ (fun F i hi => by rw [smul_dotProduct, hinc F i hi, smul_zero]) hne
    refine ⟨g, r, s, h3, fun F => ⟨(h4 F).1, fun y => ?_⟩⟩
    have h5 : ((k F : ℂ))⁻¹ • c F ⬝ᵥ g y = s F * (formVector (b F) (a F) ⬝ᵥ y) := (h4 F).2 y
    change c F ⬝ᵥ g y = s F * (formVector (b' F) (a' F) ⬝ᵥ y)
    rw [smul_dotProduct, smul_eq_mul] at h5
    rw [hform, smul_dotProduct, smul_eq_mul, mul_left_comm, ← h5, mul_inv_cancel_left₀ (hk' F)]

/-- Two lists of facet forms of a polytope differ by positive factors. -/
theorem facetForms_unique {ι : Type} [Fintype ι] {d : ℕ} {v : ι → Fin d → ℝ} (hv : IsPolytope v) {b b' : Facet v → ℝ} {a a' : Facet v → Fin d → ℝ}
    (h : AreFacetForms v b a) (h' : AreFacetForms v b' a') : ∃ k : Facet v → ℝ, (∀ F, 0 < k F) ∧ (∀ F, b' F = k F * b F) ∧ ∀ F, a' F = k F • a F := by
  classical
  -- the linear form of an affine function
  let φ : ℝ → (Fin d → ℝ) → (ℝ × (Fin d → ℝ)) →ₗ[ℝ] ℝ := fun b a =>
    { toFun := fun y => b * y.1 + ∑ j, a j * y.2 j
      map_add' := fun y z => by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun r y => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun j _ => by ring }
  have φv : ∀ b a i, φ b a (1, v i) = b + ∑ j, a j * v i j := fun b a i => by simp [φ]
  have hs : Submodule.span ℝ (Set.range fun i => ((1, v i) : ℝ × (Fin d → ℝ))) = ⊤ := PT4Fin.span_of_affine v hv.1
  have hE : Module.finrank ℝ (ℝ × (Fin d → ℝ)) = d + 1 := by rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun, add_comm]
  have hF : ∀ F : Facet v, ∃ k : ℝ, 0 < k ∧ b' F = k * b F ∧ a' F = k • a F := fun F => by
    set S := Submodule.span ℝ ((fun i => ((1, v i) : ℝ × (Fin d → ℝ))) '' F.1) with hS
    have hd : Module.finrank ℝ S = d := F.2.2
    obtain ⟨i, hi⟩ : ∃ i, i ∉ F.1 := by
      by_contra hc
      push Not at hc
      have : F.1 = Set.univ := Set.eq_univ_of_forall hc
      rw [hS, this, Set.image_univ, hs, finrank_top, hE] at hd
      omega
    have pos : ∀ {b a}, AreFacetForms v b a → 0 < φ (b F) (a F) (1, v i) := fun {b a} h => by
      rw [φv]; exact lt_of_le_of_ne (h F i).1 fun e => hi ((h F i).2.1 e.symm)
    have le : ∀ {b a}, AreFacetForms v b a → S ≤ LinearMap.ker (φ (b F) (a F)) := fun {b a} h => by
      rw [hS, Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, φv]; exact (h F j).2.2 hj
    have eq : S = LinearMap.ker (φ (b F) (a F)) := by
      refine Submodule.eq_of_le_of_finrank_le (le h) ?_
      have : LinearMap.ker (φ (b F) (a F)) ≠ ⊤ := fun e => (pos h).ne' (LinearMap.mem_ker.1 (e ▸ Submodule.mem_top))
      have := Submodule.finrank_lt this
      rw [hE] at this; omega
    refine ⟨φ (b' F) (a' F) (1, v i) / φ (b F) (a F) (1, v i), div_pos (pos h') (pos h), ?_⟩
    have key : ∀ y, φ (b' F) (a' F) y = φ (b' F) (a' F) (1, v i) / φ (b F) (a F) (1, v i) * φ (b F) (a F) y := fun y => by
      have h1 : y - (φ (b F) (a F) y / φ (b F) (a F) (1, v i)) • ((1, v i) : ℝ × (Fin d → ℝ)) ∈ S := by
        rw [eq, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ (pos h).ne', sub_self]
      have h2 := LinearMap.mem_ker.1 (le h' h1)
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h2
      rw [h2]; ring
    constructor
    · have := key (1, 0); simpa [φ] using this
    · funext j; have := key (0, Pi.single j 1); simpa [φ, Pi.single_apply] using this
  choose k h1 h2 h3 using hF
  exact ⟨k, h1, h2, h3⟩

/-- **Definition 12.1: the two forms agree.** For a polytope `v`, the formal definition asks for one list of facet forms. The condition is the same for
every list, because the forms are unique up to positive factors. -/
theorem definition_12_1 {ι : Type} [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) (hv : IsPolytope v) :
    (IsolatedOverC v ↔ PT4FlagP.ComplexIsolated v) ∧ (∃ b a, AreFacetForms v b a) ∧ ∀ b a, AreFacetForms v b a → (IsolatedOverC v ↔ IsolatedWith v b a) := by
  refine ⟨Iff.rfl, ?_, fun b a h => ⟨?_, fun h1 => ⟨b, a, h, h1⟩⟩⟩
  · have h : ∀ F : Facet v, ∃ (b : ℝ) (a : Fin d → ℝ), (∀ i, 0 ≤ b + ∑ k, a k * v i k) ∧ F.1 = {i | b + ∑ k, a k * v i k = 0} := fun F => F.2.1
    choose b a h1 h2 using h
    exact ⟨b, a, fun F i => ⟨h1 F i, (Set.ext_iff.1 (h2 F) i).symm⟩⟩
  · rintro ⟨b', a', h', h1⟩
    obtain ⟨k, k0, h2, h3⟩ := facetForms_unique hv h' h
    exact isolatedWith_scale v k (fun F => (k0 F).ne') h2 h3 h1

end UniquePolytopes.PrintedDefinitions
