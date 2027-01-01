/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.AlgebraicReal.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
FINITELY MANY CLASSES FORCE NUMBER FIELDS. If the realizations of the face lattice of a d-polytope, with the names of the vertices, form finitely many projective classes, then each class contains a realization with real algebraic coordinates; so each class has a realization over a real number field, and if the class has a least field, this field is a number field.
(1) `Near v P`: there are finitely many further real numbers and finitely many integer polynomials such that each point with the same signs (= 0, > 0) of these polynomials satisfies P. By `alg_point` there is then an algebraic point with P. Finitely many such P can be taken together (`Near.all`).
(2) "w is a polytope with the face lattice of v" is of this kind at v (certificates of faces, non-faces and dimension: `alg_real`).
(3) Let a be a d-polytope with algebraic coordinates. "w is not projectively equivalent to a, with the names" is of this kind at each v that is not equivalent to a. Write x_i = (1, w_i), y_i = (1, a_i). The set W of all k in R^V with g x_i = k_i y_i for some linear g is a subspace of R^V. If W has a point with all k_i > 0, then g is onto, because the y_i span; so v and a are equivalent. If not, a linear form separates W from the open positive orthant: there are c_i >= 0, not all 0, with sum c_i k_i = 0 on W. The form (g,k) -> sum c_i k_i is 0 where all g x_i - k_i y_i are 0, so it is a combination of these: there are linear forms mu_i with sum_i mu_i(g x_i) = 0 for each g and mu_i(y_i) = c_i. These are equations and inequalities for x, mu and the algebraic numbers a_i; an algebraic number is fixed by one integer equation and two rational bounds (`pin`). Conversely, if such mu_i exist and g x_i = k_i y_i with k_i > 0, then 0 = sum mu_i(g x_i) = sum k_i c_i > 0.
(4) Let the classes be finitely many, and let w be a realization. For each class that has an algebraic member choose one, a_j. If w is not equivalent to any a_j, then by (1), (2), (3) there is an algebraic realization that is not equivalent to any a_j; but its class has an algebraic member. So w is equivalent to some a_j.
(5) The coordinates of a_j are finitely many algebraic numbers, they generate a number field.

Notes on the statements. `PU6.IsPolytope`, `PU6.IsCombIso`, `PU6.IsProjIso` are the definitions; classes are classes with names (the bijection is given). Every dimension d. EVERY realization of the lattice is meant, not only realizations near v.

=== STATEMENTS
* Near, alg, Cert, sound, exists, alg_class, num_field : Words. A d-polytope is given by the finite list of its vertices in R^d: points in convex position, affine span R^d, each vertex listed once; the vertices have names. A face is the set of the vertices at which an affine form that is >= 0 on all of them is 0. Two polytopes have the same face lattice by a bijection s of the names if s carries the faces of the one to those of the other. They are projectively equivalent by s if a projective map that is defined on the whole first polytope carries each vertex to the vertex with the name that s gives. A CLASS is a class of the polytopes with one face lattice under projective equivalence that respects the names. A class HAS A MEMBER OVER a subfield L of R if some polytope in it has all coordinates in L. A basic set over Q in R^s (s a finite index set) is the set of the real points at which finitely many polynomials with rational coefficients are 0 and finitely many are > 0. (4) (`num_field`) Let v be a finite list of points in R^d, for any d, such that finitely many polytopes Q_j represent all polytopes with the faces of v up to projective equivalence with names. Then each polytope w with the faces of v is projectively equivalent with names to a polytope with all coordinates in one number field (a subfield of finite degree over Q); and each subfield K of R that is contained in every field over which the class of w has a member is of finite degree over Q. Auxiliary. `Near v P`: finitely many integer polynomials in the coordinates and in finitely many further real numbers are given, such that each point at which they have the same signs (0, > 0) as at v has the property P; then some point with algebraic coordinates has P (`Near.alg`).
* pin : An algebraic number is fixed by the signs of three integer polynomials
* near_poly : The property "polytope with the face lattice of v" at v
* near_ne : The property "not equivalent to the algebraic polytope a" at v
* fin_field : Finitely many algebraic numbers are in a subfield of finite degree
-/

/-! # K fields: conv

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module

namespace PT4.Gf

open PT4.Face

/-! ## 1. Conditions that are fixed by finitely many signs -/
/-- `y` has the signs of `x` at the polynomials of `S` -/
def Sg {N : Type} (x y : N → ℝ) (S : Finset (MvPolynomial N ℤ)) : Prop := ∀ P ∈ S, (ev x P = 0 → ev y P = 0) ∧ (0 < ev x P → 0 < ev y P)

/-- P is fixed at v by finitely many signs, with further numbers -/
def Near {M : Type} (v : M → ℝ) (P : (M → ℝ) → Prop) : Prop :=
  ∃ (N : Type) (_ : Finite N) (x : M ⊕ N → ℝ) (S : Finset (MvPolynomial (M ⊕ N) ℤ)), (∀ m, x (.inl m) = v m) ∧ ∀ y, Sg x y S → P fun m => y (.inl m)

theorem Near.alg {M : Type} [Finite M] {v : M → ℝ} {P : (M → ℝ) → Prop} (h : Near v P) : ∃ w : M → ℝ, (∀ m, IsAlgebraic ℚ (w m)) ∧ P w := by
  obtain ⟨N, _, x, S, -, h⟩ := h
  obtain ⟨y, h1, h2⟩ := alg_point x S
  exact ⟨_, fun m => h1 _, h y h2⟩

theorem ev_rename {N N' : Type} (f : N → N') (x : N' → ℝ) (P : MvPolynomial N ℤ) : ev x (MvPolynomial.rename f P) = ev (fun n => x (f n)) P := by
  unfold ev; rw [MvPolynomial.eval₂_rename]; rfl

/-- finitely many conditions together -/
theorem Near.all {M J : Type} [Finite J] {v : M → ℝ} {P : J → (M → ℝ) → Prop} (h : ∀ j, Near v (P j)) : Near v fun w => ∀ j, P j w := by
  classical
  have := Fintype.ofFinite J
  choose N hN x S hx hS using h
  let f : (j : J) → M ⊕ N j → M ⊕ (Σ j, N j) := fun j => Sum.map id (Sigma.mk j)
  let X : M ⊕ (Σ j, N j) → ℝ := Sum.elim v fun n => x n.1 (.inr n.2)
  have hX : ∀ j n, X (f j n) = x j n := by
    rintro j (m | n)
    · exact (hx j m).symm
    · rfl
  refine ⟨Σ j, N j, inferInstance, X, Finset.univ.biUnion fun j => (S j).image (MvPolynomial.rename (f j)), fun m => rfl, fun y hy j => ?_⟩
  refine hS j (fun n => y (f j n)) fun P hP => ?_
  have := hy _ (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hP⟩)
  rw [ev_rename, ev_rename, funext (hX j)] at this
  exact this

theorem Near.mono {M : Type} {v : M → ℝ} {P Q : (M → ℝ) → Prop} (h : Near v P) (hPQ : ∀ w, P w → Q w) : Near v Q := by
  obtain ⟨N, i, x, S, h1, h2⟩ := h
  exact ⟨N, i, x, S, h1, fun y hy => hPQ _ (h2 y hy)⟩

theorem Near.and {M : Type} {v : M → ℝ} {P Q : (M → ℝ) → Prop} (h : Near v P) (h' : Near v Q) : Near v fun w => P w ∧ Q w := by
  have := Near.all (J := Bool) (v := v) (P := fun b => if b then P else Q) (by intro b; cases b <;> simpa)
  exact this.mono fun w hw => ⟨by simpa using hw true, by simpa using hw false⟩

open Polynomial in
/-- an algebraic number is fixed by the signs of three integer polynomials -/
theorem pin {α : ℝ} (h : IsAlgebraic ℚ α) : ∃ T : Finset ℤ[X], ∀ z : ℝ, (∀ p ∈ T, (aeval α p = 0 → aeval z p = 0) ∧ (0 < aeval α p → 0 < aeval z p)) → z = α := by
  classical
  obtain ⟨p, hp, h0⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ (x := α)).2 h
  have hfin : ({z : ℝ | aeval z p = 0} \ {α}).Finite := by
    refine Set.Finite.subset ((p.map (Int.castRingHom ℝ)).roots.toFinset.finite_toSet) fun z hz => ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots']
    refine ⟨(Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hp, ?_⟩
    rw [IsRoot, eval_map]; exact hz.1
  have hopen : IsOpen ({z : ℝ | aeval z p = 0} \ {α})ᶜ := hfin.isClosed.isOpen_compl
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hopen α (fun h => h.2 rfl)
  obtain ⟨q, q1, q2⟩ := exists_rat_btwn (show α - ε < α by linarith)
  obtain ⟨r, r1, r2⟩ := exists_rat_btwn (show α < α + ε by linarith)
  have val : ∀ (q : ℚ) (z : ℝ), aeval z ((C (q.den : ℤ) * X - C q.num : ℤ[X])) = q.den * (z - q) := by
    intro q z
    have : (q : ℝ) = q.num / q.den := by exact_mod_cast (Rat.num_div_den q).symm
    have d : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
    have e1 : aeval z (C (q.den : ℤ) * X - C q.num : ℤ[X]) = ((q.den : ℤ) : ℝ) * z - (q.num : ℝ) := by
      rw [map_sub, map_mul, aeval_C, aeval_X, aeval_C]; rfl
    rw [e1, this]; push_cast; field_simp
  have dp : ∀ q : ℚ, (0 : ℝ) < q.den := fun q => by exact_mod_cast q.den_pos
  refine ⟨{p, C (q.den : ℤ) * X - C q.num, -(C (r.den : ℤ) * X - C r.num)}, fun z hz => ?_⟩
  have a1 := (hz p (by simp)).1 h0
  have a2 := (hz (C (q.den : ℤ) * X - C q.num) (by simp)).2 (by rw [val]; exact mul_pos (dp q) (by linarith))
  have a3 := (hz (-(C (r.den : ℤ) * X - C r.num)) (by simp)).2 (by rw [map_neg, val]; nlinarith [dp r])
  rw [val] at a2
  rw [map_neg, val] at a3
  have b2 : 0 < z - q := (mul_pos_iff_of_pos_left (dp q)).1 a2
  have b3 : 0 < (r : ℝ) - z := (mul_pos_iff_of_pos_left (dp r)).1 (by linarith)
  by_contra hne
  exact hb (show z ∈ Metric.ball α ε by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith) ⟨a1, hne⟩

section

variable {V : Type} {d : ℕ}

/-- numbers that show that v and a are not projectively equivalent with the names -/
structure Cert [Fintype V] (v a : V → Fin d → ℝ) (m : V → ℝ) (μ : V → Fin d → ℝ) : Prop where
  s0 : ∑ i, m i = 0
  s1 : ∀ k, ∑ i, μ i k = 0
  s2 : ∀ l, ∑ i, m i * v i l = 0
  s3 : ∀ l k, ∑ i, μ i k * v i l = 0
  nn : ∀ i, 0 ≤ m i + ∑ k, μ i k * a i k
  ps : ∃ i, 0 < m i + ∑ k, μ i k * a i k

/-- the certificate is enough -/
theorem Cert.sound [Fintype V] {v a : V → Fin d → ℝ} {m : V → ℝ} {μ : V → Fin d → ℝ} (h : Cert v a m μ) : ¬ PU6.IsProjIso v a (Equiv.refl V) := by
  rintro ⟨g, k, hg⟩
  -- the bilinear form is 0 on each g
  have key : ∀ g : (ℝ × (Fin d → ℝ)) →ₗ[ℝ] (ℝ × (Fin d → ℝ)), ∑ i, linf (m i) (μ i) (g (1, v i)) = 0 := by
    intro g
    have e : ∀ i, linf (m i) (μ i) (g (1, v i)) = m i * (g (1, 0)).1 + (∑ l, (m i * v i l) * (g (0, Pi.single l 1)).1) +
        (∑ k, μ i k * (g (1, 0)).2 k) + ∑ k, ∑ l, (μ i k * v i l) * (g (0, Pi.single l 1)).2 k := by
      intro i
      have e1 : g (1, v i) = g (1, 0) + ∑ l, v i l • g (0, Pi.single l 1) := by
        have : ((1, v i) : ℝ × (Fin d → ℝ)) = (1, 0) + ∑ l, v i l • ((0, Pi.single l 1) : ℝ × (Fin d → ℝ)) := by
          refine Prod.ext ?_ ?_
          · simp [Prod.fst_sum]
          · ext j; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
        rw [this, map_add, map_sum]; simp only [map_smul]
      rw [e1]
      show m i * (g (1, 0) + ∑ l, v i l • g (0, Pi.single l 1)).1 + ∑ k, μ i k * (g (1, 0) + ∑ l, v i l • g (0, Pi.single l 1)).2 k = _
      simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      simp only [mul_assoc]; ring
    simp only [e, Finset.sum_add_distrib]
    have z1 : ∑ i, m i * (g (1, 0)).1 = 0 := by rw [← Finset.sum_mul, h.s0, zero_mul]
    have z2 : ∑ i, ∑ l, (m i * v i l) * (g (0, Pi.single l 1)).1 = 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun l _ => by rw [← Finset.sum_mul, h.s2, zero_mul]
    have z3 : ∑ i, ∑ k, μ i k * (g (1, 0)).2 k = 0 := by
      rw [Finset.sum_comm]; exact Finset.sum_eq_zero fun l _ => by rw [← Finset.sum_mul, h.s1, zero_mul]
    have z4 : ∑ i, ∑ k, ∑ l, (μ i k * v i l) * (g (0, Pi.single l 1)).2 k = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun l _ => by rw [← Finset.sum_mul, h.s3, zero_mul]
    rw [z1, z2, z3, z4]; ring
  have e := key g.toLinearMap
  have e' : ∀ i, linf (m i) (μ i) (g.toLinearMap (1, v i)) = k i * (m i + ∑ l, μ i l * a i l) := by
    intro i
    have : g.toLinearMap (1, v i) = k i • ((1, a i) : ℝ × (Fin d → ℝ)) := (hg i).2
    rw [this, map_smul, linf_one, smul_eq_mul]
  simp only [e'] at e
  obtain ⟨i, hi⟩ := h.ps
  have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_nonneg (hg i).1.le (h.nn i)).1 e i (Finset.mem_univ _)
  exact (mul_pos (hg i).1 hi).ne' this

/-- a certificate exists -/
theorem Cert.exists [Fintype V] {v a : V → Fin d → ℝ} (ha : affineSpan ℝ (Set.range a) = ⊤) (h : ¬ PU6.IsProjIso v a (Equiv.refl V)) :
    ∃ m μ, Cert v a m μ := by
  classical
  let E := ℝ × (Fin d → ℝ)
  let A : ((E →ₗ[ℝ] E) × (V → ℝ)) →ₗ[ℝ] (V → E) :=
    { toFun := fun p i => p.1 (1, v i) - p.2 i • ((1, a i) : E)
      map_add' := fun p q => by funext i; simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, Pi.add_apply, add_smul]; abel
      map_smul' := fun c p => by funext i; simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, Pi.smul_apply, RingHom.id_apply, smul_sub, smul_eq_mul, mul_smul] }
  let W : Submodule ℝ (V → ℝ) := (LinearMap.ker A).map (LinearMap.snd ℝ _ _)
  let O : Set (V → ℝ) := Set.univ.pi fun _ => Set.Ioi 0
  have hO : IsOpen O := isOpen_set_pi Set.finite_univ fun _ _ => isOpen_Ioi
  have hOc : Convex ℝ O := convex_pi fun _ _ => convex_Ioi 0
  have disj : Disjoint O (W : Set (V → ℝ)) := by
    rw [Set.disjoint_left]
    rintro k hk ⟨⟨g, k'⟩, hg, hkk⟩
    obtain rfl : k' = k := hkk
    apply h
    have hg' : ∀ i, g (1, v i) = k' i • ((1, a i) : E) := fun i => by
      have := congrFun (LinearMap.mem_ker.1 hg) i
      exact sub_eq_zero.1 this
    have pos : ∀ i, 0 < k' i := fun i => hk i trivial
    have surj : Function.Surjective g := by
      rw [← LinearMap.range_eq_top, eq_top_iff, ← hat_span ha, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨(k' i)⁻¹ • ((1, v i) : E), ?_⟩
      rw [map_smul, hg', smul_smul, inv_mul_cancel₀ (pos i).ne', one_smul]
    exact ⟨LinearEquiv.ofBijective g ⟨LinearMap.injective_iff_surjective.2 surj, surj⟩, k', fun i => ⟨pos i, hg' i⟩⟩
  obtain ⟨f, u, f1, f2⟩ := geometric_hahn_banach_open hOc hO W.convex disj
  have hW : ∀ x ∈ W, f x = 0 := by
    intro x hx
    by_contra hne
    have := f2 (((u - 1) / f x) • x) (W.smul_mem _ hx)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at this
    linarith
  have u0 : u ≤ 0 := by simpa using f2 0 W.zero_mem
  let c : V → ℝ := fun i => -(f (Pi.single i 1))
  have fc : ∀ k : V → ℝ, f k = -∑ i, c i * k i := by
    intro k
    have : k = ∑ i, k i • (Pi.single i 1 : V → ℝ) := by funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [this, map_sum]
    simp only [map_smul, smul_eq_mul, c, neg_mul, Finset.sum_neg_distrib, neg_neg]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have c0 : ∀ i, 0 ≤ c i := by
    intro i
    by_contra hc
    push Not at hc
    -- the point with a large i-th coordinate
    let B := ∑ j, |c j|
    have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => abs_nonneg _
    let k : V → ℝ := fun j => 1 + if j = i then (B + 1) / (-c i) else 0
    have hk : k ∈ O := fun j _ => by
      show (0 : ℝ) < 1 + (if j = i then (B + 1) / (-c i) else 0)
      split_ifs
      · have : 0 ≤ (B + 1) / (-c i) := div_nonneg (by linarith) (by linarith)
        linarith
      · norm_num
    have e1 := f1 k hk
    rw [fc] at e1
    have e2 : ∑ j, c j * k j = ∑ j, c j + c i * ((B + 1) / (-c i)) := by
      simp only [k, mul_add, mul_one, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have e3 : c i * ((B + 1) / (-c i)) = -(B + 1) := by have := hc.ne; field_simp
    have e4 : ∑ j, c j ≤ B := Finset.sum_le_sum fun j _ => le_abs_self _
    rw [e2, e3] at e1
    linarith
  have c1 : ∃ i, 0 < c i := by
    by_contra hc
    push Not at hc
    have := f1 1 (fun _ _ => by show (0 : ℝ) < 1; norm_num)
    rw [fc] at this
    have z : ∑ i, c i * (1 : V → ℝ) i = 0 := Finset.sum_eq_zero fun i _ => by rw [le_antisymm (hc i) (c0 i), zero_mul]
    rw [z] at this; linarith
  -- the form as a combination
  let φ : Dual ℝ ((E →ₗ[ℝ] E) × (V → ℝ)) := f.toLinearMap ∘ₗ LinearMap.snd ℝ _ _
  have hφ : φ ∈ (LinearMap.ker A).dualAnnihilator := by
    rw [Submodule.mem_dualAnnihilator]
    intro p hp
    exact hW _ ⟨p, hp, rfl⟩
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hφ
  obtain ⟨Λ, hΛ⟩ := hφ
  have L : ∀ g k, Λ (A (g, k)) = f k := fun g k => by
    have := congrArg (fun q => q (g, k)) hΛ; exact this
  have Ls : ∀ q : V → E, Λ q = ∑ i, Λ (Pi.single i (q i)) := fun q => by
    rw [← map_sum]; congr 1; funext j; simp [Finset.sum_apply]
  have Le : ∀ i (x : ℝ) (y : Fin d → ℝ), Λ (Pi.single i (x, y)) = x * Λ (Pi.single i (1, 0)) + ∑ k, y k * Λ (Pi.single i (0, Pi.single k 1)) := by
    intro i x y
    have := form_eq (Λ ∘ₗ LinearMap.single ℝ (fun _ : V => E) i) y
    have e : ((x, y) : E) = (x - 1) • ((1, 0) : E) + (1, y) := by ext <;> simp
    have h1 : Λ (Pi.single i ((x, y) : E)) = (x - 1) * Λ (Pi.single i (1, 0)) + Λ (Pi.single i (1, y)) := by
      have : (Λ ∘ₗ LinearMap.single ℝ (fun _ : V => E) i) (x, y) = (x - 1) * (Λ ∘ₗ LinearMap.single ℝ (fun _ : V => E) i) (1, 0) + (Λ ∘ₗ LinearMap.single ℝ (fun _ : V => E) i) (1, y) := by
        rw [e, map_add, map_smul, smul_eq_mul]
      exact this
    have h2 : Λ (Pi.single i ((1, y) : E)) = Λ (Pi.single i (1, 0)) + ∑ k, Λ (Pi.single i (0, Pi.single k 1)) * y k := this
    rw [h1, h2]
    simp only [mul_comm (y _)]; ring
  obtain ⟨m, μ, Lf⟩ : ∃ (m : V → ℝ) (μ : V → Fin d → ℝ), ∀ i (x : ℝ) (y : Fin d → ℝ), Λ (Pi.single i (x, y)) = x * m i + ∑ k, y k * μ i k := ⟨_, fun i k => Λ (Pi.single i (0, Pi.single k 1)), Le⟩
  have G : ∀ (g : E →ₗ[ℝ] E) (x : V → ℝ) (y : V → Fin d → ℝ), (∀ i, g (1, v i) = (x i, y i)) → ∑ i, (x i * m i + ∑ k, y i k * μ i k) = 0 := by
    intro g x y hg
    have := L g 0
    rw [map_zero, Ls] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Lf, ← hg]
    congr 2
    show _ = g (1, v i) - (0 : ℝ) • ((1, a i) : E)
    rw [zero_smul, sub_zero]
  have cc : ∀ i, m i + ∑ k, μ i k * a i k = c i := by
    intro i
    have h1 := L 0 (Pi.single i 1)
    have h2 : A (0, Pi.single i 1) = -Pi.single i ((1, a i) : E) := by
      funext j
      show (0 : E) - (Pi.single i (1 : ℝ) : V → ℝ) j • ((1, a j) : E) = -(Pi.single i ((1, a i) : E) : V → E) j
      by_cases hj : j = i
      · subst hj; rw [Pi.single_eq_same, Pi.single_eq_same, one_smul, zero_sub]
      · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne hj, zero_smul, sub_zero, neg_zero]
    rw [h2, map_neg, Lf] at h1
    show _ = -(f (Pi.single i 1))
    rw [← h1, neg_neg, one_mul]
    congr 1
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine ⟨m, μ, ?_, ?_, ?_, ?_, fun i => by rw [cc]; exact c0 i, by simpa only [cc] using c1⟩
  · have := G ((LinearMap.fst ℝ ℝ (Fin d → ℝ)).smulRight (1, 0)) (fun _ => 1) (fun _ => 0) (fun i => by
      show (1 : ℝ) • (((1 : ℝ), (0 : Fin d → ℝ)) : ℝ × (Fin d → ℝ)) = (1, 0); simp)
    simpa using this
  · intro k
    have := G ((LinearMap.fst ℝ ℝ (Fin d → ℝ)).smulRight (0, Pi.single k 1)) (fun _ => 0) (fun _ => Pi.single k 1) (fun i => by
      show (1 : ℝ) • (((0 : ℝ), (Pi.single k 1 : Fin d → ℝ)) : ℝ × (Fin d → ℝ)) = (0, Pi.single k 1); simp)
    simpa [Pi.single_apply] using this
  · intro l
    have := G ((LinearMap.proj l ∘ₗ LinearMap.snd ℝ ℝ (Fin d → ℝ)).smulRight (1, 0)) (fun i => v i l) (fun _ => 0) (fun i => by
      show (v i l) • (((1 : ℝ), (0 : Fin d → ℝ)) : ℝ × (Fin d → ℝ)) = (v i l, 0); simp)
    simpa [mul_comm] using this
  · intro l k
    have := G ((LinearMap.proj l ∘ₗ LinearMap.snd ℝ ℝ (Fin d → ℝ)).smulRight (0, Pi.single k 1)) (fun _ => 0) (fun i => v i l • Pi.single k 1) (fun i => by
      show (v i l) • (((0 : ℝ), (Pi.single k 1 : Fin d → ℝ)) : ℝ × (Fin d → ℝ)) = (0, v i l • Pi.single k 1); simp)
    simpa [mul_comm, Pi.single_apply] using this

end

section

variable {V : Type} [Fintype V] {d : ℕ}

/-- the property "polytope with the face lattice of v" at v -/
theorem near_poly (v : V → Fin d → ℝ) (hv : PU6.IsPolytope v) :
    Near (fun m : V × Fin d => v m.1 m.2) fun w => PU6.IsPolytope (fun i k => w (i, k)) ∧ PU6.IsCombIso v (fun i k => w (i, k)) (Equiv.refl V) := by
  classical
  have hF : ∀ Z : Set V, ∃ (b : ℝ) (a : Fin d → ℝ), PU6.IsFace v Z → (∀ i ∈ Z, b + ∑ k, a k * v i k = 0) ∧ ∀ i, i ∉ Z → 0 < b + ∑ k, a k * v i k := by
    intro Z
    by_cases h : PU6.IsFace v Z
    · obtain ⟨b, a, h1⟩ := form_of_face h; exact ⟨b, a, fun _ => h1⟩
    · exact ⟨0, 0, fun q => absurd q h⟩
  have hN : ∀ Z : Set V, ∃ c : V → ℝ, ¬ PU6.IsFace v Z → (∀ i, i ∉ Z → 0 ≤ c i) ∧ ∑ i, c i = 0 ∧ (∀ k, ∑ i, c i * v i k = 0) ∧ ∃ i, i ∉ Z ∧ 0 < c i := by
    intro Z
    by_cases h : PU6.IsFace v Z
    · exact ⟨0, fun q => absurd h q⟩
    · obtain ⟨c, hc⟩ := nonface_cert h; exact ⟨c, fun _ => hc⟩
  choose b a hba using hF
  choose c hc using hN
  choose u hu0 hu1 using unit_cert (hat_span hv.1)
  let x : Nm V d → ℝ := fun
    | .inl (i, k) => v i k
    | .inr (.inl (Z, k)) => a Z k
    | .inr (.inr (.inl Z)) => b Z
    | .inr (.inr (.inr (.inl (Z, i)))) => c Z i
    | .inr (.inr (.inr (.inr (l, i)))) => u l i
  refine ⟨(Set V × Fin d) ⊕ (Set V) ⊕ (Set V × V) ⊕ (Fin d × V), inferInstance, x, Finset.univ.image (cond (V := V) (d := d)), fun m => rfl, fun y hS => ?_⟩
  have hS' := fun q => hS (cond q) (Finset.mem_image_of_mem _ (Finset.mem_univ q))
  let w : V → Fin d → ℝ := fun i k => y (.inl (i, k))
  have e1 : ∀ (z : Nm V d → ℝ) Z i, ev z (cond (.inl (Z, i))) = z (.inr (.inr (.inl Z))) + ∑ k, z (.inr (.inl (Z, k))) * z (.inl (i, k)) := by
    intro z Z i; simp [ev, PT4.Face.cond, MvPolynomial.eval₂_sum]
  have e2 : ∀ (z : Nm V d → ℝ) Z i, ev z (cond (.inr (.inl (Z, i)))) = z (.inr (.inr (.inr (.inl (Z, i))))) := by
    intro z Z i; simp [ev, PT4.Face.cond]
  have e3 : ∀ (z : Nm V d → ℝ) Z, ev z (cond (.inr (.inr (.inl Z)))) = ∑ i, z (.inr (.inr (.inr (.inl (Z, i))))) := by
    intro z Z; simp [ev, PT4.Face.cond, MvPolynomial.eval₂_sum]
  have e4 : ∀ (z : Nm V d → ℝ) Z k, ev z (cond (.inr (.inr (.inr (.inl (Z, k)))))) = ∑ i, z (.inr (.inr (.inr (.inl (Z, i))))) * z (.inl (i, k)) := by
    intro z Z k; simp [ev, PT4.Face.cond, MvPolynomial.eval₂_sum]
  have e5 : ∀ (z : Nm V d → ℝ) l, ev z (cond (.inr (.inr (.inr (.inr (.inl l)))))) = ∑ i, z (.inr (.inr (.inr (.inr (l, i))))) := by
    intro z l; simp [ev, PT4.Face.cond, MvPolynomial.eval₂_sum]
  have e6 : ∀ (z : Nm V d → ℝ) l k, ev z (cond (.inr (.inr (.inr (.inr (.inr (l, k))))))) =
      ∑ i, z (.inr (.inr (.inr (.inr (l, i))))) * z (.inl (i, k)) - if k = l then 1 else 0 := by
    intro z l k
    unfold ev PT4.Face.cond
    rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_C, MvPolynomial.eval₂_sum]
    simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    split_ifs <;> simp
  have iso : ∀ Z, PU6.IsFace v Z ↔ PU6.IsFace w Z := by
    intro Z
    by_cases h : PU6.IsFace v Z
    · obtain ⟨h0, h1⟩ := hba Z h
      refine iff_of_true h (face_of_form (linf (y (.inr (.inr (.inl Z)))) fun k => y (.inr (.inl (Z, k)))) (fun i hi => ?_) fun i hi => ?_)
      · rw [linf_one, ← e1]; exact (hS' _).1 (by rw [e1]; exact h0 i hi)
      · rw [linf_one, ← e1]; exact (hS' _).2 (by rw [e1]; exact h1 i hi)
    · obtain ⟨h1, h2, h3, i, hi, h4⟩ := hc Z h
      refine iff_of_false h (not_face_of_cert (c := fun i => y (.inr (.inr (.inr (.inl (Z, i)))))) (fun j hj => ?_) ?_ (fun k => ?_) ⟨i, hi, ?_⟩)
      · show 0 ≤ y _
        rw [← e2 y]
        rcases (h1 j hj).eq_or_lt with q | q
        · exact ((hS' _).1 (by rw [e2]; exact q.symm)).ge
        · exact ((hS' _).2 (by rw [e2]; exact q)).le
      · rw [← e3]; exact (hS' _).1 (by rw [e3]; exact h2)
      · show ∑ i, y _ * y (.inl (i, k)) = 0
        rw [← e4]; exact (hS' _).1 (by rw [e4]; exact h3 k)
      · show 0 < y _
        rw [← e2 y]; exact (hS' _).2 (by rw [e2]; exact h4)
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hv.1
    rw [Set.range_eq_empty, AffineSubspace.span_empty] at this
    exact bot_ne_top this
  refine ⟨⟨aff_of_cert fun l => ⟨fun i => y (.inr (.inr (.inr (.inr (l, i))))), ?_, fun k => ?_⟩,
    ci_of_faces fun i => (iso _).1 (point_face hv.2 i)⟩, fun Z => by simpa using iso Z⟩
  · rw [← e5]; exact (hS' _).1 (by rw [e5]; exact hu0 l)
  · have := (hS' (.inr (.inr (.inr (.inr (.inr (l, k))))))).1 (by rw [e6, sub_eq_zero]; exact hu1 l k)
    rw [e6, sub_eq_zero] at this
    exact this

/-- names of the numbers of a certificate: coordinates of v; m, mu, coordinates of a -/
abbrev Nc (V : Type) (d : ℕ) : Type := (V × Fin d) ⊕ V ⊕ (V × Fin d) ⊕ (V × Fin d)

open MvPolynomial in
/-- its conditions -/
noncomputable def cnd : Unit ⊕ Fin d ⊕ Fin d ⊕ (Fin d × Fin d) ⊕ V → MvPolynomial (Nc V d) ℤ
  | .inl _ => ∑ i, X (.inr (.inl i))
  | .inr (.inl k) => ∑ i, X (.inr (.inr (.inl (i, k))))
  | .inr (.inr (.inl l)) => ∑ i, X (.inr (.inl i)) * X (.inl (i, l))
  | .inr (.inr (.inr (.inl (l, k)))) => ∑ i, X (.inr (.inr (.inl (i, k)))) * X (.inl (i, l))
  | .inr (.inr (.inr (.inr i))) => X (.inr (.inl i)) + ∑ k, X (.inr (.inr (.inl (i, k)))) * X (.inr (.inr (.inr (i, k))))

theorem ev_aeval {N : Type} (y : N → ℝ) (n : N) (p : Polynomial ℤ) : ev y (Polynomial.aeval (MvPolynomial.X n) p) = Polynomial.aeval (y n) p := by
  have e : ∀ P : MvPolynomial N ℤ, ev y P = MvPolynomial.aeval y P := fun P => rfl
  rw [e, ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]

/-- the property "not equivalent to the algebraic polytope a" at v -/
theorem near_ne (v a : V → Fin d → ℝ) (ha : affineSpan ℝ (Set.range a) = ⊤) (al : ∀ i k, IsAlgebraic ℚ (a i k)) (h : ¬ PU6.IsProjIso v a (Equiv.refl V)) :
    Near (fun m : V × Fin d => v m.1 m.2) fun w => ¬ PU6.IsProjIso (fun i k => w (i, k)) a (Equiv.refl V) := by
  classical
  obtain ⟨m, μ, hC⟩ := Cert.exists ha h
  choose T hT using fun q : V × Fin d => pin (al q.1 q.2)
  let x : Nc V d → ℝ := fun
    | .inl (i, k) => v i k
    | .inr (.inl i) => m i
    | .inr (.inr (.inl (i, k))) => μ i k
    | .inr (.inr (.inr (i, k))) => a i k
  refine ⟨V ⊕ (V × Fin d) ⊕ (V × Fin d), inferInstance, x, Finset.univ.image (cnd (V := V) (d := d)) ∪ Finset.univ.biUnion fun q : V × Fin d => (T q).image fun p => Polynomial.aeval (MvPolynomial.X (.inr (.inr (.inr q)))) p,
    fun m => rfl, fun y hS => ?_⟩
  have hS' := fun q => hS (cnd q) (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ q)))
  have ya : ∀ i k, y (.inr (.inr (.inr (i, k)))) = a i k := fun i k => hT (i, k) _ fun p hp => by
    have := hS _ (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨(i, k), Finset.mem_univ _, Finset.mem_image_of_mem _ hp⟩))
    rw [ev_aeval, ev_aeval] at this; exact this
  have e0 : ∀ (z : Nc V d → ℝ) t, ev z (cnd (.inl t)) = ∑ i, z (.inr (.inl i)) := by intro z t; simp [ev, cnd, MvPolynomial.eval₂_sum]
  have e1 : ∀ (z : Nc V d → ℝ) k, ev z (cnd (.inr (.inl k))) = ∑ i, z (.inr (.inr (.inl (i, k)))) := by intro z t; simp [ev, cnd, MvPolynomial.eval₂_sum]
  have e2 : ∀ (z : Nc V d → ℝ) l, ev z (cnd (.inr (.inr (.inl l)))) = ∑ i, z (.inr (.inl i)) * z (.inl (i, l)) := by intro z t; simp [ev, cnd, MvPolynomial.eval₂_sum]
  have e3 : ∀ (z : Nc V d → ℝ) l k, ev z (cnd (.inr (.inr (.inr (.inl (l, k)))))) = ∑ i, z (.inr (.inr (.inl (i, k)))) * z (.inl (i, l)) := by intro z l k; simp [ev, cnd, MvPolynomial.eval₂_sum]
  have e4 : ∀ (z : Nc V d → ℝ) i, ev z (cnd (.inr (.inr (.inr (.inr i))))) = z (.inr (.inl i)) + ∑ k, z (.inr (.inr (.inl (i, k)))) * z (.inr (.inr (.inr (i, k)))) := by
    intro z i; simp [ev, cnd, MvPolynomial.eval₂_sum]
  have C' : Cert (fun i k => y (.inl (i, k))) a (fun i => y (.inr (.inl i))) (fun i k => y (.inr (.inr (.inl (i, k))))) := by
    refine ⟨?_, fun k => ?_, fun l => ?_, fun l k => ?_, fun i => ?_, ?_⟩
    · rw [← e0 y ()]; exact (hS' _).1 (by rw [e0]; exact hC.s0)
    · rw [← e1 y k]; exact (hS' _).1 (by rw [e1]; exact hC.s1 k)
    · rw [← e2 y l]; exact (hS' _).1 (by rw [e2]; exact hC.s2 l)
    · rw [← e3 y l k]; exact (hS' _).1 (by rw [e3]; exact hC.s3 l k)
    · simp only [← ya]; rw [← e4 y i]
      rcases (hC.nn i).eq_or_lt with q | q
      · exact ((hS' _).1 (by rw [e4]; exact q.symm)).ge
      · exact ((hS' _).2 (by rw [e4]; exact q)).le
    · obtain ⟨i, hi⟩ := hC.ps
      refine ⟨i, ?_⟩
      simp only [← ya]; rw [← e4 y i]
      exact (hS' _).2 (by rw [e4]; exact hi)
  exact C'.sound

/-! ## 4. Finitely many classes -/
omit [Fintype V] in
theorem pj_two {v w w' : V → Fin d → ℝ} (h : PU6.IsProjIso v w (Equiv.refl V)) (h' : PU6.IsProjIso v w' (Equiv.refl V)) : PU6.IsProjIso w w' (Equiv.refl V) := by
  obtain ⟨g, k, hk⟩ := h
  obtain ⟨g', k', hk'⟩ := h'
  refine ⟨g.symm.trans g', fun i => (k i)⁻¹ * k' i, fun i => ⟨mul_pos (inv_pos.2 (hk i).1) (hk' i).1, ?_⟩⟩
  have p := (hk i).1.ne'
  have e : g.symm ((1 : ℝ), w i) = (k i)⁻¹ • ((1 : ℝ), v i) := by
    rw [LinearEquiv.symm_apply_eq, map_smul, (hk i).2, smul_smul, inv_mul_cancel₀ p, one_smul]; rfl
  show g' (g.symm ((1 : ℝ), w i)) = _
  rw [e, map_smul, (hk' i).2, smul_smul]

/-- FINITELY MANY CLASSES FORCE ALGEBRAIC MEMBERS: if each realization of the face lattice of v is equivalent to one of the Q j, j in a finite set J, then each realization is equivalent to one with real algebraic coordinates -/
theorem alg_class {J : Type} [Finite J] (v : V → Fin d → ℝ) (Q : J → V → Fin d → ℝ)
    (hQ : ∀ w : V → Fin d → ℝ, PU6.IsPolytope w → PU6.IsCombIso v w (Equiv.refl V) → ∃ j, PU6.IsProjIso (Q j) w (Equiv.refl V))
    (w : V → Fin d → ℝ) (hw : PU6.IsPolytope w) (hvw : PU6.IsCombIso v w (Equiv.refl V)) :
    ∃ a : V → Fin d → ℝ, (∀ i k, IsAlgebraic ℚ (a i k)) ∧ PU6.IsPolytope a ∧ PU6.IsCombIso v a (Equiv.refl V) ∧ PU6.IsProjIso w a (Equiv.refl V) := by
  classical
  let G : J → (V → Fin d → ℝ) → Prop := fun j a => (∀ i k, IsAlgebraic ℚ (a i k)) ∧ PU6.IsPolytope a ∧ PU6.IsCombIso v a (Equiv.refl V) ∧ PU6.IsProjIso (Q j) a (Equiv.refl V)
  choose a ha using fun j : {j // ∃ a, G j a} => j.2
  by_contra no
  have n1 : ∀ j, ¬ PU6.IsProjIso w (a j) (Equiv.refl V) := fun j q => no ⟨a j, (ha j).1, (ha j).2.1, (ha j).2.2.1, q⟩
  have near := (near_poly w hw).and (Near.all fun j => near_ne w (a j) (ha j).2.1.1 (ha j).1 (n1 j))
  obtain ⟨u, u1, ⟨u2, u3⟩, u4⟩ := near.alg
  have u5 : PU6.IsCombIso v (fun i k => u (i, k)) (Equiv.refl V) := fun Z => by
    have h1 := hvw Z; have h2 := u3 Z
    simp only [Equiv.coe_refl, Set.image_id] at h1 h2 ⊢; exact h1.trans h2
  obtain ⟨j, hj⟩ := hQ _ u2 u5
  have hG : ∃ a, G j a := ⟨_, fun i k => u1 (i, k), u2, u5, hj⟩
  exact u4 ⟨j, hG⟩ (pj_two hj (ha ⟨j, hG⟩).2.2.2)

/-- finitely many algebraic numbers are in a subfield of finite degree -/
theorem fin_field {M : Type} [Finite M] (x : M → ℝ) (hx : ∀ m, IsAlgebraic ℚ (x m)) : ∃ L : Subfield ℝ, (∀ m, x m ∈ L) ∧ ∀ K : Subfield ℝ, K ≤ L → FiniteDimensional ℚ K := by
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range x)) := IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact (hx i).isIntegral)
  refine ⟨(IntermediateField.adjoin ℚ (Set.range x)).toSubfield, fun m => IntermediateField.subset_adjoin _ _ ⟨m, rfl⟩, fun K hK => ?_⟩
  let f : K →+* IntermediateField.adjoin ℚ (Set.range x) := K.subtype.codRestrict (IntermediateField.adjoin ℚ (Set.range x)).toSubfield fun z => hK z.2
  exact FiniteDimensional.of_injective f.toRatAlgHom.toLinearMap f.injective

/-- FINITELY MANY CLASSES FORCE NUMBER FIELDS: each class has a member over a subfield of R of finite degree over Q; and if K is contained in each field L over which the class has a member, then K has finite degree over Q -/
theorem num_field {J : Type} [Finite J] (v : V → Fin d → ℝ) (Q : J → V → Fin d → ℝ)
    (hQ : ∀ w : V → Fin d → ℝ, PU6.IsPolytope w → PU6.IsCombIso v w (Equiv.refl V) → ∃ j, PU6.IsProjIso (Q j) w (Equiv.refl V))
    (w : V → Fin d → ℝ) (hw : PU6.IsPolytope w) (hvw : PU6.IsCombIso v w (Equiv.refl V)) :
    (∃ L : Subfield ℝ, FiniteDimensional ℚ L ∧ ∃ a : V → Fin d → ℝ, PU6.IsPolytope a ∧ PU6.IsProjIso w a (Equiv.refl V) ∧ ∀ i k, a i k ∈ L) ∧
    ∀ K : Subfield ℝ, (∀ (L : Subfield ℝ) (a : V → Fin d → ℝ), PU6.IsPolytope a → PU6.IsProjIso w a (Equiv.refl V) → (∀ i k, a i k ∈ L) → K ≤ L) → FiniteDimensional ℚ K := by
  obtain ⟨a, a1, a2, -, a4⟩ := alg_class v Q hQ w hw hvw
  obtain ⟨L, h1, h2⟩ := fin_field (fun m : V × Fin d => a m.1 m.2) fun m => a1 _ _
  exact ⟨⟨L, h2 L le_rfl, a, a2, a4, fun i k => h1 (i, k)⟩, fun K hK => h2 K (hK L a a2 a4 fun i k => h1 (i, k))⟩

end

end PT4.Gf
