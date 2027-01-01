/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.PolynomialSystems
public import Library.LocalStructure.Equations

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Polynomial equations as linear equations and squares

HAND PROOF. Let D ≥ 1 bound all exponents in g_1, .., g_r. The unknowns are the values y_μ of the monomials x^μ with exponents at most D and the sums s_{μ,i} = y_μ + x_i. The equations are y_0 = 1, s_{μ,i} = y_μ + y_{e_i}, the product y_μ = y_{μ-e_i} y_{e_i} in the form s² = y² + y² + 2 y_μ (with squares of unknowns), and
Σ K coeff(g_j, μ) y_μ = 0 with a common denominator K. By induction on the degree a solution over A has y_μ = x^μ for x_i = y_{e_i}, so x ↦ y is a natural bijection. For a rational number τ = N/M put p = y + τ and r = p²/2; then y² = 2r - 2τp + τ², and M² times each equation is a linear equation in p, r with integer coefficients.
Each of the numbers p, 2p, p²/2 + kp with |k| ≤ 2 is a strictly increasing function of p > 2, so in a bounded interval only finitely many τ make one of them an integer. So there is a rational τ with p > 2 for which none is an integer. The unknown x_i = p_{e_i} - τ is a translate of an unknown of the system, so the zero is isolated.

FIDELITY. `NSys I K` is a system in the printed form: the unknowns are p_a for a in a finite set I and r_a for a in a subset S of I, the equations are r_a = ½p_a² for a in S and finitely many linear equations (index set K) with integer coefficients. `Zs` is the set of the solutions over A with the given residue, `zsMap` the image under a homomorphism.
The solutions of g = 0 over A with the residue c are `Zr g c L`. "Isolated" is stated with the unknowns p alone, since they determine the r_a; so the statement is not weaker. In the proof S is all of I. The equations 0 = 0 are not excluded. -/

open MvPolynomial PT4.LocSch PT4.LocShp PT4.LocSco

namespace PT4.LocSys

/-- a system in the form of the lemma: unknowns p_a (a ∈ I) and r_a (a ∈ S); equations r_a = ½p_a² and linear equations with integer coefficients -/
structure NSys (I K : Type) where
  S : Finset I
  cp : K → I → ℤ
  cr : K → {a // a ∈ S} → ℤ
  n0 : K → ℤ

section
variable {I K : Type} [Fintype I]

/-- (p, r) is a solution over A -/
def NSys.Sol (G : NSys I K) {A : Type} [CommRing A] [Algebra ℝ A] (p : I → A) (r : {a // a ∈ G.S} → A) : Prop :=
  (∀ a, r a = algebraMap ℝ A (1 / 2) * p a.1 ^ 2) ∧ ∀ e, ∑ a, (G.cp e a : A) * p a + ∑ a, (G.cr e a : A) * r a = (G.n0 e : A)

/-- the solutions of G over A with the residue (ζ, ρ) -/
def NSys.Zs (G : NSys I K) (ζ : I → ℝ) (ρ : {a // a ∈ G.S} → ℝ) {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A) : Type :=
  {x : (I → A) × ({a // a ∈ G.S} → A) // (∀ a, L.π (x.1 a) = ζ a) ∧ (∀ a, L.π (x.2 a) = ρ a) ∧ G.Sol x.1 x.2}

theorem NSys.Sol.map {G : NSys I K} {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (φ : A →ₐ[ℝ] B) {p : I → A} {r : {a // a ∈ G.S} → A} (h : G.Sol p r) :
    G.Sol (fun a => φ (p a)) fun a => φ (r a) := by
  refine ⟨fun a => by simp only [h.1 a, map_mul, map_pow, AlgHom.commutes], fun e => ?_⟩
  have := congrArg φ (h.2 e)
  simpa only [map_add, map_sum, map_mul, map_intCast] using this

/-- the image of a solution under a homomorphism -/
def NSys.zsMap (G : NSys I K) (ζ : I → ℝ) (ρ : {a // a ∈ G.S} → ℝ) {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] {LA : Loc A} {LB : Loc B}
    (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : G.Zs ζ ρ LA) : G.Zs ζ ρ LB :=
  ⟨(fun a => φ (x.1.1 a), fun a => φ (x.1.2 a)), fun a => by rw [hφ]; exact x.2.1 a, fun a => by rw [hφ]; exact x.2.2.1 a, x.2.2.2.map φ⟩

end

/-- no integer -/
def NI (x : ℝ) : Prop := ∀ k : ℤ, x ≠ k

/-! ## 1. The translation -/

/-- a function s P²/2 + k P that is strictly increasing for P > 2 takes integer values only finitely often on a bounded interval -/
theorem fin_int {s k : ℝ} (h : ∀ P Q : ℝ, 2 < P → P < Q → s * P ^ 2 / 2 + k * P < s * Q ^ 2 / 2 + k * Q) (b : ℝ) :
    {P : ℝ | 2 < P ∧ P < b ∧ ¬ NI (s * P ^ 2 / 2 + k * P)}.Finite := by
  let f : ℝ → ℝ := fun P => s * P ^ 2 / 2 + k * P
  refine Set.Finite.of_finite_image (f := f) (((Set.finite_Icc ⌊f 2⌋ ⌈f b⌉).image fun z : ℤ => (z : ℝ)).subset ?_) ?_
  · rintro _ ⟨P, ⟨h1, h2, h3⟩, rfl⟩
    unfold NI at h3; push Not at h3
    obtain ⟨z, hz⟩ := h3
    refine ⟨z, ⟨?_, ?_⟩, hz.symm⟩
    · -- f 2 ≤ f P by continuity
      have c : Continuous f := by fun_prop
      have : f 2 ≤ f P := by
        refine le_of_tendsto (x := nhdsWithin 2 (Set.Ioi 2)) (c.continuousWithinAt (s := Set.Ioi 2) (x := 2)) ?_
        filter_upwards [Ioo_mem_nhdsGT h1] with Q hQ
        exact (h Q P hQ.1 hQ.2).le
      exact_mod_cast (Int.floor_le (f 2)).trans (this.trans hz.le)
    · exact_mod_cast hz.ge.trans ((h P b h1 h2).le.trans (Int.le_ceil (f b)))
  · intro P hP Q hQ e
    rcases lt_trichotomy P Q with q | q | q
    · exact absurd e (h P Q hP.1 q).ne
    · exact q
    · exact absurd e (h Q P hQ.1 q).ne'

/-- the numbers of the lemma that are not integers -/
def Free (P : ℝ) : Prop := NI P ∧ NI (2 * P) ∧ NI (P ^ 2 / 2) ∧ NI (P ^ 2 / 2 + P) ∧ NI (P ^ 2 / 2 - P) ∧ NI (P ^ 2 / 2 + 2 * P) ∧ NI (P ^ 2 / 2 - 2 * P)

theorem shift {I : Type} [Finite I] (q : I → ℝ) : ∃ τ : ℚ, ∀ a, 2 < q a + τ ∧ Free (q a + τ) := by
  obtain ⟨T, hT⟩ : ∃ T : ℕ, ∀ a, 2 - q a < T := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun a => 2 - q a).bddAbove
    obtain ⟨T, h⟩ := exists_nat_gt M
    exact ⟨T, fun a => (hM ⟨a, rfl⟩).trans_lt h⟩
  let Bad : I → Set ℝ := fun a => {P : ℝ | 2 < P ∧ P < q a + T + 1 ∧ ¬ Free P}
  have fb : ∀ a, (Bad a).Finite := fun a => by
    have lin : ∀ k : ℝ, 0 < k → ∀ P Q : ℝ, 2 < P → P < Q → (0 : ℝ) * P ^ 2 / 2 + k * P < 0 * Q ^ 2 / 2 + k * Q := fun k hk P Q _ h => by nlinarith
    have sq : ∀ k : ℝ, -2 ≤ k → ∀ P Q : ℝ, 2 < P → P < Q → (1 : ℝ) * P ^ 2 / 2 + k * P < 1 * Q ^ 2 / 2 + k * Q := fun k hk P Q h0 h => by nlinarith [mul_pos (sub_pos.2 h) (by linarith : 0 < (P + Q) / 2 + k)]
    refine (((fin_int (lin 1 one_pos) (q a + T + 1)).union (fin_int (lin 2 two_pos) (q a + T + 1))).union ((((fin_int (sq 0 (by norm_num)) (q a + T + 1)).union (fin_int (sq 1 (by norm_num)) (q a + T + 1))).union
      (fin_int (sq (-1) (by norm_num)) (q a + T + 1))).union ((fin_int (sq 2 (by norm_num)) (q a + T + 1)).union (fin_int (sq (-2) le_rfl) (q a + T + 1))))).subset ?_
    rintro P ⟨h1, h2, h3⟩
    by_contra k
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, h1, h2, true_and, not_not] at k
    obtain ⟨⟨k1, k2⟩, ⟨⟨k3, k4⟩, k5⟩, k6, k7⟩ := k
    refine h3 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · convert k1 using 1; ring
    · convert k2 using 1; ring
    · convert k3 using 1; ring
    · convert k4 using 1; ring
    · convert k5 using 1; ring
    · convert k6 using 1; ring
    · convert k7 using 1; ring
  have fin : (⋃ a, (fun τ : ℚ => q a + (τ : ℝ)) ⁻¹' Bad a).Finite := Set.finite_iUnion fun a => (fb a).preimage (fun x _ y _ e => by
    have : (x : ℝ) = y := by simpa using e
    exact_mod_cast this)
  obtain ⟨τ, h1, h2⟩ := (Set.Ioo_infinite (show ((T : ℕ) : ℚ) < T + 1 by linarith)).exists_notMem_finite fin
  refine ⟨τ, fun a => ?_⟩
  have l1 : (T : ℝ) < τ := by exact_mod_cast h1.1
  have l2 : (τ : ℝ) < T + 1 := by exact_mod_cast h1.2
  have l := hT a
  refine ⟨by linarith, ?_⟩
  by_contra k
  exact h2 (Set.mem_iUnion.2 ⟨a, by linarith, by linarith, k⟩)

/-! ## 2. The computation of the monomials -/

section
variable {n D : ℕ}

/-- the monomials with exponents at most D + 1 -/
abbrev Mo (n D : ℕ) : Type := Fin n → Fin (D + 1 + 1)

/-- the monomial x_i -/
def eM (i : Fin n) : Mo n D := Pi.single i 1

/-- one factor x_i less -/
def dec (μ : Mo n D) (i : Fin n) : Mo n D := Function.update μ i ⟨(μ i).val - 1, by have := (μ i).isLt; omega⟩

variable {A : Type} [CommRing A] [Algebra ℝ A]

/-- the value of a monomial -/
def moV (x : Fin n → A) (μ : Mo n D) : A := ∏ i, x i ^ (μ i).val

theorem moV_zero (x : Fin n → A) : moV x (0 : Mo n D) = 1 := by simp [moV]

theorem moV_e (x : Fin n → A) (i : Fin n) : moV x (eM i : Mo n D) = x i := by
  classical
  rw [moV, Finset.prod_eq_single i]
  · simp [eM]
  · intro j _ h; simp [eM, Pi.single_eq_of_ne h]
  · intro h; exact absurd (Finset.mem_univ i) h

theorem moV_dec (x : Fin n → A) (μ : Mo n D) (i : Fin n) (h : (μ i).val ≠ 0) : moV x μ = moV x (dec μ i) * x i := by
  classical
  rw [moV, moV, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase Finset.univ (fun j => x j ^ (dec μ i j).val) (Finset.mem_univ i)]
  have e1 : ∏ j ∈ Finset.univ.erase i, x j ^ (dec μ i j).val = ∏ j ∈ Finset.univ.erase i, x j ^ (μ j).val := Finset.prod_congr rfl fun j hj => by
    rw [dec, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [e1, show (dec μ i i).val = (μ i).val - 1 by simp [dec]]
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h
  rw [hk]; simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, pow_succ]; ring

/-- the rules of the computation determine all monomials -/
theorem mo_unique {y : Mo n D → A} (h0 : y 0 = 1) (h : ∀ μ i, (μ i).val ≠ 0 → y μ = y (dec μ i) * y (eM i)) (μ : Mo n D) : y μ = moV (fun i => y (eM i)) μ := by
  classical
  suffices H : ∀ N : ℕ, ∀ μ : Mo n D, ∑ i, (μ i).val = N → y μ = moV (fun i => y (eM i)) μ from H _ μ rfl
  intro N
  induction N with
  | zero =>
    intro μ hμ
    have : μ = 0 := funext fun i => Fin.ext (by simpa using (Finset.sum_eq_zero_iff.1 hμ) i (Finset.mem_univ i))
    rw [this, h0, moV_zero]
  | succ N ih =>
    intro μ hμ
    obtain ⟨i, hi⟩ : ∃ i, (μ i).val ≠ 0 := by
      by_contra k; push Not at k; simp [k] at hμ
    rw [h μ i hi, moV_dec _ μ i hi, ih (dec μ i) ?_]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hμ ⊢
    have e1 : ∑ j ∈ Finset.univ.erase i, (dec μ i j).val = ∑ j ∈ Finset.univ.erase i, (μ j).val := Finset.sum_congr rfl fun j hj => by
      rw [dec, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [e1, show (dec μ i i).val = (μ i).val - 1 by simp [dec]]
    omega

/-- the exponent vector of a monomial -/
noncomputable def fsM (μ : Mo n D) : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (μ i).val

theorem fsM_inj : Function.Injective (fsM : Mo n D → _) := fun μ ν h => funext fun i => Fin.ext (DFunLike.congr_fun h i)

/-- a polynomial with bounded exponents is the sum over the monomials -/
theorem pev_mo (g : MvPolynomial (Fin n) ℚ) (hg : ∀ d ∈ g.support, ∀ i, d i ≤ D + 1) (x : Fin n → A) : pev g x = ∑ μ : Mo n D, algebraMap ℝ A ((g.coeff (fsM μ) : ℚ) : ℝ) * moV x μ := by
  classical
  have e : pev g x = ∑ d ∈ g.support, algebraMap ℝ A ((g.coeff d : ℚ) : ℝ) * ∏ i, x i ^ d i := by
    rw [pev, aeval_def, eval₂_map, eval₂_eq']; rfl
  rw [e]
  have sub : g.support ⊆ Finset.univ.image (fsM : Mo n D → _) := fun d hd => Finset.mem_image.2 ⟨fun i => ⟨d i, by have := hg d hd i; omega⟩, Finset.mem_univ _, by ext i; simp [fsM]⟩
  rw [Finset.sum_subset sub fun d _ hd => by rw [notMem_support_iff.1 hd]; simp, Finset.sum_image fun _ _ _ _ h => fsM_inj h]
  rfl

end

/-! ## 3. The system -/

/-- the names of the equations before the translation -/
abbrev KN (n D r : ℕ) : Type := Unit ⊕ (Mo n D × Fin n) ⊕ {q : Mo n D × Fin n // (q.1 q.2).val ≠ 0} ⊕ Fin r

set_option maxHeartbeats 1600000 in
/-- LEMMA. Polynomial equations as linear equations and squares.
Printed words: "There are a system G and a real zero ζ of it with the following properties. The unknowns are p_1,…,p_m and r_a for the elements a of a set S ⊂ {1,…,m}. The equations are r_a = ½p_a² for a ∈ S and finitely many linear equations with integer coefficients. The solutions of G over A with the residue ζ correspond bijectively and naturally to
the solutions of g_1=…=g_r=0 over A with the residue c, and ζ is an isolated real zero of G. At ζ we have p_a>2 for all a, no p_a is an integer, and for a ∈ S none of the numbers 2p_a, r_a, r_a±p_a, r_a±2p_a is an integer."
HAND PROOF. See the heading. FIDELITY. See the heading. The hypothesis on c is that of the theorem: c is an isolated real zero of g (`IsoZ`). -/
theorem square_form {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) (hc : IsoZ g c) :
    ∃ (I K : Type) (_ : Fintype I) (_ : DecidableEq I) (_ : Fintype K) (G : NSys I K) (ζ : I → ℝ) (ρ : {a // a ∈ G.S} → ℝ), G.Sol ζ ρ ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ (p : I → ℝ) (r : {a // a ∈ G.S} → ℝ), G.Sol p r → (∀ a, |p a - ζ a| < ε) → p = ζ ∧ r = ρ) ∧
      (∀ a, 2 < ζ a ∧ NI (ζ a)) ∧
      (∀ a : {a // a ∈ G.S}, NI (2 * ζ a) ∧ NI (ρ a) ∧ NI (ρ a + ζ a) ∧ NI (ρ a - ζ a) ∧ NI (ρ a + 2 * ζ a) ∧ NI (ρ a - 2 * ζ a)) ∧
      (∀ L : Subfield ℝ, (∀ i, c i ∈ L) → ∀ a, ζ a ∈ L) ∧
      ∃ F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Zr g c L → G.Zs ζ ρ L,
        (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (F A L)) ∧
        ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Zr g c LA),
          F B LB (zrMap g c φ hφ x) = G.zsMap ζ ρ φ hφ (F A LA x) := by
  classical
  -- a bound for the exponents
  obtain ⟨D, hD⟩ : ∃ D : ℕ, ∀ j, ∀ d ∈ (g j).support, ∀ i, d i ≤ D + 1 := by
    refine ⟨∑ j, ∑ d ∈ (g j).support, ∑ i, d i, fun j d hd i => ?_⟩
    have h1 : d i ≤ ∑ i, d i := Finset.single_le_sum (f := fun i => d i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : ∑ i, d i ≤ ∑ d ∈ (g j).support, ∑ i, d i := Finset.single_le_sum (f := fun d : Fin n →₀ ℕ => ∑ i, d i) (fun _ _ => Nat.zero_le _) hd
    have h3 := Finset.single_le_sum (f := fun j => ∑ d ∈ (g j).support, ∑ i, d i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  -- common denominators
  have den : ∀ j, ∃ (Q : ℕ) (z : Mo n D → ℤ), 0 < Q ∧ ∀ μ, (Q : ℚ) * (g j).coeff (fsM μ) = z μ := fun j => by
    refine ⟨∏ μ : Mo n D, ((g j).coeff (fsM μ)).den, fun μ => ((∏ ν ∈ Finset.univ.erase μ, ((g j).coeff (fsM ν)).den : ℕ) : ℤ) * ((g j).coeff (fsM μ)).num, Finset.prod_pos fun μ _ => Rat.den_pos _, fun μ => ?_⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ μ)]
    push_cast
    have := Rat.mul_den_eq_num ((g j).coeff (fsM μ))
    linear_combination (∏ ν ∈ Finset.univ.erase μ, (((g j).coeff (fsM ν)).den : ℚ)) * this
  choose Q z hQ hz using den
  let I := Mo n D ⊕ (Mo n D × Fin n)
  let K := KN n D r
  -- the unknowns y at x
  let yv : ∀ {A : Type} [CommRing A] [Algebra ℝ A], (Fin n → A) → I → A := fun {A} _ _ x a => Sum.elim (fun μ => moV x μ) (fun q => moV x q.1 + x q.2) a
  let α : K → I → ℤ := Sum.elim (fun _ => Pi.single (.inl 0) 1) (Sum.elim (fun q => Pi.single (.inr q) 1 - Pi.single (.inl q.1) 1 - Pi.single (.inl (eM q.2)) 1)
    (Sum.elim (fun q => Pi.single (.inl q.1.1) (-2)) fun j => Sum.elim (z j) 0))
  let β : K → I → ℤ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0)
    (Sum.elim (fun q => Pi.single (.inr (dec q.1.1 q.1.2, q.1.2)) 1 - Pi.single (.inl (dec q.1.1 q.1.2)) 1 - Pi.single (.inl (eM q.1.2)) 1) fun _ => 0))
  let γ : K → ℤ := Sum.elim (fun _ => 1) fun _ => 0
  -- the solutions of the system before the translation
  have sing : ∀ {A : Type} [CommRing A] (u : I) (k : ℤ) (y : I → A), ∑ a, ((Pi.single u k : I → ℤ) a : A) * y a = k * y u := fun u k y => by
    rw [Finset.sum_eq_single u]
    · simp
    · intro b _ h; simp [Pi.single_eq_of_ne h]
    · intro h; exact absurd (Finset.mem_univ u) h
  have sys : ∀ {A : Type} [CommRing A] [Algebra ℝ A] (y : I → A), (∀ e, ∑ a, (α e a : A) * y a + ∑ a, (β e a : A) * y a ^ 2 = γ e) ↔
      y = yv (fun i => y (.inl (eM i))) ∧ ∀ j, pev (g j) (fun i => y (.inl (eM i))) = 0 := by
    intro A _ _ y
    have two : IsUnit (2 : A) := by have := (isUnit_iff_ne_zero.2 (two_ne_zero (α := ℝ))).map (algebraMap ℝ A); rwa [map_ofNat] at this
    have E0 : (∑ a, (α (.inl ()) a : A) * y a + ∑ a, (β (.inl ()) a : A) * y a ^ 2 = γ (.inl ())) ↔ y (.inl 0) = 1 := by
      show (∑ a, ((Pi.single (.inl 0) 1 : I → ℤ) a : A) * y a + ∑ a, ((0 : ℤ) : A) * y a ^ 2 = ((1 : ℤ) : A)) ↔ _
      rw [sing]; simp
    have E1 : ∀ q : Mo n D × Fin n, (∑ a, (α (.inr (.inl q)) a : A) * y a + ∑ a, (β (.inr (.inl q)) a : A) * y a ^ 2 = γ (.inr (.inl q))) ↔ y (.inr q) = y (.inl q.1) + y (.inl (eM q.2)) := fun q => by
      show (∑ a, ((Pi.single (.inr q) 1 - Pi.single (.inl q.1) 1 - Pi.single (.inl (eM q.2)) 1 : I → ℤ) a : A) * y a + ∑ a, ((0 : ℤ) : A) * y a ^ 2 = ((0 : ℤ) : A)) ↔ _
      simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
      rw [sing, sing, sing]; simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
      constructor <;> intro h <;> linear_combination h
    have E2 : ∀ q : {q : Mo n D × Fin n // (q.1 q.2).val ≠ 0}, (∑ a, (α (.inr (.inr (.inl q))) a : A) * y a + ∑ a, (β (.inr (.inr (.inl q))) a : A) * y a ^ 2 = γ (.inr (.inr (.inl q)))) ↔
        y (.inr (dec q.1.1 q.1.2, q.1.2)) ^ 2 = y (.inl (dec q.1.1 q.1.2)) ^ 2 + y (.inl (eM q.1.2)) ^ 2 + 2 * y (.inl q.1.1) := fun q => by
      show (∑ a, ((Pi.single (.inl q.1.1) (-2) : I → ℤ) a : A) * y a + ∑ a, ((Pi.single (.inr (dec q.1.1 q.1.2, q.1.2)) 1 - Pi.single (.inl (dec q.1.1 q.1.2)) 1 - Pi.single (.inl (eM q.1.2)) 1 : I → ℤ) a : A) * y a ^ 2 = ((0 : ℤ) : A)) ↔ _
      simp only [Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
      rw [sing, sing _ _ fun a => y a ^ 2, sing _ _ fun a => y a ^ 2, sing _ _ fun a => y a ^ 2]; simp only [Int.cast_one, one_mul, Int.cast_zero, Int.cast_neg, Int.cast_ofNat]
      constructor <;> intro h <;> linear_combination h
    have E3 : ∀ j : Fin r, (∀ μ : Mo n D, y (.inl μ) = moV (fun i => y (.inl (eM i))) μ) → ((∑ a, (α (.inr (.inr (.inr j))) a : A) * y a + ∑ a, (β (.inr (.inr (.inr j))) a : A) * y a ^ 2 = γ (.inr (.inr (.inr j)))) ↔ pev (g j) (fun i => y (.inl (eM i))) = 0) := fun j hy => by
      show (∑ a : Mo n D ⊕ (Mo n D × Fin n), ((Sum.elim (z j) 0 a : ℤ) : A) * y a + ∑ a, ((0 : ℤ) : A) * y a ^ 2 = ((0 : ℤ) : A)) ↔ _
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Int.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
      rw [pev_mo (g j) (hD j)]
      have uQ : IsUnit (algebraMap ℝ A (Q j)) := (isUnit_iff_ne_zero.2 (by exact_mod_cast (hQ j).ne')).map _
      have e : ∑ μ, ((z j μ : ℤ) : A) * y (.inl μ) = algebraMap ℝ A (Q j) * ∑ μ : Mo n D, algebraMap ℝ A (((g j).coeff (fsM μ) : ℚ) : ℝ) * moV (fun i => y (.inl (eM i))) μ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [hy μ, ← mul_assoc, ← map_mul]
        congr 1
        have : (Q j : ℝ) * (((g j).coeff (fsM μ) : ℚ) : ℝ) = ((z j μ : ℤ) : ℝ) := by exact_mod_cast hz j μ
        rw [this, map_intCast]
      rw [e]
      exact ⟨fun h => uQ.mul_left_cancel (by rw [h, mul_zero]), fun h => by rw [h, mul_zero]⟩
    constructor
    · intro h
      have h0 := E0.1 (h (.inl ()))
      have h1 := fun q => (E1 q).1 (h (.inr (.inl q)))
      have h2 := fun q => (E2 q).1 (h (.inr (.inr (.inl q))))
      have hm : ∀ μ, y (.inl μ) = moV (fun i => y (.inl (eM i))) μ := mo_unique (y := fun μ => y (.inl μ)) h0 fun μ i hi => by
        have := h2 ⟨(μ, i), hi⟩
        rw [h1] at this
        exact two.mul_left_cancel (by simp only at this ⊢; linear_combination -this)
      refine ⟨funext fun a => ?_, fun j => (E3 j hm).1 (h (.inr (.inr (.inr j))))⟩
      rcases a with μ | q
      · exact hm μ
      · show _ = moV _ q.1 + y (.inl (eM q.2)); rw [h1, ← hm]
    · rintro ⟨h1, h2⟩
      have hm : ∀ μ, y (.inl μ) = moV (fun i => y (.inl (eM i))) μ := fun μ => congrFun h1 (.inl μ)
      have hs : ∀ q, y (.inr q) = y (.inl q.1) + y (.inl (eM q.2)) := fun q => (congrFun h1 (.inr q)).trans (by show moV _ q.1 + _ = _; rw [← hm q.1])
      rintro (_ | q | q | j)
      · exact E0.2 (by rw [hm, moV_zero])
      · exact (E1 q).2 (hs q)
      · refine (E2 q).2 ?_
        rw [hs, hm q.1.1, moV_dec _ _ _ q.2, ← hm]; ring
      · exact (E3 j hm).2 (h2 j)
  have yve : ∀ {A : Type} [CommRing A] [Algebra ℝ A] (x : Fin n → A) (i : Fin n), yv x (.inl (eM i)) = x i := fun x i => moV_e x i
  -- the translation
  obtain ⟨τ, hτ⟩ := shift (yv c)
  let N := τ.num
  let M : ℤ := τ.den
  have M0 : (M : ℝ) ≠ 0 := by have := τ.den_pos; simp only [M]; positivity
  have τe : (τ : ℝ) * M = N := by simp only [N, M]; have := Rat.mul_den_eq_num τ; exact_mod_cast this
  let G : NSys I K := ⟨Finset.univ, fun e a => M ^ 2 * α e a - 2 * N * M * β e a, fun e a => 2 * M ^ 2 * β e a.1, fun e => M ^ 2 * γ e + N * M * ∑ a, α e a - N ^ 2 * ∑ a, β e a⟩
  have solG : ∀ {A : Type} [CommRing A] [Algebra ℝ A] (p : I → A) (w : {a // a ∈ G.S} → A), G.Sol p w ↔ (∀ a, w a = algebraMap ℝ A (1 / 2) * p a.1 ^ 2) ∧
      ∀ e, ∑ a, (α e a : A) * (p a - algebraMap ℝ A τ) + ∑ a, (β e a : A) * (p a - algebraMap ℝ A τ) ^ 2 = γ e := by
    intro A _ _ p w
    refine and_congr_right fun hw => forall_congr' fun e => ?_
    have uM : IsUnit ((M : A) ^ 2) := by have := ((isUnit_iff_ne_zero.2 M0).map (algebraMap ℝ A)).pow 2; rwa [map_intCast] at this
    have tM : algebraMap ℝ A τ * (M : A) = N := by rw [← map_intCast (algebraMap ℝ A) M, ← map_mul, τe, map_intCast]
    have half : 2 * algebraMap ℝ A (1 / 2) = 1 := by rw [← map_ofNat (algebraMap ℝ A) 2, ← map_mul]; norm_num
    have s1 : ∑ a : {a // a ∈ G.S}, (G.cr e a : A) * w a = ∑ a, ((2 * M ^ 2 * β e a : ℤ) : A) * (algebraMap ℝ A (1 / 2) * p a ^ 2) := by
      exact (Finset.sum_congr rfl fun a _ => by rw [hw a]).trans (Finset.sum_coe_sort Finset.univ fun a => ((2 * M ^ 2 * β e a : ℤ) : A) * (algebraMap ℝ A (1 / 2) * p a ^ 2))
    have id : ∑ a, (G.cp e a : A) * p a + ∑ a, (G.cr e a : A) * w a - (G.n0 e : A) =
        (M : A) ^ 2 * (∑ a, (α e a : A) * (p a - algebraMap ℝ A τ) + ∑ a, (β e a : A) * (p a - algebraMap ℝ A τ) ^ 2 - γ e) := by
      rw [s1]
      show ∑ a, ((M ^ 2 * α e a - 2 * N * M * β e a : ℤ) : A) * p a + _ - ((M ^ 2 * γ e + N * M * ∑ a, α e a - N ^ 2 * ∑ a, β e a : ℤ) : A) = _
      push_cast
      rw [mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      have key : ∑ a, ((M : A) ^ 2 * (α e a : A) - 2 * (N : A) * (M : A) * (β e a : A)) * p a + ∑ a, 2 * (M : A) ^ 2 * (β e a : A) * (algebraMap ℝ A (1 / 2) * p a ^ 2) - ∑ a, (N : A) * (M : A) * (α e a : A) + ∑ a, (N : A) ^ 2 * (β e a : A) =
          ∑ a, (M : A) ^ 2 * ((α e a : A) * (p a - algebraMap ℝ A τ)) + ∑ a, (M : A) ^ 2 * ((β e a : A) * (p a - algebraMap ℝ A τ) ^ 2) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← tM]; linear_combination (M : A) ^ 2 * (β e a : A) * p a ^ 2 * half
      linear_combination key
    rw [← sub_eq_zero, id]
    constructor
    · intro h; exact sub_eq_zero.1 (uM.mul_left_cancel (by rw [h, mul_zero]))
    · intro h; rw [h, sub_self, mul_zero]
  -- the solutions of G and of g
  let pt' : ∀ {A : Type} [CommRing A] [Algebra ℝ A], (Fin n → A) → I → A := fun {A} _ _ x a => yv x a + algebraMap ℝ A τ
  let rt' : ∀ {A : Type} [CommRing A] [Algebra ℝ A], (Fin n → A) → {a // a ∈ G.S} → A := fun {A} _ _ x a => algebraMap ℝ A (1 / 2) * pt' x a.1 ^ 2
  have fwd : ∀ {A : Type} [CommRing A] [Algebra ℝ A] (x : Fin n → A), (∀ j, pev (g j) x = 0) → G.Sol (pt' x) (rt' x) := fun x hx => by
    refine (solG _ _).2 ⟨fun _ => rfl, ?_⟩
    have e : (fun a => pt' x a - algebraMap ℝ _ τ) = yv x := funext fun a => by simp only [pt', add_sub_cancel_right]
    have e' : (fun i => yv x (.inl (eM i))) = x := funext (yve x)
    have := (sys (yv x)).2 ⟨by rw [e'], fun j => by rw [e']; exact hx j⟩
    intro e1; have k := this e1
    rw [← e] at k; exact k
  have bwd : ∀ {A : Type} [CommRing A] [Algebra ℝ A] (p : I → A) (w : {a // a ∈ G.S} → A), G.Sol p w →
      p = pt' (fun i => p (.inl (eM i)) - algebraMap ℝ A τ) ∧ w = rt' (fun i => p (.inl (eM i)) - algebraMap ℝ A τ) ∧ ∀ j, pev (g j) (fun i => p (.inl (eM i)) - algebraMap ℝ A τ) = 0 := fun p w h => by
    obtain ⟨h1, h2⟩ := (solG p w).1 h
    obtain ⟨k1, k2⟩ := (sys fun a => p a - algebraMap ℝ _ τ).1 h2
    have e : p = pt' (fun i => p (.inl (eM i)) - algebraMap ℝ _ τ) := funext fun a => by have := congrFun k1 a; simp only [pt']; rw [← this]; ring
    exact ⟨e, funext fun a => by rw [h1 a]; simp only [rt']; rw [← e], k2⟩
  have inj : ∀ {A : Type} [CommRing A] [Algebra ℝ A] (x x' : Fin n → A), pt' x = pt' x' → x = x' := fun x x' h => funext fun i => by
    have := congrFun h (.inl (eM i)); simp only [pt'] at this; rw [yve, yve] at this; exact add_right_cancel this
  have hm : ∀ {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (φ : A →ₐ[ℝ] B) (x : Fin n → A) (a : I), pt' (fun i => φ (x i)) a = φ (pt' x a) := fun φ x a => by
    simp only [pt', map_add, AlgHom.commutes]; congr 1
    rcases a with μ | q <;> simp [yv, moV, map_prod]
  have hr : ∀ {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (φ : A →ₐ[ℝ] B) (x : Fin n → A) (a : {a // a ∈ G.S}), rt' (fun i => φ (x i)) a = φ (rt' x a) := fun φ x a => by
    simp only [rt', map_mul, map_pow, AlgHom.commutes, hm]
  have at0 : ∀ a, pt' c a = yv c a + τ := fun a => rfl
  refine ⟨I, K, inferInstance, inferInstance, inferInstance, G, pt' c, rt' c, fwd c hc.1, ?_, fun a => ⟨(hτ a).1, (hτ a).2.1⟩, fun a => ?_, fun S hS a => ?_, fun A _ _ L x => ⟨(pt' x.1, rt' x.1), fun a => ?_, fun a => ?_, fwd x.1 x.2.2⟩, fun A _ _ L => ⟨fun x x' h => ?_, fun y => ?_⟩, fun A B _ _ _ _ LA LB φ hφ x => ?_⟩
  · obtain ⟨-, ε, hε, h⟩ := hc
    refine ⟨ε, hε, fun p w hp hd => ?_⟩
    obtain ⟨k1, k2, k3⟩ := bwd p w hp
    have := h _ k3 fun i => by
      have := hd (.inl (eM i))
      have e : pt' c (.inl (eM i)) = c i + algebraMap ℝ ℝ τ := by simp only [pt']; rw [yve]
      rw [e] at this
      convert this using 2; ring
    exact ⟨by rw [k1, this], by rw [k2, this]⟩
  · obtain ⟨-, h2, h3, h4, h5, h6, h7⟩ := (hτ a.1).2
    have e : rt' c a = pt' c a.1 ^ 2 / 2 := by simp only [rt', Algebra.algebraMap_self, RingHom.id_apply]; ring
    rw [e]
    exact ⟨h2, h3, h4, h5, h6, h7⟩
  · have m : ∀ μ : Mo n D, moV c μ ∈ S := fun μ => prod_mem fun i _ => pow_mem (hS i) _
    have τm : (τ : ℝ) ∈ S := SubfieldClass.ratCast_mem S τ
    refine add_mem ?_ (show algebraMap ℝ ℝ (τ : ℝ) ∈ S from τm)
    rcases a with μ | q
    · exact m μ
    · exact add_mem (m q.1) (hS q.2)
  · have := hm L.π x.1 a
    rw [← this]; congr 1; exact funext x.2.1
  · have := hr L.π x.1 a
    rw [← this]; congr 1; exact funext x.2.1
  · exact Subtype.ext (inj _ _ (congrArg (fun q => q.1.1) h))
  · obtain ⟨k1, k2, k3⟩ := bwd y.1.1 y.1.2 y.2.2.2
    refine ⟨⟨fun i => y.1.1 (.inl (eM i)) - algebraMap ℝ A τ, fun i => ?_, k3⟩, Subtype.ext (Prod.ext k1.symm k2.symm)⟩
    rw [map_sub, y.2.1, AlgHom.commutes]; simp only [pt']; rw [yve]; simp
  · exact Subtype.ext (Prod.ext (funext fun a => hm φ x.1 a) (funext fun a => hr φ x.1 a))

end PT4.LocSys
