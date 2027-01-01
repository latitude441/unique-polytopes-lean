/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.Equations

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let O be the local ring of {G = 0} at p: the polynomials modulo G, localized at the polynomials that are not 0 at p. It is a commutative ℝ-algebra
with residue field ℝ in which each element with a residue different from 0 is a unit, so it is allowed as a coefficient ring. Its coordinates form a solution ξ of G
with residue p, and each solution x of G over a ring A with residue p is the image of ξ under exactly one homomorphism O → A (`univ`). Let O' and ξ' be the same
for H, q. Let ζ in H(O) be the image of ξ and let θ in G(O') be the element whose image is ξ'. Let φ : O' → O be the homomorphism with φ(ξ') = ζ. Then φ(θ) has
the image φ(ξ') = ζ, so φ(θ) = ξ; and in the same way ψ(ζ) = ξ' for the homomorphism ψ : O → O' with ψ(ξ) = θ. Write ζ_j = N_j(ξ)/D(ξ) and θ_i = M_i(ξ')/E(ξ') with
polynomials and one denominator each, D(p) ≠ 0, E(q) ≠ 0. The finitely many equations H_l(N/D) = 0 and M_i(N/D) = x_i E(N/D) hold at ξ in O. After multiplication by a
power of D they are equations between polynomials in ξ, and an equation in O holds, after multiplication by one polynomial that is not 0 at p, modulo G. So they
hold at each solution x of G over any commutative ℝ-algebra at which D and finitely many other polynomials, not 0 at p, are units. The same holds for the other
direction. With larger denominators the two maps are inverse to each other.

=== STATEMENTS
`locIso_of`, THE STEP FROM LOCAL RINGS TO LOCAL ISOMORPHISM. Two finite systems of polynomials over ℝ whose solutions over all local ℝ-algebras with residue field ℝ
correspond naturally (at given real zeros p and q) are isomorphic near p and q by quotients of polynomials.


FIDELITY. `Loc A` is a commutative ℝ-algebra with a homomorphism to ℝ (the residue) such that each element with a residue that is not 0 is a unit. `Zl G p L` is the set of the solutions of G over A with the residue p. `LocIso G p H q` is the relation "locally isomorphic": quotients of polynomials with the denominators D and E, D(p) ≠ 0, E(q) ≠ 0, that are inverse bijections between the solutions of G with D(x) a unit and the solutions of H with E(y) a unit, over each commutative ℝ-algebra.
-/

/-! # Local structure: local isomorphism

An extract: this file holds only the declarations that the theorems of this repository use. -/

open MvPolynomial PT4.LocSch
namespace PT4.Ger

/-- the solutions of G over A with the residue p -/
def Zl {σ κ : Type} (G : κ → MvPolynomial σ ℝ) (p : σ → ℝ) {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A) : Type :=
  {x : σ → A // (∀ s, L.π (x s) = p s) ∧ ∀ k, aeval x (G k) = 0}

theorem hom_aeval {σ A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (φ : A →ₐ[ℝ] B) (x : σ → A) (f : MvPolynomial σ ℝ) : aeval (fun s => φ (x s)) f = φ (aeval x f) := by
  rw [← MvPolynomial.comp_aeval]; rfl

/-- the image of a solution under a homomorphism that respects the residues -/
def zlMap {σ κ : Type} (G : κ → MvPolynomial σ ℝ) (p : σ → ℝ) {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] {LA : Loc A} {LB : Loc B}
    (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Zl G p LA) : Zl G p LB :=
  ⟨fun s => φ (x.1 s), fun s => by rw [hφ]; exact x.2.1 s, fun k => by rw [hom_aeval, x.2.2 k, map_zero]⟩

/-- LOCALLY ISOMORPHIC: there are polynomials D, N_j with D(p) ≠ 0 and E, M_i with E(q) ≠ 0 such that x ↦ N(x)/D(x) and y ↦ M(y)/E(y) take p to q and q to p and are
inverse bijections between the solutions of G at which D is a unit and the solutions of H at which E is a unit, over every commutative ℝ-algebra B -/
def LocIso {σ κ τ l : Type} (G : κ → MvPolynomial σ ℝ) (p : σ → ℝ) (H : l → MvPolynomial τ ℝ) (q : τ → ℝ) : Prop :=
  ∃ (D : MvPolynomial σ ℝ) (N : τ → MvPolynomial σ ℝ) (E : MvPolynomial τ ℝ) (M : σ → MvPolynomial τ ℝ),
    aeval p D ≠ 0 ∧ aeval q E ≠ 0 ∧ (∀ j, aeval p (N j) = q j * aeval p D) ∧ (∀ i, aeval q (M i) = p i * aeval q E) ∧
    (∀ (B : Type) [CommRing B] [Algebra ℝ B] (x : σ → B) (u : B), (∀ k, aeval x (G k) = 0) → aeval x D * u = 1 →
      (∀ k, aeval (fun j => aeval x (N j) * u) (H k) = 0) ∧
      ∃ w, aeval (fun j => aeval x (N j) * u) E * w = 1 ∧ ∀ i, aeval (fun j => aeval x (N j) * u) (M i) * w = x i) ∧
    ∀ (B : Type) [CommRing B] [Algebra ℝ B] (y : τ → B) (w : B), (∀ k, aeval y (H k) = 0) → aeval y E * w = 1 →
      (∀ k, aeval (fun i => aeval y (M i) * w) (G k) = 0) ∧
      ∃ u, aeval (fun i => aeval y (M i) * w) D * u = 1 ∧ ∀ j, aeval (fun i => aeval y (M i) * w) (N j) * u = y j

section ring

variable {σ κ : Type} (G : κ → MvPolynomial σ ℝ) {p : σ → ℝ} (hp : ∀ k, aeval p (G k) = 0)
/-- the polynomials modulo G -/
def Rq : Type := MvPolynomial σ ℝ ⧸ Ideal.span (Set.range G)

noncomputable instance : CommRing (Rq G) := inferInstanceAs (CommRing (MvPolynomial σ ℝ ⧸ Ideal.span (Set.range G)))

noncomputable instance : Algebra ℝ (Rq G) := inferInstanceAs (Algebra ℝ (MvPolynomial σ ℝ ⧸ Ideal.span (Set.range G)))

/-- the class of a polynomial -/
noncomputable def mq : MvPolynomial σ ℝ →ₐ[ℝ] Rq G := Ideal.Quotient.mkₐ ℝ (Ideal.span (Set.range G))

variable {G}
theorem mq_surj (a : Rq G) : ∃ f, mq G f = a := Ideal.Quotient.mk_surjective a

theorem mq_G (k : κ) : mq G (G k) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨k, rfl⟩)

theorem ker_of {B : Type} [CommRing B] [Algebra ℝ B] {x : σ → B} (h : ∀ k, aeval x (G k) = 0) : ∀ a ∈ Ideal.span (Set.range G), (aeval x : MvPolynomial σ ℝ →ₐ[ℝ] B) a = 0 := by
  intro a ha
  have : Ideal.span (Set.range G) ≤ RingHom.ker (aeval x : MvPolynomial σ ℝ →ₐ[ℝ] B) := Ideal.span_le.2 (by rintro _ ⟨k, rfl⟩; exact h k)
  exact this ha

/-- the value at a solution -/
noncomputable def qv {B : Type} [CommRing B] [Algebra ℝ B] (x : σ → B) (h : ∀ k, aeval x (G k) = 0) : Rq G →ₐ[ℝ] B := Ideal.Quotient.liftₐ (Ideal.span (Set.range G)) (aeval x) (ker_of h)

theorem qv_mk {B : Type} [CommRing B] [Algebra ℝ B] (x : σ → B) (h : ∀ k, aeval x (G k) = 0) (f : MvPolynomial σ ℝ) : qv x h (mq G f) = aeval x f := rfl

/-- the polynomials that are not 0 at p -/
noncomputable def Sp0 : Submonoid (Rq G) := (nonZeroDivisors ℝ).comap (qv p hp)

theorem mem_S (a : Rq G) : a ∈ Sp0 hp ↔ qv p hp a ≠ 0 := by
  rw [Sp0, Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero]

/-- the local ring of {G = 0} at p -/
def Ol : Type := Localization (Sp0 hp)

noncomputable instance : CommRing (Ol hp) := inferInstanceAs (CommRing (Localization (Sp0 hp)))

noncomputable instance : Algebra (Rq G) (Ol hp) := inferInstanceAs (Algebra (Rq G) (Localization (Sp0 hp)))

instance : IsLocalization (Sp0 hp) (Ol hp) := inferInstanceAs (IsLocalization (Sp0 hp) (Localization (Sp0 hp)))

noncomputable instance : Algebra ℝ (Ol hp) := ((algebraMap (Rq G) (Ol hp)).comp (algebraMap ℝ (Rq G))).toAlgebra

instance : IsScalarTower ℝ (Rq G) (Ol hp) := IsScalarTower.of_algebraMap_eq fun _ => rfl

/-- a homomorphism from the local ring -/
theorem lift_ex {A : Type} [CommRing A] [Algebra ℝ A] (f : Rq G →ₐ[ℝ] A) (h : ∀ a ∈ Sp0 hp, IsUnit (f a)) : ∃ φ : Ol hp →ₐ[ℝ] A, ∀ a, φ (algebraMap (Rq G) (Ol hp) a) = f a := by
  let φ : Ol hp →+* A := IsLocalization.lift (M := Sp0 hp) (g := f.toRingHom) fun y => h y.1 y.2
  have e : ∀ a, φ (algebraMap (Rq G) (Ol hp) a) = f a := fun a => IsLocalization.lift_eq _ a
  exact ⟨{ φ with commutes' := fun r => (e (algebraMap ℝ (Rq G) r)).trans (f.commutes r) }, e⟩

/-- its residue map -/
noncomputable def resO : Ol hp →ₐ[ℝ] ℝ := (lift_ex hp (qv p hp) fun a h => isUnit_iff_ne_zero.2 ((mem_S hp a).1 h)).choose

theorem resO_alg (a : Rq G) : resO hp (algebraMap (Rq G) (Ol hp) a) = qv p hp a :=
  (lift_ex hp (qv p hp) fun a h => isUnit_iff_ne_zero.2 ((mem_S hp a).1 h)).choose_spec a

theorem unit_S {a : Rq G} (h : a ∈ Sp0 hp) : IsUnit (algebraMap (Rq G) (Ol hp) a) := IsLocalization.map_units (Ol hp) (⟨a, h⟩ : Sp0 hp)

theorem fr (a : Ol hp) : ∃ r s : Rq G, s ∈ Sp0 hp ∧ a * algebraMap (Rq G) (Ol hp) s = algebraMap (Rq G) (Ol hp) r := by
  obtain ⟨⟨r, s⟩, e⟩ := IsLocalization.surj (Sp0 hp) a
  exact ⟨r, s.1, s.2, e⟩

/-- the local ring is a test ring in the wide sense -/
noncomputable def LO : Loc (Ol hp) := ⟨resO hp, fun a h => by
  obtain ⟨r, s, hs, e⟩ := fr hp a
  have hr : r ∈ Sp0 hp := by
    rw [mem_S]
    have := congrArg (resO hp) e
    rw [map_mul, resO_alg, resO_alg] at this
    rw [← this]
    exact mul_ne_zero h ((mem_S hp _).1 hs)
  have hu := unit_S hp hr
  rw [← e] at hu
  exact isUnit_of_mul_isUnit_left hu⟩

/-- the coordinates in the local ring -/
noncomputable def xi (s : σ) : Ol hp := algebraMap (Rq G) (Ol hp) (mq G (X s))

theorem aeval_xi (f : MvPolynomial σ ℝ) : aeval (xi hp) f = algebraMap (Rq G) (Ol hp) (mq G f) := by
  let a : MvPolynomial σ ℝ →ₐ[ℝ] Ol hp := (IsScalarTower.toAlgHom ℝ (Rq G) (Ol hp)).comp (mq G)
  have : (aeval (xi hp) : MvPolynomial σ ℝ →ₐ[ℝ] Ol hp) = a := by
    refine MvPolynomial.algHom_ext fun s => ?_
    rw [aeval_X]; rfl
  exact congrArg (fun g : MvPolynomial σ ℝ →ₐ[ℝ] Ol hp => g f) this

theorem res_xi (f : MvPolynomial σ ℝ) : (LO hp).π (aeval (xi hp) f) = aeval p f := by
  show resO hp _ = _
  rw [aeval_xi, resO_alg, qv_mk]

/-- the universal solution -/
noncomputable def xiZ : Zl G p (LO hp) := ⟨xi hp, fun s => by
  have := res_xi hp (X s)
  rwa [aeval_X, aeval_X] at this, fun k => by rw [aeval_xi, mq_G, map_zero]⟩

/-- each solution is the image of the universal one under one homomorphism -/
theorem univ {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A) (x : Zl G p L) : ∃ φ : Ol hp →ₐ[ℝ] A, (∀ a, L.π (φ a) = (LO hp).π a) ∧ ∀ s, φ (xi hp s) = x.1 s := by
  have e : ∀ a, L.π (qv x.1 x.2.2 a) = qv p hp a := fun a => by
    obtain ⟨f, rfl⟩ := mq_surj a
    rw [qv_mk, qv_mk, ← hom_aeval]
    exact congrArg (fun y => aeval y f) (funext x.2.1)
  obtain ⟨φ, h1⟩ := lift_ex hp (qv x.1 x.2.2) fun a h => L.unit (by rw [e]; exact (mem_S hp a).1 h)
  refine ⟨φ, fun a => ?_, fun s => ?_⟩
  · obtain ⟨r, s, hs, q⟩ := fr hp a
    have k1 := congrArg (fun t => L.π (φ t)) q
    have k2 := congrArg (resO hp) q
    simp only [map_mul, h1, e] at k1
    simp only [map_mul, resO_alg] at k2
    exact mul_right_cancel₀ ((mem_S hp _).1 hs) (k1.trans k2.symm)
  · rw [xi, h1, qv_mk, aeval_X]

/-- finitely many elements of the local ring have one denominator -/
theorem fracs {τ : Type} [Finite τ] (z : τ → Ol hp) : ∃ (D : MvPolynomial σ ℝ) (N : τ → MvPolynomial σ ℝ), aeval p D ≠ 0 ∧ ∀ j, z j * aeval (xi hp) D = aeval (xi hp) (N j) := by
  classical
  have := Fintype.ofFinite τ
  have h : ∀ j, ∃ d n : MvPolynomial σ ℝ, aeval p d ≠ 0 ∧ z j * aeval (xi hp) d = aeval (xi hp) n := fun j => by
    obtain ⟨r, s, hs, e⟩ := fr hp (z j)
    obtain ⟨n, rfl⟩ := mq_surj r
    obtain ⟨d, rfl⟩ := mq_surj s
    exact ⟨d, n, (mem_S hp _).1 hs, by rw [aeval_xi, aeval_xi]; exact e⟩
  choose d n h1 h2 using h
  refine ⟨∏ j, d j, fun j => n j * ∏ i ∈ Finset.univ.erase j, d i, ?_, fun j => ?_⟩
  · rw [map_prod]; exact Finset.prod_ne_zero_iff.2 fun j _ => h1 j
  · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, map_mul, ← h2, mul_assoc]

/-- an equation in the local ring holds near p -/
theorem near_zero {f : MvPolynomial σ ℝ} (h : aeval (xi hp) f = 0) : ∃ s : MvPolynomial σ ℝ, aeval p s ≠ 0 ∧
    ∀ (B : Type) [CommRing B] [Algebra ℝ B] (x : σ → B), (∀ k, aeval x (G k) = 0) → aeval x s * aeval x f = 0 := by
  rw [aeval_xi] at h
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff (Sp0 hp) (Ol hp) (mq G f)).1 h
  obtain ⟨s, hs⟩ := mq_surj (m : Rq G)
  refine ⟨s, ?_, fun B _ _ x hx => ?_⟩
  · have := (mem_S hp _).1 m.2
    rwa [← hs, qv_mk] at this
  · have := congrArg (qv x hx) hm
    rwa [← hs, map_mul, qv_mk, qv_mk, map_zero] at this

end ring

/-- (sharp) the value of a polynomial at N(x)/D(x), times a power of D(x), is the value of one polynomial at x -/
theorem sharp {σ τ : Type} (D : MvPolynomial σ ℝ) (N : τ → MvPolynomial σ ℝ) (h : MvPolynomial τ ℝ) : ∃ (m : ℕ) (g : MvPolynomial σ ℝ),
    ∀ (B : Type) [CommRing B] [Algebra ℝ B] (x : σ → B) (u : B), aeval x D * u = 1 → aeval (fun j => aeval x (N j) * u) h * aeval x D ^ m = aeval x g := by
  induction h using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun B _ _ x u _ => by simp⟩
  | add f g hf hg =>
    obtain ⟨m, f', hf⟩ := hf
    obtain ⟨n, g', hg⟩ := hg
    refine ⟨m + n, f' * D ^ n + g' * D ^ m, fun B _ _ x u hu => ?_⟩
    rw [map_add, map_add, map_mul, map_mul, map_pow, map_pow, ← hf B x u hu, ← hg B x u hu]; ring
  | mul_X f j hf =>
    obtain ⟨m, f', hf⟩ := hf
    refine ⟨m + 1, f' * N j, fun B _ _ x u hu => ?_⟩
    rw [map_mul, map_mul, aeval_X, ← hf B x u hu]
    linear_combination (aeval (fun j => aeval x (N j) * u) f * aeval x D ^ m * aeval x (N j)) * hu

section stage

variable {σ κ τ l : Type} [Finite l] {G : κ → MvPolynomial σ ℝ} {p : σ → ℝ} (hp : ∀ k, aeval p (G k) = 0) {H : l → MvPolynomial τ ℝ}
/-- finitely many equations between N(ξ)/D(ξ) and ξ hold near p -/
theorem stage [Finite σ] {z : τ → Ol hp} (hz : ∀ k, aeval z (H k) = 0) {D : MvPolynomial σ ℝ} {N : τ → MvPolynomial σ ℝ} (hD : aeval p D ≠ 0) (hN : ∀ j, z j * aeval (xi hp) D = aeval (xi hp) (N j))
    (E : MvPolynomial τ ℝ) (M : σ → MvPolynomial τ ℝ) (hM : ∀ i, aeval z (M i) = xi hp i * aeval z E) :
    ∃ K : MvPolynomial σ ℝ, aeval p K ≠ 0 ∧ ∀ (B : Type) [CommRing B] [Algebra ℝ B] (x : σ → B) (u : B), (∀ k, aeval x (G k) = 0) → aeval x D * u = 1 → IsUnit (aeval x K) →
      (∀ k, aeval (fun j => aeval x (N j) * u) (H k) = 0) ∧ ∀ i, aeval (fun j => aeval x (N j) * u) (M i) = x i * aeval (fun j => aeval x (N j) * u) E := by
  classical
  have := Fintype.ofFinite σ
  have := Fintype.ofFinite l
  -- D(ξ) is a unit
  have hDu : IsUnit (aeval (xi hp) D) := (LO hp).unit (by rw [res_xi]; exact hD)
  obtain ⟨u0, hu0⟩ := hDu.exists_right_inv
  have ez : (fun j => aeval (xi hp) (N j) * u0) = z := funext fun j => by rw [← hN, mul_assoc, hu0, mul_one]
  -- the equations of H
  have a1 : ∀ k : l, ∃ s : MvPolynomial σ ℝ, aeval p s ≠ 0 ∧ ∀ (B : Type) [CommRing B] [Algebra ℝ B] (x : σ → B) (u : B), (∀ k, aeval x (G k) = 0) → aeval x D * u = 1 →
      IsUnit (aeval x s) → aeval (fun j => aeval x (N j) * u) (H k) = 0 := fun k => by
    obtain ⟨m, g, hg⟩ := sharp D N (H k)
    have h0 : aeval (xi hp) g = 0 := by rw [← hg _ _ u0 hu0, ez, hz, zero_mul]
    obtain ⟨s, s0, hs⟩ := near_zero hp h0
    refine ⟨s, s0, fun B _ _ x u hx hu hsu => ?_⟩
    have e := hs B x hx
    rw [hsu.mul_right_eq_zero, ← hg B x u hu] at e
    exact ((IsUnit.of_mul_eq_one u hu).pow m).mul_left_eq_zero.1 e
  have a2 : ∀ i : σ, ∃ s : MvPolynomial σ ℝ, aeval p s ≠ 0 ∧ ∀ (B : Type) [CommRing B] [Algebra ℝ B] (x : σ → B) (u : B), (∀ k, aeval x (G k) = 0) → aeval x D * u = 1 →
      IsUnit (aeval x s) → aeval (fun j => aeval x (N j) * u) (M i) = x i * aeval (fun j => aeval x (N j) * u) E := fun i => by
    obtain ⟨m, g, hg⟩ := sharp D N (M i)
    obtain ⟨n, e, he⟩ := sharp D N E
    have key : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (x : σ → B) (u : B), aeval x D * u = 1 → aeval x (g * D ^ n - X i * e * D ^ m) =
        (aeval (fun j => aeval x (N j) * u) (M i) - x i * aeval (fun j => aeval x (N j) * u) E) * aeval x D ^ (m + n) := fun B _ _ x u hu => by
      rw [map_sub, map_mul, map_mul, map_mul, map_pow, map_pow, aeval_X, ← hg B x u hu, ← he B x u hu]; ring
    have h0 : aeval (xi hp) (g * D ^ n - X i * e * D ^ m) = 0 := by rw [key _ _ u0 hu0, ez, hM, sub_self, zero_mul]
    obtain ⟨s, s0, hs⟩ := near_zero hp h0
    refine ⟨s, s0, fun B _ _ x u hx hu hsu => ?_⟩
    have k := hs B x hx
    rw [hsu.mul_right_eq_zero, key B x u hu] at k
    exact sub_eq_zero.1 (((IsUnit.of_mul_eq_one u hu).pow (m + n)).mul_left_eq_zero.1 k)
  choose s s0 hs using a1
  choose t t0 ht using a2
  refine ⟨(∏ k, s k) * ∏ i, t i, ?_, fun B _ _ x u hx hu hK => ?_⟩
  · rw [map_mul, map_prod, map_prod]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun k _ => s0 k) (Finset.prod_ne_zero_iff.2 fun i _ => t0 i)
  · rw [map_mul, map_prod, map_prod] at hK
    have k1 := isUnit_of_mul_isUnit_left hK
    have k2 := isUnit_of_mul_isUnit_right hK
    exact ⟨fun k => hs k B x u hx hu (isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun k => aeval x (s k)) (Finset.mem_univ k)) k1),
      fun i => ht i B x u hx hu (isUnit_of_dvd_unit (Finset.dvd_prod_of_mem (fun i => aeval x (t i)) (Finset.mem_univ i)) k2)⟩

end stage

/-- FROM TEST RINGS TO THE GERM: if the solutions of G with residue p and the solutions of H with residue q correspond, by bijections for all local ℝ-algebras with residue field ℝ
that commute with the homomorphisms over the residues, then {G = 0} at p and {H = 0} at q are locally isomorphic
Printed words: "Suppose that for all A there are natural bijections Φ from the solutions of G over A with the residue p to the solutions of H over A with the residue q. Then G at p and H at q are locally isomorphic."
HAND PROOF. See the heading: apply Φ to the coordinates of the local ring of G at p and to those of the local ring of H at q, and clear the denominators in the finitely many equations.
FIDELITY. The same as the printed words. The rings A are commutative ℝ-algebras with a residue map to ℝ such that each element with a residue that is not 0 is a unit; "natural" is the hypothesis `hn`. -/
theorem locIso_of {σ κ τ l : Type} [Finite σ] [Finite κ] [Finite τ] [Finite l] {G : κ → MvPolynomial σ ℝ} {p : σ → ℝ} (hp : ∀ k, aeval p (G k) = 0)
    {H : l → MvPolynomial τ ℝ} {q : τ → ℝ} (hq : ∀ k, aeval q (H k) = 0)
    (f : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Zl G p L → Zl H q L)
    (hf : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (f A L))
    (hn : ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Zl G p LA),
      zlMap H q φ hφ (f A LA x) = f B LB (zlMap G p φ hφ x)) : LocIso G p H q := by
  -- the two universal solutions and their partners
  let ζ := f _ (LO hp) (xiZ hp)
  obtain ⟨θ, hθ⟩ := (hf _ (LO hq)).2 (xiZ hq)
  obtain ⟨φ, φ1, φ2⟩ := univ hq (LO hp) ζ
  obtain ⟨ψ, ψ1, ψ2⟩ := univ hp (LO hq) θ
  have hφθ : ∀ i, φ (θ.1 i) = xi hp i := by
    have : zlMap G p φ φ1 θ = xiZ hp := by
      refine (hf _ (LO hp)).1 ?_
      rw [← hn, hθ]
      exact Subtype.ext (funext φ2)
    exact fun i => congrFun (congrArg Subtype.val this) i
  have hψζ : ∀ j, ψ (ζ.1 j) = xi hq j := by
    have : zlMap H q ψ ψ1 ζ = xiZ hq := by
      rw [hn, ← hθ]
      exact congrArg _ (Subtype.ext (funext ψ2))
    exact fun j => congrFun (congrArg Subtype.val this) j
  obtain ⟨D, N, D0, hN⟩ := fracs hp ζ.1
  obtain ⟨E, M, E0, hM⟩ := fracs hq θ.1
  -- the relations between the numerators
  have r1 : ∀ i, aeval ζ.1 (M i) = xi hp i * aeval ζ.1 E := fun i => by
    have := congrArg φ (hM i)
    rw [map_mul, hφθ, ← hom_aeval, ← hom_aeval, show (fun i => φ (xi hq i)) = ζ.1 from funext φ2] at this
    exact this.symm
  have r2 : ∀ j, aeval θ.1 (N j) = xi hq j * aeval θ.1 D := fun j => by
    have := congrArg ψ (hN j)
    rw [map_mul, hψζ, ← hom_aeval, ← hom_aeval, show (fun i => ψ (xi hp i)) = θ.1 from funext ψ2] at this
    exact this.symm
  obtain ⟨K, K0, hK⟩ := stage hp ζ.2.2 D0 hN E M r1
  obtain ⟨J, J0, hJ⟩ := stage hq θ.2.2 E0 hM D N r2
  obtain ⟨m, g, hg⟩ := sharp D N (E * J)
  obtain ⟨n, h, hh⟩ := sharp E M (D * K)
  -- the residues
  have v1 : ∀ j, aeval p (N j) = q j * aeval p D := fun j => by
    have := congrArg (LO hp).π (hN j)
    rw [map_mul, ζ.2.1] at this
    rw [res_xi, res_xi] at this; exact this.symm
  have v2 : ∀ i, aeval q (M i) = p i * aeval q E := fun i => by
    have := congrArg (LO hq).π (hM i)
    rw [map_mul, θ.2.1] at this
    rw [res_xi, res_xi] at this; exact this.symm
  have g0 : aeval p g ≠ 0 := by
    have u := mul_inv_cancel₀ D0
    have e := hg ℝ p _ u
    rw [show (fun j => aeval p (N j) * (aeval p D)⁻¹) = q from funext fun j => by rw [v1, mul_assoc, u, mul_one]] at e
    rw [← e, map_mul]; exact mul_ne_zero (mul_ne_zero E0 J0) (pow_ne_zero _ D0)
  have h0 : aeval q h ≠ 0 := by
    have u := mul_inv_cancel₀ E0
    have e := hh ℝ q _ u
    rw [show (fun j => aeval q (M j) * (aeval q E)⁻¹) = p from funext fun j => by rw [v2, mul_assoc, u, mul_one]] at e
    rw [← e, map_mul]; exact mul_ne_zero (mul_ne_zero D0 K0) (pow_ne_zero _ E0)
  refine ⟨D * (K * g), fun j => N j * (K * g), E * (J * h), fun i => M i * (J * h), ?_, ?_, fun j => ?_, fun i => ?_, fun B _ _ x u hx hu => ?_, fun B _ _ y w hy hw => ?_⟩
  · rw [map_mul, map_mul]; exact mul_ne_zero D0 (mul_ne_zero K0 g0)
  · rw [map_mul, map_mul]; exact mul_ne_zero E0 (mul_ne_zero J0 h0)
  · simp only [map_mul, v1]; ring
  · simp only [map_mul, v2]; ring
  · simp only [map_mul] at hu ⊢
    have hu' : aeval x D * (aeval x K * aeval x g * u) = 1 := by rw [← hu]; ring
    have ey : (fun j => aeval x (N j) * (aeval x K * aeval x g) * u) = fun j => aeval x (N j) * (aeval x K * aeval x g * u) := funext fun j => by ring
    rw [ey]
    have hKu : IsUnit (aeval x K) := IsUnit.of_mul_eq_one (aeval x D * aeval x g * u) (by rw [← hu]; ring)
    obtain ⟨c1, c2⟩ := hK B x _ hx hu' hKu
    refine ⟨c1, ?_⟩
    set y : τ → B := fun j => aeval x (N j) * (aeval x K * aeval x g * u) with hy
    have hgu : IsUnit (aeval x g) := IsUnit.of_mul_eq_one (aeval x D * aeval x K * u) (by rw [← hu]; ring)
    rw [← hg B x _ hu', map_mul] at hgu
    have hEJ : IsUnit (aeval y E * aeval y J) := isUnit_of_mul_isUnit_left hgu
    have hEu : IsUnit (aeval y E) := isUnit_of_mul_isUnit_left hEJ
    obtain ⟨w0, hw0⟩ := hEu.exists_right_inv
    have ex : (fun i => aeval y (M i) * w0) = x := funext fun i => by rw [c2, mul_assoc, hw0, mul_one]
    have hhu : IsUnit (aeval y h) := by
      rw [← hh B y w0 hw0, ex, map_mul]
      exact ((IsUnit.of_mul_eq_one _ hu').mul hKu).mul (hEu.pow n)
    obtain ⟨w, hw⟩ := (hEu.mul ((isUnit_of_mul_isUnit_right hEJ).mul hhu)).exists_right_inv
    exact ⟨w, hw, fun i => by rw [c2]; linear_combination x i * hw⟩
  · simp only [map_mul] at hw ⊢
    have hw' : aeval y E * (aeval y J * aeval y h * w) = 1 := by rw [← hw]; ring
    have ey : (fun i => aeval y (M i) * (aeval y J * aeval y h) * w) = fun i => aeval y (M i) * (aeval y J * aeval y h * w) := funext fun j => by ring
    rw [ey]
    have hJu : IsUnit (aeval y J) := IsUnit.of_mul_eq_one (aeval y E * aeval y h * w) (by rw [← hw]; ring)
    obtain ⟨c1, c2⟩ := hJ B y _ hy hw' hJu
    refine ⟨c1, ?_⟩
    set x : σ → B := fun i => aeval y (M i) * (aeval y J * aeval y h * w) with hx
    have hhu : IsUnit (aeval y h) := IsUnit.of_mul_eq_one (aeval y E * aeval y J * w) (by rw [← hw]; ring)
    rw [← hh B y _ hw', map_mul] at hhu
    have hDK : IsUnit (aeval x D * aeval x K) := isUnit_of_mul_isUnit_left hhu
    have hDu : IsUnit (aeval x D) := isUnit_of_mul_isUnit_left hDK
    obtain ⟨u0, hu0⟩ := hDu.exists_right_inv
    have ex : (fun j => aeval x (N j) * u0) = y := funext fun j => by rw [c2, mul_assoc, hu0, mul_one]
    have hgu : IsUnit (aeval x g) := by
      rw [← hg B x u0 hu0, ex, map_mul]
      exact ((IsUnit.of_mul_eq_one _ hw').mul hJu).mul (hDu.pow m)
    obtain ⟨u, hu⟩ := (hDu.mul ((isUnit_of_mul_isUnit_right hDK).mul hgu)).exists_right_inv
    exact ⟨u, hu, fun j => by rw [c2]; linear_combination y j * hu⟩

end PT4.Ger
