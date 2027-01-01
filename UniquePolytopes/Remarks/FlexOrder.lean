/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.Polytopes

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Let R_n = ℝ[t]/(t^(n+1)) and let ε be the class of t in R_1.
(1) A family x_i(t), a_Z(t) of polynomials with x_i(0) = x_i, a_Z(0) = a_Z that solves the incidence equations modulo t^(n+1) gives an R_n-realization. Its first-order part is trivial if and only if
the realization x_i + ε ξ_i over R_1 is equivalent to the constant one. Indeed, if G x_i(ε) = u_i x_i with G = G_0 + ε G_1 and u_i = r_i + ε s_i, then G_0 x_i = r_i x_i and G_0 ξ_i + G_1 x_i = s_i x_i, so ξ_i = -G_0^(-1)G_1 x_i + (s_i/r_i) x_i.
The form η_Z + a_Z ∘ A is then 0 on Z, so it is a multiple of a_Z. Conversely 1 - εA is the equivalence.
(2) Take y = t in R_k. Then y^(k+1) = 0. The class of y has a realization with x_i(0) = x_i and a_Z(0) = a_Z. Its image in R_1 belongs to ε ≠ 0, so the first-order part is not trivial.
(3) Let a family solve the equations modulo t^(k+2). Its class belongs to an element y of R_(k+1) with y^(k+1) = 0. If y = ct + ..., then y^(k+1) = c^(k+1) t^(k+1), so c = 0. So the image of y in R_1 is 0, and the first-order part is trivial.

=== STATEMENTS
`flex_order`: If the classes of realizations of v over all test rings are the solutions of y^(k+1) = 0, then v has a nontrivial first-order flex that extends to a solution of the
incidence equations up to order k, and no nontrivial first-order flex extends up to order k + 1.
`flex_order_locIso`: The same, if one normalized system of v is locally isomorphic to y^(k+1) = 0 at 0. This is the printed hypothesis.


FIDELITY. See the comment at the theorem.
-/

/-! # Flexes of exact order -/

open Module Matrix
open scoped Polynomial
namespace PT4.Ger

open PT4.LocSch PT4.GConv PT4.LocSco PT4.LocSb
open PU6 (IsPolytope IsFace IsCombIso IsProjIso ProjectivelyUnique)
open PT4.G (Cls cl base)
open PT4Fin (Eh hom Fct)

/-- the families of vectors x_i(t) and forms a_Z(t) through the realization that solve the incidence equations up to order k (modulo t^(k+1)) -/
structure Fam {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (a : Fac v → Fin (d + 1) → ℝ) (k : ℕ) (x : V → Fin (d + 1) → ℝ[X]) (α : Fac v → Fin (d + 1) → ℝ[X]) : Prop where
  x0 : ∀ i j, (x i j).coeff 0 = hz (v i) j
  a0 : ∀ Z j, (α Z j).coeff 0 = a Z j
  inc : ∀ Z i, i ∈ Z.1 → Polynomial.X ^ (k + 1) ∣ ∑ j, α Z j * x i j

/-- the trivial first-order flexes: ξ_i = A x_i + s_i x_i and η_Z = - a_Z ∘ A + t_Z a_Z -/
def Triv {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (a : Fac v → Fin (d + 1) → ℝ) (ξ : V → Fin (d + 1) → ℝ) (η : Fac v → Fin (d + 1) → ℝ) : Prop :=
  ∃ (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (s : V → ℝ) (t : Fac v → ℝ), (∀ i, ξ i = A *ᵥ hz (v i) + s i • hz (v i)) ∧ ∀ Z, η Z = -(a Z ᵥ* A) + t Z • a Z

/-! ## 1. The rings ℝ[t]/(t^(n+1)) -/

/-- ℝ[t]/(t^(n+1)) -/
abbrev Tr (n : ℕ) : Type := ℝ[X] ⧸ Ideal.span {(Polynomial.X : ℝ[X]) ^ (n + 1)}

noncomputable def mT (n : ℕ) : ℝ[X] →ₐ[ℝ] Tr n := Ideal.Quotient.mkₐ ℝ _

theorem mT_surj (n : ℕ) (a : Tr n) : ∃ f, mT n f = a := Ideal.Quotient.mk_surjective a

theorem mT_zero (n : ℕ) (f : ℝ[X]) : mT n f = 0 ↔ Polynomial.X ^ (n + 1) ∣ f := Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton

theorem lift_T (n : ℕ) {B : Type} [CommRing B] [Algebra ℝ B] (b : B) (h : b ^ (n + 1) = 0) : ∃ φ : Tr n →ₐ[ℝ] B, ∀ f, φ (mT n f) = Polynomial.aeval b f :=
  ⟨Ideal.Quotient.liftₐ _ (Polynomial.aeval b) (fun a ha => by
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.1 ha
    rw [map_mul, map_pow, Polynomial.aeval_X, h, zero_mul]), fun _ => rfl⟩

noncomputable def rT (n : ℕ) : Tr n →ₐ[ℝ] ℝ := (lift_T n (0 : ℝ) (zero_pow n.succ_ne_zero)).choose

theorem rT_mk (n : ℕ) (f : ℝ[X]) : rT n (mT n f) = f.coeff 0 :=
   ((lift_T n (0 : ℝ) (zero_pow n.succ_ne_zero)).choose_spec f).trans (Polynomial.coeff_zero_eq_aeval_zero f).symm

/-- it is a test ring -/
noncomputable def LT (n : ℕ) : Loc (Tr n) := ⟨rT n, fun a h => by
  obtain ⟨f, rfl⟩ := mT_surj n a
  rw [rT_mk] at h
  have h1 : IsCoprime (Polynomial.X ^ (n + 1)) f :=
    ((Polynomial.irreducible_X.coprime_iff_not_dvd).2 fun q => h (Polynomial.X_dvd_iff.1 q)).pow_left
  obtain ⟨p, q, e⟩ := h1
  refine IsUnit.of_mul_eq_one (mT n q) ?_
  have := congrArg (mT n) e
  rwa [map_add, map_mul, map_mul, (mT_zero n _).2 dvd_rfl, mul_zero, zero_add, map_one, mul_comm] at this⟩

open scoped DualNumber
open TrivSqZeroExt
set_option linter.unusedSimpArgs false
theorem eps_sq : (ε : ℝ[ε]) ^ 2 = 0 := by rw [pow_two, DualNumber.eps_mul_eps]

theorem aeval_eps (f : ℝ[X]) : Polynomial.aeval (ε : ℝ[ε]) f = inl (f.coeff 0) + inr (f.coeff 1) := by
  have h1 := Polynomial.divX_mul_X_add f
  have h2 := Polynomial.divX_mul_X_add f.divX
  have e : f = f.divX.divX * Polynomial.X ^ 2 + Polynomial.C (f.coeff 1) * Polynomial.X + Polynomial.C (f.coeff 0) := by
    conv_lhs => rw [← h1, ← h2, Polynomial.coeff_divX]
    ring
  conv_lhs => rw [e]
  rw [map_add, map_add, map_mul, map_mul, map_pow, Polynomial.aeval_X, eps_sq, mul_zero, zero_add, Polynomial.aeval_C, Polynomial.aeval_C, add_comm]
  have e1 : (algebraMap ℝ ℝ[ε]) (f.coeff 1) * ε = inr (f.coeff 1) := by
    show (inl (f.coeff 1) : ℝ[ε]) * inr 1 = inr (f.coeff 1)
    rw [inl_mul_inr, smul_eq_mul, mul_one]
  rw [e1]; rfl

/-- the reduction to ℝ[t]/(t^2) -/
theorem red_ex {n : ℕ} (hn : 1 ≤ n) : ∃ φ : Tr n →ₐ[ℝ] ℝ[ε], (∀ f, φ (mT n f) = inl (f.coeff 0) + inr (f.coeff 1)) ∧ ∀ a, locD.π (φ a) = (LT n).π a := by
  obtain ⟨φ, h⟩ := lift_T n (ε : ℝ[ε]) (by
    obtain ⟨m, hm⟩ : ∃ m, n + 1 = 2 + m := ⟨n - 1, by omega⟩
    rw [hm, pow_add, eps_sq, zero_mul])
  refine ⟨φ, fun f => by rw [h, aeval_eps], fun a => ?_⟩
  obtain ⟨f, rfl⟩ := mT_surj n a
  rw [h, aeval_eps]
  show fst (inl (f.coeff 0) + inr (f.coeff 1) : ℝ[ε]) = rT n (mT n f)
  rw [rT_mk]; simp

section

variable {V : Type} {d : ℕ} {v : V → Fin d → ℝ}
/-- the constant realization over ℝ[t]/(t^2), and the realization x_i + ε ξ_i -/
noncomputable def ptE (v : V → Fin d → ℝ) (ξ : V → Fin (d + 1) → ℝ) (i : V) (j : Fin (d + 1)) : ℝ[ε] := inl (hz (v i) j) + inr (ξ i j)

theorem triv_of_eqv (ξ : V → Fin (d + 1) → ℝ) (h : Eqv locD (ptE v ξ) (ptE v 0)) : ∃ (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (s : V → ℝ), ∀ i, ξ i = A *ᵥ hz (v i) + s i • hz (v i) := by
  obtain ⟨g, u, hu⟩ := h
  let G := LinearMap.toMatrix' g.toLinearMap
  let G0 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := G.map fst
  let G1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := G.map snd
  have e : ∀ i m, ∑ j, G m j * ptE v ξ i j = u i * ptE v 0 i m := fun i m => by
    have e1 : g (ptE v ξ i) = G *ᵥ ptE v ξ i := by rw [LinearMap.toMatrix'_mulVec]; rfl
    exact congrFun (e1.symm.trans (hu i).2) m
  have f0 : ∀ i, G0 *ᵥ hz (v i) = fst (u i) • hz (v i) := fun i => funext fun m => by
    have := congrArg fst (e i m)
    simpa [ptE, fst_sum, Matrix.mulVec, dotProduct, G0] using this
  have f1 : ∀ i, G1 *ᵥ hz (v i) + G0 *ᵥ ξ i = snd (u i) • hz (v i) := fun i => funext fun m => by
    have := congrArg snd (e i m)
    simp only [ptE, snd_sum, snd_mul, fst_add, snd_add, fst_inl, fst_inr, snd_inl, snd_inr, add_zero, zero_add, Pi.zero_apply, smul_zero, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Finset.sum_add_distrib] at this
    show ∑ j, snd (G m j) * hz (v i) j + ∑ j, fst (G m j) * ξ i j = snd (u i) * hz (v i) m
    linarith
  have hdet : IsUnit G0.det := by
    have h1 : IsUnit G.det := LinearEquiv.isUnit_det' g |>.map (RingHom.id _) |> fun h => by simpa [G, LinearMap.det_toMatrix'] using h
    have h2 := h1.map (fstHom ℝ ℝ ℝ)
    rwa [AlgHom.map_det] at h2
  have inv : ∀ y, G0⁻¹ *ᵥ (G0 *ᵥ y) = y := fun y => by rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have r0 : ∀ i, fst (u i) ≠ 0 := fun i => (hu i).1.ne'
  have i0 : ∀ i, G0⁻¹ *ᵥ hz (v i) = (fst (u i))⁻¹ • hz (v i) := fun i => by
    have := inv (hz (v i))
    rw [f0, Matrix.mulVec_smul] at this
    rw [← this, smul_smul, inv_mul_cancel₀ (r0 i), one_smul, this]
  refine ⟨-(G0⁻¹ * G1), fun i => snd (u i) * (fst (u i))⁻¹, fun i => ?_⟩
  have h1 := inv (ξ i)
  rw [show G0 *ᵥ ξ i = snd (u i) • hz (v i) - G1 *ᵥ hz (v i) from eq_sub_of_add_eq' (f1 i), Matrix.mulVec_sub, Matrix.mulVec_smul, i0, Matrix.mulVec_mulVec, smul_smul] at h1
  rw [← h1, Matrix.neg_mulVec]; abel

theorem eqv_of_triv {ξ : V → Fin (d + 1) → ℝ} {A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {s : V → ℝ} (h : ∀ i, ξ i = A *ᵥ hz (v i) + s i • hz (v i)) : Eqv locD (ptE v ξ) (ptE v 0) := by
  let P : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ[ε] := Matrix.of fun j m => inl ((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) j m) + inr (-(A m j))
  have hP : IsUnit P.det := unit_det locD _ (by
    have : P.map locD.π = 1 := by
      ext j m
      show fst (inl ((1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) j m) + inr (-(A m j)) : ℝ[ε]) = _
      simp
    rw [this, Matrix.det_one]; exact one_ne_zero)
  refine ⟨gm P hP, fun i => inl 1 + inr (s i), fun i => ⟨?_, ?_⟩⟩
  · show (0 : ℝ) < fst (inl 1 + inr (s i) : ℝ[ε]); simp
  · rw [gm_val]
    funext m
    have hm := congrFun (h i) m
    have o1 : ∀ y : Fin (d + 1) → ℝ, ∑ j, y j * (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) j m = y m := fun y => by simp [Matrix.one_apply]
    show ∑ j, ptE v ξ i j * P j m = (inl 1 + inr (s i)) * ptE v 0 i m
    ext
    · simpa [ptE, P, fst_sum] using o1 (hz (v i))
    · simp only [ptE, P, Matrix.of_apply, snd_sum, snd_mul, fst_add, snd_add, fst_inl, fst_inr, snd_inl, snd_inr, add_zero, zero_add, Pi.zero_apply, smul_zero, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, Finset.sum_add_distrib]
      have o2 := o1 (ξ i)
      have o3 : ∑ j, hz (v i) j * -(A m j) = -((A *ᵥ hz (v i)) m) := by
        rw [Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
      have o4 : ∑ j, (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) j m * ξ i j = ξ i m := by rw [← o2]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hm
      first
        | (rw [o3, o4, hm]; ring)
        | (rw [o3, o2, hm]; ring)

end

/-! ## 3. The theorem -/

/-- the classes of realizations of v over all test rings are the solutions of y^m = 0, naturally -/
def PowRep {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (m : ℕ) : Prop :=
  ∃ f : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), {y : A // y ^ m = 0} → Def L v,
    (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (f A L)) ∧
    ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (y : {y : A // y ^ m = 0}),
      dmap φ hφ v (f A LA y) = f B LB (powMap m φ y)

/-- **Flexes of exact order.**
Printed words: "Let k ≥ 1. A polytope as in (a) with m = k + 1 has a nontrivial first-order flex that extends up to order k, and none of its nontrivial first-order flexes extends up to order k + 1."
HAND PROOF. See the heading, (1) to (3).
FIDELITY. "A polytope as in (a)" is the hypothesis `PowRep v (k + 1)`: the classes of realizations over all test rings are, naturally, the solutions of y^(k+1) = 0. The print has the hypothesis that the normalized systems are locally isomorphic to y^(k+1) = 0; `powRep_of_locIso` gives `PowRep v (k + 1)` from it, and `flex_order_locIso` is the theorem with this hypothesis. The forms a are any supporting forms, one for
each facet. `Fam v a k x α`: polynomials with the values x_i, a_F at t = 0 and a_F(t)(x_i(t)) divisible by t^(k+1) for each vertex i of F. `Triv` is the definition of a trivial first-order flex. -/
theorem flex_order {V : Type} [Fintype V] {v : V → Fin 4 → ℝ} (hv : IsPolytope v) (hnp : ¬ PT4FlagP.IsPyramid v) {k : ℕ} (hk : 1 ≤ k) (h : PowRep v (k + 1)) {a : Fac v → Fin 5 → ℝ} (ha : Supp v a) :
    (∃ x α, Fam v a k x α ∧ ¬ Triv v a (fun i j => (x i j).coeff 1) fun Z j => (α Z j).coeff 1) ∧
    ∀ x α, Fam v a (k + 1) x α → Triv v a (fun i j => (x i j).coeff 1) fun Z j => (α Z j).coeff 1 := by
  obtain ⟨b, T, N⟩ := exists_norm hv hnp ha
  obtain ⟨f, hf, hn⟩ := h
  have z0 : ∀ (A : Type) [CommRing A], (0 : A) ^ (k + 1) = 0 := fun A _ => zero_pow k.succ_ne_zero
  -- the class of 0 is the class of the constant realization
  let ι : ℝ →ₐ[ℝ] ℝ[ε] := Algebra.ofId ℝ ℝ[ε]
  have hι : ∀ r, locD.π (ι r) = locR.π r := fun r => by show fst (inl r : ℝ[ε]) = r; simp
  have cst : ∀ X (hX : AReal locD v X), Eqv locD X (ptE v 0) ↔ f _ locD ⟨0, z0 _⟩ = Quotient.mk _ ⟨X, hX⟩ := fun X hX => by
    obtain ⟨Y, hY⟩ := Quotient.exists_rep (f _ locR ⟨0, z0 _⟩)
    have e1 := hn _ _ locR locD ι hι ⟨0, z0 _⟩
    rw [show powMap (k + 1) ι ⟨0, z0 _⟩ = ⟨0, z0 _⟩ from Subtype.ext (map_zero ι), ← hY] at e1
    have e2 : Eqv locD (fun i j => ι (Y.1 i j)) (ptE v 0) := by
      have := eqv_map (LA := locR) (LB := locD) ι hι (real_one v Y.1 Y.2)
      refine cast (congrArg (Eqv locD _) (funext fun i => funext fun j => ?_)) this
      show (inl (hz (v i) j) : ℝ[ε]) = inl (hz (v i) j) + inr 0
      rw [inr_zero, add_zero]
    have E := Eqv.equivalence locD V 5
    rw [← e1]
    exact ⟨fun h => Quotient.sound (E.trans e2 (E.symm h)), fun h => E.trans (E.symm (Quotient.exact h)) e2⟩
  constructor
  · -- the solution y = t over ℝ[t]/(t^(k+1))
    let y : {y : Tr k // y ^ (k + 1) = 0} := ⟨mT k Polynomial.X, by rw [← map_pow]; exact (mT_zero k _).2 dvd_rfl⟩
    obtain ⟨X, hX⟩ := Quotient.exists_rep (f _ (LT k) y)
    obtain ⟨x, hx⟩ := zl_surj hv N X.2
    choose p hp using fun s => mT_surj k (x.1 s)
    have p0 : ∀ s, (p s).coeff 0 = npt v a s := fun s => by
      rw [← rT_mk k, hp]; exact x.2.1 s
    refine ⟨fun i j => p (.inl i, j), fun Z j => p (.inr Z, j), ⟨fun i j => p0 _, fun Z j => p0 _, fun Z i hi => ?_⟩, fun ⟨A, s, t, h1, _⟩ => ?_⟩
    · have := ((nsys_iff x.1).1 x.2.2).1 Z i hi
      rw [← mT_zero k, map_sum]
      rw [← this]
      exact Finset.sum_congr rfl fun j _ => by rw [map_mul, hp, hp]; rfl
    · obtain ⟨φ, r1, r2⟩ := red_ex hk
      have hE : Eqv locD (fun i j => φ (vc x.1 i j)) (ptE v 0) := by
        rw [show (fun i j => φ (vc x.1 i j)) = ptE v fun i j => (p (.inl i, j)).coeff 1 from funext fun i => funext fun j => by
          show φ (x.1 (.inl i, j)) = _
          rw [← hp, r1, p0]; rfl]
        exact eqv_of_triv h1
      have h2 := (cst _ (areal_map φ r2 (zl_real N x))).1 hE
      have h3 := hn _ _ (LT k) locD φ r2 y
      rw [← hX] at h3
      have h4 : dmap φ r2 v (Quotient.mk _ X) = Quotient.mk _ ⟨_, areal_map φ r2 (zl_real N x)⟩ := by
        rw [show (Quotient.mk _ X : Def (LT k) v) = Quotient.mk _ ⟨vc x.1, zl_real N x⟩ from (Quotient.sound hx).symm]; rfl
      rw [h4, ← h2] at h3
      have h5 := congrArg Subtype.val ((hf _ locD).1 h3)
      have h6 : (0 : ℝ[ε]) = φ (mT k Polynomial.X) := h5
      rw [r1] at h6
      have := congrArg snd h6
      simp at this
  · -- no solution up to order k + 1 has a nontrivial first-order part
    intro x α F
    have hR : AReal (LT (k + 1)) v fun i j => mT (k + 1) (x i j) := by
      refine ⟨fun i => ⟨1, one_pos, ?_⟩, fun Z hZ => ⟨fun j => mT (k + 1) (α ⟨Z, hZ⟩ j), ?_⟩⟩
      · rw [one_smul]; funext j; exact (rT_mk _ _).trans (F.x0 i j)
      · have e : (LT (k + 1)).pv (fun j => mT (k + 1) (α ⟨Z, hZ⟩ j)) = a ⟨Z, hZ⟩ := funext fun j => (rT_mk _ _).trans (F.a0 _ j)
        rw [e]
        refine ⟨fun i => ha.1 ⟨Z, hZ⟩ i, fun i => ha.2 ⟨Z, hZ⟩ i, fun i hi => ?_⟩
        have := (mT_zero (k + 1) _).2 (F.inc ⟨Z, hZ⟩ i hi)
        rw [map_sum] at this
        rw [← this]
        exact Finset.sum_congr rfl fun j _ => (map_mul _ _ _).symm
    obtain ⟨y, hy⟩ := (hf _ (LT (k + 1))).2 (Quotient.mk _ ⟨_, hR⟩)
    obtain ⟨φ, r1, r2⟩ := red_ex (n := k + 1) (by omega)
    obtain ⟨g, hg⟩ := mT_surj (k + 1) y.1
    have y0 : φ y.1 = 0 := by
      have h1 := y.2
      rw [← hg, ← map_pow, mT_zero] at h1
      have h2 : (Polynomial.X : ℝ[X]) ∣ g := Polynomial.prime_X.dvd_of_dvd_pow ((dvd_pow_self _ (by omega)).trans h1)
      obtain ⟨g1, rfl⟩ := h2
      have h3 : (Polynomial.X : ℝ[X]) ∣ g1 := by
        rw [mul_pow, show k + 1 + 1 = (k + 1) + 1 from rfl, pow_succ] at h1
        exact Polynomial.prime_X.dvd_of_dvd_pow ((mul_dvd_mul_iff_left (pow_ne_zero _ Polynomial.X_ne_zero)).1 h1)
      obtain ⟨g2, rfl⟩ := h3
      rw [← hg, r1]
      ext <;> simp [Polynomial.coeff_X_mul, mul_assoc]
    have h3 := hn _ _ (LT (k + 1)) locD φ r2 y
    rw [hy, show powMap (k + 1) φ y = ⟨0, z0 _⟩ from Subtype.ext y0] at h3
    have hE := (cst _ (areal_map φ r2 hR)).2 h3.symm
    rw [show (fun i j => φ (mT (k + 1) (x i j))) = ptE v fun i j => (x i j).coeff 1 from funext fun i => funext fun j => by
      rw [r1, F.x0]; rfl] at hE
    obtain ⟨A, s, h1⟩ := triv_of_eqv _ hE
    -- the forms
    have hform : ∀ Z : Fac v, ∃ t : ℝ, (fun j => (α Z j).coeff 1) + a Z ᵥ* A = t • a Z := fun Z => by
      obtain ⟨i0, h0⟩ := (Set.ne_univ_iff_exists_notMem Z.1).1 Z.2.2.1
      have pvR : ∀ y : Fin (4 + 1) → ℝ, locR.pv y = y := fun y => rfl
      obtain ⟨t, ht⟩ := prop_fac locR hv (N.ctx hv) (X := fun i => hz (v i)) (fun i => ⟨1, one_pos, by rw [pvR, one_smul]; rfl⟩) Z h0 (a Z) ((fun j => (α Z j).coeff 1) + a Z ᵥ* A) (fun i hi => (N.inc Z i).2 hi)
        (fun i hi => by
          have e1 : ∑ j, ((α Z j).coeff 0 * (x i j).coeff 1 + (α Z j).coeff 1 * (x i j).coeff 0) = 0 := by
            have h5 := (Polynomial.X_pow_dvd_iff.1 (F.inc Z i hi)) 1 (by omega)
            rw [← Polynomial.lcoeff_apply, map_sum] at h5
            simp only [Polynomial.lcoeff_apply] at h5
            rw [← h5]
            exact Finset.sum_congr rfl fun j _ => by rw [Polynomial.mul_coeff_one]
          simp only [F.x0, F.a0, Finset.sum_add_distrib] at e1
          have e2 : a Z ⬝ᵥ (A *ᵥ hz (v i) + s i • hz (v i)) = a Z ⬝ᵥ (A *ᵥ hz (v i)) := by rw [dotProduct_add, dotProduct_smul, (N.inc Z i).2 hi, smul_zero, add_zero]
          have e3 : a Z ⬝ᵥ (fun j => (x i j).coeff 1) + (fun j => (α Z j).coeff 1) ⬝ᵥ hz (v i) = 0 := e1
          rw [show (fun j => (x i j).coeff 1) = A *ᵥ hz (v i) + s i • hz (v i) from h1 i, e2] at e3
          rw [add_dotProduct, ← Matrix.dotProduct_mulVec]; linarith)
        (isUnit_iff_ne_zero.2 fun q => h0 ((N.inc Z i0).1 q))
      refine ⟨t, sub_eq_zero.1 (kill locR (fun s => hz (v (b s))) N.ind _ fun s => ?_)⟩
      rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, ht, sub_self]
    choose t ht using hform
    exact ⟨A, s, t, h1, fun Z => by rw [← ht]; abel⟩

/-! ## 4. The hypothesis of the printed corollary -/

/-- **A local isomorphism gives natural bijections of solutions over all test rings.**
HAND PROOF. Let D, N_j, E, M_i be the polynomials of the local isomorphism. Let y be a solution of H over A with the residue q. The residue of E(y) is E(q), which is not 0, so E(y) is a unit. Put x_i = M_i(y)/E(y). This is a solution of G, and its residue is
M_i(q)/E(q) = p_i. The map y ↦ x is injective, because y_j = N_j(x)/D(x). It is surjective: for a solution x with the residue p the value D(x) is a unit, y_j = N_j(x)/D(x) is a solution of H with the residue q, and M_i(y)/E(y) = x_i. A homomorphism of ℝ-algebras
commutes with polynomials and with inverses, so the map is natural.
FIDELITY. The paper has this step in the proof of the corollary on flexes of exact order, for the rings ℝ[t]/(t^(j+1)). Here it is for each test ring. The converse is `locIso_of`. -/
theorem zl_of_locIso {σ κ τ l : Type} {G : κ → MvPolynomial σ ℝ} {p : σ → ℝ} {H : l → MvPolynomial τ ℝ} {q : τ → ℝ} (h : LocIso G p H q) :
    ∃ g : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Zl H q L → Zl G p L,
      (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (g A L)) ∧
      ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (y : Zl H q LA),
        zlMap G p φ hφ (g A LA y) = g B LB (zlMap H q φ hφ y) := by
  obtain ⟨D, P, E, M, hD, hE, hP, hM, h1, h2⟩ := h
  have res : ∀ {ρ A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A) {x : ρ → A} {c : ρ → ℝ} (_ : ∀ s, L.π (x s) = c s) (f : MvPolynomial ρ ℝ), L.π (MvPolynomial.aeval x f) = MvPolynomial.aeval c f :=
    fun {ρ A} _ _ L {x c} hx f => by rw [← hom_aeval, show (fun s => L.π (x s)) = c from funext hx]
  have uE : ∀ {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A) (y : Zl H q L), MvPolynomial.aeval y.1 E * Ring.inverse (MvPolynomial.aeval y.1 E) = 1 :=
    fun L y => Ring.mul_inverse_cancel _ (L.unit (by rw [res L y.2.1]; exact hE))
  have uD : ∀ {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A) (x : Zl G p L), MvPolynomial.aeval x.1 D * Ring.inverse (MvPolynomial.aeval x.1 D) = 1 :=
    fun L x => Ring.mul_inverse_cancel _ (L.unit (by rw [res L x.2.1]; exact hD))
  have uniq : ∀ {A : Type} [CommRing A] {a b c : A}, a * b = 1 → a * c = 1 → b = c := fun {A} _ {a b c} e e' => by
    calc b = b * (a * c) := by rw [e', mul_one]
      _ = (a * b) * c := by ring
      _ = c := by rw [e, one_mul]
  -- the residue of a quotient
  have rq : ∀ {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A) {n e w : A} {c : ℝ}, e * w = 1 → L.π e ≠ 0 → L.π n = c * L.π e → L.π (n * w) = c := fun {A} _ _ L {n e w c} h3 h4 h5 => by
    have h6 : L.π e * L.π w = 1 := by rw [← map_mul, h3, map_one]
    rw [map_mul, h5, mul_assoc, h6, mul_one]
  refine ⟨fun A _ _ L y => ⟨fun i => MvPolynomial.aeval y.1 (M i) * Ring.inverse (MvPolynomial.aeval y.1 E), fun i => ?_, (h2 A y.1 _ y.2.2 (uE L y)).1⟩, fun A _ _ L => ⟨fun y y' e => ?_, fun x => ?_⟩, fun A B _ _ _ _ LA LB φ hφ y => ?_⟩
  · exact rq L (uE L y) (by rw [res L y.2.1]; exact hE) (by rw [res L y.2.1, res L y.2.1]; exact hM i)
  · obtain ⟨u, u1, u2⟩ := (h2 A y.1 _ y.2.2 (uE L y)).2
    obtain ⟨u', u1', u2'⟩ := (h2 A y'.1 _ y'.2.2 (uE L y')).2
    have e1 := congrArg Subtype.val e
    dsimp only at e1
    rw [← e1] at u1' u2'
    have e2 := uniq u1 u1'
    subst e2
    exact Subtype.ext (funext fun j => (u2 j).symm.trans (u2' j))
  · obtain ⟨h3, w, w1, w2⟩ := h1 A x.1 _ x.2.2 (uD L x)
    let y : Zl H q L := ⟨fun j => MvPolynomial.aeval x.1 (P j) * Ring.inverse (MvPolynomial.aeval x.1 D), fun j => rq L (uD L x) (by rw [res L x.2.1]; exact hD) (by rw [res L x.2.1, res L x.2.1]; exact hP j), h3⟩
    refine ⟨y, Subtype.ext (funext fun i => ?_)⟩
    have e2 : Ring.inverse (MvPolynomial.aeval y.1 E) = w := uniq (uE L y) w1
    show MvPolynomial.aeval y.1 (M i) * Ring.inverse (MvPolynomial.aeval y.1 E) = x.1 i
    rw [e2]; exact w2 i
  · refine Subtype.ext (funext fun i => ?_)
    show φ (MvPolynomial.aeval y.1 (M i) * Ring.inverse (MvPolynomial.aeval y.1 E)) = MvPolynomial.aeval (fun s => φ (y.1 s)) (M i) * Ring.inverse (MvPolynomial.aeval (fun s => φ (y.1 s)) E)
    have e1 : MvPolynomial.aeval (fun s => φ (y.1 s)) E * φ (Ring.inverse (MvPolynomial.aeval y.1 E)) = 1 := by rw [hom_aeval, ← map_mul, uE LA y, map_one]
    have e2 := uniq (uE LB (zlMap H q φ hφ y)) e1
    rw [map_mul, hom_aeval φ y.1 (M i)]
    exact congrArg _ e2.symm

/-- **The step from the printed hypothesis to `PowRep`.** If one normalized system of a polytope is locally isomorphic to y^m = 0 at 0, then the classes of realizations over all test rings are, naturally, the solutions of y^m = 0.
HAND PROOF. By `zl_of_locIso` the solutions of the normalized system with the residue p correspond naturally to the solutions y of y^m = 0 with the residue 0. Each y with y^m = 0 has the residue 0, because its residue is a real number with the power 0. By `norm_iso` the
solutions of the normalized system correspond naturally to the classes of realizations. -/
theorem powRep_of_locIso {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) {a : Fac v → Fin (d + 1) → ℝ} {b : Fin (d + 1) → V} {T : SimpleGraph (V ⊕ Fac v)} (N : Norm v a b T) {m : ℕ} (hm : m ≠ 0)
    (h : LocIso (nsys v a b T) (npt v a) (fun _ : Unit => (MvPolynomial.X () : MvPolynomial Unit ℝ) ^ m) fun _ => 0) : PowRep v m := by
  obtain ⟨g, g1, g2⟩ := zl_of_locIso h
  obtain ⟨f, f1, f2⟩ := norm_iso hv N
  let H : Unit → MvPolynomial Unit ℝ := fun _ => MvPolynomial.X () ^ m
  have hH : ∀ {A : Type} [CommRing A] [Algebra ℝ A] (y : Unit → A) (k : Unit), MvPolynomial.aeval y (H k) = y () ^ m := fun y k => by simp [H]
  let e : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), {y : A // y ^ m = 0} → Zl H (fun _ => 0) L := fun A _ _ L y => ⟨fun _ => y.1, fun _ => by
    have := congrArg L.π y.2
    rw [map_pow, map_zero] at this
    exact (pow_eq_zero_iff hm).1 this, fun k => by rw [hH _ k]; exact y.2⟩
  have he : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (e A L) := fun A _ _ L =>
    ⟨fun x y h => Subtype.ext (congrFun (congrArg Subtype.val h) ()), fun y => ⟨⟨y.1 (), by have := y.2.2 (); rwa [hH _ ()] at this⟩, rfl⟩⟩
  refine ⟨fun A _ _ L y => f A L (g A L (e A L y)), fun A _ _ L => (f1 A L).comp ((g1 A L).comp (he A L)), fun A B _ _ _ _ LA LB φ hφ y => ?_⟩
  rw [f2 A B LA LB φ hφ]
  exact congrArg (f B LB) (g2 A B LA LB φ hφ (e A LA y))

/-- **Flexes of exact order, with the printed hypothesis.**
Printed words: "Let k ≥ 1. A polytope as in (a) with m = k + 1 has a nontrivial first-order flex that extends up to order k, and none of its nontrivial first-order flexes extends up to order k + 1."
HAND PROOF. `powRep_of_locIso` gives the hypothesis of `flex_order` for m = k + 1.
FIDELITY. "A polytope as in (a)" is a 4-polytope, not a pyramid, with a normalized system that is locally isomorphic to y^(k+1) = 0 at 0. One normalized system is enough here; in print all of them have this property. The theorem does not need that the polytope is projectively
unique or that its vertices are rational. The conclusion is that of `flex_order`, for any supporting forms a'. A separate AI reader compared this theorem with the print, without the proof: FAITHFUL. -/
theorem flex_order_locIso {V : Type} [Fintype V] {v : V → Fin 4 → ℝ} (hv : IsPolytope v) (hnp : ¬ PT4FlagP.IsPyramid v) {k : ℕ} (hk : 1 ≤ k) {a : Fac v → Fin 5 → ℝ} {b : Fin 5 → V} {T : SimpleGraph (V ⊕ Fac v)} (N : Norm v a b T)
    (h : LocIso (nsys v a b T) (npt v a) (fun _ : Unit => (MvPolynomial.X () : MvPolynomial Unit ℝ) ^ (k + 1)) fun _ => 0) {a' : Fac v → Fin 5 → ℝ} (ha : Supp v a') :
    (∃ x α, Fam v a' k x α ∧ ¬ Triv v a' (fun i j => (x i j).coeff 1) fun Z j => (α Z j).coeff 1) ∧
    ∀ x α, Fam v a' (k + 1) x α → Triv v a' (fun i j => (x i j).coeff 1) fun Z j => (α Z j).coeff 1 :=
  flex_order hv hnp hk (powRep_of_locIso hv N k.succ_ne_zero h) ha

end PT4.Ger
