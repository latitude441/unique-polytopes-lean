/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.PolynomialSystems

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
A STEP SYSTEM WITH ONE SMALL RATIONAL CONSTANT, AT A REAL POINT THAT IS NOT 0. For a system S of sums and products (`Qs` of `Library/LocalStructure/SquareSystems.lean`) and a variable u, `syc S u` is the step system sy S with ten more names h_0, .., h_9 (h_0 + h_0 = 1/6, h_(j+1) + h_(j+1) = h_j, so h_j = 2^(-j)/12) and the sum 1/6 + h_9 = (1/6 + x_u),
which forces x_u = κ = 1/6144 over every ℝ-algebra. (L1, L2) its solutions over A are the zc x with S.Pt x and x_u = κ; (L3) its A-points of residue vc x0 are the solutions x over A with x_u = κ and residue x0, naturally in A; (L4) if x0 is a real solution with x0_u = κ and all |x0_i| < 1/4000,
then vc x0 is a solution of syc inside the bounds Nr; (L5) each real solution of syc is vc x for a real solution x with x_u = κ and all x_i in (-1/6, 5/6). `transAt_of_qs`: so TransAt g c follows from a system S with these properties and a natural bijection from Zr g c to its solutions.
HAND PROOF. (L1) zz_of on the names of sy S; the halving sums give h_j = 2^(-j)/12 (2 is a unit); the last sum gives x_u = h_9. (L2) zz_ln, zz_sq and the arithmetic of 2^(-j)/12. (L3) as toPt_bij, with residues by zz_map for φ = π. (L4) each name of sy S is a fixed number in [1/12, 5/6] plus a deviation that is at most
13|d| + 3d^2 with |d| < 1/2000; Nr: |u - 1/2| = |d|, |w - 5/12| = |3d^2 - 13d|. (L5) (L1) over ℝ and the bounds 0 < 1/6 + x_i < 1 of the names m of the variables.
FIDELITY. `Qd S u x0 L` = {x : I → A | S.Pt x, x_u = κ, π(x_i) = x0_i for all i}. ES, Sl, Nr, Ok, APt are those of `Library/LocalStructure/Helpers.lean`, `Library/LocalStructure/FromSolutions.lean` word for word.

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
Let S be a finite system of equations x_a + x_b = x_c and x_p x_q = x_r, and let u be one of its variables. (`zc_of`) There is a step system whose solutions over each commutative R-algebra are given by the solutions of S with x_u = 1/6144. (`syc_sl`) A real solution of S with x_u = 1/6144 and all entries smaller than 1/4000 gives a real solution of the step system near the given numbers. (`syc_only`) If it is the only real solution of S with x_u = 1/6144 and all entries in (-1/6, 5/6), then the step system has only one real solution. (`transAt_of_qs`) So the statement TransAt g c of `Library/LocalStructure/PolynomialSystems.lean` follows from such a system S and a compatible family of bijections from the points over A of g = 0 with residue c onto the solutions of S over A with x_u = 1/6144 and the given residue.
-/

/-! # Local structure: constants

An extract: this file holds only the declarations that the theorems of this repository use. -/

namespace PT4.LocShp

export PT4.LocSb (dl)

end PT4.LocShp

open Module MvPolynomial PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo PT4.Nil PT4.LocSch PT4.LocSb
set_option linter.unusedSectionVars false
namespace PT4.LocShp

abbrev CN (I K P : Type) := Nm I K P ⊕ Fin 10

abbrev CK (I K P : Type) := Km I K P ⊕ (Fin 9 ⊕ (Unit ⊕ Unit))

/-- the values of the halving names -/
noncomputable def hv (j : Fin 10) : ℝ := 1 / 12 * (1 / 2) ^ (j : ℕ)

/-- the constant κ = 1/6144 -/
noncomputable def κ : ℝ := hv (Fin.last 9)

theorem κ_val : κ = 1 / 6144 := by simp [κ, hv]; norm_num

section

variable {I K P : Type} (S : Qs I K P) (u : I)
/-- THE STEP SYSTEM WITH THE CONSTANT x_u = κ -/
def syc : ES (CN I K P) (CK I K P) (I ⊕ P) where
  a := Sum.elim (fun k => Sum.inl ((sy S).a k)) (Sum.elim (fun j => Sum.inr j.succ) (Sum.elim (fun _ => Sum.inr 0) (fun _ => Sum.inl (nc .z2))))
  b := Sum.elim (fun k => Sum.inl ((sy S).b k)) (Sum.elim (fun j => Sum.inr j.succ) (Sum.elim (fun _ => Sum.inr 0) (fun _ => Sum.inr (Fin.last 9))))
  c := Sum.elim (fun k => Sum.inl ((sy S).c k)) (Sum.elim (fun j => Sum.inr j.castSucc) (Sum.elim (fun _ => Sum.inl (nc .z2)) (fun _ => Sum.inl (ns (.inl u) .m))))
  g := Sum.elim (sy S).g (fun _ => 0)
  u := fun d => Sum.inl ((sy S).u d)
  m := fun d => Sum.inl ((sy S).m d)
  w := fun d => Sum.inl ((sy S).w d)

section

variable {A : Type} [CommRing A] [Algebra ℝ A]
/-- the point of a solution -/
noncomputable def zc (x : I → A) : CN I K P → A := Sum.elim (zz S x) (fun j => algebraMap ℝ A (hv j))

theorem hv_succ (j : Fin 9) : hv j.succ + hv j.succ = hv j.castSucc := by
  simp only [hv, Fin.val_succ, Fin.val_castSucc, pow_succ]; ring

/-- (L2) -/
theorem zc_ln {x : I → A} (hx : S.Pt x) (hu : x u = algebraMap ℝ A κ) (k : CK I K P) :
    zc S x ((syc S u).a k) + zc S x ((syc S u).b k) = zc S x ((syc S u).c k) + ((syc S u).g k : A) := by
  rcases k with k | j | ⟨⟩ | ⟨⟩
  · exact zz_ln S hx k
  · show algebraMap ℝ A (hv j.succ) + algebraMap ℝ A (hv j.succ) = algebraMap ℝ A (hv j.castSucc) + ((0 : ℤ) : A)
    rw [← map_add, hv_succ, Int.cast_zero, add_zero]
  · show algebraMap ℝ A (hv 0) + algebraMap ℝ A (hv 0) = (algebraMap ℝ A (1 / 6) + 0) + ((0 : ℤ) : A)
    rw [← map_add, Int.cast_zero, add_zero, add_zero]
    congr 1; simp [hv]; norm_num
  · show (algebraMap ℝ A (1 / 6) + 0) + algebraMap ℝ A (hv (Fin.last 9)) = (algebraMap ℝ A (1 / 6) + x u) + ((0 : ℤ) : A)
    rw [hu, κ, Int.cast_zero]; ring

theorem zc_sq (x : I → A) (d : I ⊕ P) : 2 * (14 + zc S x ((syc S u).w d)) = 3 * ((2 + zc S x ((syc S u).u d)) ^ 2 + (-2 + zc S x ((syc S u).m d)) ^ 2) :=
  zz_sq S x d

/-- (L1) EACH SOLUTION OVER A IS zc x WITH x_u = κ -/
theorem zc_of {z : CN I K P → A} (ln : ∀ k, z ((syc S u).a k) + z ((syc S u).b k) = z ((syc S u).c k) + ((syc S u).g k : A))
    (sq : ∀ d, 2 * (14 + z ((syc S u).w d)) = 3 * ((2 + z ((syc S u).u d)) ^ 2 + (-2 + z ((syc S u).m d)) ^ 2)) :
    ∃ x : I → A, S.Pt x ∧ x u = algebraMap ℝ A κ ∧ z = zc S x := by
  obtain ⟨x, hx, e⟩ := zz_of S (z := fun n => z (Sum.inl n)) (fun k => ln (Sum.inl k)) (fun d => sq d)
  have ez : ∀ n, z (Sum.inl n) = zz S x n := fun n => congrFun e n
  obtain ⟨h12, h2, -, -⟩ := c12 A
  have l0 : z (Sum.inr 0) + z (Sum.inr 0) = z (Sum.inl (nc .z2)) + ((0 : ℤ) : A) := ln (Sum.inr (Sum.inr (Sum.inl ())))
  have lk : z (Sum.inl (nc .z2)) + z (Sum.inr (Fin.last 9)) = z (Sum.inl (ns (.inl u) .m)) + ((0 : ℤ) : A) := ln (Sum.inr (Sum.inr (Sum.inr ())))
  have lj : ∀ j : Fin 9, z (Sum.inr j.succ) + z (Sum.inr j.succ) = z (Sum.inr j.castSucc) + ((0 : ℤ) : A) := fun j => ln (Sum.inr (Sum.inl j))
  have z2 : z (Sum.inl (nc .z2)) = algebraMap ℝ A (1 / 6) := by rw [ez]; show algebraMap ℝ A (1 / 6) + 0 = _; rw [add_zero]
  have zm : z (Sum.inl (ns (.inl u) .m)) = algebraMap ℝ A (1 / 6) + x u := ez _
  have ch : ∀ j : Fin 10, z (Sum.inr j) = algebraMap ℝ A (hv j) := by
    intro j
    induction j using Fin.induction with
    | zero =>
      have : (2 : A) * (z (Sum.inr 0) - algebraMap ℝ A (hv 0)) = 0 := by
        have e0 : hv 0 = 1 / 12 := by simp [hv]
        rw [e0]
        linear_combination l0 + z2 + h2
      exact sub_eq_zero.1 (can (n := 2) (by norm_num) (by exact_mod_cast this))
    | succ j ih =>
      have hs := hv_succ j
      have : (2 : A) * (z (Sum.inr j.succ) - algebraMap ℝ A (hv j.succ)) = 0 := by
        have k := congrArg (algebraMap ℝ A) hs
        rw [map_add] at k
        linear_combination lj j + ih - k
      exact sub_eq_zero.1 (can (n := 2) (by norm_num) (by exact_mod_cast this))
  refine ⟨x, hx, ?_, ?_⟩
  · rw [z2, zm, ch] at lk
    show x u = algebraMap ℝ A (hv (Fin.last 9))
    linear_combination -lk
  · funext n
    rcases n with n | j
    · exact ez n
    · exact ch j

/-- the solutions over A with x_u = κ and residue x0 -/
def Qd (x0 : I → ℝ) (L : Loc A) : Type := {x : I → A // S.Pt x ∧ x u = algebraMap ℝ A κ ∧ ∀ i, L.π (x i) = x0 i}

end

/-- the real point of a real solution -/
noncomputable def vc (x0 : I → ℝ) : CN I K P → ℝ := zc S x0

section

variable {A : Type} [CommRing A] [Algebra ℝ A] [Fintype I] [Fintype K] [Fintype P] [DecidableEq I] [DecidableEq K] [DecidableEq P]
/-- (L3) the A-point of a solution -/
noncomputable def toC (x0 : I → ℝ) (L : Loc A) (x : Qd S u x0 L) : {z : CN I K P → A // APt L (syc S u) (vc S x0) z} :=
  ⟨zc S x.1, fun n => by
    rcases n with n | j
    · show L.π (zz S x.1 n) = zz S x0 n
      rw [← zz_map S L.π x.1 n]
      congr 1
      funext i; exact x.2.2.2 i
    · show L.π (algebraMap ℝ A (hv j)) = algebraMap ℝ ℝ (hv j)
      simp, zc_ln S u x.2.1 x.2.2.1, zc_sq S u x.1⟩

theorem toC_bij (x0 : I → ℝ) (L : Loc A) : Function.Bijective (toC S u x0 L) := by
  constructor
  · intro x y e
    refine Subtype.ext (funext fun i => ?_)
    have k := congrFun (congrArg Subtype.val e) (Sum.inl (ns (.inl i) .m))
    exact add_left_cancel (a := algebraMap ℝ A (1 / 6)) k
  · rintro ⟨z, hz⟩
    obtain ⟨x, hx, hu, e⟩ := zc_of S u hz.ln hz.sq
    refine ⟨⟨x, hx, hu, fun i => ?_⟩, Subtype.ext e.symm⟩
    have r := hz.res (Sum.inl (ns (.inl i) .m))
    rw [e] at r
    have r' : L.π (algebraMap ℝ A (1 / 6) + x i) = algebraMap ℝ ℝ (1 / 6) + x0 i := r
    rw [map_add, AlgHom.commutes] at r'
    exact add_left_cancel r'

/-- a map over ℝ -/
def qdMap {B : Type} [CommRing B] [Algebra ℝ B] {LA : Loc A} {LB : Loc B} (x0 : I → ℝ) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Qd S u x0 LA) : Qd S u x0 LB :=
  ⟨fun i => φ (x.1 i), ⟨fun k => by rw [← map_add, x.2.1.s], fun k => by rw [← map_mul, x.2.1.t]⟩, by show φ (x.1 u) = _; rw [x.2.2.1, AlgHom.commutes], fun i => by rw [hφ]; exact x.2.2.2 i⟩

theorem toC_nat {B : Type} [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (x0 : I → ℝ) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Qd S u x0 LA) :
    (toC S u x0 LB (qdMap S u x0 φ hφ x)).1 = fun n => φ ((toC S u x0 LA x).1 n) := by
  funext n
  rcases n with n | j
  · exact zz_map S φ x.1 n
  · exact (AlgHom.commutes φ (hv j)).symm

end

/-- (L4) THE REAL POINT OF A SMALL REAL SOLUTION IS A SOLUTION OF syc INSIDE THE BOUNDS -/
theorem syc_sl {x0 : I → ℝ} (hx : S.Pt x0) (hu : x0 u = κ) (hs : ∀ i, |x0 i| < 1 / 4000) : (syc S u).Sl (vc S x0) ∧ (syc S u).Nr (vc S x0) := by
  have hb : ∀ i, -1 / 4000 < x0 i ∧ x0 i < 1 / 4000 := fun i => by have := abs_lt.1 (hs i); constructor <;> linarith [this.1, this.2]
  have hd : ∀ d, -1 / 2000 < dl S x0 d ∧ dl S x0 d < 1 / 2000 := by
    rintro (i | s)
    · have := hb i; simp only [dl]; constructor <;> linarith [this.1, this.2]
    · have := hb (S.p s); have := hb (S.q s); simp only [dl]; constructor <;> linarith
  have hu' : x0 u = algebraMap ℝ ℝ κ := by rw [hu]; rfl
  refine ⟨⟨?_, zc_ln S u hx hu', fun d => ?_⟩, fun d => ?_⟩
  · rintro (n | j)
    · show 0 < zz S x0 n ∧ zz S x0 n < 1
      rcases n with c | ⟨d, t⟩ | ⟨s, t⟩ | k
      · cases c <;> simp only [zz, bv, PT4.Gf.cv, dv, Algebra.algebraMap_self, RingHom.id_apply] <;> norm_num
      · obtain ⟨d1, d2⟩ := hd d
        cases t <;> simp only [zz, bv, dv, Algebra.algebraMap_self, RingHom.id_apply] <;> constructor <;> nlinarith
      · obtain ⟨p1, p2⟩ := hb (S.p s)
        obtain ⟨q1, q2⟩ := hb (S.q s)
        obtain ⟨r1, r2⟩ := hb (S.r s)
        cases t <;> simp only [zz, bv, dv, Algebra.algebraMap_self, RingHom.id_apply] <;> constructor <;> nlinarith
      · obtain ⟨a1, a2⟩ := hb (S.a k)
        obtain ⟨b1, b2⟩ := hb (S.b k)
        simp only [zz, bv, dv, Algebra.algebraMap_self, RingHom.id_apply]; constructor <;> linarith
    · show 0 < algebraMap ℝ ℝ (hv j) ∧ algebraMap ℝ ℝ (hv j) < 1
      simp only [Algebra.algebraMap_self, RingHom.id_apply, hv]
      have : (1 / 2 : ℝ) ^ (j : ℕ) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      constructor
      · positivity
      · nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (j : ℕ)]
  · have k : 2 * (14 + vc S x0 ((syc S u).w d)) = 3 * ((2 + vc S x0 ((syc S u).u d)) ^ 2 + (-2 + vc S x0 ((syc S u).m d)) ^ 2) := zc_sq S u x0 d
    linear_combination k / 2
  · obtain ⟨d1, d2⟩ := hd d
    show |zz S x0 (ns d .u) - 1 / 2| < 1 / 1000 ∧ |zz S x0 (ns d .w) - 5 / 12| < 14 / 1000
    simp only [zz, bv, dv, Algebra.algebraMap_self, RingHom.id_apply]
    constructor
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> nlinarith

/-- (L5) EACH REAL SOLUTION OF syc COMES FROM A REAL SOLUTION WITH x_u = κ IN THE BOX (-1/6, 5/6) -/
theorem syc_only {x0 : I → ℝ} (H : ∀ x : I → ℝ, S.Pt x → x u = κ → (∀ i, -1 / 6 < x i ∧ x i < 5 / 6) → x = x0) {v : CN I K P → ℝ} (hv : (syc S u).Sl v) : v = vc S x0 := by
  obtain ⟨x, hx, hxu, e⟩ := zc_of S u (A := ℝ) (z := v) (fun k => by simpa using hv.ln k) (fun d => by linear_combination 2 * hv.sq d)
  have hb : ∀ i, -1 / 6 < x i ∧ x i < 5 / 6 := fun i => by
    have b := hv.bd (Sum.inl (ns (.inl i) .m))
    rw [e] at b
    have b' : 0 < algebraMap ℝ ℝ (1 / 6) + x i ∧ algebraMap ℝ ℝ (1 / 6) + x i < 1 := b
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at b'
    constructor <;> linarith [b'.1, b'.2]
  have := H x hx (by rw [hxu]; rfl) hb
  rw [e, this]; rfl

end

/-- TransAt FROM A SYSTEM WITH THE CONSTANT x_u = κ, A SMALL REAL SOLUTION x0 THAT IS THE ONLY ONE IN THE BOX, AND A NATURAL BIJECTION Zr g c ≅ Qd -/
theorem transAt_of_qs {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) {I K P : Type} [Fintype I] [Fintype K] [Fintype P] [DecidableEq I] [DecidableEq K] [DecidableEq P]
    (S : Qs I K P) (u : I) (x0 : I → ℝ) (hx : S.Pt x0) (hu : x0 u = κ) (hs : ∀ i, |x0 i| < 1 / 4000)
    (H : ∀ x : I → ℝ, S.Pt x → x u = κ → (∀ i, -1 / 6 < x i ∧ x i < 5 / 6) → x = x0)
    (G : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Zr g c L → Qd S u x0 L)
    (Gb : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (G A L))
    (Gn : ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Zr g c LA),
      G B LB (zrMap g c φ hφ x) = qdMap S u x0 φ hφ (G A LA x)) : TransAt g c := by
  obtain ⟨h1, h2⟩ := syc_sl S u hx hu hs
  refine ⟨_, _, _, inferInstance, inferInstance, inferInstance, Classical.decEq _, Classical.decEq _, syc S u, vc S x0, ⟨?_, ?_⟩, h1, h2, fun v hv => syc_only S u H hv,
    fun A _ _ L x => toC S u x0 L (G A L x), fun A _ _ L => (toC_bij S u x0 L).comp (Gb A L), fun A B _ _ _ _ LA LB φ hφ x => ?_⟩
  · rintro (k | j | ⟨⟩ | ⟨⟩)
    · exact (sy_ok S).g01 k
    all_goals (left; rfl)
  · intro v hb l d
    exact (sy_ok S).um (fun n => v (Sum.inl n)) (fun n => hb (Sum.inl n)) (fun k => l (Sum.inl k)) d
  · show (toC S u x0 LB (G B LB (zrMap g c φ hφ x))).1 = fun i => φ ((toC S u x0 LA (G A LA x)).1 i)
    rw [Gn]
    exact toC_nat S u LA LB x0 φ hφ (G A LA x)

end PT4.LocShp
