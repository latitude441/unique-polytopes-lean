/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.SquareSystems
public import Library.LocalStructure.Surjectivity

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
PROJECTIVELY UNIQUE 4-POLYTOPES WITH A PRESCRIBED DEFORMATION FUNCTOR (under the statement IntA of `Library/LocalStructure/IntegerFaces.lean` for the step systems used). For each finite list S of equations x_a + x_b = x_c, x_p x_q = x_r whose only real solution with |x_i| < 1 is 0, and each N, there is a projectively unique 4-polytope with rational vertices and more than N vertices
with Def(A) = {solutions of S over A with residue 0} for every A, naturally in A. For S = the list of the powers of y with y^m = 0 (m ≥ 1): Def(A) = {y in A : y^m = 0}.
HAND PROOF. The step system `sy S` (`Library/LocalStructure/SquareSystems.lean`) has one real solution, so by the engine (`lay_input` of `Library/LocalStructure/Helpers.lean`, `realize` of `Library/LocalStructure/Helpers.lean`) the polytope is projectively unique; its coordinates are rational because the values are. Its A-points are the solutions of S over A with residue 0 (`toPt_bij`), and by
`endS_of_int` (`Library/LocalStructure/Surjectivity.lean`) the A-points are in bijection with Def(A). Naturality: zz (φ x) = φ (zz x) (rational coefficients) and `nat_pmap` of `Library/LocalStructure/Naturality.lean`.
Powers: I = {0, .., n}, x_(j+1) = x_j x_0, x_n + x_n = x_n. So x_j = y^(j+1) with y = x_0, and x_n = 0 means y^(n+1) = 0; the residue of y is 0 because its power is 0.
FIDELITY. `germ` and `pow_germ` have the hypothesis IntA (`Library/LocalStructure/IntegerFaces.lean`) for the one system `sy S` at its point `bv`; `Library/LocalStructure/AllTestRings.lean` removes it when IntA is proved. PU6.IsPolytope, PU6.ProjectivelyUnique are the definitions of `Library/DimSix/Main.lean`. `Def`, `dmap` are those of `Library/LocalStructure/TestRings.lean`, `Library/LocalStructure/Naturality.lean`. "Def(A) = .." means: a bijection for every A with a Loc structure
(local, residue field ℝ), compatible with every map A → B over ℝ.

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
Let S be a finite system of sums and products whose only real solution in the open cube is 0. If the statement IntA holds for the step system of S, then the polytope of S is projectively unique and rational, and its classes over each test ring A are in bijection with the solutions of S in A with residue 0, compatible with all maps of test rings (`germ`). The same for the system of the powers of y with y^m = 0 (`pow_germ`).
-/

/-! # Local structure: germs

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo PT4.Nil PT4.LocSch
namespace PT4.LocSb

section

variable {I K P : Type} (S : Qs I K P)
theorem bv_rat (n : Nm I K P) : ∃ q : ℚ, (q : ℝ) = bv n := by
  rcases n with c | ⟨d, t⟩ | ⟨s, t⟩ | k
  · cases c <;> simp only [bv, PT4.Gf.cv]
    exacts [⟨1 / 12, by norm_num⟩, ⟨1 / 6, by norm_num⟩, ⟨1 / 3, by norm_num⟩, ⟨1 / 2, by norm_num⟩, ⟨7 / 12, by norm_num⟩, ⟨2 / 3, by norm_num⟩]
  · cases t <;> simp only [bv]
    exacts [⟨1 / 6, by norm_num⟩, ⟨1 / 2, by norm_num⟩, ⟨1 / 3, by norm_num⟩, ⟨2 / 3, by norm_num⟩, ⟨1 / 3, by norm_num⟩, ⟨5 / 6, by norm_num⟩, ⟨1 / 6, by norm_num⟩, ⟨1 / 6, by norm_num⟩, ⟨1 / 3, by norm_num⟩,
      ⟨1 / 2, by norm_num⟩, ⟨7 / 12, by norm_num⟩, ⟨5 / 12, by norm_num⟩]
  · cases t <;> simp only [bv]
    exacts [⟨1 / 3, by norm_num⟩, ⟨1 / 3, by norm_num⟩, ⟨1 / 2, by norm_num⟩, ⟨2 / 3, by norm_num⟩]
  · exact ⟨1 / 3, by simp only [bv]; norm_num⟩

section

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] {LA : Loc A} {LB : Loc B}
/-- a map over ℝ on the solutions -/
def spMap (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Sp S LA) : Sp S LB :=
  ⟨fun i => φ (x.1 i), ⟨fun k => by rw [← map_add, x.2.1.s], fun k => by rw [← map_mul, x.2.1.t]⟩, fun i => by rw [hφ]; exact x.2.2 i⟩

theorem zz_map (φ : A →ₐ[ℝ] B) (x : I → A) (n : Nm I K P) : zz S (fun i => φ (x i)) n = φ (zz S x n) := by
  have hd : ∀ d, dl S (fun i => φ (x i)) d = φ (dl S x d) := by rintro (i | s) <;> simp [dl]
  have : dv S (fun i => φ (x i)) n = φ (dv S x n) := by
    rcases n with c | ⟨d, t⟩ | ⟨s, t⟩ | k
    · simp [dv]
    · cases t <;> simp [dv, hd, map_ofNat φ]
    · cases t <;> simp [dv, map_ofNat φ]
    · simp [dv]
  rw [zz, zz, this, map_add, AlgHom.commutes]

end

variable [Fintype I] [Fintype K] [Fintype P] [DecidableEq I] [DecidableEq K] [DecidableEq P]
set_option synthInstance.maxSize 1000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- the standard instance (the search needs a larger limit) -/
instance km_dec : DecidableEq (Km I K P) := inferInstance

/-- A PROJECTIVELY UNIQUE 4-POLYTOPE FOR EACH SYSTEM OF SUMS AND PRODUCTS WITH THE ONLY REAL SOLUTION 0: its deformation functor is the functor of the solutions near 0 -/
theorem germ (hu : ∀ x : I → ℝ, S.Pt x → (∀ i, |x i| < 1) → x = 0) (N : ℕ) (HI : IntA N (sy_ok S) (sy_sl S) (sy_nr S)) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧ (∀ i k, ∃ q : ℚ, v i k = q) ∧
      ∃ f : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Sp S L → Def L v,
        (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (f A L)) ∧
        ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Sp S LA),
          dmap φ hφ v (f A LA x) = f B LB (spMap S φ hφ x) := by
  have inp := lay_input (sy S) N (sy_ok S) (fun _ : Unit => bv) (fun _ => sy_sl S) (fun _ => sy_nr S) (fun _ _ _ => rfl) (fun x hx => ⟨(), sy_only S hu hx⟩)
  let D := lay (sy S) N
  let fV : Fintype (VV (Qc' (Nm I K P) (Km I K P) (I ⊕ P) ⊕ (I ⊕ P)) D.N1 D.M1 D.S.card) := Fintype.ofFinite _
  refine ⟨_, fV, Qc D.N1 D.M1 D.S.card (Xv (sy S) N bv) (Cv (sy S) N bv) (inp.card ()), ?_, poly_c (inp.sys ()) _, ?_, ?_,
    fun A _ _ L x => pmap (L := L) (N := N) (sy_ok S) (sy_sl S) (sy_nr S) (toPt S x), fun A _ _ L => (endS_of_int N _ _ _ HI A L).comp (toPt_bij S), fun A B _ _ _ _ LA LB φ hφ x => ?_⟩
  · have k := Fintype.card_le_of_injective (Sum.inl : ZMod (D.N1 + D.S.card + 100 + 1) → VV (Qc' (Nm I K P) (Km I K P) (I ⊕ P) ⊕ (I ⊕ P)) D.N1 D.M1 D.S.card) Sum.inl_injective
    rw [ZMod.card] at k
    have : N ≤ D.N1 := by show N ≤ N + _ + 100; omega
    exact lt_of_lt_of_le (by omega) k
  · intro κ _ w _ σ hσ
    obtain ⟨_, h⟩ := realize _ _ inp.sys inp.card inp.same () (inp.rigid ()) w σ hσ
    exact h
  · intro i k
    have L := Qc_in (inp.sys ()) (inp.card ()) (algebraMap ℚ ℝ).fieldRange ((lay_field (sy S) N bv _).2 fun n => ?_) i k
    · obtain ⟨q, hq⟩ := L; exact ⟨q, hq.symm⟩
    · obtain ⟨q, hq⟩ := bv_rat n; exact ⟨q, hq⟩
  · have k := nat_pmap φ hφ N (sy_ok S) (sy_sl S) (sy_nr S) (toPt S x).2
    refine k.trans (congrArg _ (Subtype.ext (funext fun n => ?_)))
    exact (zz_map S φ x.1 n).symm

end

/-! ## The powers -/

/-- x_(j+1) = x_j x_0 for j < n, and x_n = 0 -/
def pw (n : ℕ) : Qs (Fin (n + 1)) Unit (Fin n) := ⟨fun _ => Fin.last n, fun _ => Fin.last n, fun _ => Fin.last n, Fin.castSucc, fun _ => 0, Fin.succ⟩

section

variable {A : Type} [CommRing A]
theorem pw_of {n : ℕ} {x : Fin (n + 1) → A} (h : (pw n).Pt x) : (∀ j, x j = x 0 ^ (j.val + 1)) ∧ x 0 ^ (n + 1) = 0 := by
  have a : ∀ j, x j = x 0 ^ (j.val + 1) := by
    intro j
    induction j using Fin.induction with
    | zero => simp
    | succ j ih =>
      have e : x j.castSucc * x 0 = x j.succ := h.t j
      rw [← e, ih, Fin.val_succ, Fin.val_castSucc, ← pow_succ]
  refine ⟨a, ?_⟩
  have e : x (Fin.last n) + x (Fin.last n) = x (Fin.last n) := h.s ()
  have z : x (Fin.last n) = 0 := add_eq_left.1 e
  rw [a] at z; exact z

theorem pw_to {n : ℕ} {y : A} (h : y ^ (n + 1) = 0) : (pw n).Pt fun j => y ^ (j.val + 1) := by
  refine ⟨fun _ => ?_, fun j => ?_⟩
  · show y ^ ((Fin.last n).val + 1) + y ^ ((Fin.last n).val + 1) = y ^ ((Fin.last n).val + 1)
    rw [Fin.val_last, h, add_zero]
  · show y ^ (j.castSucc.val + 1) * y ^ ((0 : Fin (n + 1)).val + 1) = y ^ (j.succ.val + 1)
    rw [Fin.val_castSucc, Fin.val_succ, Fin.val_zero, zero_add, pow_one, ← pow_succ]

variable [Algebra ℝ A] {L : Loc A}
theorem res_pow {n : ℕ} {y : A} (h : y ^ (n + 1) = 0) : L.π y = 0 := by
  have := congrArg L.π h
  rw [map_pow, map_zero] at this
  exact pow_eq_zero_iff (Nat.succ_ne_zero n) |>.1 this

/-- the solution of an element y with y^(n+1) = 0 -/
def pwSp (n : ℕ) (L : Loc A) (y : {y : A // y ^ (n + 1) = 0}) : Sp (pw n) L := ⟨fun j => y.1 ^ (j.val + 1), pw_to y.2, fun j => by rw [map_pow, res_pow (L := L) y.2, zero_pow (Nat.succ_ne_zero _)]⟩

theorem pwSp_bij (n : ℕ) : Function.Bijective (pwSp n L) := by
  constructor
  · intro y y' e
    have k := congrFun (congrArg Subtype.val e) 0
    simp only [pwSp, Fin.val_zero, zero_add, pow_one] at k
    exact Subtype.ext k
  · rintro ⟨x, h1, h2⟩
    obtain ⟨a, b⟩ := pw_of h1
    exact ⟨⟨x 0, b⟩, Subtype.ext (funext fun j => (a j).symm)⟩

end

/-- a map over ℝ on the elements with y^m = 0 -/
def powMap {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (m : ℕ) (φ : A →ₐ[ℝ] B) (y : {y : A // y ^ m = 0}) : {y : B // y ^ m = 0} := ⟨φ y.1, by rw [← map_pow, y.2, map_zero]⟩

theorem pw_only (n : ℕ) (x : Fin (n + 1) → ℝ) (h : (pw n).Pt x) (_ : ∀ i, |x i| < 1) : x = 0 := by
  obtain ⟨a, b⟩ := pw_of h
  have z : x 0 = 0 := pow_eq_zero_iff (Nat.succ_ne_zero n) |>.1 b
  funext j; rw [a, z]; simp

/-- (S3) FOR EACH n AND N A PROJECTIVELY UNIQUE 4-POLYTOPE, RATIONAL, WITH MORE THAN N VERTICES, WHOSE DEFORMATION FUNCTOR IS A ↦ {y ∈ A : y^(n+1) = 0} -/
theorem pow_germ (n N : ℕ) (HI : IntA N (sy_ok (pw n)) (sy_sl (pw n)) (sy_nr (pw n))) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧ (∀ i k, ∃ q : ℚ, v i k = q) ∧
      ∃ f : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), {y : A // y ^ (n + 1) = 0} → Def L v,
        (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (f A L)) ∧
        ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (y : {y : A // y ^ (n + 1) = 0}),
          dmap φ hφ v (f A LA y) = f B LB (powMap (n + 1) φ y) := by
  obtain ⟨V, fV, v, h1, h2, h3, h4, f, f1, f2⟩ := germ (pw n) (pw_only n) N HI
  refine ⟨V, fV, v, h1, h2, h3, h4, fun A _ _ L y => f A L (pwSp n L y), fun A _ _ L => (f1 A L).comp (pwSp_bij n), fun A B _ _ _ _ LA LB φ hφ y => ?_⟩
  refine (f2 A B LA LB φ hφ _).trans (congrArg _ (Subtype.ext (funext fun j => ?_)))
  show φ (y.1 ^ (j.val + 1)) = (φ y.1) ^ (j.val + 1)
  rw [map_pow]

end PT4.LocSb
