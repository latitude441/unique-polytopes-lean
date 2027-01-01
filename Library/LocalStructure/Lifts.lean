/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.Reduction
public import Library.LocalStructure.IntegerPoints
public import Library.LocalStructure.Incidences

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
IntA IS TRUE. For every step system E with E.Ok, every solution x0 near the given numbers, every N and every A: each A-realization of the polytope of E at x0 is equivalent to one with planar data over A whose integer points are the real ones (`IntA` of `Library/LocalStructure/IntegerFaces.lean`). `intG` is the same for every weak system of the engine.
HAND PROOF. (1) `liftS` of `Library/LocalStructure/Incidences.lean` gives vectors W v over A with residue gvec v and forms of all valid cells with residue T(cell). (2) `redA` of `Library/LocalStructure/Reduction.lean` gives a matrix M with residue 1 and planar points a t, b r over A; the hypotheses on real sides are side_np, side_nd.
(3) The caps of the layout with the rims D, X, D', X', L1, L2, L3 satisfy the hypothesis of `integer_pointsA` of `Library/LocalStructure/IntegerPoints.lean`: the vector M W c of a cap c is the pair f = (w0, w1, w2), g = (0, w3, w4); its residue is not 0 because the coefficient of x^2 is positive. So the integer points are p + k u + k^2 w in each plane, with residues (0,0), (1,0), (0,1).
(4) `aff_solveA`: the affine map x -> p + x1 u + x2 w has a determinant with residue 1, so it is a bijection of A × A; its residue is the identity. Let a'' t, b'' r be the inverse images of a t, b r: a'' is (k, k^2) at the integer columns, b'' r = (r, r^2) in all rows.
(5) T(aff x, aff y)(w) = T(x, y)(H w) for one matrix H with residue 1. Y v = H M W v has residue gvec v and is killed by the forms (1, a'' t, b'' r) at all incidences. (6) P Y v = (P H M Q)(k v X0 v), k v > 0 real, and P H M Q is invertible (its residue is P Q = 1). So P Y is equivalent to X0.
(7) `areal_eqv`: a family equivalent to an A-realization, whose residues are positive multiples of the (1, q v), is an A-realization: compose the facet forms with g.
FIDELITY. `IntG`, `IntA`, `IntD` are the definitions of `Library/LocalStructure/IntegerFaces.lean`, word for word. The hypotheses are only E.Ok, E.Sl, E.Nr of the step system (`Library/LocalStructure/Helpers.lean`); A is any Loc A. All A-realizations are covered (AReal: near v0, as in `Library/LocalStructure/TestRings.lean`).

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
For each good step system, each real solution near the given numbers, each N and each test ring A, the statement IntA of `Library/LocalStructure/IntegerFaces.lean` holds (`intA`): each A-realization is equivalent to one with planar data over A whose integer points are the real ones.
-/

/-! # Local structure: lifts

An extract: this file holds only the declarations that the theorems of this repository use. -/

open scoped Matrix
open Module PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo PT4.Nil
namespace PT4.LocSch

section

variable {A : Type} [CommRing A] [Algebra ℝ A] {L : Loc A}
/-! ## Affine maps over A with residue 1 -/

/-- residues (0,0), (1,0), (0,1) -/
def Res1 (L : Loc A) (px py ux uy wx wy : A) : Prop := L.π px = 0 ∧ L.π py = 0 ∧ L.π ux = 1 ∧ L.π uy = 0 ∧ L.π wx = 0 ∧ L.π wy = 1

theorem aff_solveA {px py ux uy wx wy : A} (h : Res1 L px py ux uy wx wy) (y : A × A) : ∃ x : A × A, (y.1 = px + x.1 * ux + x.2 * wx ∧ y.2 = py + x.1 * uy + x.2 * wy) ∧ (L.π x.1 = L.π y.1 ∧ L.π x.2 = L.π y.2) ∧
    ∀ z : A × A, y.1 = px + z.1 * ux + z.2 * wx → y.2 = py + z.1 * uy + z.2 * wy → x = z := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have u : IsUnit (ux * wy - uy * wx) := L.unit (by rw [map_sub, map_mul, map_mul, h3, h4, h5, h6]; norm_num)
  obtain ⟨i, hi⟩ : ∃ i, i * (ux * wy - uy * wx) = 1 := ⟨Ring.inverse _, Ring.inverse_mul_cancel _ u⟩
  have e1 : y.1 = px + (i * (wy * (y.1 - px) - wx * (y.2 - py))) * ux + (i * (-uy * (y.1 - px) + ux * (y.2 - py))) * wx := by linear_combination -(y.1 - px) * hi
  have e2 : y.2 = py + (i * (wy * (y.1 - px) - wx * (y.2 - py))) * uy + (i * (-uy * (y.1 - px) + ux * (y.2 - py))) * wy := by linear_combination -(y.2 - py) * hi
  refine ⟨(i * (wy * (y.1 - px) - wx * (y.2 - py)), i * (-uy * (y.1 - px) + ux * (y.2 - py))), ⟨e1, e2⟩, ?_, fun z k1 k2 => ?_⟩
  · have f1 := congrArg L.π e1; have f2 := congrArg L.π e2
    rw [map_add, map_add, map_mul _ _ ux, map_mul _ _ wx, h1, h3, h5] at f1
    rw [map_add, map_add, map_mul _ _ uy, map_mul _ _ wy, h2, h4, h6] at f2
    exact ⟨by linear_combination -f1, by linear_combination -f2⟩
  · refine Prod.ext ?_ ?_
    · show i * (wy * (y.1 - px) - wx * (y.2 - py)) = z.1
      rw [k1, k2]; linear_combination z.1 * hi
    · show i * (-uy * (y.1 - px) + ux * (y.2 - py)) = z.2
      rw [k1, k2]; linear_combination z.2 * hi

/-- the matrix of two affine maps on the coordinates (1, x, x2, z, z2) -/
def Hm (px py ux uy wx wy qx qy ux' uy' wx' wy' : A) : Matrix (Fin 5) (Fin 5) A :=
  !![1, px, py, qx, qy; 0, ux, uy, 0, 0; 0, wx, wy, 0, 0; 0, 0, 0, ux', uy'; 0, 0, 0, wx', wy']

theorem Hm_res {px py ux uy wx wy qx qy ux' uy' wx' wy' : A} (h : Res1 L px py ux uy wx wy) (h' : Res1 L qx qy ux' uy' wx' wy') : (Hm px py ux uy wx wy qx qy ux' uy' wx' wy').map L.π = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := h'
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Hm, Matrix.one_apply, *]

theorem Hm_dot {px py ux uy wx wy qx qy ux' uy' wx' wy' : A} {a a'' b b'' : A × A} (ha : a.1 = px + a''.1 * ux + a''.2 * wx ∧ a.2 = py + a''.1 * uy + a''.2 * wy)
    (hb : b.1 = qx + b''.1 * ux' + b''.2 * wx' ∧ b.2 = qy + b''.1 * uy' + b''.2 * wy') (x : Fin 5 → A) : tP a'' b'' ⬝ᵥ (Hm px py ux uy wx wy qx qy ux' uy' wx' wy' *ᵥ x) = tP a b ⬝ᵥ x := by
  rw [tP_dot, tP_dot, ha.1, ha.2, hb.1, hb.2]
  simp [Hm, Matrix.mulVec, dotProduct, Fin.sum_univ_five]
  ring

/-! ## Equivalence -/

/-- a family equivalent to an A-realization, with the right residues, is an A-realization -/
theorem areal_eqv {V : Type} {d : ℕ} {q : V → Fin d → ℝ} {Y X0 : V → Fin (d + 1) → A} (h : AReal L q X0) (hr : ∀ i, ∃ ρ : ℝ, 0 < ρ ∧ L.pv (Y i) = ρ • hz (q i)) (e : Eqv L Y X0) : AReal L q Y := by
  obtain ⟨g, u, hu⟩ := e
  refine ⟨hr, fun Z hZ => ?_⟩
  obtain ⟨α, h1, h2, h3⟩ := h.fac Z hZ
  have key : ∀ x, (fun j => α ⬝ᵥ g (Pi.single j 1)) ⬝ᵥ x = α ⬝ᵥ g x := by
    intro x
    have ex : x = ∑ j, x j • (Pi.single j (1 : A) : Fin (d + 1) → A) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [ex, map_sum]
    rw [dotProduct_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, dotProduct_smul, smul_eq_mul, mul_comm]
  have val : ∀ i, ∃ r : ℝ, 0 < r ∧ L.pv (fun j => α ⬝ᵥ g (Pi.single j 1)) ⬝ᵥ hz (q i) = r * (L.pv α ⬝ᵥ hz (q i)) := by
    intro i
    obtain ⟨ρ, r0, r1⟩ := hr i
    obtain ⟨σ, s0, s1⟩ := h.res i
    have a : L.π ((fun j => α ⬝ᵥ g (Pi.single j 1)) ⬝ᵥ Y i) = ρ * (L.pv (fun j => α ⬝ᵥ g (Pi.single j 1)) ⬝ᵥ hz (q i)) := by rw [pv_dot, r1, dotProduct_smul, smul_eq_mul]
    have b : L.π (α ⬝ᵥ g (Y i)) = L.π (u i) * (σ * (L.pv α ⬝ᵥ hz (q i))) := by rw [(hu i).2, dotProduct_smul, smul_eq_mul, map_mul, pv_dot, s1, dotProduct_smul, smul_eq_mul]
    rw [key, b] at a
    refine ⟨ρ⁻¹ * (L.π (u i) * σ), mul_pos (inv_pos.2 r0) (mul_pos (hu i).1 s0), ?_⟩
    apply mul_left_cancel₀ r0.ne'
    rw [← a]
    have := r0.ne'
    field_simp
  refine ⟨fun j => α ⬝ᵥ g (Pi.single j 1), fun i => ?_, fun i => ?_, fun i hi => ?_⟩
  · obtain ⟨r, r0, e⟩ := val i
    rw [e]; exact mul_nonneg r0.le (h1 i)
  · obtain ⟨r, r0, e⟩ := val i
    rw [e, mul_eq_zero, or_iff_right r0.ne']; exact h2 i
  · rw [key, (hu i).2, dotProduct_smul, h3 i hi, smul_zero]

/-- the linear isomorphism of an invertible matrix -/
noncomputable def glm {n : ℕ} (N : Matrix (Fin n) (Fin n) A) (h : IsUnit N.det) : (Fin n → A) ≃ₗ[A] (Fin n → A) :=
  LinearEquiv.ofLinear (Matrix.mulVecLin N) (Matrix.mulVecLin N⁻¹)
    (by refine LinearMap.ext fun x => ?_; simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec, LinearMap.id_apply])
    (by refine LinearMap.ext fun x => ?_; simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ h, Matrix.one_mulVec, LinearMap.id_apply])

theorem glm_apply {n : ℕ} (N : Matrix (Fin n) (Fin n) A) (h : IsUnit N.det) (x : Fin n → A) : glm N h x = N *ᵥ x := rfl

section

variable {ι : Type} [Finite ι] {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → Ell}
omit [Finite ι] in
/-- a list of integer cells in the rim of a cap gives a cap over A -/
theorem capA_of (hA : Sys0 N1 M1 X C) {a : ZMod (nn N1 X) → A × A} {b : ZMod (mm M1) → A × A} {Y : Vtx ι N1 M1 X → Fin 5 → A} (hY : ∀ v, L.pv (Y v) = vec N1 M1 X C v)
    (hv : ∀ t r, ok N1 M1 X C t r → ∀ v, Inc N1 M1 X C t r v → tP (a t) (b r) ⬝ᵥ Y v = 0) {R : List (ℤ × ℤ)}
    (hR : ∀ a b : ℤ, (a, b) ∈ R → 0 ≤ a ∧ a ≤ N1 + 100 ∧ 0 ≤ b ∧ b ≤ M1 + 100) (h : HasRim N1 M1 X C R) :
    CapA L (fun k => (a (puIota N1 X k)).1) (fun k => (a (puIota N1 X k)).2) (fun k => (b (puIota' M1 k)).1) (fun k => (b (puIota' M1 k)).2) R := by
  obtain ⟨c, hc⟩ := puLayOf (layout0 hA) hR h
  refine ⟨(Y (.inr (.inr c)) 0, Y (.inr (.inr c)) 1, Y (.inr (.inr c)) 2), (0, Y (.inr (.inr c)) 3, Y (.inr (.inr c)) 4), fun p hp => ?_, fun hz => ?_⟩
  · have := hv _ _ (hc p hp).1 (.inr (.inr c)) (hc p hp).2
    rw [tP_dot] at this
    simp only [afA]
    linear_combination this
  · have e : L.π (Y (.inr (.inr c)) 2) = (cap N1 M1 X C c).la := by
      have := congrFun (hY (.inr (.inr c))) 2
      exact this
    exact (cap_pos hA c).1.ne' (e.symm.trans hz.2.1)

/-- PLANAR DATA FOR EACH A-REALIZATION -/
theorem planar_data (hA : Sys0 N1 M1 X C) (X0 : Vtx ι N1 M1 X → Fin 5 → A) (h : AReal L (Qc N1 M1 X.card X C rfl) X0) :
    ∃ (a : ZMod (nn N1 X) → A × A) (Y : Vtx ι N1 M1 X → Fin 5 → A), (∀ t, L.π (a t).1 = col N1 X t.val) ∧ (∀ t, L.π (a t).2 = col N1 X t.val ^ 2) ∧ (∀ t, ∀ k : ℕ, col N1 X t.val = k → a t = ptA (k : A)) ∧
      (∀ v, L.pv (Y v) = vec N1 M1 X C v) ∧ (∀ t r v, ok N1 M1 X C t r → Inc N1 M1 X C t r v → tP (a t) (ptA (r.val : A)) ⬝ᵥ Y v = 0) ∧
      Eqv L (fun v => (Pm (thC hA rfl)).map (algebraMap ℝ A) *ᵥ Y v) X0 := by
  have La := layout0 hA
  have hn : 4 ≤ nn N1 X := by simp only [nn]; omega
  have hm : 4 ≤ mm M1 := by simp only [mm]; omega
  obtain ⟨W, k, FA, hW, W0, F0, Fz⟩ := liftS hA X0 h
  have S : SideA L (fun t => vec N1 M1 X C (.inl t)) (fun r => vec N1 M1 X C (.inr (.inl r))) (fun c => vec N1 M1 X C (.inr (.inr c)))
      (fun t r => TL (pt (col N1 X t.val)) (pt (r.val : ℝ))) (ok N1 M1 X C) (rim N1 M1 X C) (fun t => W (.inl t)) (fun r => W (.inr (.inl r))) (fun c => W (.inr (.inr c))) FA :=
    { rv := fun i => W0 _
      ru := fun j => W0 _
      rw := fun c => W0 _
      rF := fun t r o x => F0 t r o x
      zv := fun t r o i hi => Fz t r o (.inl i) hi
      zu := fun t r o j hj => Fz t r o (.inr (.inl j)) hj
      zw := fun t r o c hc => Fz t r o (.inr (.inr c)) hc }
  obtain ⟨M, a, b, Mr, ar, br, hF⟩ := redA hn hm (side_real hA) (side_real' hA) S (p := fun t => pt (col N1 X t.val)) (q := fun r => pt (r.val : ℝ)) (fun t r x => rfl)
    (fun i => ⟨rfl, rfl⟩) (fun j => ⟨rfl, rfl⟩) (fun i => side_two _) (fun j => side_two _)
    (i0 := ((nn N1 X - 1 : ℕ) : ZMod (nn N1 X))) (j0 := ((mm M1 - 1 : ℕ) : ZMod (mm M1)))
    (fun i k hi hk hik => side_np (inc_col hA) (by omega) i k hi hk hik) (fun i k hi hk hik => side_np inc_row (by omega) i k hi hk hik)
    (fun t => side_nd (inc_col hA) (by omega) t) (fun t => side_nd inc_row (by omega) t)
  let Y1 : Vtx ι N1 M1 X → Fin 5 → A := fun v => M *ᵥ W v
  have Y1r : ∀ v, L.pv (Y1 v) = vec N1 M1 X C v := fun v => by
    show L.pv (M *ᵥ W v) = _
    rw [pv_mulVecA, Mr, Matrix.one_mulVec, W0]
  have Y1z : ∀ t r, ok N1 M1 X C t r → ∀ v, Inc N1 M1 X C t r v → tP (a t) (b r) ⬝ᵥ Y1 v = 0 := by
    intro t r o v hv
    obtain ⟨c, c1, e⟩ := hF t r o
    have z := Fz t r o v hv
    rw [e, smul_dotProduct, ← Matrix.dotProduct_mulVec, smul_eq_mul] at z
    exact (L.unit (by rw [c1]; exact one_ne_zero)).mul_right_eq_zero.1 z
  -- the integer points
  have cap : ∀ {R : List (ℤ × ℤ)}, (∀ a b : ℤ, (a, b) ∈ R → 0 ≤ a ∧ a ≤ N1 + 100 ∧ 0 ≤ b ∧ b ≤ M1 + 100) → HasRim N1 M1 X C R →
      CapA L (fun k => (a (puIota N1 X k)).1) (fun k => (a (puIota N1 X k)).2) (fun k => (b (puIota' M1 k)).1) (fun k => (b (puIota' M1 k)).2) R := fun hR hr => capA_of hA Y1r Y1z hR hr
  obtain ⟨⟨px, py, ux, uy, wx, wy, r1, eA⟩, ⟨qx, qy, ux', uy', wx', wy', r2, eB⟩⟩ := integer_pointsA (L := L) (N := (N1 : ℤ) + 100) (M := (M1 : ℤ) + 100) (by omega) (by omega)
    (X := fun k => (a (puIota N1 X k)).1) (Y := fun k => (a (puIota N1 X k)).2) (X' := fun k => (b (puIota' M1 k)).1) (Y' := fun k => (b (puIota' M1 k)).2)
    (fun k k0 k1 => by
      have e := ar (puIota N1 X k)
      rw [puIotaCol La k0 k1] at e
      exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)
    (fun k k0 k1 => by
      have e := br (puIota' M1 k)
      rw [puIota'Val k0 k1] at e
      exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)
    (fun i h1 h2 => by
      obtain ⟨j, j1, j2, hr⟩ := La.capD i h1 h2
      exact ⟨j, j1, j2, cap (fun a b hab => by simp only [Int.rimD, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun i h1 h2 => by
      obtain ⟨j, j1, j2, hr⟩ := La.capX i h1 h2
      exact ⟨j, j1, j2, cap (fun a b hab => by simp only [Int.rimX, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun j h1 h2 => by
      obtain ⟨i, i1, i2, hr⟩ := La.capD' j h1 h2
      exact ⟨i, i1, i2, cap (fun a b hab => by simp only [Int.rimD', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun j h1 h2 => by
      obtain ⟨i, i1, i2, hr⟩ := La.capX' j h1 h2
      exact ⟨i, i1, i2, cap (fun a b hab => by simp only [Int.rimX', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (c := (N1 : ℤ) + 40) (d := (N1 : ℤ) + 48) (c' := (M1 : ℤ) + 45) (c1 := (N1 : ℤ) + 47) (c1' := (M1 : ℤ) + 56)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (cap (fun a b hab => by simp only [Int.rimL1, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) La.capL1)
    (cap (fun a b hab => by simp only [Int.rimL2, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) La.capL2)
    (cap (fun a b hab => by simp only [Int.rimL3, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) La.capL3)
  choose a' ha' ra' ua' using fun t => aff_solveA r1 (a t)
  choose b' hb' rb' ub' using fun r => aff_solveA r2 (b r)
  have bE : ∀ r : ZMod (mm M1), b' r = ptA (r.val : A) := by
    intro r
    have lt := ZMod.val_lt r
    have e := eB (r.val : ℤ) (by positivity) (by simp only [mm] at lt; omega)
    have er : puIota' M1 (r.val : ℤ) = r := by
      show (((r.val : ℤ).toNat : ℕ) : ZMod (mm M1)) = r
      rw [Int.toNat_natCast]; exact ZMod.natCast_zmod_val r
    simp only [ParA, er, Int.cast_natCast] at e
    exact ub' r (ptA (r.val : A)) e.1 e.2
  have aE : ∀ t, ∀ k : ℕ, col N1 X t.val = k → a' t = ptA (k : A) := by
    intro t k hk
    have k1 : k ≤ N1 + 100 := by
      rcases La.mem t.val (ZMod.val_lt t) with hX | ⟨k', hk', e'⟩
      · exact absurd hk (fun e => (hA.hX _ hX).2.2 k (by exact_mod_cast e))
      · rw [hk] at e'; have : k = k' := by exact_mod_cast e'
        omega
    have et : puIota N1 X (k : ℤ) = t := by
      have q := puIotaCol La (k := (k : ℤ)) (by positivity) (by exact_mod_cast k1)
      refine ZMod.val_injective _ (puColInj La (ZMod.val_lt _) (ZMod.val_lt t) ?_)
      rw [q, hk]; simp
    have e := eA (k : ℤ) (by positivity) (by exact_mod_cast k1)
    simp only [ParA, et, Int.cast_natCast] at e
    exact ua' t (ptA (k : A)) e.1 e.2
  let H := Hm px py ux uy wx wy qx qy ux' uy' wx' wy'
  have Hr : H.map L.π = 1 := Hm_res r1 r2
  refine ⟨a', fun v => H *ᵥ Y1 v, fun t => ?_, fun t => ?_, aE, fun v => ?_, fun t r v o hv => ?_, ?_⟩
  · rw [(ra' t).1]; exact congrArg Prod.fst (ar t)
  · rw [(ra' t).2]; exact congrArg Prod.snd (ar t)
  · rw [pv_mulVecA, Hr, Matrix.one_mulVec, Y1r]
  · rw [← bE, Hm_dot (ha' t) (hb' r)]; exact Y1z t r o v hv
  · let P := (Pm (thC hA rfl)).map (algebraMap ℝ A)
    let Q := (Qm (thC hA rfl)).map (algebraMap ℝ A)
    have PQA : P * Q = 1 := by show (Pm _).map _ * (Qm _).map _ = 1; rw [← Matrix.map_mul, PQ, Matrix.map_one _ (map_zero _) (map_one _)]
    let Nm := P * H * M * Q
    have Nu : IsUnit Nm.det := by
      have h1 : IsUnit H.det := det_unit L _ (by rw [Hr, Matrix.det_one]; exact one_ne_zero)
      have h2 : IsUnit M.det := det_unit L _ (by rw [Mr, Matrix.det_one]; exact one_ne_zero)
      have h3 : P.det * Q.det = 1 := by rw [← Matrix.det_mul, PQA, Matrix.det_one]
      have : Nm.det = H.det * M.det := by
        show (P * H * M * Q).det = _
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]; linear_combination (H.det * M.det) * h3
      rw [this]; exact h1.mul h2
    refine ⟨(glm Nm Nu).symm, fun v => algebraMap ℝ A (k v), fun v => ⟨by rw [AlgHom.commutes]; exact (hW v).1, ?_⟩⟩
    rw [LinearEquiv.symm_apply_eq, map_smul, glm_apply]
    show P *ᵥ (H *ᵥ (M *ᵥ W v)) = _
    rw [(hW v).2]
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    congr 2
    simp only [Nm, Q, Matrix.mul_assoc]

/-- INTG: THE INTERFACE FOR EVERY WEAK SYSTEM OF THE ENGINE -/
theorem intG {c : ℕ} (hA : Sys0 N1 M1 X C) (h : X.card = c) (L : Loc A) : IntG hA h L := by
  subst h
  intro X0 h0
  obtain ⟨a, Y, h1, h2, h3, h4, h5, h6⟩ := planar_data hA X0 h0
  have o : ∀ t r, okc N1 M1 X.card X C t r ↔ ok N1 M1 X C t r := fun t r => forall_congr' fun κ => by rw [EE_cap]; exact Iff.rfl
  have ic : ∀ t r i, Incc N1 M1 X.card X C t r i ↔ Inc N1 M1 X C t r i := by
    rintro t r (i | j | κ)
    · exact Iff.rfl
    · exact Iff.rfl
    · show (EE N1 M1 X.card X C κ).F _ _ = 0 ↔ _
      rw [EE_cap]; exact Iff.rfl
  refine ⟨a, Y, ⟨h1, h2, h3, fun v => by rw [gv_vec]; exact h4 v, fun t r v hh hi => h5 t r v ((o t r).1 hh) ((ic t r v).1 hi)⟩, areal_eqv h0 (fun v => ?_) h6, h6⟩
  obtain ⟨ρ, hρ⟩ := chartP (ι := ι) hA
  refine ⟨ρ v, (hρ v).1, ?_⟩
  show L.pv ((Pm (thC hA rfl)).map (algebraMap ℝ A) *ᵥ Y v) = _
  rw [pv_mulVec, h4]; exact (hρ v).2.1

end

end

section

variable {I K R : Type} [Fintype I] [Fintype K] [Fintype R] [DecidableEq I] [DecidableEq K] {E : ES I K R} {x0 : I → ℝ}
/-- INTA IS TRUE for every step system, every N and every A -/
theorem intA (N : ℕ) (h : E.Ok) (h0 : E.Sl x0) (n0 : E.Nr x0) : IntA N h h0 n0 := fun _ _ _ L => intG _ _ L

end

end PT4.LocSch
