/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.Polytopes
public import UniquePolytopes.Remarks.ProductOfNodes
public import Library.LocalSystems.ClassOfVectors
public import Library.LocalSystems.ProjectiveClasses

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Near P(a,b) the solutions of the incidence equations are exactly the product of the ab nodes

SOURCE. Proposition `prop:pabgerm` of the second version of the paper: the complex solutions of the normalized system of P(a,b) near p are exactly a product of ab plane curves with a node at 0, their dimension at p is ab, and the flexes modulo the trivial flexes have dimension 2ab.

HAND PROOF. Let A be a commutative ℝ-algebra with a homomorphism to ℝ (the residue) such that each element with a residue that is not 0 is a unit. An A-realization of P(a,b) consists of vectors over A for the vertices, with the vertices as residues up to positive factors, such that each facet has a linear
form over A that is 0 at its vectors and has the form of the facet as its residue. Two of them are in one class if they differ by a linear bijection and by factors with positive residues. We write the vectors as functions f(x) + g(z) with polynomials f, g of degree at most 2 (coefficients e_0 + e_1 x + e_2 x^2 + e_3 z + e_4 z^2).

(1) The grid (`int_data`). The caps of the fixed part of the polytope force that, after a linear bijection with the identity as residue, the forms of the open cells are units times the evaluations at the integer cells. This is the argument for the completion theorem over A (`redA`, `integer_pointsA`): it uses no sign and no condition on W_1, W_2.
(2) The constant vectors (`const_mult`). Each vertex other than the W_1, W_2 of the copies is determined over ℝ up to a factor by the open cells on it. So its vector over A is a unit times the real function (`mulA`).
(3) The points (`edge_param`). The facet at a point s = (k + τ, l) of a copy contains v_k, u_(l-1), u_l. A form over A that is 0 at these three real functions and has a multiple of the evaluation at s as its residue is a unit times the evaluation at (k + τ + δ, l) for a number δ with residue 0. On the facets at s_4, .., s_7 there is also
one of the real functions R_1, .., R_4, and its values at the two ends of the grid edge are different, so δ = 0 there. Let x, h, y be the numbers δ for s_1, s_2, s_3.
(4) The two caps (`one_eq`, `two_eq'`). The vector of W_1 is 0 at the moved points s_1, s_2, s_3 and at s_4, s_5, and its coefficient at x^2 is a unit. Linear algebra gives 3x + 90h + 9y - 40xh - 10xy = 0, and the vector is a unit times p1(x,y). The vector of W_2 is 0 at the moved points s_1, s_2, s_3 and at s_6, s_7. This gives
(28 - 20y)x^2 - 36xy + (135 - 150x)y^2 = 0, and the vector is a unit times p2(x,y).
(5) So each class contains one of the families `XA t` with t = (x_c, y_c) for the ab copies c, where the residues of t are 0 and each pair solves the cubic (`surj`). Conversely each such t gives an A-realization (`areal_XA`): h exists since 90 - 40x is a unit; the facets at the points have the moved evaluations as forms (`five_kill`);
a facet without a W_1, W_2 keeps its real form; each other facet has four vertices with independent residues, so there is a form over A (`form_four`). Different t give different classes (`eqv_inj`): a linear bijection that respects the real functions v_0, .., v_3, u_0, .., u_3 up to units is a unit times the identity, and p1(x,y), p2(x,y) determine
(x,y) up to units (`p_inj`).
(6) These bijections are natural in A. The classes are also, naturally, the solutions of each normalized system with the residue p. By `iso_norm` the normalized system at p and the ab cubics at 0 are locally isomorphic (`locIso_cubs`). The other theorems follow from this: `germ_nodes` is the case of complex solutions; `lin_nsys` the case of the dual
numbers, where each point ε t solves the cubics because these have no terms of degree 0 or 1; `flexes_exact` compares the normalized flexes with all flexes; for `dim_nsys` the local rings are isomorphic, and the ring of the cubics has dimension ab: at least 2ab - ab by Krull, and at most ab since modulo the ab elements y_c its maximal ideal is the only prime ideal.

FIDELITY. See the comments at the theorems `locIso_cubs`, `germ_nodes`, `dim_nsys`, `lin_nsys`, `flexes_exact`.
-/

open scoped Matrix
open Module PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo PT4.Nil PT4.LocSch
namespace UniquePolytopes.Germ

section
variable {A : Type} [CommRing A] [Algebra ℝ A] {L : Loc A} {ι : Type} {N1 M1 : ℕ} {C : ι → Ell} {K : ι → Prop}

theorem inc_col (hA : PT4.Acn.Sys N1 M1 ∅ C K) : Inc1 (nn N1 ∅) (col N1 ∅) := fun a b h h' => (PT4.Acn.layout hA).mono a b h h'

theorem side_real (hA : PT4.Acn.Sys N1 M1 ∅ C K) : Side (fun t => vec N1 M1 ∅ C (.inl t)) (fun r => vec N1 M1 ∅ C (.inr (.inl r))) (fun c => vec N1 M1 ∅ C (.inr (.inr c)))
    (fun t r => TL (pt (col N1 ∅ t.val)) (pt (r.val : ℝ))) (ok N1 M1 ∅ C) (rim N1 M1 ∅ C) where
  fv := fun _ _ o i => PT4.Acn.form_val hA o (.inl i)
  fu := fun _ _ o j => PT4.Acn.form_val hA o (.inr (.inl j))
  fw := fun _ _ o c => PT4.Acn.form_val hA o (.inr (.inr c))
  off := (PT4.Acn.layout hA).off
  row := (PT4.Acn.layout hA).row
  dom := (PT4.Acn.layout hA).dom

theorem side_real' (hA : PT4.Acn.Sys N1 M1 ∅ C K) : Side (fun r => vec N1 M1 ∅ C (.inr (.inl r))) (fun t => vec N1 M1 ∅ C (.inl t)) (fun c => vec N1 M1 ∅ C (.inr (.inr c)))
    (fun r t => TL (pt (col N1 ∅ t.val)) (pt (r.val : ℝ))) (fun r t => ok N1 M1 ∅ C t r) (fun c r t => rim N1 M1 ∅ C c t r) where
  fv := fun _ _ o j => PT4.Acn.form_val hA o (.inr (.inl j))
  fu := fun _ _ o i => PT4.Acn.form_val hA o (.inl i)
  fw := fun _ _ o c => PT4.Acn.form_val hA o (.inr (.inr c))
  off := fun c => by obtain ⟨t, r, o, k⟩ := (PT4.Acn.layout hA).off c; exact ⟨r, t, o, k⟩
  row := (PT4.Acn.layout hA).colu
  dom := (PT4.Acn.layout hA).dom'

theorem capA_of (hA : PT4.Acn.Sys N1 M1 ∅ C K) {a : ZMod (nn N1 ∅) → A × A} {b : ZMod (mm M1) → A × A} {Y : Vtx ι N1 M1 ∅ → Fin 5 → A} (hY : ∀ v, L.pv (Y v) = vec N1 M1 ∅ C v)
    (hv : ∀ t r, ok N1 M1 ∅ C t r → ∀ v, Inc N1 M1 ∅ C t r v → tP (a t) (b r) ⬝ᵥ Y v = 0) {R : List (ℤ × ℤ)}
    (hR : ∀ a b : ℤ, (a, b) ∈ R → 0 ≤ a ∧ a ≤ (N1 : ℤ) + 100 ∧ 0 ≤ b ∧ b ≤ (M1 : ℤ) + 100) (h : HasRim N1 M1 ∅ C R) :
    CapA L (fun k => (a (PT4.Acn.ia N1 k)).1) (fun k => (a (PT4.Acn.ia N1 k)).2) (fun k => (b (PT4.Acn.ib M1 k)).1) (fun k => (b (PT4.Acn.ib M1 k)).2) R := by
  obtain ⟨c, hc⟩ := PT4.Acn.lay_of hA hR h
  refine ⟨(Y (.inr (.inr c)) 0, Y (.inr (.inr c)) 1, Y (.inr (.inr c)) 2), (0, Y (.inr (.inr c)) 3, Y (.inr (.inr c)) 4), fun p hp => ?_, fun hz => ?_⟩
  · have := hv _ _ (hc p hp).1 (.inr (.inr c)) (hc p hp).2
    rw [tP_dot] at this
    simp only [afA]
    linear_combination this
  · have e : L.π (Y (.inr (.inr c)) 2) = (cap N1 M1 ∅ C c).la := congrFun (hY (.inr (.inr c))) 2
    exact (PT4.Acn.cap_pos hA c).1.ne' (e.symm.trans hz.2.1)

/-- THE GRID IS FIXED OVER A. Vectors over A with the residues of the functions of the vertices, and forms over A of the open cells with the residues of the evaluations that keep the incidences: after a linear map with residue 1 the forms of the open cells
are the evaluations at the cells. HAND PROOF. As for `planar_data`; the two caps W_1, W_2 of a copy need not have disjoint holes and need not be known from the rim, because these conditions are not used. -/
theorem int_data (hA : PT4.Acn.Sys N1 M1 ∅ C K) (W : Vtx ι N1 M1 ∅ → Fin 5 → A) (FA : ZMod (nn N1 ∅) → ZMod (mm M1) → Fin 5 → A) (W0 : ∀ v, L.pv (W v) = vec N1 M1 ∅ C v)
    (F0 : ∀ t r, ok N1 M1 ∅ C t r → ∀ x, T (pt (col N1 ∅ t.val)) (pt (r.val : ℝ)) x = L.pv (FA t r) ⬝ᵥ x) (Fz : ∀ t r, ok N1 M1 ∅ C t r → ∀ v, Inc N1 M1 ∅ C t r v → FA t r ⬝ᵥ W v = 0) :
    ∃ N : Matrix (Fin 5) (Fin 5) A, N.map L.π = 1 ∧ ∀ t r, ok N1 M1 ∅ C t r → ∀ v, Inc N1 M1 ∅ C t r v → tP (ptA (t.val : A)) (ptA (r.val : A)) ⬝ᵥ (N *ᵥ W v) = 0 := by
  have La := PT4.Acn.layout hA
  have hn : 4 ≤ nn N1 ∅ := by simp only [nn]; omega
  have hm : 4 ≤ mm M1 := by simp only [mm]; omega
  have S : SideA L (fun t => vec N1 M1 ∅ C (.inl t)) (fun r => vec N1 M1 ∅ C (.inr (.inl r))) (fun c => vec N1 M1 ∅ C (.inr (.inr c)))
      (fun t r => TL (pt (col N1 ∅ t.val)) (pt (r.val : ℝ))) (ok N1 M1 ∅ C) (rim N1 M1 ∅ C) (fun t => W (.inl t)) (fun r => W (.inr (.inl r))) (fun c => W (.inr (.inr c))) FA :=
    { rv := fun i => W0 _
      ru := fun j => W0 _
      rw := fun c => W0 _
      rF := fun t r o x => F0 t r o x
      zv := fun t r o i hi => Fz t r o (.inl i) hi
      zu := fun t r o j hj => Fz t r o (.inr (.inl j)) hj
      zw := fun t r o c hc => Fz t r o (.inr (.inr c)) hc }
  obtain ⟨M, a, b, Mr, ar, br, hF⟩ := redA hn hm (side_real hA) (side_real' hA) S (p := fun t => pt (col N1 ∅ t.val)) (q := fun r => pt (r.val : ℝ)) (fun t r x => rfl)
    (fun i => ⟨rfl, rfl⟩) (fun j => ⟨rfl, rfl⟩) (fun i => side_two _) (fun j => side_two _)
    (i0 := ((nn N1 ∅ - 1 : ℕ) : ZMod (nn N1 ∅))) (j0 := ((mm M1 - 1 : ℕ) : ZMod (mm M1)))
    (fun i k hi hk hik => side_np (inc_col hA) (by omega) i k hi hk hik) (fun i k hi hk hik => side_np inc_row (by omega) i k hi hk hik)
    (fun t => side_nd (inc_col hA) (by omega) t) (fun t => side_nd inc_row (by omega) t)
  let Y1 : Vtx ι N1 M1 ∅ → Fin 5 → A := fun v => M *ᵥ W v
  have Y1r : ∀ v, L.pv (Y1 v) = vec N1 M1 ∅ C v := fun v => by
    show L.pv (M *ᵥ W v) = _
    rw [pv_mulVecA, Mr, Matrix.one_mulVec, W0]
  have Y1z : ∀ t r, ok N1 M1 ∅ C t r → ∀ v, Inc N1 M1 ∅ C t r v → tP (a t) (b r) ⬝ᵥ Y1 v = 0 := by
    intro t r o v hv
    obtain ⟨c, c1, e⟩ := hF t r o
    have z := Fz t r o v hv
    rw [e, smul_dotProduct, ← Matrix.dotProduct_mulVec, smul_eq_mul] at z
    exact (L.unit (by rw [c1]; exact one_ne_zero)).mul_right_eq_zero.1 z
  have cap : ∀ {R : List (ℤ × ℤ)}, (∀ a b : ℤ, (a, b) ∈ R → 0 ≤ a ∧ a ≤ (N1 : ℤ) + 100 ∧ 0 ≤ b ∧ b ≤ (M1 : ℤ) + 100) → HasRim N1 M1 ∅ C R →
      CapA L (fun k => (a (PT4.Acn.ia N1 k)).1) (fun k => (a (PT4.Acn.ia N1 k)).2) (fun k => (b (PT4.Acn.ib M1 k)).1) (fun k => (b (PT4.Acn.ib M1 k)).2) R := fun hR hr => capA_of hA Y1r Y1z hR hr
  obtain ⟨⟨px, py, ux, uy, wx, wy, r1, eA⟩, ⟨qx, qy, ux', uy', wx', wy', r2, eB⟩⟩ := integer_pointsA (L := L) (N := (N1 : ℤ) + 100) (M := (M1 : ℤ) + 100) (by omega) (by omega)
    (X := fun k => (a (PT4.Acn.ia N1 k)).1) (Y := fun k => (a (PT4.Acn.ia N1 k)).2) (X' := fun k => (b (PT4.Acn.ib M1 k)).1) (Y' := fun k => (b (PT4.Acn.ib M1 k)).2)
    (fun k k0 k1 => by
      have e := ar (PT4.Acn.ia N1 k)
      have q : ((PT4.Acn.ia N1 k).val : ℝ) = k := by exact_mod_cast PT4.Acn.ia_val k0 k1
      rw [PT4.Acn.col0 (ZMod.val_lt _), q] at e
      exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)
    (fun k k0 k1 => by
      have e := br (PT4.Acn.ib M1 k)
      have q : ((PT4.Acn.ib M1 k).val : ℝ) = k := by exact_mod_cast PT4.Acn.ib_val k0 k1
      rw [q] at e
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
  refine ⟨Hm px py ux uy wx wy qx qy ux' uy' wx' wy' * M, ?_, fun t r o v hv => ?_⟩
  · have e : (Hm px py ux uy wx wy qx qy ux' uy' wx' wy' * M).map L.π = (Hm px py ux uy wx wy qx qy ux' uy' wx' wy').map L.π * M.map L.π := Matrix.map_mul
    rw [e, Hm_res r1 r2, Mr, one_mul]
  · have t1 := ZMod.val_lt t
    have r1' := ZMod.val_lt r
    have nn1 : nn N1 ∅ = N1 + 101 := by simp [nn]
    have mm1 : mm M1 = M1 + 101 := rfl
    have e1 := eA (t.val : ℤ) (by positivity) (by omega)
    have e2 := eB (r.val : ℤ) (by positivity) (by omega)
    have h1 : PT4.Acn.ia N1 (t.val : ℤ) = t := by show (((t.val : ℤ).toNat : ℕ) : ZMod _) = t; rw [Int.toNat_natCast]; exact ZMod.natCast_zmod_val t
    have h2 : PT4.Acn.ib M1 (r.val : ℤ) = r := by show (((r.val : ℤ).toNat : ℕ) : ZMod _) = r; rw [Int.toNat_natCast]; exact ZMod.natCast_zmod_val r
    simp only [ParA, h1, Int.cast_natCast] at e1
    simp only [ParA, h2, Int.cast_natCast] at e2
    rw [← Matrix.mulVec_mulVec, Hm_dot (a := a t) (b := b r) e1 e2]
    exact Y1z t r o v hv
end

open PT4.LocSch
section gadget
variable {R : Type} [CommRing R]

/-- the cubic of a copy -/
def cub (x y : R) : R := (28 - 20 * y) * x ^ 2 - 36 * x * y + (135 - 150 * x) * y ^ 2

/-- 20 times the evaluation at the point with the parameter n/20 + δ of the grid edge from (k,l) to (k+1,l) -/
def evn (k l n : ℤ) (δ : R) : Fin 5 → R := ![20, 20 * k + (n + 20 * δ), 20 * k ^ 2 + (2 * k + 1) * (n + 20 * δ), 20 * l, 20 * l ^ 2]

theorem evn_dot (k l n : ℤ) (δ : R) (e : Fin 5 → R) : evn k l n δ ⬝ᵥ e = 20 * e 0 + (20 * k + (n + 20 * δ)) * e 1 + (20 * k ^ 2 + (2 * k + 1) * (n + 20 * δ)) * e 2 + 20 * l * e 3 + 20 * l ^ 2 * e 4 := by
  simp [evn, dotProduct, Fin.sum_univ_five]

/-- the functions w_1, w_2 of a copy, up to factors -/
def p1 (x y : R) : Fin 5 → R := ![108 * (10 * x + 1), 120 * (5 * x - 18), -(120 * (5 * x - 9)), -(100 * x * y - 2770 * x - 90 * y + 10269), 100 * x * y - 730 * x - 90 * y + 2601]
def p2 (x y : R) : Fin 5 → R := ![-(8 * (10 * x + 1) * (5 * y - 7) * (3 * (4 * x - 9))), 600 * y * (3 * (4 * x - 9)), -(40 * (3 * (4 * x - 9)) * (5 * y + 14)),
  2 * (1400 * x ^ 2 * y - 1960 * x ^ 2 + 2400 * x * y ^ 2 + 7470 * x * y + 12222 * x - 2160 * y ^ 2 - 20979 * y - 19845),
  -(2 * (200 * x ^ 2 * y - 280 * x ^ 2 + 600 * x * y ^ 2 + 1710 * x * y + 2142 * x - 540 * y ^ 2 - 4131 * y - 3969))]

/-- the first equation -/
def fst1 (x h y : R) : R := 3 * x + 90 * h + 9 * y - 40 * x * h - 10 * x * y

theorem p1_kill (x h y : R) (e : fst1 x h y = 0) : evn 0 0 2 x ⬝ᵥ p1 x y = 0 ∧ evn (-2) 3 5 h ⬝ᵥ p1 x y = 0 ∧ evn 1 4 8 y ⬝ᵥ p1 x y = 0 ∧ evn 1 0 18 0 ⬝ᵥ p1 x y = 0 ∧ evn (-2) 1 4 0 ⬝ᵥ p1 x y = 0 := by
  unfold fst1 at e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [evn_dot] <;> simp [p1]
  · ring
  · linear_combination (-1200) * e
  · ring
  · ring
  · ring

theorem p2_s7 (x y : R) : evn (-1) 5 18 0 ⬝ᵥ p2 x y = 800 * cub x y := by
  rw [evn_dot]; simp [p2, cub]; ring

theorem p2_kill (x h y : R) (e : fst1 x h y = 0) (c : cub x y = 0) : evn 0 0 2 x ⬝ᵥ p2 x y = 0 ∧ evn (-2) 3 5 h ⬝ᵥ p2 x y = 0 ∧ evn 1 4 8 y ⬝ᵥ p2 x y = 0 ∧ evn (-2) 4 12 0 ⬝ᵥ p2 x y = 0 ∧ evn (-1) 5 18 0 ⬝ᵥ p2 x y = 0 := by
  refine ⟨?_, ?_, ?_, ?_, by rw [p2_s7, c, mul_zero]⟩ <;> rw [evn_dot] <;> unfold fst1 at e <;> simp [p2]
  · ring
  · linear_combination (-20 * (360 * y + 504)) * e
  · ring
  · ring

variable {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A)

theorem natU (L : Loc A) (n : ℕ) (h : n ≠ 0) : IsUnit (n : A) := L.unit (by rw [map_natCast]; exact_mod_cast h)

/-- the equations of w_1 -/
theorem one_eq {x h y : A} {e : Fin 5 → A} (hx : L.π x = 0) (h2 : L.π (e 2) = 120) (E0 : evn 0 0 2 x ⬝ᵥ e = 0) (E1 : evn (-2) 3 5 h ⬝ᵥ e = 0) (E2 : evn 1 4 8 y ⬝ᵥ e = 0)
    (E3 : evn 1 0 18 0 ⬝ᵥ e = 0) (E4 : evn (-2) 1 4 0 ⬝ᵥ e = 0) : fst1 x h y = 0 ∧ ∃ u : A, 0 < L.π u ∧ e = u • p1 x y := by
  have u2 : IsUnit (e 2) := L.unit (by rw [h2]; norm_num)
  rw [evn_dot] at E0 E1 E2 E3 E4
  push_cast at E0 E1 E2 E3 E4
  have F : fst1 x h y = 0 := by
    have k : ((80 : ℕ) : A) * (e 2 * fst1 x h y) = 0 := by
      unfold fst1; push_cast
      linear_combination (20 * x - 36) * (E0 + 2 * E1 - E2 - 2 * E4) - (20 * x + 40 * h - 20 * y - 24) * (E0 - E3)
    exact u2.mul_right_eq_zero.1 ((natU L 80 (by norm_num)).mul_right_eq_zero.1 k)
  have c1 : e 1 * p1 x y 2 = e 2 * p1 x y 1 := by simp [p1]; linear_combination (-30) * (E0 - E3)
  have c0 : e 0 * p1 x y 2 = e 2 * p1 x y 0 := by
    have k : ((20 : ℕ) : A) * (e 0 * p1 x y 2 - e 2 * p1 x y 0) = 0 := by
      simp [p1]; linear_combination (-120 * (5 * x - 9)) * E0 + 30 * (2 + 20 * x) * (E0 - E3)
    exact sub_eq_zero.1 ((natU L 20 (by norm_num)).mul_right_eq_zero.1 k)
  have c4 : e 4 * p1 x y 2 = e 2 * p1 x y 4 := by
    have k : ((240 : ℕ) : A) * (e 4 * p1 x y 2 - e 2 * p1 x y 4) = 0 := by
      simp [p1]; linear_combination (-(120 * (5 * x - 9))) * (E2 - 4 * E4) - 360 * (5 * x - 9) * E0 + (90 * (2 + 20 * x) + 30 * (172 + 20 * y)) * (E0 - E3)
    exact sub_eq_zero.1 ((natU L 240 (by norm_num)).mul_right_eq_zero.1 k)
  have c3 : e 3 * p1 x y 2 = e 2 * p1 x y 3 := by
    have k : ((240 : ℕ) : A) * (e 3 * p1 x y 2 - e 2 * p1 x y 3) = 0 := by
      simp [p1]; linear_combination (-(120 * (5 * x - 9))) * (16 * E4 - E2) - 15 * (-(120 * (5 * x - 9)) * E0 + 30 * (2 + 20 * x) * (E0 - E3)) - 30 * (604 + 20 * y) * (E0 - E3)
    exact sub_eq_zero.1 ((natU L 240 (by norm_num)).mul_right_eq_zero.1 k)
  have r : L.π (p1 x y 2) = 1080 := by simp [p1, hx, map_ofNat]; norm_num
  have v := L.unit (a := p1 x y 2) (by rw [r]; norm_num)
  refine ⟨F, Ring.inverse (p1 x y 2) * e 2, ?_, ?_⟩
  · rw [map_mul, h2]; exact mul_pos (PT4.LocSb.inv_pos_res L (by rw [r]; norm_num)) (by norm_num)
  · funext k
    have key : e k * p1 x y 2 = e 2 * p1 x y k := by fin_cases k; exacts [c0, c1, rfl, c3, c4]
    show e k = Ring.inverse (p1 x y 2) * e 2 * p1 x y k
    rw [mul_assoc, ← key, mul_comm (e k), ← mul_assoc, Ring.inverse_mul_cancel _ v, one_mul]

/-- the equations of w_2 -/
theorem two_eq' {x h y : A} {e : Fin 5 → A} (hx : L.π x = 0) (hy : L.π y = 0) (h2 : L.π (e 2) = 40) (F : fst1 x h y = 0) (E0 : evn 0 0 2 x ⬝ᵥ e = 0) (E1 : evn (-2) 3 5 h ⬝ᵥ e = 0) (E2 : evn 1 4 8 y ⬝ᵥ e = 0)
    (E5 : evn (-2) 4 12 0 ⬝ᵥ e = 0) (E6 : evn (-1) 5 18 0 ⬝ᵥ e = 0) : cub x y = 0 ∧ ∃ u : A, 0 < L.π u ∧ e = u • p2 x y := by
  have u2 : IsUnit (e 2) := L.unit (by rw [h2]; norm_num)
  have E6' := E6
  rw [evn_dot] at E0 E1 E2 E5 E6
  push_cast at E0 E1 E2 E5 E6
  unfold fst1 at F
  have c1 : e 1 * p2 x y 2 = e 2 * p2 x y 1 := by simp [p2]; linear_combination (-30 * (4 * x - 9)) * (E2 - E5)
  have c0 : e 0 * p2 x y 2 = e 2 * p2 x y 0 := by
    have k : ((20 : ℕ) : A) * (e 0 * p2 x y 2 - e 2 * p2 x y 0) = 0 := by
      simp [p2]; linear_combination (-(40 * (3 * (4 * x - 9)) * (5 * y + 14))) * E0 + 30 * (2 + 20 * x) * (4 * x - 9) * (E2 - E5)
    exact sub_eq_zero.1 ((natU L 20 (by norm_num)).mul_right_eq_zero.1 k)
  have c4 : e 4 * p2 x y 2 = e 2 * p2 x y 4 := by
    have k : ((240 : ℕ) : A) * (e 4 * p2 x y 2 - e 2 * p2 x y 4) = 0 := by
      simp [p2]; linear_combination (-(40 * (3 * (4 * x - 9)) * (5 * y + 14))) * (3 * E5 - 4 * E1 + E0) + 30 * (2 + 20 * x) * (4 * x - 9) * (E2 - E5) - 30 * (80 * h - 56) * (4 * x - 9) * (E2 - E5) - 5760 * (5 * y + 7) * e 2 * F
    exact sub_eq_zero.1 ((natU L 240 (by norm_num)).mul_right_eq_zero.1 k)
  have c3 : e 3 * p2 x y 2 = e 2 * p2 x y 3 := by
    have k : ((240 : ℕ) : A) * (e 3 * p2 x y 2 - e 2 * p2 x y 3) = 0 := by
      simp [p2]; linear_combination (-(40 * (3 * (4 * x - 9)) * (5 * y + 14))) * (16 * E1 - 9 * E5 - 7 * E0) - 210 * (2 + 20 * x) * (4 * x - 9) * (E2 - E5) - 30 * (308 - 320 * h) * (4 * x - 9) * (E2 - E5) + 23040 * (5 * y + 7) * e 2 * F
    exact sub_eq_zero.1 ((natU L 240 (by norm_num)).mul_right_eq_zero.1 k)
  have r : L.π (p2 x y 2) = 15120 := by simp [p2, hx, hy, map_ofNat]; norm_num
  have v := L.unit (a := p2 x y 2) (by rw [r]; norm_num)
  have key : ∀ k, e k * p2 x y 2 = e 2 * p2 x y k := fun k => by fin_cases k; exacts [c0, c1, rfl, c3, c4]
  have C : cub x y = 0 := by
    have s := p2_s7 x y
    rw [evn_dot] at s; push_cast at s
    have k : ((800 : ℕ) : A) * (e 2 * cub x y) = 0 := by
      push_cast
      linear_combination p2 x y 2 * E6 - e 2 * s - 20 * key 0 - (20 * (-1) + (18 + 20 * 0)) * key 1 - (20 * (-1) ^ 2 + (2 * (-1) + 1) * (18 + 20 * 0)) * key 2 - 20 * 5 * key 3 - 20 * 5 ^ 2 * key 4
    exact u2.mul_right_eq_zero.1 ((natU L 800 (by norm_num)).mul_right_eq_zero.1 k)
  refine ⟨C, Ring.inverse (p2 x y 2) * e 2, ?_, ?_⟩
  · rw [map_mul, h2]; exact mul_pos (PT4.LocSb.inv_pos_res L (by rw [r]; norm_num)) (by norm_num)
  · funext k
    show e k = Ring.inverse (p2 x y 2) * e 2 * p2 x y k
    rw [mul_assoc, ← key, mul_comm (e k), ← mul_assoc, Ring.inverse_mul_cancel _ v, one_mul]

/-- different parameters give different functions -/
theorem p_inj {x y x' y' : A} (hx : L.π x = 0) (hx' : L.π x' = 0) {u v : A} (h1 : p1 x y = u • p1 x' y') (h2 : p2 x y = v • p2 x' y') : x = x' ∧ y = y' := by
  have a1 : 120 * (5 * x - 18) = u * (120 * (5 * x' - 18)) := congrFun h1 1
  have a2 : -(120 * (5 * x - 9)) = u * -(120 * (5 * x' - 9)) := congrFun h1 2
  have b1 : 600 * y * (3 * (4 * x - 9)) = v * (600 * y' * (3 * (4 * x' - 9))) := congrFun h2 1
  have b2 : -(40 * (3 * (4 * x - 9)) * (5 * y + 14)) = v * -(40 * (3 * (4 * x' - 9)) * (5 * y' + 14)) := congrFun h2 2
  have ex : x = x' := by
    have k : ((648000 : ℕ) : A) * (x - x') = 0 := by
      push_cast
      linear_combination (120 * (5 * x' - 9)) * a1 + (120 * (5 * x' - 18)) * a2
    exact sub_eq_zero.1 ((natU L 648000 (by norm_num)).mul_right_eq_zero.1 k)
  refine ⟨ex, ?_⟩
  have q : IsUnit (4 * x - 9) := L.unit (by simp [hx, map_ofNat])
  have q' : IsUnit (4 * x' - 9) := L.unit (by simp [hx', map_ofNat])
  have k : ((3024000 : ℕ) : A) * ((4 * x - 9) * ((4 * x' - 9) * (y - y'))) = 0 := by
    push_cast
    linear_combination (40 * (3 * (4 * x' - 9)) * (5 * y' + 14)) * b1 + (600 * y' * (3 * (4 * x' - 9))) * b2
  exact sub_eq_zero.1 (q'.mul_right_eq_zero.1 (q.mul_right_eq_zero.1 ((natU L 3024000 (by norm_num)).mul_right_eq_zero.1 k)))

end gadget
section assembly
open PT4.Red PT4.Arith PT4.Acn PT4.PapForm PL.U3
open UniquePolytopes.Strength (mset cset Wset)

/-- a real vector over A -/
def al (A : Type) [CommRing A] [Algebra ℝ A] {n : ℕ} (x : Fin n → ℝ) : Fin n → A := fun k => algebraMap ℝ A (x k)

variable {a b : ℕ}

/-- the function of a vertex of P(a,b) -/
noncomputable abbrev Vf (a b : ℕ) (w : Strength.Nms a b) : Fin 5 → ℝ := vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) w

/-- the coefficients of the six caps -/
def cr (κ : Fin 6) : Fin 5 → ℤ := ![co κ 4, co κ 2, co κ 0, co κ 3, co κ 1]

section ring
variable {R : Type} [CommRing R]
/-- a function moved by (x0, z0) -/
def shA (g : Fin 5 → R) (x0 z0 : R) : Fin 5 → R :=
  ![g 0 - g 1 * x0 + g 2 * x0 ^ 2 - g 3 * z0 + g 4 * z0 ^ 2, g 1 - 2 * g 2 * x0, g 2, g 3 - 2 * g 4 * z0, g 4]

theorem shA_inv (g : Fin 5 → R) (x0 z0 : R) : shA (shA g (-x0) (-z0)) x0 z0 = g := by
  funext k; fin_cases k <;> simp [shA] <;> ring

theorem shA_inv' (g : Fin 5 → R) (x0 z0 : R) : shA (shA g x0 z0) (-x0) (-z0) = g := by
  funext k; fin_cases k <;> simp [shA] <;> ring

theorem shA_smul (c : R) (g : Fin 5 → R) (x0 z0 : R) : shA (c • g) x0 z0 = c • shA g x0 z0 := by
  funext k; fin_cases k <;> simp [shA] <;> ring

theorem evn_sh (k l n x0 z0 : ℤ) (δ : R) (g : Fin 5 → R) : evn (x0 + k) (z0 + l) n δ ⬝ᵥ shA g x0 z0 = evn k l n δ ⬝ᵥ g := by
  rw [evn_dot, evn_dot]; simp [shA]; ring
end ring

variable {A : Type} [CommRing A] [Algebra ℝ A] {L : Loc A}

theorem al_dot {n : ℕ} (x y : Fin n → ℝ) : al A x ⬝ᵥ al A y = algebraMap ℝ A (x ⬝ᵥ y) := dot_alg x y
theorem pv_al {n : ℕ} (x : Fin n → ℝ) : L.pv (al A x) = x := pv_alg L x
theorem al_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : M.map (algebraMap ℝ A) *ᵥ al A x = al A (M *ᵥ x) := by
  funext k; simp [al, Matrix.mulVec, dotProduct, map_sum, map_mul]

/-- the functions of a copy -/
def gA (x y : A) (κ : Fin 6) : Fin 5 → A := if κ = 4 then p1 x y else if κ = 5 then p2 x y else fun k => (cr κ k : A)

/-- the functions of the vertices over A -/
noncomputable def EA (t : Fin a × Fin b → A × A) : Strength.Nms a b → Fin 5 → A
  | .inr (.inr (.inl (i, j, κ))) => shA (gA (t (i, j)).1 (t (i, j)).2 κ) ((12 + 17 * (i : ℕ) : ℤ) : A) ((6 + 14 * (j : ℕ) : ℤ) : A)
  | w => al A (Vf a b w)

theorem al_gad (i : Fin a) (j : Fin b) (κ : Fin 6) : al A (Vf a b (.inr (.inr (.inl (i, j, κ))))) = shA (fun k => (cr κ k : A)) ((12 + 17 * (i : ℕ) : ℤ) : A) ((6 + 14 * (j : ℕ) : ℤ) : A) := by
  show al A (mk κ (12 + 17 * (i : ℕ)) (6 + 14 * (j : ℕ))).vec = _
  rw [mk_vec]
  funext k
  fin_cases k <;> simp [al, shA, cr, map_ofNat]

theorem EA_off (t : Fin a × Fin b → A × A) {w : Strength.Nms a b} (h : w ∉ Wset a b) : EA t w = al A (Vf a b w) := by
  rcases w with s | s | ⟨i, j, κ⟩ | c
  · rfl
  · rfl
  · have k : ¬ 4 ≤ (κ : ℕ) := fun k => h ⟨⟨(i, j, κ), k⟩, rfl⟩
    have k1 : κ ≠ 4 := by rintro rfl; exact k (by decide)
    have k2 : κ ≠ 5 := by rintro rfl; exact k (by decide)
    rw [al_gad]
    show shA (gA _ _ κ) _ _ = _
    simp only [gA, k1, k2, ite_false]
  · rfl

theorem pv_sh (g : Fin 5 → A) (x0 z0 : ℤ) : L.pv (shA g (x0 : A) (z0 : A)) = shA (L.pv g) (x0 : ℝ) (z0 : ℝ) := by
  funext k; fin_cases k <;> simp [Loc.pv, shA, map_ofNat]

/-- the residues of the functions -/
theorem EA_res {t : Fin a × Fin b → A × A} (ht : ∀ c, L.π (t c).1 = 0 ∧ L.π (t c).2 = 0) (w : Strength.Nms a b) : ∃ ρ : ℝ, 0 < ρ ∧ L.pv (EA t w) = ρ • Vf a b w := by
  by_cases h : w ∈ Wset a b
  · obtain ⟨⟨⟨i, j, κ⟩, k⟩, rfl⟩ := h
    have e : Vf a b (.inr (.inr (.inl (i, j, κ)))) = shA (fun k => (cr κ k : ℝ)) ((12 + 17 * (i : ℕ) : ℤ) : ℝ) ((6 + 14 * (j : ℕ) : ℤ) : ℝ) := by
      have := al_gad (A := ℝ) i j κ; exact this
    have g : ∀ ρ : ℝ, L.pv (gA (t (i, j)).1 (t (i, j)).2 κ) = ρ • (fun k => (cr κ k : ℝ)) → L.pv (EA t (.inr (.inr (.inl (i, j, κ))))) = ρ • Vf a b (.inr (.inr (.inl (i, j, κ)))) := fun ρ h => by
      show L.pv (shA (gA _ _ κ) _ _) = _
      rw [pv_sh, h, shA_smul, e]
    obtain rfl | rfl : κ = 4 ∨ κ = 5 := kind45 (by simpa using k)
    · refine ⟨9, by norm_num, g 9 ?_⟩
      funext k
      fin_cases k <;> simp [Loc.pv, gA, p1, cr, co, ht (i, j), map_ofNat] <;> norm_num
    · refine ⟨378, by norm_num, g 378 ?_⟩
      funext k
      fin_cases k <;> simp [Loc.pv, gA, p2, cr, co, ht (i, j), map_ofNat] <;> norm_num
  · exact ⟨1, one_pos, by rw [EA_off t h, pv_al, one_smul]⟩

/-- the three polygon vertices at a point -/
theorem three_vec (i : Fin a) (j : Fin b) (ν : Fin 7) : Vf a b (.inl ((kC i ν : ℤ) : ZMod _)) = ![(kC i ν : ℝ) * (kC i ν + 1), -(2 * kC i ν + 1), 1, 0, 0] ∧
    Vf a b (.inr (.inl ((lC j ν - 1 : ℤ) : ZMod _))) = ![((lC j ν : ℝ) - 1) * lC j ν, 0, 0, -(2 * lC j ν - 1), 1] ∧ Vf a b (.inr (.inl ((lC j ν : ℤ) : ZMod _))) = ![(lC j ν : ℝ) * (lC j ν + 1), 0, 0, -(2 * lC j ν + 1), 1] := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := tab_num ν
  obtain ⟨-, -, b1, b2⟩ := tabB (num ν)
  have hi := i.isLt
  have hj := j.isLt
  set s : Gs a b := (i, j, num ν) with hs
  have ek : kC i ν = (pk s : ℕ) := by simp only [kC, pk, hs, n1]; push_cast; ring
  have el : lC j ν = (pr s : ℕ) := by simp only [lC, pr, hs, n3]; push_cast; ring
  have r1 : 1 ≤ pr s := by simp only [pr]; omega
  have bk : pk s + 2 < 17 * a + 1 := by simp only [pk, hs]; omega
  have bl : pr s + 1 < 14 * b + 1 := by simp only [pr, hs]; omega
  have nA : nn (17 * a + 1) ∅ = 17 * a + 102 := by simp only [nn, Finset.card_empty]
  have mB : mm (14 * b + 1) = 14 * b + 102 := rfl
  have e : ((lC j ν - 1 : ℤ) : ZMod (mm (14 * b + 1))) = ((pr s - 1 : ℕ) : ZMod (mm (14 * b + 1))) := by rw [el, Nat.cast_sub r1]; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [ek]; simp only [Int.cast_natCast]; exact vecV (by omega)
  · show vec _ _ _ _ _ = _
    rw [e, vecU (by omega), el, Nat.cast_sub r1]; simp only [Int.cast_natCast]
    funext k; fin_cases k <;> simp <;> ring
  · rw [el]; simp only [Int.cast_natCast]; exact vecU (by omega)

/-- the caps R_i and the points s_4, .., s_7 -/
theorem tabZR : ∀ (ν : Fin 7) (κ : Fin 6), κ = z1 ν ∨ κ = z2 ν → (κ : ℕ) < 4 ∨ (κ = 4 ∧ (ν : ℕ) < 5) ∨ (κ = 5 ∧ ν ≠ 3 ∧ ν ≠ 4) := by decide +kernel
theorem tabR0 : ∀ (ν : Fin 7) (κ : Fin 6), κ = z1 ν ∨ κ = z2 ν → (κ : ℕ) < 4 → 3 ≤ (ν : ℕ) ∧
    20 * cr κ 0 + (20 * kk ν + nt ν) * cr κ 1 + (20 * kk ν ^ 2 + (2 * kk ν + 1) * nt ν) * cr κ 2 + 20 * ll ν * cr κ 3 + 20 * ll ν ^ 2 * cr κ 4 = 0 := by decide +kernel
theorem tabR1 : ∀ ν : Fin 7, 3 ≤ (ν : ℕ) → (z1 ν : ℕ) < 4 ∧ cr (z1 ν) 1 + (2 * kk ν + 1) * cr (z1 ν) 2 ≠ 0 := by decide +kernel

/-- the changes of the parameters -/
def dl (x h y : A) : Fin 7 → A := ![x, h, y, 0, 0, 0, 0]

theorem cap_kill {x h y : A} (F : fst1 x h y = 0) (C : cub x y = 0) (ν : Fin 7) (κ : Fin 6) (hκ : κ = z1 ν ∨ κ = z2 ν) : evn (kk ν) (ll ν) (nt ν) (dl x h y ν) ⬝ᵥ gA x y κ = 0 := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := p1_kill x h y F
  obtain ⟨c0, c1, c2, c5, c6⟩ := p2_kill x h y F C
  rcases tabZR ν κ hκ with h' | ⟨rfl, h'⟩ | ⟨rfl, h1, h2⟩
  · obtain ⟨n3, z⟩ := tabR0 ν κ hκ h'
    have k4 : κ ≠ 4 := by rintro rfl; exact absurd h' (by decide)
    have k5 : κ ≠ 5 := by rintro rfl; exact absurd h' (by decide)
    have d0 : dl x h y ν = 0 := by
      fin_cases ν <;> first | rfl | exact absurd n3 (by decide)
    simp only [gA, k4, k5, ite_false]
    rw [d0, evn_dot]
    have := congrArg (Int.cast : ℤ → A) z
    push_cast at this
    linear_combination this
  · show _ ⬝ᵥ p1 x y = 0
    fin_cases ν
    exacts [a0, a1, a2, a3, a4, absurd h' (by decide), absurd h' (by decide)]
  · show _ ⬝ᵥ p2 x y = 0
    fin_cases ν
    exacts [c0, c1, c2, absurd rfl h1, absurd rfl h2, c5, c6]

/-- the incidences on the facet at a point -/
theorem five_kill (t : Fin a × Fin b → A × A) (i : Fin a) (j : Fin b) {h : A} (F : fst1 (t (i, j)).1 h (t (i, j)).2 = 0) (C : cub (t (i, j)).1 (t (i, j)).2 = 0) (ν : Fin 7) (w : Strength.Nms a b) (hw : w ∈ five i j ν) :
    evn (kC i ν) (lC j ν) (nt ν) (dl (t (i, j)).1 h (t (i, j)).2 ν) ⬝ᵥ EA t w = 0 := by
  obtain ⟨v1, v2, v3⟩ := three_vec i j ν
  have cap : ∀ κ, κ = z1 ν ∨ κ = z2 ν → evn (kC i ν) (lC j ν) (nt ν) (dl (t (i, j)).1 h (t (i, j)).2 ν) ⬝ᵥ EA t (.inr (.inr (.inl (i, j, κ)))) = 0 := fun κ hκ => by
    rw [← cap_kill F C ν κ hκ]
    exact evn_sh (kk ν) (ll ν) (nt ν) (12 + 17 * (i : ℕ)) (6 + 14 * (j : ℕ)) _ _
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · show _ ⬝ᵥ al A (Vf a b _) = 0
    rw [v1, evn_dot]; simp [al, map_ofNat]; ring
  · show _ ⬝ᵥ al A (Vf a b _) = 0
    rw [v2, evn_dot]; simp [al, map_ofNat]; ring
  · show _ ⬝ᵥ al A (Vf a b _) = 0
    rw [v3, evn_dot]; simp [al, map_ofNat]; ring
  · exact cap _ (Or.inl rfl)
  · exact cap _ (Or.inr rfl)

/-- the change of coordinates of the polytope -/
structure Chart (P : NmP a b → Fin 4 → ℝ) (R S : Matrix (Fin 5) (Fin 5) ℝ) (l : Strength.Nms a b → ℝ) : Prop where
  RS : R * S = 1
  SR : S * R = 1
  pos : ∀ w, 0 < l w
  map : ∀ w, R *ᵥ Vf a b w = l w • hz (P (ren a b w))

theorem exists_chart {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) : ∃ R S l, Chart P R S l := by
  obtain ⟨-, ⟨Θ, l, hΘ⟩, -⟩ := hP.isModel
  let J : (Fin 5 → ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ) := Θ.trans Strength.cE
  have SR : LinearMap.toMatrix' J.symm.toLinearMap * LinearMap.toMatrix' J.toLinearMap = 1 := by
    rw [← LinearMap.toMatrix'_comp, show J.symm.toLinearMap ∘ₗ J.toLinearMap = LinearMap.id from LinearMap.ext fun u => J.symm_apply_apply u, LinearMap.toMatrix'_id]
  refine ⟨LinearMap.toMatrix' J.toLinearMap, LinearMap.toMatrix' J.symm.toLinearMap, fun w => l (ren a b w), mul_eq_one_comm.1 SR, SR, fun w => (hΘ _).1, fun w => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  show Strength.cE (Θ (Vf a b w)) = _
  have h := (hΘ (ren a b w)).2
  rw [ren_vec] at h
  rw [h, map_smul]; rfl

section chart
variable {P : NmP a b → Fin 4 → ℝ} {R S : Matrix (Fin 5) (Fin 5) ℝ} {l : Strength.Nms a b → ℝ}

theorem Chart.val (c : Chart P R S l) (x : Fin 5 → ℝ) (w) : (x ᵥ* R) ⬝ᵥ Vf a b w = l w * (x ⬝ᵥ hz (P (ren a b w))) := by
  rw [← Matrix.dotProduct_mulVec, c.map, dotProduct_smul, smul_eq_mul]

theorem spanV (x : Fin 5 → ℝ) (h : ∀ w, x ⬝ᵥ Vf a b w = 0) : x = 0 := by
  have s := PT4.Acn.spans (gad_sys a b)
  have : ∀ y, x ⬝ᵥ y = 0 := fun y => by
    have hy : y ∈ Submodule.span ℝ (Set.range (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b))) := by rw [s]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨w, rfl⟩ := hy; exact h w
    | zero => exact dotProduct_zero _
    | add y z _ _ h1 h2 => rw [dotProduct_add, h1, h2, add_zero]
    | smul c y _ h1 => rw [dotProduct_smul, h1, smul_zero]
  exact dotProduct_self_eq_zero.1 (this x)

theorem Chart.sp (c : Chart P R S l) (x : Fin 5 → ℝ) (h : ∀ y, x ⬝ᵥ hz (P y) = 0) : x = 0 := by
  have k : x ᵥ* R = 0 := spanV _ fun w => by rw [c.val, h, mul_zero]
  have := congrArg (fun u => u ᵥ* S) k
  simpa [Matrix.vecMul_vecMul, c.RS] using this

/-- the real forms that are 0 at the functions of a facet are multiples of each other -/
theorem Chart.uniq (c : Chart P R S l) (hP : IsPab a b P) {F : Set (Strength.Nms a b)} (hF : PT4Fin.IsFacet (acn a b) F) {x x' : Fin 5 → ℝ} (h : ∀ w ∈ F, x ⬝ᵥ Vf a b w = 0)
    (h' : ∀ w ∈ F, x' ⬝ᵥ Vf a b w = 0) (h0 : x ≠ 0) : ∃ k : ℝ, x' = k • x := by
  have : Finite (NmP a b) := Finite.of_equiv _ (ren a b)
  have iso := proj_combIso (model_proj hP.isModel)
  obtain ⟨φ, f0, f1, f2, f3⟩ := PT4.LocSys.facet_form c.sp (comb_facet iso F hF)
  have key : ∀ x : Fin 5 → ℝ, (∀ w ∈ F, x ⬝ᵥ Vf a b w = 0) → ∃ k : ℝ, x = k • (φ ᵥ* R) := fun x h => by
    obtain ⟨k, hk⟩ := f3 (x ᵥ* S) (by
      rintro _ ⟨w, hw, rfl⟩
      have e := c.val (x ᵥ* S) w
      rw [Matrix.vecMul_vecMul, c.SR, Matrix.vecMul_one, h w hw] at e
      exact (mul_eq_zero.1 e.symm).resolve_left (c.pos w).ne')
    refine ⟨k, ?_⟩
    rw [← Matrix.smul_vecMul, ← hk, Matrix.vecMul_vecMul, c.SR, Matrix.vecMul_one]
  obtain ⟨k, hk⟩ := key x h
  obtain ⟨k', hk'⟩ := key x' h'
  have n0 : k ≠ 0 := by rintro rfl; exact h0 (by rw [hk, zero_smul])
  exact ⟨k' / k, by rw [hk, smul_smul, div_mul_cancel₀ _ n0, hk']⟩

/-- the vectors of P(a,b) over A for the values t of the parameters -/
noncomputable def XA (R : Matrix (Fin 5) (Fin 5) ℝ) (t : Fin a × Fin b → A × A) (y : NmP a b) : Fin 5 → A := R.map (algebraMap ℝ A) *ᵥ EA t ((ren a b).symm y)

theorem XA_ren (R : Matrix (Fin 5) (Fin 5) ℝ) (t : Fin a × Fin b → A × A) (w : Strength.Nms a b) : XA R t (ren a b w) = R.map (algebraMap ℝ A) *ᵥ EA t w := by
  simp only [XA, Equiv.symm_apply_apply]

theorem Chart.dotA (c : Chart P R S l) (u y : Fin 5 → A) : (u ᵥ* S.map (algebraMap ℝ A)) ⬝ᵥ (R.map (algebraMap ℝ A) *ᵥ y) = u ⬝ᵥ y := by
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, c.SR, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]

theorem evn_real (k l' n : ℤ) (e : Fin 5 → ℝ) : evn k l' n (0 : ℝ) ⬝ᵥ e = 20 * edgeVal k ((n : ℝ) / 20) l' (fn e) := by
  rw [evn_dot]; simp only [edgeVal, fn]; ring

theorem evn_pv (k l' n : ℤ) {δ : A} (h : L.π δ = 0) : L.pv (evn k l' n δ) = evn k l' n (0 : ℝ) := by
  funext m; fin_cases m <;> simp [Loc.pv, evn, h, map_ofNat]

/-- the evaluation at a point is a supporting form of its facet -/
theorem evn_supp (i : Fin a) (j : Fin b) (ν : Fin 7) (w : Strength.Nms a b) : 0 ≤ evn (kC i ν) (lC j ν) (nt ν) (0 : ℝ) ⬝ᵥ Vf a b w ∧
    (evn (kC i ν) (lC j ν) (nt ν) (0 : ℝ) ⬝ᵥ Vf a b w = 0 ↔ w ∈ mset (i, j, num ν)) := by
  obtain ⟨Θ, l, h⟩ := acn_model a b
  have f := (five_gen a b _ Θ l (fun v => (h v).1) (fun v => (h v).2) i j ν).1 w
  rw [evn_real, Strength.mset_zero]
  exact ⟨mul_nonneg (by norm_num) f, by rw [mul_eq_zero, or_iff_right (by norm_num)]; rfl⟩

/-- the number h with the first equation -/
theorem exists_h (L : Loc A) {x : A} (y : A) (hx : L.π x = 0) (hy : L.π y = 0) : ∃ h : A, L.π h = 0 ∧ fst1 x h y = 0 := by
  have u : IsUnit (90 - 40 * x) := L.unit (by simp [hx, map_ofNat])
  refine ⟨Ring.inverse (90 - 40 * x) * (10 * x * y - 3 * x - 9 * y), by simp [hx, hy], ?_⟩
  have e := Ring.inverse_mul_cancel _ u
  unfold fst1
  linear_combination (10 * x * y - 3 * x - 9 * y) * e

/-- SOLUTIONS OF THE CUBICS GIVE A-REALIZATIONS -/
theorem areal_XA (c : Chart P R S l) (hP : IsPab a b P) {t : Fin a × Fin b → A × A} (ht : ∀ c, L.π (t c).1 = 0 ∧ L.π (t c).2 = 0) (hc : ∀ c, cub (t c).1 (t c).2 = 0) : AReal L P (XA R t) := by
  have fin : Finite (NmP a b) := Finite.of_equiv _ (ren a b)
  have iso := proj_combIso (model_proj hP.isModel)
  have res : ∀ y, ∃ ρ : ℝ, 0 < ρ ∧ L.pv (XA R t y) = ρ • hz (P y) := fun y => by
    obtain ⟨w, rfl⟩ := (ren a b).surjective y
    obtain ⟨ρ, r0, r1⟩ := EA_res (L := L) ht w
    exact ⟨ρ * l w, mul_pos r0 (c.pos w), by rw [XA_ren, PT4.LocSch.pv_mulVec, r1, Matrix.mulVec_smul, c.map, smul_smul]⟩
  refine ⟨res, fun Z hZ => ?_⟩
  obtain ⟨φ, f0, f1, f2, f3⟩ := PT4.LocSys.facet_form c.sp hZ
  have hF := comb_facet (PT4.G.comb_symm iso) Z hZ
  have mem : ∀ w, w ∈ (ren a b).symm '' Z ↔ ren a b w ∈ Z := fun w =>
    ⟨by rintro ⟨y, hy, rfl⟩; rwa [Equiv.apply_symm_apply], fun h => ⟨_, h, Equiv.symm_apply_apply _ _⟩⟩
  by_cases rg : ∀ w ∈ (ren a b).symm '' Z, w ∉ Wset a b
  · refine ⟨al A φ, fun i => by rw [pv_al]; exact f1 i, fun i => by rw [pv_al]; exact f2 i, fun y hy => ?_⟩
    obtain ⟨w, rfl⟩ := (ren a b).surjective y
    rw [XA_ren, EA_off t (rg w ((mem w).2 hy)), al_mul, al_dot, c.map, dotProduct_smul, (f2 _).2 hy, smul_zero, map_zero]
  rcases Strength.facet_card hF rg with h4 | ⟨⟨i, j, m⟩, hs⟩
  · have hZ4 : Z.ncard ≤ 4 := by rwa [Set.ncard_image_of_injective _ (ren a b).symm.injective] at h4
    have hPv := ((prop_acnunique a b).2 P hP).1
    let : Fintype (NmP a b) := Fintype.ofFinite _
    obtain ⟨g, -⟩ := Strength.facet_li (⟨Z, (PT4Fin.isFacet_iff P hPv Z).1 hZ⟩ : PT4Fin.Fct P) hZ4
    choose ρ r0 r1 using res
    obtain ⟨β, b1, b2⟩ := PT4.LocSys.form_four L (φ := φ) f0 (y := fun s => ρ (g s) • hz (P (g s))) (fun s => by
        have e : φ ⬝ᵥ hz (P (g s)) = 0 := (f2 _).2 (g s).2
        rw [dotProduct_smul, e, smul_zero])
      (fun x hx => f3 x fun i hi => by
        have := hx (g.symm ⟨i, hi⟩)
        rw [dotProduct_smul, smul_eq_mul, mul_eq_zero, or_iff_right (r0 _).ne'] at this
        simpa using this) (X := fun s => XA R t (g s)) (fun s => r1 _)
    refine ⟨β, fun i => by rw [b1]; exact f1 i, fun i => by rw [b1]; exact f2 i, fun y hy => ?_⟩
    have := b2 (g.symm ⟨y, hy⟩)
    simpa using this
  · obtain ⟨ν, rfl⟩ : ∃ ν, num ν = m := ⟨num m, Strength.num_num m⟩
    obtain ⟨h, h0, hF1⟩ := exists_h L (t (i, j)).2 (ht (i, j)).1 (ht (i, j)).2
    have d0 : L.π (dl (t (i, j)).1 h (t (i, j)).2 ν) = 0 := by fin_cases ν <;> simp [dl, h0, ht (i, j)]
    have val : ∀ w, L.pv (evn (kC i ν) (lC j ν) (nt ν) (dl (t (i, j)).1 h (t (i, j)).2 ν) ᵥ* S.map (algebraMap ℝ A)) ⬝ᵥ hz (P (ren a b w)) = (l w)⁻¹ * (evn (kC i ν) (lC j ν) (nt ν) (0 : ℝ) ⬝ᵥ Vf a b w) := fun w => by
      have e := c.val (evn (kC i ν) (lC j ν) (nt ν) (0 : ℝ) ᵥ* S) w
      rw [Matrix.vecMul_vecMul, c.SR, Matrix.vecMul_one] at e
      rw [PT4.LocSch.pv_vecMul, evn_pv _ _ _ d0, e, inv_mul_cancel_left₀ (c.pos w).ne']
    refine ⟨evn (kC i ν) (lC j ν) (nt ν) (dl (t (i, j)).1 h (t (i, j)).2 ν) ᵥ* S.map (algebraMap ℝ A), fun y => ?_, fun y => ?_, fun y hy => ?_⟩
    · obtain ⟨w, rfl⟩ := (ren a b).surjective y
      rw [val]; exact mul_nonneg (inv_pos.2 (c.pos w)).le (evn_supp i j ν w).1
    · obtain ⟨w, rfl⟩ := (ren a b).surjective y
      rw [val, mul_eq_zero, or_iff_right (inv_pos.2 (c.pos w)).ne', (evn_supp i j ν w).2, ← hs, mem]
    · obtain ⟨w, rfl⟩ := (ren a b).surjective y
      rw [XA_ren, c.dotA]
      exact five_kill t i j hF1 (hc _) ν w (by rw [← Strength.mset_five, ← hs]; exact (mem w).2 hy)

end chart
/-! ### Different parameters give different classes -/

/-- a linear map with the first row and column vectors as eigenvectors is a multiple of the identity -/
theorem scal (L : Loc A) (Φ : (Fin 5 → A) →ₗ[A] (Fin 5 → A)) (l k : Fin 4 → A) (U0 : Φ (uuA 0) = l 0 • uuA 0) (U1 : Φ (uuA 1) = l 1 • uuA 1) (U2 : Φ (uuA 2) = l 2 • uuA 2) (U3 : Φ (uuA 3) = l 3 • uuA 3)
    (W0 : Φ (vvA 0) = k 0 • vvA 0) (W1 : Φ (vvA 1) = k 1 • vvA 1) (W2 : Φ (vvA 2) = k 2 • vvA 2) (W3 : Φ (vvA 3) = k 3 • vvA 3) : ∃ ν : A, ∀ y, Φ y = ν • y := by
  obtain ⟨ν, h⟩ := eigA L Φ l k U0 U1 U2 U3 W0 W1 W2 W3
  have e2 : Φ ![0, 0, 1, 0, 0] = ν • ![0, 0, 1, 0, 0] := by have := h 0 0; simpa using this
  have e0 : Φ ![1, 0, 0, 0, 0] = ν • ![1, 0, 0, 0, 0] := by
    have q : (![1, 0, 0, 0, 0] : Fin 5 → A) = ![1, -0, 1, 0, 0] - ![0, 0, 1, 0, 0] := by ext i; fin_cases i <;> simp
    rw [q, map_sub, h, e2, smul_sub]
  have e1 : Φ ![0, 1, 0, 0, 0] = ν • ![0, 1, 0, 0, 0] := by
    have q : (![0, 1, 0, 0, 0] : Fin 5 → A) = ![0, -(-1), 1, 0, 0] - ![0, 0, 1, 0, 0] := by ext i; fin_cases i <;> simp
    rw [q, map_sub, h, e2, smul_sub]
  have r : uuA (0 : A) - (2 : A) • uuA 1 + uuA 2 = (2 : A) • ![1, 0, 0, 0, 0] := by ext i; fin_cases i <;> simp [uuA] <;> ring
  have r' := congrArg Φ r
  rw [map_add, map_sub, map_smul, map_smul, U0, U1, U2, e0] at r'
  have r0 := congrFun r' 0; have r3 := congrFun r' 3; have r4 := congrFun r' 4
  simp [uuA] at r0 r3 r4
  have a1 : l 1 = l 2 := by
    have : ((4 : ℕ) : A) * (l 1 - l 2) = 0 := by push_cast; linear_combination r3 + r4
    exact sub_eq_zero.1 ((natU L 4 (by norm_num)).mul_right_eq_zero.1 this)
  have a2 : l 1 = ν := by
    have : ((2 : ℕ) : A) * (l 1 - ν) = 0 := by push_cast; linear_combination r0 + 6 * a1
    exact sub_eq_zero.1 ((natU L 2 (by norm_num)).mul_right_eq_zero.1 this)
  have a0 : l 0 = ν := by linear_combination r4 + a1 + a2
  refine ⟨ν, fun y => ?_⟩
  have q : (2 : A) • y = (2 * y 0) • ![1, 0, 0, 0, 0] + (2 * y 1) • ![0, 1, 0, 0, 0] + (2 * y 2) • ![0, 0, 1, 0, 0] + (y 3 + y 4) • (uuA 0 - uuA 1 + (2 : A) • ![1, 0, 0, 0, 0]) + (2 * y 4) • uuA 0 := by
    ext i; fin_cases i <;> simp [uuA] <;> ring
  have q' : (2 : A) • Φ y = (2 : A) • (ν • y) := by
    rw [← map_smul, smul_comm (2 : A) ν y, q]
    simp only [map_add, map_sub, map_smul, e0, e1, e2, U0, U1, a0, a2]
    module
  exact (two_unit L).smul_left_cancel.1 q'

theorem uu_vec (m : ℕ) (hm : m < 4) : al A (Vf a b (.inr (.inl ((m : ℕ) : ZMod _)))) = uuA (m : A) := by
  have mB : mm (14 * b + 1) = 14 * b + 102 := rfl
  have e : Vf a b (.inr (.inl ((m : ℕ) : ZMod _))) = _ := vecU (N1 := 17 * a + 1) (C := gad a b) (show m + 1 < mm (14 * b + 1) by omega)
  rw [e]; funext k; fin_cases k <;> simp [al, uuA, map_ofNat] <;> ring

theorem vv_vec (m : ℕ) (hm : m < 4) : al A (Vf a b (.inl ((m : ℕ) : ZMod _))) = vvA (m : A) := by
  have nA : nn (17 * a + 1) ∅ = 17 * a + 102 := by simp only [nn, Finset.card_empty]
  have e : Vf a b (.inl ((m : ℕ) : ZMod _)) = _ := vecV (M1 := 14 * b + 1) (C := gad a b) (show m + 1 < nn (17 * a + 1) ∅ by omega)
  rw [e]; funext k; fin_cases k <;> simp [al, vvA, map_ofNat] <;> ring

theorem shA_inj {g g' : Fin 5 → A} {x0 z0 : A} (h : shA g x0 z0 = shA g' x0 z0) : g = g' := by
  rw [← shA_inv' g x0 z0, h, shA_inv']

section chart2
variable {P : NmP a b → Fin 4 → ℝ} {R S : Matrix (Fin 5) (Fin 5) ℝ} {l : Strength.Nms a b → ℝ}

theorem eqv_inj (c : Chart P R S l) {t t' : Fin a × Fin b → A × A} (ht : ∀ c, L.π (t c).1 = 0 ∧ L.π (t c).2 = 0) (ht' : ∀ c, L.π (t' c).1 = 0 ∧ L.π (t' c).2 = 0)
    (h : Eqv L (XA R t) (XA R t')) : t = t' := by
  obtain ⟨g, u, hu⟩ := h
  let Φ : (Fin 5 → A) →ₗ[A] (Fin 5 → A) := (Matrix.mulVecLin (S.map (algebraMap ℝ A))).comp (g.toLinearMap.comp (Matrix.mulVecLin (R.map (algebraMap ℝ A))))
  have SRA : S.map (algebraMap ℝ A) * R.map (algebraMap ℝ A) = 1 := by rw [← Matrix.map_mul, c.SR, Matrix.map_one _ (map_zero _) (map_one _)]
  have hΦ : ∀ w, Φ (EA t w) = u (ren a b w) • EA t' w := fun w => by
    show S.map (algebraMap ℝ A) *ᵥ g (R.map (algebraMap ℝ A) *ᵥ EA t w) = _
    rw [← XA_ren, (hu _).2, XA_ren, Matrix.mulVec_smul, Matrix.mulVec_mulVec, SRA, Matrix.one_mulVec]
  have cV : ∀ m : ℕ, m < 4 → Φ (vvA (m : A)) = u (ren a b (.inl ((m : ℕ) : ZMod _))) • vvA (m : A) := fun m hm => by
    have := hΦ (.inl ((m : ℕ) : ZMod _))
    have e : ∀ t : Fin a × Fin b → A × A, EA t (.inl ((m : ℕ) : ZMod _)) = vvA (m : A) := fun t => vv_vec m hm
    rwa [e, e] at this
  have cU : ∀ m : ℕ, m < 4 → Φ (uuA (m : A)) = u (ren a b (.inr (.inl ((m : ℕ) : ZMod _)))) • uuA (m : A) := fun m hm => by
    have := hΦ (.inr (.inl ((m : ℕ) : ZMod _)))
    have e : ∀ t : Fin a × Fin b → A × A, EA t (.inr (.inl ((m : ℕ) : ZMod _))) = uuA (m : A) := fun t => uu_vec m hm
    rwa [e, e] at this
  obtain ⟨ν, hν⟩ := scal L Φ (fun m => u (ren a b (.inr (.inl ((m : ℕ) : ZMod _))))) (fun m => u (ren a b (.inl ((m : ℕ) : ZMod _))))
    (by simpa using cU 0 (by norm_num)) (by simpa using cU 1 (by norm_num)) (by simpa using cU 2 (by norm_num)) (by simpa using cU 3 (by norm_num))
    (by simpa using cV 0 (by norm_num)) (by simpa using cV 1 (by norm_num)) (by simpa using cV 2 (by norm_num)) (by simpa using cV 3 (by norm_num))
  have νu : IsUnit ν := by
    have e := cV 0 (by norm_num)
    rw [hν] at e
    have e2 := congrFun e 2
    simp [vvA] at e2
    rw [e2]; exact L.unit (hu _).1.ne'
  obtain ⟨μ, hμ⟩ : ∃ μ, μ * ν = 1 := ⟨Ring.inverse ν, Ring.inverse_mul_cancel _ νu⟩
  have key : ∀ i j κ, gA (t (i, j)).1 (t (i, j)).2 κ = (μ * u (ren a b (.inr (.inr (.inl (i, j, κ)))))) • gA (t' (i, j)).1 (t' (i, j)).2 κ := fun i j κ => by
    have e := hΦ (.inr (.inr (.inl (i, j, κ))))
    rw [hν] at e
    refine shA_inj (x0 := ((12 + 17 * (i : ℕ) : ℤ) : A)) (z0 := ((6 + 14 * (j : ℕ) : ℤ) : A)) ?_
    rw [shA_smul, mul_smul]
    have e' : ν • shA (gA (t (i, j)).1 (t (i, j)).2 κ) ((12 + 17 * (i : ℕ) : ℤ) : A) ((6 + 14 * (j : ℕ) : ℤ) : A) = u (ren a b (.inr (.inr (.inl (i, j, κ))))) • shA (gA (t' (i, j)).1 (t' (i, j)).2 κ) ((12 + 17 * (i : ℕ) : ℤ) : A) ((6 + 14 * (j : ℕ) : ℤ) : A) := e
    rw [← e', smul_smul, hμ, one_smul]
  funext ⟨i, j⟩
  obtain ⟨h1, h2⟩ := p_inj L (ht (i, j)).1 (ht' (i, j)).1 (key i j 4) (key i j 5)
  exact Prod.ext h1 h2

end chart2
/-! ### Each realization over A comes from solutions of the cubics -/

section chart3
variable {P : NmP a b → Fin 4 → ℝ} {R S : Matrix (Fin 5) (Fin 5) ℝ} {l : Strength.Nms a b → ℝ}

/-- the evaluation at a cell -/
def ce (x : Strength.Cel a b) : Fin 5 → ℝ := ![1, (x.1.val : ℝ), (x.1.val : ℝ) ^ 2, (x.2.val : ℝ), (x.2.val : ℝ) ^ 2]

theorem ce_dot (x : Strength.Cel a b) (y : Fin 5 → ℝ) : ce x ⬝ᵥ y = TT (17 * a + 1) (14 * b + 1) ∅ x.1 x.2 y := by
  simp only [TT, T, pt, PT4.Acn.col0 (ZMod.val_lt x.1)]
  simp [ce, dotProduct, Fin.sum_univ_five]

theorem ce_pv (x : Strength.Cel a b) : L.pv (tP (ptA (x.1.val : A)) (ptA (x.2.val : A))) = ce x := by
  funext k; fin_cases k <;> simp [Loc.pv, tP, ptA, ce, -ZMod.natCast_val]

theorem ce_al (x : Strength.Cel a b) : tP (ptA (x.1.val : A)) (ptA (x.2.val : A)) = al A (ce x) := by
  funext k; fin_cases k <;> simp [al, tP, ptA, ce, -ZMod.natCast_val]

/-- the functions other than W_1, W_2 are known from the open cells -/
theorem const_mult (w : Strength.Nms a b) (hw : w ∉ Wset a b) {y : Fin 5 → A} (hy : L.pv y = Vf a b w)
    (h : ∀ t r, ok (17 * a + 1) (14 * b + 1) ∅ (gad a b) t r → Inc (17 * a + 1) (14 * b + 1) ∅ (gad a b) t r w → tP (ptA (t.val : A)) (ptA (r.val : A)) ⬝ᵥ y = 0) :
    ∃ u : A, 0 < L.π u ∧ y = u • al A (Vf a b w) := by
  have hA := gad_sys a b
  let J := {x : Strength.Cel a b // ok (17 * a + 1) (14 * b + 1) ∅ (gad a b) x.1 x.2 ∧ Inc (17 * a + 1) (14 * b + 1) ∅ (gad a b) x.1 x.2 w}
  let : Fintype J := Fintype.ofFinite _
  have w0 : Vf a b w ≠ 0 := fun e => by
    obtain ⟨t, r, o, k⟩ := PT4.Acn.out hA w
    refine k ((PT4.Acn.form_val hA o w).2.1 ?_)
    show TT _ _ _ _ _ (Vf a b w) = 0
    rw [e]; simp [TT, T]
  refine PT4.LocSb.mulA L (J := J) (fun x => tP (ptA (x.1.1.val : A)) (ptA (x.1.2.val : A))) w0 (fun x hx => ?_) (fun x => h _ _ x.2.1 x.2.2) (fun x => ?_) (ρ := 1) (ρ' := 1) one_pos one_pos (by rw [one_smul, hy]) (by rw [one_smul, pv_al])
  · have H : ∀ t r, ok (17 * a + 1) (14 * b + 1) ∅ (gad a b) t r → Inc (17 * a + 1) (14 * b + 1) ∅ (gad a b) t r w → TT (17 * a + 1) (14 * b + 1) ∅ t r x = 0 := fun t r o i => by
      have := hx ⟨(t, r), o, i⟩
      rw [ce_pv, ce_dot] at this; exact this
    rcases w with s | s | c
    · exact PT4.Acn.kerV hA s x H
    · exact PT4.Acn.kerU hA s x H
    · refine (PT4.Acn.layout hA).ker c ?_ x fun t r hr => H t r ((PT4.Acn.layout hA).rim_ok c t r hr) hr
      rcases c with g | d
      · show (g.2.2 : ℕ) < 4
        by_contra k
        exact hw ⟨⟨g, not_lt.1 k⟩, rfl⟩
      · trivial
  · show _ ⬝ᵥ al A (Vf a b w) = 0
    rw [ce_al, al_dot, ce_dot]
    have := (PT4.Acn.form_val hA x.2.1 w).2.2 x.2.2
    rw [show TT (17 * a + 1) (14 * b + 1) ∅ x.1.1 x.1.2 (Vf a b w) = 0 from this, map_zero]

/-- a form over A that is 0 at v_k, u_(l-1), u_l and whose residue is a multiple of the evaluation at the point is a multiple of the evaluation at a point of the grid edge -/
theorem edge_param (k m n : ℤ) {γ : Fin 5 → A} {c : ℝ} (c0 : c ≠ 0) (hγ : L.pv γ = c • evn k m n (0 : ℝ)) (h1 : γ ⬝ᵥ al A ![(k : ℝ) * (k + 1), -(2 * k + 1), 1, 0, 0] = 0)
    (h2 : γ ⬝ᵥ al A ![((m : ℝ) - 1) * m, 0, 0, -(2 * m - 1), 1] = 0) (h3 : γ ⬝ᵥ al A ![(m : ℝ) * (m + 1), 0, 0, -(2 * m + 1), 1] = 0) :
    ∃ δ : A, L.π δ = 0 ∧ ∀ y, γ ⬝ᵥ y = 0 → evn k m n δ ⬝ᵥ y = 0 := by
  have q0 : L.π (γ 0) = c * 20 := by have := congrFun hγ 0; simpa [Loc.pv, evn] using this
  have q1 : L.π (γ 1) = c * (20 * k + n) := by have := congrFun hγ 1; simpa [Loc.pv, evn] using this
  have u0 : IsUnit (γ 0) := L.unit (by rw [q0]; exact mul_ne_zero c0 (by norm_num))
  simp [dotProduct, Fin.sum_univ_five, al, map_ofNat] at h1 h2 h3
  have e3 : γ 3 = m * γ 0 := by
    have : ((2 : ℕ) : A) * (γ 3 - m * γ 0) = 0 := by push_cast; linear_combination h2 - h3
    exact sub_eq_zero.1 ((natU L 2 (by norm_num)).mul_right_eq_zero.1 this)
  have e4 : γ 4 = m ^ 2 * γ 0 := by linear_combination h3 + (2 * m + 1) * e3
  have e2 : γ 2 = (2 * k + 1) * γ 1 - k * (k + 1) * γ 0 := by linear_combination h1
  obtain ⟨i, hi⟩ : ∃ i, i * γ 0 = 1 := ⟨Ring.inverse (γ 0), Ring.inverse_mul_cancel _ u0⟩
  have qi : L.π i * (c * 20) = 1 := by have := congrArg L.π hi; rwa [map_mul, q0, map_one] at this
  have n20 : (20 : A) * algebraMap ℝ A ((n : ℝ) / 20) = n := by
    have : (20 : A) = algebraMap ℝ A 20 := by simp [map_ofNat]
    rw [this, ← map_mul, mul_div_cancel₀ _ (by norm_num), map_intCast]
  refine ⟨i * γ 1 - k - algebraMap ℝ A ((n : ℝ) / 20), ?_, fun y hy => ?_⟩
  · rw [map_sub, map_sub, map_mul, q1, map_intCast, AlgHom.commutes]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    linear_combination ((k : ℝ) + n / 20) * qi
  · apply u0.mul_right_eq_zero.1
    rw [evn_dot]
    simp only [dotProduct, Fin.sum_univ_five] at hy
    rw [e3, e4, e2] at hy
    linear_combination 20 * hy + (20 * γ 1 * y 1 + 20 * (2 * k + 1) * γ 1 * y 2) * hi - γ 0 * (y 1 + (2 * k + 1) * y 2) * n20

theorem surj (c : Chart P R S l) (hP : IsPab a b P) {X : NmP a b → Fin 5 → A} (h : AReal L P X) :
    ∃ t : Fin a × Fin b → A × A, (∀ c, L.π (t c).1 = 0 ∧ L.π (t c).2 = 0) ∧ (∀ c, cub (t c).1 (t c).2 = 0) ∧ Eqv L (XA R t) X := by
  classical
  have fin : Finite (NmP a b) := Finite.of_equiv _ (ren a b)
  have hA := gad_sys a b
  have iso := proj_combIso (model_proj hP.isModel)
  have SRA : S.map (algebraMap ℝ A) * R.map (algebraMap ℝ A) = 1 := by rw [← Matrix.map_mul, c.SR, Matrix.map_one _ (map_zero _) (map_one _)]
  have RSA : R.map (algebraMap ℝ A) * S.map (algebraMap ℝ A) = 1 := mul_eq_one_comm.1 SRA
  have mapS : ∀ w, S *ᵥ hz (P (ren a b w)) = (l w)⁻¹ • Vf a b w := fun w => by
    have e := congrArg (fun x => S *ᵥ x) (c.map w)
    simp only [Matrix.mulVec_mulVec, c.SR, Matrix.one_mulVec, Matrix.mulVec_smul] at e
    rw [e, smul_smul, inv_mul_cancel₀ (c.pos w).ne', one_smul]
  choose ρ ρ0 eρ using h.res
  let κ : Strength.Nms a b → ℝ := fun w => l w * (ρ (ren a b w))⁻¹
  have κ0 : ∀ w, 0 < κ w := fun w => mul_pos (c.pos w) (inv_pos.2 (ρ0 _))
  let W : Strength.Nms a b → Fin 5 → A := fun w => algebraMap ℝ A (κ w) • (S.map (algebraMap ℝ A) *ᵥ X (ren a b w))
  have W0 : ∀ w, L.pv (W w) = Vf a b w := fun w => by
    show L.pv (algebraMap ℝ A _ • _) = _
    rw [pv_smulR, PT4.LocSch.pv_mulVec, eρ, Matrix.mulVec_smul, mapS, smul_smul, smul_smul]
    have x1 := (c.pos w).ne'; have x2 := (ρ0 (ren a b w)).ne'
    rw [show κ w * ρ (ren a b w) * (l w)⁻¹ = 1 by simp only [κ]; field_simp, one_smul]
  -- the forms of the facets
  have form : ∀ F : Set (Strength.Nms a b), PT4Fin.IsFacet (acn a b) F → ∃ β : Fin 5 → A, (∀ w, L.pv β ⬝ᵥ Vf a b w = 0 ↔ w ∈ F) ∧ ∀ w ∈ F, β ⬝ᵥ W w = 0 := fun F hF => by
    obtain ⟨α, -, a2, a3⟩ := h.fac _ (comb_facet iso F hF)
    refine ⟨α ᵥ* R.map (algebraMap ℝ A), fun w => ?_, fun w hw => ?_⟩
    · rw [PT4.LocSch.pv_vecMul, c.val, mul_eq_zero, or_iff_right (c.pos w).ne', a2]
      exact (ren a b).injective.mem_set_image
    · show _ ⬝ᵥ (algebraMap ℝ A _ • _) = 0
      rw [dotProduct_smul, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, RSA, Matrix.one_mulVec, a3 _ (Set.mem_image_of_mem _ hw), smul_zero]
  -- the open cells
  have cell : ∀ t r, ok (17 * a + 1) (14 * b + 1) ∅ (gad a b) t r → ∃ β : Fin 5 → A, L.pv β = ce (t, r) ∧ ∀ w, Inc (17 * a + 1) (14 * b + 1) ∅ (gad a b) t r w → β ⬝ᵥ W w = 0 := fun t r o => by
    have hF := Strength.cset_facet (t, r) o
    obtain ⟨β, b1, b2⟩ := form _ hF
    obtain ⟨k, hk⟩ := c.uniq hP hF (x := ce (t, r)) (x' := L.pv β) (fun w hw => by rw [ce_dot]; exact (PT4.Acn.form_val hA o w).2.2 hw) (fun w hw => (b1 w).2 hw)
      (fun e => by have := congrFun e 0; simp [ce] at this)
    have k0 : k ≠ 0 := by
      rintro rfl
      exact inc_ne_univ t r (Set.eq_univ_of_forall fun w => (b1 w).1 (by rw [hk, zero_smul, zero_dotProduct]))
    refine ⟨algebraMap ℝ A k⁻¹ • β, by rw [pv_smulR, hk, smul_smul, inv_mul_cancel₀ k0, one_smul], fun w hw => by rw [smul_dotProduct, b2 w hw, smul_zero]⟩
  choose! FA f1 f2 using cell
  obtain ⟨N, Nr, Nz⟩ := int_data (L := L) hA W FA W0 (fun t r o x => by rw [f1 t r o, ce_dot]; rfl) f2
  have Nu : IsUnit N.det := det_unit L _ (by rw [Nr, Matrix.det_one]; exact one_ne_zero)
  let Y : Strength.Nms a b → Fin 5 → A := fun w => N *ᵥ W w
  have Yr : ∀ w, L.pv (Y w) = Vf a b w := fun w => by
    show L.pv (N *ᵥ W w) = _
    rw [pv_mulVecA, Nr, Matrix.one_mulVec, W0]
  have cst : ∀ w, w ∉ Wset a b → ∃ u : A, 0 < L.π u ∧ Y w = u • al A (Vf a b w) := fun w hw => const_mult w hw (Yr w) fun t r o i => Nz t r o w i
  -- the points
  have pts : ∀ i j ν, ∃ δ : A, L.π δ = 0 ∧ ∀ w ∈ five i j ν, evn (kC i ν) (lC j ν) (nt ν) δ ⬝ᵥ Y w = 0 := fun i j ν => by
    have hF := Strength.mset_facet (a := a) (b := b) (i, j, num ν)
    obtain ⟨β, b1, b2⟩ := form _ hF
    let γ : Fin 5 → A := β ᵥ* N⁻¹
    have γY : ∀ w, γ ⬝ᵥ Y w = β ⬝ᵥ W w := fun w => by
      show (β ᵥ* N⁻¹) ⬝ᵥ (N *ᵥ W w) = _
      rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ Nu, Matrix.one_mulVec]
    have γr : L.pv γ = L.pv β := by
      have e : γ ᵥ* N = β := by
        show (β ᵥ* N⁻¹) ᵥ* N = β
        rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ Nu, Matrix.vecMul_one]
      have e2 : L.pv (γ ᵥ* N) = L.pv γ ᵥ* N.map L.π := by funext k; simp [Loc.pv, Matrix.vecMul, dotProduct, map_sum, map_mul]
      rw [← e, e2, Nr, Matrix.vecMul_one]
    obtain ⟨k, hk⟩ := c.uniq hP hF (x := evn (kC i ν) (lC j ν) (nt ν) (0 : ℝ)) (x' := L.pv β) (fun w hw => (evn_supp i j ν w).2.2 hw) (fun w hw => (b1 w).2 hw)
      (fun e => by have := congrFun e 0; simp [evn] at this)
    have k0 : k ≠ 0 := by
      rintro rfl
      exact hF.2.1 (Set.eq_univ_of_forall fun w => (b1 w).1 (by rw [hk, zero_smul, zero_dotProduct]))
    have kill : ∀ w ∈ five i j ν, γ ⬝ᵥ Y w = 0 := fun w hw => by rw [γY]; exact b2 w (by rw [Strength.mset_five]; exact hw)
    have kill' : ∀ w ∈ five i j ν, w ∉ Wset a b → γ ⬝ᵥ al A (Vf a b w) = 0 := fun w hw hn => by
      obtain ⟨u, u0, e⟩ := cst w hn
      have := kill w hw
      rw [e, dotProduct_smul, smul_eq_mul] at this
      exact (L.unit u0.ne').mul_right_eq_zero.1 this
    obtain ⟨v1, v2, v3⟩ := three_vec i j ν
    obtain ⟨δ, d0, d1⟩ := edge_param (L := L) (kC i ν) (lC j ν) (nt ν) (γ := γ) k0 (by rw [γr, hk]) (by
        rw [← v1]; exact kill' _ (Or.inl rfl) (by rintro ⟨g, h⟩; cases h)) (by
        rw [← v2]; exact kill' _ (Or.inr (Or.inl rfl)) (by rintro ⟨g, h⟩; cases h)) (by
        rw [← v3]; exact kill' _ (Or.inr (Or.inr (Or.inl rfl))) (by rintro ⟨g, h⟩; cases h))
    exact ⟨δ, d0, fun w hw => d1 _ (kill w hw)⟩
  choose δ d0 d1 using pts
  have dz : ∀ (i : Fin a) (j : Fin b) (ν : Fin 7), 3 ≤ (ν : ℕ) → δ i j ν = 0 := fun i j ν hν => by
    obtain ⟨z4, z5⟩ := tabR1 ν hν
    obtain ⟨-, z6⟩ := tabR0 ν (z1 ν) (Or.inl rfl) z4
    have hw : (.inr (.inr (.inl (i, j, z1 ν))) : Strength.Nms a b) ∉ Wset a b := by
      rintro ⟨⟨g, k⟩, h⟩
      have h := Sum.inl.inj (Sum.inr.inj (Sum.inr.inj h))
      subst h
      exact absurd z4 (not_lt.2 k)
    obtain ⟨u, u0, e⟩ := cst _ hw
    have k := d1 i j ν _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    rw [e, dotProduct_smul, smul_eq_mul] at k
    have k := (L.unit u0.ne').mul_right_eq_zero.1 k
    rw [al_gad] at k
    have k : evn (kk ν) (ll ν) (nt ν) (δ i j ν) ⬝ᵥ (fun m => (cr (z1 ν) m : A)) = 0 := (evn_sh (kk ν) (ll ν) (nt ν) (12 + 17 * (i : ℕ)) (6 + 14 * (j : ℕ)) (δ i j ν) _).symm.trans k
    rw [evn_dot] at k
    have z7 := congrArg (Int.cast : ℤ → A) z6
    push_cast at z7
    have k2 : ((20 * (cr (z1 ν) 1 + (2 * kk ν + 1) * cr (z1 ν) 2) : ℤ) : A) * δ i j ν = 0 := by push_cast; linear_combination k - z7
    refine (L.unit (a := ((20 * (cr (z1 ν) 1 + (2 * kk ν + 1) * cr (z1 ν) 2) : ℤ) : A)) ?_).mul_right_eq_zero.1 k2
    rw [map_intCast]; exact_mod_cast mul_ne_zero (by norm_num) z5
  -- the two caps of a copy
  let t : Fin a × Fin b → A × A := fun c => (δ c.1 c.2 0, δ c.1 c.2 2)
  have cop : ∀ i j, cub (t (i, j)).1 (t (i, j)).2 = 0 ∧ (∃ u : A, 0 < L.π u ∧ Y (.inr (.inr (.inl (i, j, 4)))) = u • EA t (.inr (.inr (.inl (i, j, 4))))) ∧
      ∃ u : A, 0 < L.π u ∧ Y (.inr (.inr (.inl (i, j, 5)))) = u • EA t (.inr (.inr (.inl (i, j, 5)))) := fun i j => by
    let e : Fin 6 → Fin 5 → A := fun κ => shA (Y (.inr (.inr (.inl (i, j, κ))))) (-((12 + 17 * (i : ℕ) : ℤ) : A)) (-((6 + 14 * (j : ℕ) : ℤ) : A))
    have he : ∀ κ, Y (.inr (.inr (.inl (i, j, κ)))) = shA (e κ) ((12 + 17 * (i : ℕ) : ℤ) : A) ((6 + 14 * (j : ℕ) : ℤ) : A) := fun κ => (shA_inv _ _ _).symm
    have e2 : ∀ κ, L.π (e κ 2) = co κ 0 := fun κ => by
      show L.π (Y (.inr (.inr (.inl (i, j, κ)))) 2) = _
      have := congrFun (Yr (.inr (.inr (.inl (i, j, κ))))) 2
      exact this
    have E : ∀ ν κ, κ = z1 ν ∨ κ = z2 ν → evn (kk ν) (ll ν) (nt ν) (δ i j ν) ⬝ᵥ e κ = 0 := fun ν κ hκ => by
      have k := d1 i j ν (.inr (.inr (.inl (i, j, κ)))) (by
        rcases hκ with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))
      rw [he] at k
      exact (evn_sh (kk ν) (ll ν) (nt ν) (12 + 17 * (i : ℕ)) (6 + 14 * (j : ℕ)) (δ i j ν) _).symm.trans k
    have E33 := E 3 4 (by decide); have E44 := E 4 4 (by decide)
    have E55 := E 5 5 (by decide); have E66 := E 6 5 (by decide)
    rw [dz i j 3 (by decide)] at E33; rw [dz i j 4 (by decide)] at E44
    rw [dz i j 5 (by decide)] at E55; rw [dz i j 6 (by decide)] at E66
    obtain ⟨F, u, u0, hu⟩ := one_eq L (x := δ i j 0) (h := δ i j 1) (y := δ i j 2) (e := e 4) (d0 i j 0) (by rw [e2]; norm_num [co]) (E 0 4 (by decide)) (E 1 4 (by decide)) (E 2 4 (by decide)) E33 E44
    obtain ⟨C, v, v0, hv⟩ := two_eq' L (x := δ i j 0) (h := δ i j 1) (y := δ i j 2) (e := e 5) (d0 i j 0) (d0 i j 2) (by rw [e2]; norm_num [co]) F (E 0 5 (by decide)) (E 1 5 (by decide)) (E 2 5 (by decide)) E55 E66
    refine ⟨C, ⟨u, u0, ?_⟩, v, v0, ?_⟩
    · rw [he, hu, shA_smul]; rfl
    · rw [he, hv, shA_smul]; rfl
  have all : ∀ w, ∃ u : A, 0 < L.π u ∧ Y w = u • EA t w := fun w => by
    by_cases hw : w ∈ Wset a b
    · obtain ⟨⟨⟨i, j, κ⟩, k⟩, rfl⟩ := hw
      obtain rfl | rfl : κ = 4 ∨ κ = 5 := kind45 (by simpa using k)
      · exact (cop i j).2.1
      · exact (cop i j).2.2
    · obtain ⟨u, u0, e⟩ := cst w hw
      exact ⟨u, u0, by rw [EA_off t hw]; exact e⟩
  refine ⟨t, fun c => ⟨d0 _ _ _, d0 _ _ _⟩, fun c => (cop c.1 c.2).1, (Eqv.equivalence L _ _).symm ?_⟩
  choose u u0 hu using all
  let Q := R.map (algebraMap ℝ A) * N * S.map (algebraMap ℝ A)
  have Qu : IsUnit Q.det := by
    have h3 : (R.map (algebraMap ℝ A)).det * (S.map (algebraMap ℝ A)).det = 1 := by rw [← Matrix.det_mul, RSA, Matrix.det_one]
    have : Q.det = N.det := by
      show (_ * N * _).det = _
      rw [Matrix.det_mul, Matrix.det_mul]; linear_combination N.det * h3
    rw [this]; exact Nu
  refine ⟨glm Q Qu, fun y => algebraMap ℝ A (κ ((ren a b).symm y))⁻¹ * u ((ren a b).symm y), fun y => ?_⟩
  obtain ⟨w, rfl⟩ := (ren a b).surjective y
  simp only [Equiv.symm_apply_apply]
  refine ⟨by rw [map_mul, AlgHom.commutes]; exact mul_pos (inv_pos.2 (κ0 w)) (u0 w), ?_⟩
  have e1 : S.map (algebraMap ℝ A) *ᵥ X (ren a b w) = algebraMap ℝ A (κ w)⁻¹ • W w := by
    show _ = algebraMap ℝ A (κ w)⁻¹ • (algebraMap ℝ A (κ w) • _)
    rw [smul_smul, ← map_mul, inv_mul_cancel₀ (κ0 w).ne', map_one, one_smul]
  rw [glm_apply, XA_ren]
  show (R.map (algebraMap ℝ A) * N * S.map (algebraMap ℝ A)) *ᵥ _ = _
  rw [← Matrix.mulVec_mulVec, e1, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec, show N *ᵥ W w = _ from hu w, Matrix.mulVec_smul, smul_smul]

end chart3
/-! ### The local isomorphism -/

section main
open MvPolynomial PT4.Ger PT4.GConv PT4.LocSco

/-- the ab cubics in the 2ab unknowns (x_c, y_c) -/
noncomputable def cubs (a b : ℕ) (c : Fin a × Fin b) : MvPolynomial ((Fin a × Fin b) × Fin 2) ℝ :=
  (C 28 - C 20 * X (c, 1)) * X (c, 0) ^ 2 - C 36 * (X (c, 0) * X (c, 1)) + (C 135 - C 150 * X (c, 0)) * X (c, 1) ^ 2

theorem cubs_val (y : (Fin a × Fin b) × Fin 2 → A) (c : Fin a × Fin b) : aeval y (cubs a b c) = cub (y (c, 0)) (y (c, 1)) := by
  simp [cubs, cub, map_ofNat]; try ring

/-- the parameters of a solution of the cubics -/
def prm (y : (Fin a × Fin b) × Fin 2 → A) (c : Fin a × Fin b) : A × A := (y (c, 0), y (c, 1))

/-- **THE NORMALIZED SYSTEMS OF P(a,b) ARE LOCALLY ISOMORPHIC TO THE PRODUCT OF THE NODES.**
WORDS. "Let a, b be natural numbers, let P = P(a,b), and let the five vertices, the tree and the forms of the facets be chosen in any way. The normalized system of P at p is locally isomorphic to the system of the ab equations (28 - 20 y_c) x_c^2 - 36 x_c y_c + (135 - 150 x_c) y_c^2 = 0 in the 2ab unknowns x_c, y_c at 0."
HAND PROOF. Parts (1) to (6) of the proof at the top of this file.
FIDELITY. `IsPab a b P` says that P is the polytope P(a,b) of the paper (as in Proposition 12.6), `Norm P α B T` that α are supporting forms of the facets, B five vertices with independent vectors and T a spanning tree of the graph of the non-incident pairs, `nsys` is the normalized system and `npt` the point p = (x_i, a_F).
`LocIso` is the relation "locally isomorphic" of the paper: quotients of real polynomials with denominators D, E, D(p) ≠ 0, E(0) ≠ 0, that are inverse bijections between the solutions with D a unit and with E a unit over EVERY commutative ℝ-algebra. The numbers a, b can be 0 here; then the system of cubics is empty. No hypothesis is a cited theorem. -/
theorem locIso_cubs {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) {α : Fac P → Fin 5 → ℝ} {B : Fin 5 → NmP a b} {T : SimpleGraph (NmP a b ⊕ Fac P)} (N : Norm P α B T) :
    LocIso (nsys P α B T) (npt P α) (cubs a b) fun _ => 0 := by
  have hPv := ((prop_acnunique a b).2 P hP).1
  have fin : Finite (NmP a b) := Finite.of_equiv _ (ren a b)
  obtain ⟨R, S, l, c⟩ := exists_chart hP
  have h0 : ∀ {A : Type} [CommRing A] [Algebra ℝ A] {L : Loc A} (y : Zl (cubs a b) (fun _ => 0) L), ∀ c, L.π (prm y.1 c).1 = 0 ∧ L.π (prm y.1 c).2 = 0 := fun y c => ⟨y.2.1 _, y.2.1 _⟩
  have h1 : ∀ {A : Type} [CommRing A] [Algebra ℝ A] {L : Loc A} (y : Zl (cubs a b) (fun _ => 0) L), ∀ c, cub (prm y.1 c).1 (prm y.1 c).2 = 0 := fun y c => (cubs_val _ c).symm.trans (y.2.2 c)
  refine iso_norm hPv (H := cubs a b) (q := fun _ => 0) (fun k => by rw [cubs_val]; simp [cub]) (fun A _ _ L y => Quotient.mk _ ⟨XA R (prm y.1), areal_XA c hP (h0 y) (h1 y)⟩) (fun A _ _ L => ⟨fun y y' e => ?_, fun z => ?_⟩) (fun A B _ _ _ _ LA LB φ hφ y => ?_) N
  · have e := eqv_inj c (h0 y) (h0 y') (Quotient.exact e)
    refine Subtype.ext (funext fun ⟨s, k⟩ => ?_)
    have := congrFun e s
    fin_cases k
    · exact congrArg Prod.fst this
    · exact congrArg Prod.snd this
  · obtain ⟨⟨X, hX⟩, rfl⟩ := Quotient.exists_rep z
    obtain ⟨t, t0, t1, t2⟩ := surj c hP hX
    have e : prm (fun s : (Fin a × Fin b) × Fin 2 => if s.2 = 0 then (t s.1).1 else (t s.1).2) = t := by funext s; simp [prm]
    refine ⟨⟨fun s => if s.2 = 0 then (t s.1).1 else (t s.1).2, fun s => ?_, fun k => ?_⟩, Quotient.sound ?_⟩
    · show L.π (if s.2 = 0 then _ else _) = 0
      split_ifs
      exacts [(t0 _).1, (t0 _).2]
    · rw [cubs_val]; simpa using t1 k
    · show Eqv L (XA R (prm _)) X
      rw [e]; exact t2
  · refine congrArg (Quotient.mk _) (Subtype.ext ?_)
    funext i k
    have alφ : ∀ x : Fin 5 → ℝ, (fun m => φ (al A x m)) = al B x := fun x => by funext m; exact φ.commutes _
    have e : ∀ w, (fun m => φ (EA (prm y.1) w m)) = EA (prm fun s => φ (y.1 s)) w := fun w => by
      by_cases hw : w ∈ Wset a b
      · obtain ⟨⟨⟨i, j, κ⟩, k⟩, rfl⟩ := hw
        show (fun m => φ (shA (gA _ _ κ) _ _ m)) = shA (gA _ _ κ) _ _
        obtain rfl | rfl : κ = 4 ∨ κ = 5 := kind45 (by simpa using k)
        · funext m; fin_cases m <;> simp [shA, gA, p1, prm, map_ofNat]
        · funext m; fin_cases m <;> simp [shA, gA, p2, prm, map_ofNat]
      · rw [EA_off _ hw, EA_off _ hw]; exact alφ _
    show φ ((R.map (algebraMap ℝ A) *ᵥ EA (prm y.1) ((ren a b).symm i)) k) = (R.map (algebraMap ℝ B) *ᵥ EA (prm fun s => φ (y.1 s)) ((ren a b).symm i)) k
    rw [← e]
    simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

/-- there are such polytopes and normalizations: P(a,b) exists, and each choice of supporting forms is a part of a normalization -/
theorem exists_norm_pab (a b : ℕ) : (∃ P, IsPab a b P) ∧ ∀ P, IsPab a b P → ∀ α : Fac P → Fin 5 → ℝ, Supp P α → ∃ B T, Norm P α B T := by
  refine ⟨(prop_acnunique a b).1, fun P hP α hα => ?_⟩
  have : Finite (NmP a b) := Finite.of_equiv _ (ren a b)
  let : Fintype (NmP a b) := Fintype.ofFinite _
  obtain ⟨hv, -, hn⟩ := (prop_acnunique a b).2 P hP
  exact exists_norm hv hn hα

end main
/-! ### The complex solutions and the linearized equations -/

section consequences
open MvPolynomial PT4.Ger PT4.GConv PT4.LocSco TrivSqZeroExt Topology

section tangent
variable {σ κ τ l : Type} [Fintype σ] [Fintype τ] {K : Type} [Field K] [Algebra ℝ K]

/-- the derivative of f at the real point p in the direction ξ -/
noncomputable def dd (p : σ → ℝ) (f : MvPolynomial σ ℝ) (ξ : σ → K) : K := ∑ s, algebraMap ℝ K (aeval p (pderiv s f)) * ξ s

/-- the solutions over K of the linearized equations of G at p -/
def lin (K : Type) [Field K] [Algebra ℝ K] (G : κ → MvPolynomial σ ℝ) (p : σ → ℝ) : Submodule K (σ → K) where
  carrier := {ξ | ∀ k, dd p (G k) ξ = 0}
  zero_mem' := fun k => by simp [dd]
  add_mem' := fun {x y} hx hy k => by
    have h1 := hx k; have h2 := hy k
    simp only [dd] at h1 h2 ⊢
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, h1, h2, add_zero]
  smul_mem' := fun c x hx k => by
    have h1 := hx k
    simp only [dd] at h1 ⊢
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, h1, mul_zero]

/-- the point p + ε ξ -/
def dpt (p : σ → ℝ) (ξ : σ → K) (s : σ) : TrivSqZeroExt K K := inl (algebraMap ℝ K (p s)) + inr (ξ s)

theorem dual_val (p : σ → ℝ) (ξ : σ → K) (f : MvPolynomial σ ℝ) : aeval (dpt p ξ) f = inl (algebraMap ℝ K (aeval p f)) + inr (dd p f ξ) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C r => simp [dd, algebraMap_eq_inl']
  | add f g hf hg =>
    rw [map_add, hf, hg]
    have : dd p (f + g) ξ = dd p f ξ + dd p g ξ := by simp only [dd, map_add, add_mul, Finset.sum_add_distrib]
    rw [this]
    ext <;> simp
  | mul_X f n hf =>
    rw [map_mul, hf, aeval_X]
    have : dd p (f * X n) ξ = algebraMap ℝ K (p n) * dd p f ξ + algebraMap ℝ K (aeval p f) * ξ n := by
      have h : ∀ s, algebraMap ℝ K (aeval p (pderiv s (f * X n))) * ξ s = algebraMap ℝ K (p n) * (algebraMap ℝ K (aeval p (pderiv s f)) * ξ s) + if s = n then algebraMap ℝ K (aeval p f) * ξ n else 0 := fun s => by
        rw [Derivation.leibniz, pderiv_X]
        by_cases e : s = n
        · subst e; simp; ring
        · rw [Pi.single_eq_of_ne (Ne.symm e)]; simp [e]; ring
      simp only [dd, h, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [this]
    ext
    · simp [dpt]
    · simp [dpt]; ring

theorem quot_val {p : σ → ℝ} {N D : MvPolynomial σ ℝ} {c : ℝ} (hD : aeval p D ≠ 0) (hN : aeval p N = c * aeval p D) (ξ : σ → K) {w : TrivSqZeroExt K K} (hw : aeval (dpt p ξ) D * w = 1) :
    aeval (dpt p ξ) N * w = inl (algebraMap ℝ K c) + inr ((algebraMap ℝ K (aeval p D))⁻¹ * (dd p N ξ - algebraMap ℝ K c * dd p D ξ)) := by
  have a0 : algebraMap ℝ K (aeval p D) ≠ 0 := (map_ne_zero _).2 hD
  have e : aeval (dpt p ξ) N = (inl (algebraMap ℝ K c) + inr ((algebraMap ℝ K (aeval p D))⁻¹ * (dd p N ξ - algebraMap ℝ K c * dd p D ξ))) * aeval (dpt p ξ) D := by
    rw [dual_val, dual_val, hN, map_mul]
    generalize algebraMap ℝ K (aeval p D) = A at a0 ⊢
    ext
    · simp
    · simp; field_simp; ring
  rw [e, mul_assoc, hw, mul_one]

theorem exists_inv {p : σ → ℝ} {D : MvPolynomial σ ℝ} (hD : aeval p D ≠ 0) (ξ : σ → K) : ∃ w, aeval (dpt p ξ) D * w = 1 := by
  have a0 : algebraMap ℝ K (aeval p D) ≠ 0 := (map_ne_zero _).2 hD
  refine ⟨inl (algebraMap ℝ K (aeval p D))⁻¹ - inr ((algebraMap ℝ K (aeval p D))⁻¹ ^ 2 * dd p D ξ), ?_⟩
  rw [dual_val]
  generalize algebraMap ℝ K (aeval p D) = A at a0 ⊢
  ext
  · simp [a0]
  · simp; field_simp; ring

theorem lin_iff (G : κ → MvPolynomial σ ℝ) {p : σ → ℝ} (hp : ∀ k, aeval p (G k) = 0) (ξ : σ → K) : ξ ∈ lin K G p ↔ ∀ k, aeval (dpt p ξ) (G k) = 0 := by
  refine forall_congr' fun k => ?_
  rw [dual_val, hp, map_zero, inl_zero, zero_add]
  exact ⟨fun h => by rw [h, inr_zero], fun h => by simpa using congrArg snd h⟩

theorem LocIso.symm' {G : κ → MvPolynomial σ ℝ} {p : σ → ℝ} {H : l → MvPolynomial τ ℝ} {q : τ → ℝ} (h : LocIso G p H q) : LocIso H q G p := by
  obtain ⟨D, N, E, M, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨E, M, D, N, h2, h1, h4, h3, h6, h5⟩

theorem lin_le {G : κ → MvPolynomial σ ℝ} {p : σ → ℝ} {H : l → MvPolynomial τ ℝ} {q : τ → ℝ} (hp : ∀ k, aeval p (G k) = 0) (hq : ∀ k, aeval q (H k) = 0) (h : LocIso G p H q) :
    finrank K (lin K G p) ≤ finrank K (lin K H q) := by
  obtain ⟨D, N, E, M, h1, h2, h3, h4, h5, h6⟩ := h
  let d : (σ → K) → τ → K := fun ξ j => (algebraMap ℝ K (aeval p D))⁻¹ * (dd p (N j) ξ - algebraMap ℝ K (q j) * dd p D ξ)
  have hd : ∀ ξ ∈ lin K G p, d ξ ∈ lin K H q ∧ ∀ i, ξ i = (algebraMap ℝ K (aeval q E))⁻¹ * (dd q (M i) (d ξ) - algebraMap ℝ K (p i) * dd q E (d ξ)) := fun ξ hξ => by
    obtain ⟨u, hu⟩ := exists_inv h1 ξ
    obtain ⟨k1, w, hw, k2⟩ := h5 _ (dpt p ξ) u ((lin_iff G hp ξ).1 hξ) hu
    have e : (fun j => aeval (dpt p ξ) (N j) * u) = dpt q (d ξ) := funext fun j => quot_val h1 (h3 j) ξ hu
    rw [e] at k1 hw k2
    refine ⟨(lin_iff H hq _).2 k1, fun i => ?_⟩
    have := k2 i
    rw [quot_val h2 (h4 i) _ hw] at this
    have := congrArg snd this
    simpa [dpt] using this.symm
  have add : ∀ f (x y : σ → K), dd p f (x + y) = dd p f x + dd p f y := fun f x y => by simp only [dd, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have smu : ∀ f c (x : σ → K), dd p f (c • x) = c * dd p f x := fun f c x => by simp only [dd, Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, Finset.mul_sum]
  let L : lin K G p →ₗ[K] lin K H q :=
    { toFun := fun ξ => ⟨d ξ.1, (hd _ ξ.2).1⟩
      map_add' := fun x y => Subtype.ext (funext fun j => by simp only [d, Submodule.coe_add, add, Pi.add_apply]; ring)
      map_smul' := fun c x => Subtype.ext (funext fun j => by simp only [d, Submodule.coe_smul, smu, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring) }
  refine LinearMap.finrank_le_finrank_of_injective (f := L) fun x y e => Subtype.ext (funext fun i => ?_)
  have e : d x.1 = d y.1 := congrArg Subtype.val e
  rw [(hd _ x.2).2 i, (hd _ y.2).2 i, e]

/-- locally isomorphic systems have linearized equations with solution spaces of the same dimension -/
theorem lin_eq {G : κ → MvPolynomial σ ℝ} {p : σ → ℝ} {H : l → MvPolynomial τ ℝ} {q : τ → ℝ} (hp : ∀ k, aeval p (G k) = 0) (hq : ∀ k, aeval q (H k) = 0) (h : LocIso G p H q) :
    finrank K (lin K G p) = finrank K (lin K H q) := le_antisymm (lin_le hp hq h) (lin_le hq hp (LocIso.symm' h))

end tangent

theorem lin_cubs (K : Type) [Field K] [Algebra ℝ K] (a b : ℕ) : finrank K (lin K (cubs a b) fun _ => 0) = 2 * (a * b) := by
  have h0 : ∀ k, aeval (fun _ => (0 : ℝ)) (cubs a b k) = 0 := fun k => by rw [cubs_val]; simp [cub]
  have e : lin K (cubs a b) (fun _ => 0) = ⊤ := by
    refine eq_top_iff.2 fun ξ _ => (lin_iff _ h0 ξ).2 fun k => ?_
    rw [cubs_val]
    ext <;> simp [cub, dpt, pow_two]
  rw [e, finrank_top, Module.finrank_fintype_fun_eq_card]
  simp; ring

/-- **THE LINEARIZED EQUATIONS HAVE EXACTLY 2ab INDEPENDENT SOLUTIONS.**
WORDS. "The linearized equations of each normalized system of P(a,b) at p have exactly 2ab independent complex solutions." The same for each field that contains ℝ.
HAND PROOF. A vector ξ solves the linearized equations if and only if p + εξ solves the equations over the dual numbers (`lin_iff`). A local isomorphism gives a linear bijection between the solutions of the linearized equations (`lin_eq`). The cubics have no terms of degree 0 or 1, so each of the 2ab-tuples is a solution (`lin_cubs`).
FIDELITY. `lin K G p` is the space of the ξ in K^n with Σ_s ∂_s G_k(p) ξ_s = 0 for all k. The paper says "at least 2ab" (Proposition 12.8 (e)). -/
theorem lin_nsys (K : Type) [Field K] [Algebra ℝ K] {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) {α : Fac P → Fin 5 → ℝ} {B : Fin 5 → NmP a b} {T : SimpleGraph (NmP a b ⊕ Fac P)} (N : Norm P α B T) [Fintype (Vr P)] :
    finrank K (lin K (nsys P α B T) (npt P α)) = 2 * (a * b) := by
  rw [← lin_cubs K a b]
  exact lin_eq (npt_zero N) (fun k => by rw [cubs_val]; simp [cub]) (locIso_cubs hP N)

theorem an_poly {σ : Type} [Fintype σ] (f : MvPolynomial σ ℝ) (x0 : σ → ℂ) : AnalyticAt ℂ (fun x : σ → ℂ => aeval x f) x0 := by
  induction f using MvPolynomial.induction_on with
  | C r => simpa using analyticAt_const
  | add f g hf hg => simp only [map_add]; exact hf.add hg
  | mul_X f n hf => simp only [map_mul, aeval_X]; exact hf.mul ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : σ => ℂ) n).analyticAt x0)

theorem aeval_real {σ : Type} (p : σ → ℝ) (f : MvPolynomial σ ℝ) : aeval (fun s => (p s : ℂ)) f = ((aeval p f : ℝ) : ℂ) := hom_aeval (Algebra.ofId ℝ ℂ) p f

/-- **NEAR p THE COMPLEX SOLUTIONS ARE EXACTLY THE PRODUCT OF THE NODES.**
WORDS. "Let P = P(a,b), with any normalization, let Z be the set of the complex solutions of the normalized system, and let Δ be the set of the zeros of the cubic. There are maps Λ, holomorphic near p, and Ψ, holomorphic near 0, with Λ(p) = 0 and Ψ(0) = p such that near p the map Λ takes Z into Δ^(ab) with Ψ(Λ(x)) = x, and near 0 the map Ψ takes
Δ^(ab) into Z with Λ(Ψ(t)) = t." So near p the set Z is the image of Δ^(ab) under Ψ.
HAND PROOF. This is `locIso_cubs` for the ℝ-algebra ℂ: Λ = N/D and Ψ = M/E.
FIDELITY. Near p and near 0: for all points of a neighbourhood (`∀ᶠ`). `Strength.cubic` is the left side of (12.5) of the paper. A complex solution is a zero over ℂ of the real polynomials `nsys`. The equations are those of Section 12: the incidences, x_i' = x_i for the five vertices, a_F'(x_i') = a_F(x_i) for the edges of the tree. -/
theorem germ_nodes {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) {α : Fac P → Fin 5 → ℝ} {B : Fin 5 → NmP a b} {T : SimpleGraph (NmP a b ⊕ Fac P)} (N : Norm P α B T) [Fintype (Vr P)] :
    ∃ (Λ : (Vr P → ℂ) → Fin a × Fin b → ℂ × ℂ) (Ψ : (Fin a × Fin b → ℂ × ℂ) → Vr P → ℂ),
      AnalyticAt ℂ Λ (fun s => (npt P α s : ℂ)) ∧ AnalyticAt ℂ Ψ 0 ∧ Λ (fun s => (npt P α s : ℂ)) = 0 ∧ Ψ 0 = (fun s => (npt P α s : ℂ)) ∧
      (∀ᶠ x in 𝓝 (fun s => (npt P α s : ℂ)), (∀ k, aeval x (nsys P α B T k) = 0) → (∀ c, Strength.cubic (Λ x c).1 (Λ x c).2 = 0) ∧ Ψ (Λ x) = x) ∧
      ∀ᶠ t in 𝓝 0, (∀ c, Strength.cubic (t c).1 (t c).2 = 0) → (∀ k, aeval (Ψ t) (nsys P α B T k) = 0) ∧ Λ (Ψ t) = t := by
  obtain ⟨D, N', E, M, h1, h2, h3, h4, h5, h6⟩ := locIso_cubs hP N
  let un : (Fin a × Fin b → ℂ × ℂ) → (Fin a × Fin b) × Fin 2 → ℂ := fun t s => if s.2 = 0 then (t s.1).1 else (t s.1).2
  have un0 : un 0 = fun s => (((fun _ => 0 : (Fin a × Fin b) × Fin 2 → ℝ) s : ℝ) : ℂ) := by funext s; simp [un]
  have uan : AnalyticAt ℂ un 0 := by
    refine AnalyticAt.pi fun s => ?_
    have h : AnalyticAt ℂ (fun t : Fin a × Fin b → ℂ × ℂ => t s.1) 0 := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin a × Fin b => ℂ × ℂ) s.1).analyticAt 0
    by_cases e : s.2 = 0
    · simp only [un, e, ite_true]; exact analyticAt_fst.comp h
    · simp only [un, e, ite_false]; exact analyticAt_snd.comp h
  let Λ : (Vr P → ℂ) → Fin a × Fin b → ℂ × ℂ := fun x c => (aeval x (N' (c, 0)) * (aeval x D)⁻¹, aeval x (N' (c, 1)) * (aeval x D)⁻¹)
  let Ψ : (Fin a × Fin b → ℂ × ℂ) → Vr P → ℂ := fun t i => aeval (un t) (M i) * (aeval (un t) E)⁻¹
  have D0 : aeval (fun s => (npt P α s : ℂ)) D ≠ 0 := by rw [aeval_real]; exact_mod_cast h1
  have E0 : aeval (un 0) E ≠ 0 := by rw [un0, aeval_real]; exact_mod_cast h2
  have uΛ : ∀ x, un (Λ x) = fun j => aeval x (N' j) * (aeval x D)⁻¹ := fun x => by
    funext ⟨c, k⟩; fin_cases k <;> simp [un, Λ]
  have cq : ∀ t : Fin a × Fin b → ℂ × ℂ, ∀ c, aeval (un t) (cubs a b c) = Strength.cubic (t c).1 (t c).2 := fun t c => by rw [cubs_val]; rfl
  refine ⟨Λ, Ψ, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact AnalyticAt.pi fun c => ((an_poly _ _).mul ((an_poly D _).inv D0)).prod ((an_poly _ _).mul ((an_poly D _).inv D0))
  · exact AnalyticAt.pi fun i => ((an_poly (M i) _).comp uan).mul (((an_poly E _).comp uan).inv E0)
  · funext c
    refine Prod.ext ?_ ?_ <;>
    · show aeval _ (N' _) * _ = 0
      rw [aeval_real, h3]; simp
  · funext i
    show aeval (un 0) (M i) * (aeval (un 0) E)⁻¹ = _
    rw [un0] at E0 ⊢
    rw [aeval_real, h4, aeval_real] at *
    push_cast
    exact mul_inv_cancel_right₀ E0 _
  · have cD := (an_poly D (fun s => (npt P α s : ℂ))).continuousAt.eventually_ne D0
    filter_upwards [cD] with x hx hz
    obtain ⟨k1, w, hw, k2⟩ := h5 ℂ x _ hz (mul_inv_cancel₀ hx)
    rw [← uΛ] at k1 hw k2
    refine ⟨fun c => by rw [← cq]; exact k1 c, funext fun i => ?_⟩
    show aeval (un (Λ x)) (M i) * (aeval (un (Λ x)) E)⁻¹ = x i
    rw [← eq_inv_of_mul_eq_one_right hw]; exact k2 i
  · have cE := ((an_poly E (un 0)).comp uan).continuousAt.eventually_ne E0
    filter_upwards [cE] with t ht hz
    obtain ⟨k1, w, hw, k2⟩ := h6 ℂ (un t) _ (fun k => by rw [cq]; exact hz k) (mul_inv_cancel₀ ht)
    refine ⟨k1, ?_⟩
    have e : un (Λ (Ψ t)) = un t := by
      rw [uΛ]; funext j
      have : (aeval (Ψ t) D)⁻¹ = w := (eq_inv_of_mul_eq_one_right hw).symm
      rw [this]; exact k2 j
    funext c
    exact Prod.ext (by simpa [un] using congrFun e (c, 0)) (by simpa [un] using congrFun e (c, 1))

end consequences
/-! ### The number of the flexes -/

section flexcount
open MvPolynomial PT4.Ger PT4.GConv PT4.LocSco TrivSqZeroExt
open UniquePolytopes.Strength UniquePolytopes.Challenge

variable {V : Type} [Fintype V] {v : V → Fin 4 → ℝ} {β : Facet v → ℝ} {α : Facet v → Fin 4 → ℝ}

/-- each edge of the tree joins a vertex and a facet -/
theorem tree_const {a : Fac v → Fin 5 → ℝ} {b : Fin 5 → V} {T : SimpleGraph (V ⊕ Fac v)} (N : Norm v a b T) (φ : V ⊕ Fac v → ℝ) (h : ∀ i Z, i ∉ Z.1 → φ (.inl i) = φ (.inr Z)) (x y) : φ x = φ y := by
  have adj : ∀ u w, T.Adj u w → φ u = φ w := fun u w huw => by
    have g := N.sub huw
    rcases u with i | Z <;> rcases w with j | Z'
    · simp [graph] at g
    · exact h i Z' ((graph_adj i Z').1 g)
    · exact (h j Z ((graph_adj j Z).1 g.symm)).symm
    · simp [graph] at g
  obtain ⟨W⟩ := N.tree.connected.preconnected x y
  induction W with
  | nil => rfl
  | cons h _ ih => exact (adj _ _ h).trans ih

/-- the space of the parameters of the trivial flexes that give 0 has dimension at most 1 -/
theorem ker_triv (hf : AreFacetForms v β α) (e : Fac v ≃ Facet v) (he : ∀ Z, (e Z).1 = Z.1) {a : Fac v → Fin 5 → ℝ} {b : Fin 5 → V} {T : SimpleGraph (V ⊕ Fac v)} (N : Norm v a b T) :
    finrank ℝ (LinearMap.ker (trivialMap v β α)) ≤ 1 := by
  classical
  have : Finite (Facet v) := Subtype.finite
  let : Fintype (Facet v) := Fintype.ofFinite _
  let L : LinearMap.ker (trivialMap v β α) →ₗ[ℝ] ℝ := ((LinearMap.proj (b 0)).comp ((LinearMap.fst ℝ (V → ℝ) (Facet v → ℝ)).comp (LinearMap.snd ℝ (Matrix (Fin 5) (Fin 5) ℝ) _))).comp (LinearMap.ker (trivialMap v β α)).subtype
  have hL : Function.Injective L := (injective_iff_map_eq_zero L).2 fun q hq => by
    obtain ⟨⟨M, s, t⟩, hk⟩ := q
    have hq : s (b 0) = 0 := hq
    have hk := LinearMap.mem_ker.1 hk
    have k1 : ∀ i, M *ᵥ xv v i + s i • xv v i = 0 := fun i => congrFun (congrArg Prod.fst hk) i
    have k2 : ∀ F, t F • av v β α F - av v β α F ᵥ* M = 0 := fun F => congrFun (congrArg Prod.snd hk) F
    have key : ∀ i (Z : Fac v), i ∉ Z.1 → s i = - t (e Z) := fun i Z hi => by
      have h1 := congrArg (fun x => av v β α (e Z) ⬝ᵥ x) (k1 i)
      have h2 := congrArg (fun x => x ⬝ᵥ xv v i) (k2 (e Z))
      simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, sub_dotProduct, smul_dotProduct, zero_dotProduct, smul_eq_mul, Matrix.dotProduct_mulVec] at h1 h2
      have ne : av v β α (e Z) ⬝ᵥ xv v i ≠ 0 := fun h => hi (by rw [← he]; exact (ph_zero hf (e Z) i).1 h)
      have := mul_right_cancel₀ ne (show s i * _ = (- t (e Z)) * _ by linear_combination h1 + h2)
      exact this
    have c := tree_const N (Sum.elim s fun Z => - t (e Z)) key
    have s0 : ∀ i, s i = 0 := fun i => (c (.inl i) (.inl (b 0))).trans hq
    have t0 : ∀ F, t F = 0 := fun F => by
      have := (c (.inr (e.symm F)) (.inl (b 0))).trans hq
      simpa using this
    have M0 : M = 0 := by
      have h : M * (Matrix.of fun s => hz (v (b s)))ᵀ = 0 := by
        ext i j
        have := congrFun (k1 (b j)) i
        rw [s0, zero_smul, add_zero] at this
        exact this
      have u : IsUnit ((Matrix.of fun s => hz (v (b s)))ᵀ).det := by rw [Matrix.det_transpose]; exact N.ind.isUnit
      rw [← Matrix.mul_nonsing_inv_cancel_right _ M u, h, Matrix.zero_mul]
    exact Subtype.ext (Prod.ext M0 (Prod.ext (funext s0) (funext t0)))
  simpa using LinearMap.finrank_le_finrank_of_injective hL

/-- the flexes modulo the trivial flexes have at most the dimension of the solutions of the linearized normalized system -/
theorem flexes_le (hf : AreFacetForms v β α) (e : Fac v ≃ Facet v) (he : ∀ Z, (e Z).1 = Z.1) {b : Fin 5 → V} {T : SimpleGraph (V ⊕ Fac v)}
    (N : Norm v (fun Z => av v β α (e Z)) b T) [Fintype (Vr v)] :
    finrank ℝ (flexes v β α ⧸ (trivialFlexes v β α).comap (flexes v β α).subtype) ≤ finrank ℝ (lin ℝ (nsys v (fun Z => av v β α (e Z)) b T) (npt v fun Z => av v β α (e Z))) := by
  classical
  have : Finite (Facet v) := Subtype.finite
  let : Fintype (Facet v) := Fintype.ofFinite _
  let E := {p : V × Fac v // T.Adj (.inl p.1) (.inr p.2)}
  let : Fintype E := Fintype.ofFinite _
  have hT : trivialFlexes v β α ≤ flexes v β α := (first_order v β α hf).1
  -- the number of the trivial flexes
  have c1 : finrank ℝ (trivialFlexes v β α) + finrank ℝ (LinearMap.ker (trivialMap v β α)) = 25 + (Fintype.card V + Fintype.card (Facet v)) := by
    rw [show trivialFlexes v β α = LinearMap.range (trivialMap v β α) from rfl, LinearMap.finrank_range_add_finrank_ker]
    simp [Module.finrank_prod, Module.finrank_matrix]
  have c2 := ker_triv hf e he N
  have c3 : finrank ℝ ((trivialFlexes v β α).comap (flexes v β α).subtype) = finrank ℝ (trivialFlexes v β α) := (Submodule.comapSubtypeEquivOfLe hT).finrank_eq
  have c4 := Submodule.finrank_quotient_add_finrank ((trivialFlexes v β α).comap (flexes v β α).subtype)
  -- the number of the edges of the tree
  have c5 : Fintype.card E + 1 ≤ Fintype.card V + Fintype.card (Facet v) := by
    have h := N.tree.card_edgeFinset
    rw [Fintype.card_sum, Fintype.card_congr e] at h
    rw [← h]
    refine Nat.succ_le_succ ?_
    rw [← Finset.card_univ]
    refine Finset.card_le_card_of_injOn (fun p => s(.inl p.1.1, .inr p.1.2)) (fun p _ => by simpa using p.2) fun p _ q _ h => ?_
    have h : s((.inl p.1.1 : V ⊕ Fac v), .inr p.1.2) = s(.inl q.1.1, .inr q.1.2) := h
    simp at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  -- the values of the normalization
  let G : flexes v β α →ₗ[ℝ] ((Fin 5 → Fin 5 → ℝ) × (E → ℝ)) :=
    { toFun := fun p => (fun j => p.1.1 (b j), fun x => p.1.2 (e x.1.2) ⬝ᵥ xv v x.1.1 + av v β α (e x.1.2) ⬝ᵥ p.1.1 x.1.1)
      map_add' := fun p q => Prod.ext rfl (funext fun x => by
        show (p.1.2 _ + q.1.2 _) ⬝ᵥ _ + _ ⬝ᵥ (p.1.1 _ + q.1.1 _) = (_ + _) + (_ + _)
        rw [add_dotProduct, dotProduct_add]; ring)
      map_smul' := fun c p => Prod.ext rfl (funext fun x => by
        show (c • p.1.2 _) ⬝ᵥ _ + _ ⬝ᵥ (c • p.1.1 _) = c * (_ + _)
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring) }
  have c6 := LinearMap.finrank_range_add_finrank_ker G
  have c7 : finrank ℝ (LinearMap.range G) ≤ 25 + Fintype.card E := by
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    simp [Module.finrank_prod, Module.finrank_pi_fintype]
  have c8 : finrank ℝ (LinearMap.ker G) ≤ finrank ℝ (lin ℝ (nsys v (fun Z => av v β α (e Z)) b T) (npt v fun Z => av v β α (e Z))) := by
    let u : LinearMap.ker G → Vr v → ℝ := fun p s => match s with
      | (.inl i, k) => p.1.1.1 i k
      | (.inr Z, k) => p.1.1.2 (e Z) k
    have val0 : ∀ (p : LinearMap.ker G) i Z, aeval (dpt (npt v fun Z => av v β α (e Z)) (u p)) (val v Z i) = inl (av v β α (e Z) ⬝ᵥ hz (v i)) + inr (p.1.1.2 (e Z) ⬝ᵥ xv v i + av v β α (e Z) ⬝ᵥ p.1.1.1 i) := fun p i Z => by
      rw [PT4.Ger.val, map_sum, dotProduct, dotProduct, dotProduct, ← Finset.sum_add_distrib]
      rw [← inlHom_apply, ← inrHom_apply ℝ, map_sum, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, aeval_X, aeval_X]
      have hx : xv v i k = hz (v i) k := rfl
      ext <;> simp [dpt, npt, u, hx] <;> ring
    have mem : ∀ p, u p ∈ lin ℝ (nsys v (fun Z => av v β α (e Z)) b T) (npt v fun Z => av v β α (e Z)) := fun p => (lin_iff _ (npt_zero N) _).2 fun k => by
      have kr := LinearMap.mem_ker.1 p.2
      rcases k with x | x | x
      · show aeval _ (val v x.1.2 x.1.1) = 0
        rw [val0, (N.inc x.1.2 x.1.1).2 x.2, p.1.2 (e x.1.2) x.1.1 (by rw [he]; exact x.2)]; simp
      · show aeval _ (X _ - C _) = 0
        have h : p.1.1.1 (b x.1) x.2 = 0 := congrFun (congrFun (congrArg Prod.fst kr) x.1) x.2
        rw [map_sub, aeval_X, aeval_C]
        ext <;> simp [dpt, npt, u, h, algebraMap_eq_inl']
      · show aeval _ (val v x.1.2 x.1.1 - C _) = 0
        have h : p.1.1.2 (e x.1.2) ⬝ᵥ xv v x.1.1 + av v β α (e x.1.2) ⬝ᵥ p.1.1.1 x.1.1 = 0 := congrFun (congrArg Prod.snd kr) x
        rw [map_sub, aeval_C, val0, h]
        ext <;> simp [algebraMap_eq_inl']
    let U : LinearMap.ker G →ₗ[ℝ] lin ℝ (nsys v (fun Z => av v β α (e Z)) b T) (npt v fun Z => av v β α (e Z)) :=
      { toFun := fun p => ⟨u p, mem p⟩
        map_add' := fun p q => Subtype.ext (funext fun s => by rcases s with ⟨i | Z, k⟩ <;> rfl)
        map_smul' := fun c p => Subtype.ext (funext fun s => by rcases s with ⟨i | Z, k⟩ <;> rfl) }
    refine LinearMap.finrank_le_finrank_of_injective (f := U) fun p q h => Subtype.ext (Subtype.ext (Prod.ext (funext fun i => funext fun k => ?_) (funext fun F => funext fun k => ?_)))
    · exact congrFun (congrArg Subtype.val h) (.inl i, k)
    · have := congrFun (congrArg Subtype.val h) (.inr (e.symm F), k)
      have w : ∀ p : LinearMap.ker G, (U p).1 (.inr (e.symm F), k) = p.1.1.2 (e (e.symm F)) k := fun p => rfl
      rw [w, w, Equiv.apply_symm_apply] at this
      exact this
  omega

/-- **THE FLEXES OF P(a,b) MODULO THE TRIVIAL FLEXES HAVE DIMENSION EXACTLY 2ab.**
WORDS. "For the polytope P(a,b) the space of the first-order flexes modulo the trivial flexes has dimension exactly 2ab."
HAND PROOF. At least 2ab: `flexes_pab`. At most 2ab: take a normalization. The normalization values of a flex are its five vectors at the chosen vertices and the numbers η_F(x_i) + a_F(ξ_i) for the f_0 + f_3 - 1 edges of the tree, together 25 + f_0 + f_3 - 1 numbers. The flexes with all these values 0 are the solutions of the linearized normalized
system, so they form a space of dimension 2ab (`lin_nsys`). So the flexes have dimension at most 2ab + 24 + f_0 + f_3. The trivial flexes are the image of the space of the (M, s, t), of dimension 25 + f_0 + f_3, and the kernel has dimension at most 1 (`ker_triv`): along the tree all s_i are equal to one number c and all t_F to -c, and M = -c.
FIDELITY. `flexes` and `trivialFlexes` are the spaces of Proposition 12.10; `AreFacetForms` says that β, α are supporting forms of the facets. The paper says "at least 2ab" (Proposition 12.10 (c)). -/
theorem flexes_exact (a b : ℕ) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) {β : Facet P → ℝ} {α : Facet P → Fin 4 → ℝ} (hf : AreFacetForms P β α) :
    finrank ℝ (flexes P β α ⧸ (trivialFlexes P β α).comap (flexes P β α).subtype) = 2 * (a * b) := by
  classical
  obtain ⟨hPv, -, hnp⟩ := (prop_acnunique a b).2 P hP
  have : Finite (NmP a b) := Finite.of_equiv _ (ren a b)
  let : Fintype (NmP a b) := Fintype.ofFinite _
  let e : Fac P ≃ Facet P := Equiv.subtypeEquivRight (PT4Fin.isFacet_iff P hPv)
  have he : ∀ Z, (e Z).1 = Z.1 := fun Z => rfl
  have sup : Supp P fun Z => av P β α (e Z) := by
    have h : ∀ F i, av P β α F ⬝ᵥ hz (P i) = β F + ∑ k, α F k * P i k := fun F i => by simp [av, hz, dotProduct, Fin.sum_univ_succ]
    exact ⟨fun Z i => by rw [h]; exact (hf (e Z) i).1, fun Z i => by rw [h]; exact (hf (e Z) i).2⟩
  obtain ⟨b', T, N⟩ := exists_norm hPv hnp sup
  let : Fintype (Vr P) := Fintype.ofFinite _
  exact le_antisymm ((flexes_le hf e he N).trans (lin_nsys ℝ hP N).le) (flexes_pab a b hP hf)

end flexcount
/-! ### The dimension -/

section dimension
open MvPolynomial PT4.Ger PT4.GConv PT4.LocSco PL.F2

section germring
variable {σ κ τ l : Type}

/-- the local ring at p of the complex solutions of G -/
abbrev Sg (G : κ → MvPolynomial σ ℝ) (p : σ → ℝ) : Type :=
  Localization.AtPrime (vanishingIdeal ℂ {fun s => (p s : ℂ)} : Ideal (MvPolynomial σ ℂ)) ⧸
    (Ideal.span (Set.range fun k => map (algebraMap ℝ ℂ) (G k))).map (algebraMap (MvPolynomial σ ℂ) (Localization.AtPrime (vanishingIdeal ℂ {fun s => (p s : ℂ)} : Ideal (MvPolynomial σ ℂ))))

/-- S with the elements ξ is the local ring at p of the complex solutions of G -/
structure IsGermRing (G : κ → MvPolynomial σ ℝ) (p : σ → ℝ) (S : Type) [CommRing S] [Algebra ℂ S] (ξ : σ → S) : Prop where
  zero : ∀ k, aeval ξ (map (algebraMap ℝ ℂ) (G k)) = 0
  unit : ∀ f : MvPolynomial σ ℂ, eval (fun s => (p s : ℂ)) f ≠ 0 → IsUnit (aeval ξ f)
  surj : ∀ a : S, ∃ f g : MvPolynomial σ ℂ, eval (fun s => (p s : ℂ)) g ≠ 0 ∧ a * aeval ξ g = aeval ξ f
  lift : ∀ (R : Type) [CommRing R] [Algebra ℂ R] (x : σ → R), (∀ k, aeval x (map (algebraMap ℝ ℂ) (G k)) = 0) → (∀ f : MvPolynomial σ ℂ, eval (fun s => (p s : ℂ)) f ≠ 0 → IsUnit (aeval x f)) →
    ∃ φ : S →ₐ[ℂ] R, ∀ s, φ (ξ s) = x s

theorem isGermRing (G : κ → MvPolynomial σ ℝ) (p : σ → ℝ) : ∃ ξ : σ → Sg G p, IsGermRing G p (Sg G p) ξ := by
  let m : Ideal (MvPolynomial σ ℂ) := vanishingIdeal ℂ {fun s => (p s : ℂ)}
  have hm : ∀ f, f ∈ m ↔ eval (fun s => (p s : ℂ)) f = 0 := fun f => by rw [mem_vanishingIdeal_singleton_iff, aeval_eq_eval]
  let I : Ideal (MvPolynomial σ ℂ) := Ideal.span (Set.range fun k => map (algebraMap ℝ ℂ) (G k))
  let S := Localization.AtPrime m
  let cl : MvPolynomial σ ℂ →ₐ[ℂ] Sg G p := (Ideal.Quotient.mkₐ ℂ (I.map (algebraMap (MvPolynomial σ ℂ) S))).comp (IsScalarTower.toAlgHom ℂ (MvPolynomial σ ℂ) S)
  have hc : ∀ f, aeval (fun s => cl (X s)) f = cl f := fun f => by rw [← MvPolynomial.comp_aeval]; simp
  refine ⟨fun s => cl (X s), fun k => ?_, fun f hf => ?_, fun a => ?_, fun R _ _ x h1 h2 => ?_⟩
  · rw [hc]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ (Ideal.subset_span ⟨k, rfl⟩))
  · rw [hc]
    exact (IsLocalization.map_units S (⟨f, fun h => hf ((hm f).1 h)⟩ : m.primeCompl)).map (Ideal.Quotient.mkₐ ℂ (I.map (algebraMap (MvPolynomial σ ℂ) S)))
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨⟨f, t⟩, h⟩ := IsLocalization.surj m.primeCompl a
    refine ⟨f, t.1, fun h => t.2 ((hm _).2 h), ?_⟩
    rw [hc, hc]
    exact congrArg (Ideal.Quotient.mk (I.map (algebraMap (MvPolynomial σ ℂ) S))) h
  · let φ : S →ₐ[ℂ] R := IsLocalization.liftAlgHom (M := m.primeCompl) (f := (aeval x : MvPolynomial σ ℂ →ₐ[ℂ] R)) fun t => h2 _ fun h => t.2 ((hm _).2 h)
    have hφ : ∀ f, φ (algebraMap _ S f) = aeval x f := fun f => IsLocalization.lift_eq _ f
    refine ⟨Ideal.Quotient.liftₐ _ φ ?_, fun s => ?_⟩
    · have : I.map (algebraMap (MvPolynomial σ ℂ) S) ≤ RingHom.ker φ := by
        rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
        rintro _ ⟨k, rfl⟩
        exact (hφ _).trans (h1 k)
      exact fun a ha => this ha
    · show φ (algebraMap _ S (X s)) = x s
      rw [hφ, aeval_X]

variable {G : κ → MvPolynomial σ ℝ} {p : σ → ℝ} {S : Type} [CommRing S] [Algebra ℂ S] {ξ : σ → S}

theorem hom_ev {R R' : Type} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R'] (ρ : R →ₐ[ℂ] R') (x : σ → R) (f : MvPolynomial σ ℂ) : ρ (aeval x f) = aeval (fun s => ρ (x s)) f := by
  rw [← MvPolynomial.comp_aeval]; rfl

theorem IsGermRing.ext (h : IsGermRing G p S ξ) {R : Type} [CommRing R] [Algebra ℂ R] {φ ψ : S →ₐ[ℂ] R} (e : ∀ s, φ (ξ s) = ψ (ξ s)) : φ = ψ := by
  refine AlgHom.ext fun a => ?_
  obtain ⟨f, g, hg, h1⟩ := h.surj a
  have k : ∀ f, φ (aeval ξ f) = ψ (aeval ξ f) := fun f => by rw [hom_ev, hom_ev, funext e]
  have a1 := congrArg φ h1
  have a2 := congrArg ψ h1
  rw [map_mul] at a1 a2
  rw [k f, ← a2, ← k g] at a1
  exact ((h.unit g hg).map φ).mul_right_cancel a1

theorem IsGermRing.res (h : IsGermRing G p S ξ) (hp : ∀ k, aeval p (G k) = 0) : ∃ ρ : S →ₐ[ℂ] ℂ, ∀ s, ρ (ξ s) = (p s : ℂ) :=
  h.lift ℂ _ (fun k => by rw [aeval_map_algebraMap, aeval_real, hp]; simp) fun f hf => by rw [aeval_eq_eval]; exact isUnit_iff_ne_zero.2 hf

theorem IsGermRing.unit' (h : IsGermRing G p S ξ) {ρ : S →ₐ[ℂ] ℂ} (hρ : ∀ s, ρ (ξ s) = (p s : ℂ)) {a : S} (ha : ρ a ≠ 0) : IsUnit a := by
  obtain ⟨f, g, hg, h1⟩ := h.surj a
  have e : ∀ f, ρ (aeval ξ f) = eval (fun s => (p s : ℂ)) f := fun f => by rw [hom_ev, funext hρ, aeval_eq_eval]
  have a1 := congrArg ρ h1
  rw [map_mul, e, e] at a1
  have := h.unit f (by rw [← a1]; exact mul_ne_zero ha hg)
  rw [← h1] at this
  exact isUnit_of_mul_isUnit_left this

/-- a real polynomial as a complex polynomial -/
noncomputable abbrev mp (f : MvPolynomial σ ℝ) : MvPolynomial σ ℂ := map (algebraMap ℝ ℂ) f

/-- the second half of a local isomorphism, over the complex algebras -/
theorem cx6 {G : κ → MvPolynomial σ ℝ} {H : l → MvPolynomial τ ℝ} {D : MvPolynomial σ ℝ} {N : τ → MvPolynomial σ ℝ} {E : MvPolynomial τ ℝ} {M : σ → MvPolynomial τ ℝ}
    (h6 : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (y : τ → B) (w : B), (∀ k, aeval y (H k) = 0) → aeval y E * w = 1 →
      (∀ k, aeval (fun i => aeval y (M i) * w) (G k) = 0) ∧ ∃ u, aeval (fun i => aeval y (M i) * w) D * u = 1 ∧ ∀ j, aeval (fun i => aeval y (M i) * w) (N j) * u = y j)
    (B : Type) [CommRing B] [Algebra ℂ B] (y : τ → B) (w : B) (h1 : ∀ k, aeval y (mp (H k)) = 0) (h2 : aeval y (mp E) * w = 1) :
    (∀ k, aeval (fun i => aeval y (mp (M i)) * w) (mp (G k)) = 0) ∧ ∃ u, aeval (fun i => aeval y (mp (M i)) * w) (mp D) * u = 1 ∧ ∀ j, aeval (fun i => aeval y (mp (M i)) * w) (mp (N j)) * u = y j := by
  let : Algebra ℝ B := Algebra.compHom B (algebraMap ℝ ℂ)
  have : IsScalarTower ℝ ℂ B := IsScalarTower.of_algebraMap_eq fun _ => rfl
  simp only [mp, aeval_map_algebraMap] at h1 h2 ⊢
  exact h6 B y w h1 h2

theorem germ_hom {H : l → MvPolynomial τ ℝ} {q : τ → ℝ} {D : MvPolynomial σ ℝ} {N : τ → MvPolynomial σ ℝ} {E : MvPolynomial τ ℝ} {M : σ → MvPolynomial τ ℝ} (h2 : aeval q E ≠ 0) (h4 : ∀ i, aeval q (M i) = p i * aeval q E)
    (h6 : ∀ (B : Type) [CommRing B] [Algebra ℝ B] (y : τ → B) (w : B), (∀ k, aeval y (H k) = 0) → aeval y E * w = 1 →
      (∀ k, aeval (fun i => aeval y (M i) * w) (G k) = 0) ∧ ∃ u, aeval (fun i => aeval y (M i) * w) D * u = 1 ∧ ∀ j, aeval (fun i => aeval y (M i) * w) (N j) * u = y j)
    (hG : IsGermRing G p S ξ) {S' : Type} [CommRing S'] [Algebra ℂ S'] {η : τ → S'} (hH : IsGermRing H q S' η) (hq : ∀ k, aeval q (H k) = 0) :
    ∃ (φ : S →ₐ[ℂ] S') (w : S'), aeval η (mp E) * w = 1 ∧ ∀ i, φ (ξ i) = aeval η (mp (M i)) * w := by
  obtain ⟨ρ, hρ⟩ := hH.res hq
  have r : ∀ f : MvPolynomial τ ℝ, ρ (aeval η (mp f)) = ((aeval q f : ℝ) : ℂ) := fun f => by rw [hom_ev, funext hρ, aeval_map_algebraMap, aeval_real]
  have uE : IsUnit (aeval η (mp E)) := hH.unit' hρ (by rw [r]; exact_mod_cast h2)
  obtain ⟨w, hw⟩ := uE.exists_right_inv
  have k := (cx6 h6 S' η w hH.zero hw).1
  have rw' : ((aeval q E : ℝ) : ℂ) * ρ w = 1 := by have := congrArg ρ hw; rwa [map_mul, r, map_one] at this
  obtain ⟨φ, hφ⟩ := hG.lift S' _ k fun f hf => hH.unit' hρ (by
    rw [hom_ev]
    have : (fun i => ρ (aeval η (mp (M i)) * w)) = fun s => (p s : ℂ) := funext fun i => by
      rw [map_mul, r, h4]; push_cast; rw [mul_assoc, rw', mul_one]
    rw [this, aeval_eq_eval]; exact hf)
  exact ⟨φ, w, hw, hφ⟩

theorem germ_equiv {H : l → MvPolynomial τ ℝ} {q : τ → ℝ} (hG : IsGermRing G p S ξ) {S' : Type} [CommRing S'] [Algebra ℂ S'] {η : τ → S'} (hH : IsGermRing H q S' η)
    (hp : ∀ k, aeval p (G k) = 0) (hq : ∀ k, aeval q (H k) = 0) (h : LocIso G p H q) : Nonempty (S ≃ₐ[ℂ] S') := by
  obtain ⟨D, N, E, M, h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨φ, w, hw, hφ⟩ := germ_hom h2 h4 h6 hG hH hq
  obtain ⟨ψ, u, hu, hψ⟩ := germ_hom h1 h3 h5 hH hG hp
  have e1 : ψ.comp φ = AlgHom.id ℂ S := hG.ext fun i => by
    obtain ⟨-, w', k1, k2⟩ := cx6 h5 _ ξ u hG.zero hu
    have e := congrArg ψ hw
    rw [map_mul, hom_ev, funext hψ, map_one] at e
    show ψ (φ (ξ i)) = ξ i
    rw [hφ, map_mul, hom_ev, funext hψ, ← k2 i, left_inv_eq_right_inv ((mul_comm _ _).trans e) k1]
  have e2 : φ.comp ψ = AlgHom.id ℂ S' := hH.ext fun i => by
    obtain ⟨-, w', k1, k2⟩ := cx6 h6 _ η w hH.zero hw
    have e := congrArg φ hu
    rw [map_mul, hom_ev, funext hφ, map_one] at e
    show φ (ψ (η i)) = η i
    rw [hψ, map_mul, hom_ev, funext hφ, ← k2 i, left_inv_eq_right_inv ((mul_comm _ _).trans e) k1]
  exact ⟨AlgEquiv.ofAlgHom φ ψ e2 e1⟩

/-- locally isomorphic systems have the same local dimension -/
theorem locDim_eq {G : κ → MvPolynomial σ ℝ} {p : σ → ℝ} {H : l → MvPolynomial τ ℝ} {q : τ → ℝ} (hp : ∀ k, aeval p (G k) = 0) (hq : ∀ k, aeval q (H k) = 0) (h : LocIso G p H q) :
    LocDim (Ideal.span (Set.range fun k => mp (G k))) (fun s => (p s : ℂ)) = LocDim (Ideal.span (Set.range fun k => mp (H k))) fun s => (q s : ℂ) := by
  obtain ⟨ξ, hG⟩ := isGermRing G p
  obtain ⟨η, hH⟩ := isGermRing H q
  obtain ⟨e⟩ := germ_equiv hG hH hp hq h
  exact ringKrullDim_eq_of_ringEquiv e.toRingEquiv

end germring

/-- the local ring of the product of the ab nodes has dimension at most ab -/
theorem dim_le {a b : ℕ} {S : Type} [CommRing S] [Algebra ℂ S] [IsNoetherianRing S] {ξ : (Fin a × Fin b) × Fin 2 → S} (h : IsGermRing (cubs a b) (fun _ => 0) S ξ) : ringKrullDim S ≤ (a * b : ℕ) := by
  classical
  obtain ⟨ρ, hρ⟩ := h.res fun k => by rw [cubs_val]; simp [cub]
  have hu : ∀ x : S, IsUnit x ↔ ρ x ≠ 0 := fun x => ⟨fun h => (h.map ρ).ne_zero, h.unit' hρ⟩
  have : Nontrivial S := ρ.toRingHom.domain_nontrivial
  have loc : IsLocalRing S := IsLocalRing.of_nonunits_add fun x y hx hy => by
    rw [mem_nonunits_iff, hu, not_not] at *
    rw [map_add, hx, hy, add_zero]
  have mm : ∀ x : S, x ∈ IsLocalRing.maximalIdeal S ↔ ρ x = 0 := fun x => by rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, hu, not_not]
  let s : Set S := Set.range fun c => ξ (c, 1)
  have hs : s ⊆ Ring.jacobson S := by
    rintro _ ⟨c, rfl⟩
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact (mm _).2 (by rw [hρ]; simp)
  have hc : s.encard ≤ (a * b : ℕ) := by
    show (Set.range _).encard ≤ _
    rw [← Set.image_univ]
    refine (Set.encard_image_le _ _).trans ?_
    rw [Set.encard_univ, ENat.card_eq_coe_fintype_card]; simp
  -- each prime ideal that contains s is the maximal ideal
  have key : ∀ P : Ideal S, P.IsPrime → s ⊆ P → P = IsLocalRing.maximalIdeal S := fun P hP hsP => by
    refine le_antisymm (IsLocalRing.le_maximalIdeal hP.ne_top) fun x hx => ?_
    have h1 : ∀ c, ξ (c, 1) ∈ P := fun c => hsP ⟨c, rfl⟩
    have h0 : ∀ c, ξ (c, 0) ∈ P := fun c => by
      have z := h.zero c
      let : Algebra ℝ S := Algebra.compHom S (algebraMap ℝ ℂ)
      have : IsScalarTower ℝ ℂ S := IsScalarTower.of_algebraMap_eq fun _ => rfl
      rw [aeval_map_algebraMap, cubs_val, cub] at z
      have z : 28 * (ξ (c, 0)) ^ 2 = (20 * ξ (c, 0) ^ 2 + 36 * ξ (c, 0) - (135 - 150 * ξ (c, 0)) * ξ (c, 1)) * ξ (c, 1) := by linear_combination z
      have m : 28 * (ξ (c, 0)) ^ 2 ∈ P := z ▸ P.mul_mem_left _ (h1 c)
      have u : IsUnit (28 : S) := (hu _).2 (by simp [map_ofNat])
      exact hP.mem_of_pow_mem _ (((hP.mem_or_mem m).resolve_left fun k => hP.ne_top (P.eq_top_of_isUnit_mem k u)))
    obtain ⟨f, g, hg, e⟩ := h.surj x
    have f0 : eval (fun s => (((fun _ => 0 : (Fin a × Fin b) × Fin 2 → ℝ) s : ℝ) : ℂ)) f = 0 := by
      have e := congrArg ρ e
      rw [map_mul, (mm x).1 hx, zero_mul, hom_ev, funext hρ, aeval_eq_eval] at e
      exact e.symm
    have f1 : aeval ξ f ∈ P := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have := hom_ev (Ideal.Quotient.mkₐ ℂ P) ξ f
      have z : (fun s => Ideal.Quotient.mkₐ ℂ P (ξ s)) = fun s => algebraMap ℂ (S ⧸ P) (((fun _ => 0 : (Fin a × Fin b) × Fin 2 → ℝ) s : ℝ) : ℂ) := funext fun ⟨c, k⟩ => by
        have : ξ (c, k) ∈ P := by fin_cases k; exacts [h0 c, h1 c]
        simpa using Ideal.Quotient.eq_zero_iff_mem.2 this
      rw [z] at this
      have k := hom_ev (Algebra.ofId ℂ (S ⧸ P)) (fun s => (((fun _ => 0 : (Fin a × Fin b) × Fin 2 → ℝ) s : ℝ) : ℂ)) f
      rw [aeval_eq_eval, f0, map_zero] at k
      exact this.trans k.symm
    rw [← e] at f1
    exact (hP.mem_or_mem f1).resolve_right fun k => hP.ne_top (P.eq_top_of_isUnit_mem k (h.unit g hg))
  have d0 : ringKrullDim (S ⧸ Ideal.span s) ≤ 0 := by
    have : Subsingleton (PrimeSpectrum (S ⧸ Ideal.span s)) := ⟨fun x y => by
      apply PrimeSpectrum.comap_injective_of_surjective (Ideal.Quotient.mk (Ideal.span s)) Ideal.Quotient.mk_surjective
      have c : ∀ x : PrimeSpectrum (S ⧸ Ideal.span s), (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span s)) x).asIdeal = IsLocalRing.maximalIdeal S := fun x => key _ (PrimeSpectrum.comap _ x).2 fun y hy => by
        show Ideal.Quotient.mk (Ideal.span s) y ∈ x.asIdeal
        rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span hy)]; exact x.asIdeal.zero_mem
      exact PrimeSpectrum.ext ((c x).trans (c y).symm)⟩
    exact Order.krullDim_nonpos_of_subsingleton
  refine (ringKrullDim_le_ringKrullDim_quotient_add_encard s hs).trans ?_
  calc _ ≤ (0 : WithBot ℕ∞) + ((a * b : ℕ) : ℕ∞) := add_le_add d0 (by exact_mod_cast hc)
    _ = _ := by rw [zero_add]; rfl

/-- the local dimension of the product of the ab nodes at 0 is ab -/
theorem dim_cubs (a b : ℕ) : LocDim (Ideal.span (Set.range fun k => mp (cubs a b k))) (fun s => (((fun _ => 0 : (Fin a × Fin b) × Fin 2 → ℝ) s : ℝ) : ℂ)) = (a * b : ℕ) := by
  classical
  have hq : ∀ k, aeval (fun _ => (0 : ℝ)) (cubs a b k) = 0 := fun k => by rw [cubs_val]; simp [cub]
  refine le_antisymm ?_ (locDim_ge _ _ (fun k => ?_) _ ?_)
  · obtain ⟨ξ, h⟩ := isGermRing (cubs a b) fun _ => 0
    exact dim_le h
  · have := hq k
    rw [← aeval_eq_eval]
    show aeval _ (mp _) = _
    rw [aeval_map_algebraMap, aeval_real, hq]; simp
  · simp; omega

/-- **THE DIMENSION OF THE COMPLEX SOLUTIONS AT p IS EXACTLY ab.**
WORDS. "Let P = P(a,b), with any choice of the five vertices and of the tree. The dimension of Z at p is exactly ab."
HAND PROOF. Locally isomorphic systems have isomorphic local rings (`germ_equiv`). For the cubics at 0: at least 2ab - ab = ab by Krull's height theorem. At most ab: let 𝔭 be a prime ideal of the local ring that contains the ab elements y_c. Then 28 x_c^2 is in 𝔭, so all x_c are in 𝔭, and 𝔭 is the maximal ideal. So the quotient by the y_c has dimension 0.
FIDELITY. `LocDim I p` is the Krull dimension of the local ring at p of the zero set of I, that is the largest dimension of a component of Z through p, as in Proposition 12.8. The paper has "at least ab" for a suitable choice (Proposition 12.8 (d)). -/
theorem dim_nsys {a b : ℕ} {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) {α : Fac P → Fin 5 → ℝ} {B : Fin 5 → NmP a b} {T : SimpleGraph (NmP a b ⊕ Fac P)} (N : Norm P α B T) :
    LocDim (Ideal.span (Set.range fun k => mp (nsys P α B T k))) (fun s => (npt P α s : ℂ)) = (a * b : ℕ) := by
  rw [← dim_cubs a b]
  exact locDim_eq (npt_zero N) (fun k => by rw [cubs_val]; simp [cub]) (locIso_cubs hP N)

end dimension
end assembly

end UniquePolytopes.Germ

