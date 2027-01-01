/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.PlanarSystem
public import Library.LocalStructure.Injectivity
public import Library.LocalStructure.IntegerFaces

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
SURJECTIVITY FROM THE INTEGER POINTS. If an A-realization of the polytope of a step system is, up to GL over A and factors with positive residue, a family G of vectors in the coordinates of the engine whose valid cells have the forms of planar points a t over A and of the rows (r, r^2), with the integer columns at (k, k^2),
then it is equivalent to the A-realization XZ z of an A-point z of the step system.
HAND PROOF. (1) `mulA`: let forms α_j over A have reductions whose common kernel is the line of w0 ≠ 0, and let x, y over A be killed by all α_j and reduce to positive multiples of w0. Add the form b = <w0, .>. The real matrix of all these forms is injective, so it has a left inverse S;
S M has the reduction 1, so its determinant is a unit and M is injective over A. The vector b(y) x - b(x) y is killed by all forms, so it is 0; b(x), b(y) are units with positive residue, so x = u y with π(u) > 0.
(2) `ker_c`: for each vertex the common kernel of the real forms of the valid cells through it is the line of its vector (`puKerV` of `Library/NumberFields/ProjectiveUniqueness.lean`, puKerU for sides, Layout.ker for caps).
(3) `solveA` (`Library/LocalStructure/PlanarSystem.lean`) gives the A-point z and the columns ptA(p + z). The lifted columns liftC of XZ z have the same values (`liftC_code`), so the forms of the cells of G are tA (liftC t) r. The vectors gvecA of XZ z are killed by the same forms (`cellA` of `Library/LocalStructure/Engine.lean` with the rim identities `rimA_ok`). So by (1), (2) each vector of XZ z is a unit multiple of G v.
FIDELITY. The hypothesis `IntA` is that of `Library/LocalStructure/IntegerFaces.lean`; `Library/LocalStructure/Lifts.lean` proves it: for every A and every A-realization X of the polytope there are planar points a and vectors Y as above. `surjS_of_int` has the conclusion `SurjS` of `Library/LocalStructure/Injectivity.lean` word for word; `endS_of_int` is this bijection at v0 under IntA.
`rimA_ok` repeats the rim computation inside `map_ok` of `Library/LocalStructure/FromSolutions.lean`, which is not a separate statement there.

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
If the statement IntA holds for a good step system at a real solution v0, then each A-realization of its polytope is equivalent to XZ z for an A-point z (`surjS_of_int`).
-/

/-! # Local structure: surjectivity

An extract: this file holds only the declarations that the theorems of this repository use. -/

open scoped Matrix
open Module MvPolynomial PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo PT4.Nil PT4.LocSch
namespace PT4.LocSb

section

variable {A : Type} [CommRing A] [Algebra ℝ A] {L : Loc A}
theorem inv_pos_res (L : Loc A) {a : A} (h : 0 < L.π a) : 0 < L.π (Ring.inverse a) := by
  have e : L.π (Ring.inverse a) * L.π a = 1 := by rw [← map_mul, Ring.inverse_mul_cancel _ (L.unit h.ne'), map_one]
  by_contra k
  nlinarith [mul_nonneg_of_nonpos_of_nonpos (not_lt.1 k) (neg_nonpos.2 h.le)]

/-- TWO VECTORS OVER A IN THE KERNEL OF FORMS WHOSE REAL KERNEL IS A LINE ARE UNIT MULTIPLES -/
theorem mulA (L : Loc A) {J : Type} [Fintype J] (α : J → Fin 5 → A) {w0 : Fin 5 → ℝ} (hw : w0 ≠ 0) (hk : ∀ x : Fin 5 → ℝ, (∀ j, L.pv (α j) ⬝ᵥ x = 0) → ∃ l : ℝ, x = l • w0)
    {x y : Fin 5 → A} (hx : ∀ j, α j ⬝ᵥ x = 0) (hy : ∀ j, α j ⬝ᵥ y = 0) {ρ ρ' : ℝ} (p : 0 < ρ) (p' : 0 < ρ') (px : L.pv x = ρ • w0) (py : L.pv y = ρ' • w0) :
    ∃ u : A, 0 < L.π u ∧ x = u • y := by
  classical
  set b : Fin 5 → A := fun k => algebraMap ℝ A (w0 k) with hb
  have ww : 0 < w0 ⬝ᵥ w0 := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) fun e => hw (dotProduct_self_eq_zero.1 e.symm)
  let M : Matrix (Option J) (Fin 5) A := fun o => o.elim b α
  have inj : LinearMap.ker (Matrix.toLin' (M.map L.π)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro v hv
    have hv' : ∀ o, (fun k => L.π (M o k)) ⬝ᵥ v = 0 := fun o => congrFun hv o
    obtain ⟨l, rfl⟩ := hk v fun j => hv' (some j)
    have k := hv' none
    have e : (fun k => L.π (M none k)) = w0 := by funext k; simp [M, hb]
    rw [e, dotProduct_smul, smul_eq_mul] at k
    rw [(mul_eq_zero.1 k).resolve_right ww.ne', zero_smul]
  obtain ⟨T, hT⟩ := LinearMap.exists_leftInverse_of_injective _ inj
  set S := LinearMap.toMatrix' T with hS
  have SM : S * M.map L.π = 1 := by
    rw [hS, ← LinearMap.toMatrix'_toLin' (M.map L.π), ← LinearMap.toMatrix'_comp, hT, LinearMap.toMatrix'_id]
  set B := S.map (algebraMap ℝ A) * M with hB
  have πB : B.map L.π = 1 := by
    rw [← SM, hB]
    ext i j
    simp [Matrix.mul_apply, map_sum, map_mul]
  have dB : IsUnit B.det := L.unit (by rw [AlgHom.map_det, AlgHom.mapMatrix_apply, πB, Matrix.det_one]; exact one_ne_zero)
  have z : (b ⬝ᵥ y) • x - (b ⬝ᵥ x) • y = 0 := by
    have mz : M *ᵥ ((b ⬝ᵥ y) • x - (b ⬝ᵥ x) • y) = 0 := by
      funext o
      rcases o with _ | j
      · show b ⬝ᵥ _ = 0
        rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
      · show α j ⬝ᵥ _ = 0
        rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, hx, hy, smul_zero, smul_zero, sub_zero]
    have k : B *ᵥ ((b ⬝ᵥ y) • x - (b ⬝ᵥ x) • y) = 0 := by rw [hB, ← Matrix.mulVec_mulVec, mz, Matrix.mulVec_zero]
    have k' := congrArg (B⁻¹ *ᵥ ·) k
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ dB] using k'
  have bx : 0 < L.π (b ⬝ᵥ x) := by rw [pv_dot, pv_alg, px, dotProduct_smul, smul_eq_mul]; exact mul_pos p ww
  have byy : 0 < L.π (b ⬝ᵥ y) := by rw [pv_dot, pv_alg, py, dotProduct_smul, smul_eq_mul]; exact mul_pos p' ww
  refine ⟨Ring.inverse (b ⬝ᵥ y) * (b ⬝ᵥ x), by rw [map_mul]; exact mul_pos (inv_pos_res L byy) bx, ?_⟩
  rw [mul_smul, ← sub_eq_zero.1 z, smul_smul, Ring.inverse_mul_cancel _ (L.unit byy.ne'), one_smul]

section

variable {ι : Type} {N1 M1 c : ℕ} {X : Finset ℝ} {C : ι → Ell}
theorem ker_c (hA : Sys0 N1 M1 X C) (h : X.card = c) (v : VV ι N1 M1 c) (y : Fin 5 → ℝ)
    (hy : ∀ t r, okc N1 M1 c X C t r → Incc N1 M1 c X C t r v → T (pt (col N1 X t.val)) (pt (r.val : ℝ)) y = 0) : ∃ l : ℝ, y = l • gv N1 M1 c X C v := by
  subst h
  suffices H : ∃ l : ℝ, y = l • vec N1 M1 X C v by
    obtain ⟨l, hl⟩ := H; exact ⟨l, by rw [hl]; congr 1; exact (gv_vec v).symm⟩
  rcases v with s | j | κ
  · exact puKerV (layout0 hA) s y fun t r o hi => hy t r ((okc_iff t r).2 o) hi
  · exact puKerU (layout0 hA) j y fun t r o hi => hy t r ((okc_iff t r).2 o) hi
  · exact (layout0 hA).ker κ y fun t r hr => hy t r ((okc_iff t r).2 ((layout0 hA).rim_ok κ t r hr)) (by
      show (EE N1 M1 X.card X C κ).F _ _ = 0
      rw [EE_cap]; exact hr)

theorem form_c (hA : Sys0 N1 M1 X C) (h : X.card = c) (v : VV ι N1 M1 c) {t : ZMod (N1 + c + 100 + 1)} {r : ZMod (mm M1)} (o : okc N1 M1 c X C t r) (hi : Incc N1 M1 c X C t r v) :
    T (pt (col N1 X t.val)) (pt (r.val : ℝ)) (gv N1 M1 c X C v) = 0 := by
  subst h
  have k := (form_val hA ((okc_iff t r).1 o) v).2
  have e : gv N1 M1 X.card X C v = vec N1 M1 X C v := gv_vec v
  rw [e]
  refine k.2 ?_
  rcases v with s | j | κ
  · exact hi
  · exact hi
  · have hi' : (EE N1 M1 X.card X C κ).F (col N1 X t.val) (r.val : ℝ) = 0 := hi
    rw [EE_cap] at hi'; exact hi'

theorem gv_ne (hA : Sys0 N1 M1 X C) (h : X.card = c) (v : VV ι N1 M1 c) : gv N1 M1 c X C v ≠ 0 := by
  subst h
  have e : gv N1 M1 X.card X C v = vec N1 M1 X C v := gv_vec v
  rw [e]
  intro z
  have k := vec_pos hA v
  rw [z, ← zero_smul ℝ (0 : Fin 5 → ℝ), puHgtSmul, zero_mul] at k
  exact lt_irrefl _ k

/-- THE VECTORS OF A LIFTED GRID AND EACH FAMILY WITH THE SAME CELL FORMS ARE UNIT MULTIPLES -/
theorem compA [Finite ι] (hA : Sys0 N1 M1 X C) (h : X.card = c) (Gr : Grid (N1 + c + 100 + 1) (mm M1) (col N1 X) (fun k => (k : ℝ)) (EE N1 M1 c X C))
    {fA : ℕ → A} {EA : (ι ⊕ {d : Ix0 // d.Ok N1 M1 c}) → Fin 5 → A} (hf : ∀ t, L.π (fA t) = col N1 X t) (hE : ∀ κ, L.pv (EA κ) = (EE N1 M1 c X C κ).vec)
    (R : RimA (N1 + c + 100 + 1) (mm M1) fA (fun k => (k : A)) EA (col N1 X) (fun k => (k : ℝ)) (EE N1 M1 c X C)) {G : VV ι N1 M1 c → Fin 5 → A}
    (rG : ∀ v, ∃ ρ : ℝ, 0 < ρ ∧ L.pv (G v) = ρ • gv N1 M1 c X C v)
    (kG : ∀ t r, okc N1 M1 c X C t r → ∀ v, Incc N1 M1 c X C t r v → tA (fA t.val) (r.val : A) ⬝ᵥ G v = 0) (v : VV ι N1 M1 c) :
    ∃ u : A, 0 < L.π u ∧ gvecA (N1 + c + 100 + 1) (mm M1) fA (fun k => (k : A)) EA v = u • G v := by
  classical
  have hg : ∀ t : ℕ, L.π ((t : ℕ) : A) = (t : ℝ) := fun t => map_natCast _ t
  let J := {p : ZMod (N1 + c + 100 + 1) × ZMod (mm M1) // okc N1 M1 c X C p.1 p.2 ∧ Incc N1 M1 c X C p.1 p.2 v}
  haveI : Fintype J := Fintype.ofFinite J
  obtain ⟨ρ, p, e⟩ := rG v
  refine mulA L (J := J) (fun j => tA (fA j.1.1.val) (j.1.2.val : A)) (gv_ne hA h v) (fun x hx => ?_) (fun j => ?_) (fun j => kG _ _ j.2.1 v j.2.2) one_pos p ?_ e
  · refine ker_c hA h v x fun t r o hi => ?_
    rw [tdot (hf t.val) (hg r.val)]
    exact hx ⟨(t, r), o, hi⟩
  · exact cellA Gr R (ZMod.val_lt _) (ZMod.val_lt _) v (form_c hA h v j.2.1 j.2.2)
  · rw [one_smul]; exact pv_gvecA hf hg hE v

end

section

variable {I K R : Type} [Fintype I] [Fintype K] [Fintype R] [DecidableEq I] [DecidableEq K] {E : ES I K R} {N : ℕ} {v0 : I → ℝ}
/-- the rim values of the lifts vanish over A (the computation in `map_ok` of `Library/LocalStructure/FromSolutions.lean`) -/
theorem rimA_ok (h : E.Ok) (h0 : E.Sl v0) (n0 : E.Nr v0) {z : I → A} (hz : APt L E v0 z) :
    RimA ((lay E N).N1 + (lay E N).S.card + 100 + 1) (mm (lay E N).M1) (liftC E N v0 z) (fun k => (k : A)) (liftE E N v0 z) (col (lay E N).N1 (Xv E N v0)) (fun k => (k : ℝ))
      (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0)) := by
  obtain ⟨hcol, hvec⟩ := vals (N := N) h h0 hz
  have hV := van_pt h0 hz
  intro κ t r ht hr zr
  have c := liftC_ev (hcol t ht)
  have e := fun j => liftE_ev (hvec κ j)
  have val : ∀ v (hv : v ∈ Lw E), (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v) (Cv E N v) κ).F (col (lay E N).N1 (Xv E N v) t) r =
      (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v) (Cv E N v) κ).vec 0 + col (lay E N).N1 (Xv E N v) t * (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v) (Cv E N v) κ).vec 1 +
      (col (lay E N).N1 (Xv E N v) t * col (lay E N).N1 (Xv E N v) t) * (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v) (Cv E N v) κ).vec 2 +
      (r : ℝ) * (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v) (Cv E N v) κ).vec 3 + ((r : ℝ) * (r : ℝ)) * (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v) (Cv E N v) κ).vec 4 := by
    intro v hv
    rw [← T_vec]; simp only [T, pt]; ring
  have ev := ((((e 0).add (c.mul (e 1))).add ((c.mul c).mul (e 2))).add ((ev_const (r : ℝ)).mul (e 3))).add (((ev_const (r : ℝ)).mul (ev_const (r : ℝ))).mul (e 4))
  have ev' := ev.congr (g := fun y => (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N y.1) (Cv E N y.1) κ).F (col (lay E N).N1 (Xv E N y.1) t) r) fun y => (val y.1 y.2).symm
  have goal : tA (liftC E N v0 z t) (r : A) ⬝ᵥ liftE E N v0 z κ = liftE E N v0 z κ 0 + liftC E N v0 z t * liftE E N v0 z κ 1 + liftC E N v0 z t * liftC E N v0 z t * liftE E N v0 z κ 2 +
      algebraMap ℝ A (r : ℝ) * liftE E N v0 z κ 3 + algebraMap ℝ A (r : ℝ) * algebraMap ℝ A (r : ℝ) * liftE E N v0 z κ 4 := by
    rw [tA_dot, map_natCast]; ring
  show tA (liftC E N v0 z t) (r : A) ⬝ᵥ liftE E N v0 z κ = 0
  rw [goal]
  rcases rim_val N h h0 n0 κ ht r zr with rv | ⟨s, rv⟩
  · exact ev'.uniq hz.res hV ((ev_const 0).congr fun y => (rv y.1 y.2).symm) |>.trans (map_zero _)
  · have d := (ev_const (2 / 3 : ℝ)).mul ((((ev_const (3 / 2 : ℝ)).mul ((((ev_const 2).add (ev_coord (E.u s))).mul ((ev_const 2).add (ev_coord (E.u s)))).add
      (((ev_const (-2)).add (ev_coord (E.m s))).mul ((ev_const (-2)).add (ev_coord (E.m s)))))).add ((ev_const (-14)).add ((ev_const (-1)).mul (ev_coord (E.w s))))))
      (Y := Lw E) (v0 := v0) (z := z)
    have d' := d.congr (g := fun y => (EE (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N y.1) (Cv E N y.1) κ).F (col (lay E N).N1 (Xv E N y.1) t) r) fun y => by
      rw [rv y.1 y.2]; unfold dfc; ring
    rw [ev'.uniq hz.res hV d']
    have sq := hz.sq s
    have a2 : algebraMap ℝ A (3 / 2) * 2 = 3 := alg_two
    simp only [map_neg, map_one, map_ofNat]
    have h12 : algebraMap ℝ A (1 / 2) * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℝ A) 2, ← map_mul]; norm_num
    linear_combination (-(algebraMap ℝ A (2 / 3)) * (algebraMap ℝ A (3 / 2) * ((2 + z (E.u s)) * (2 + z (E.u s)) + (-2 + z (E.m s)) * (-2 + z (E.m s))) + (-14 + -1 * z (E.w s)))) * h12
      + (algebraMap ℝ A (2 / 3) * algebraMap ℝ A (1 / 2) * ((2 + z (E.u s)) * (2 + z (E.u s)) + (-2 + z (E.m s)) * (-2 + z (E.m s)))) * a2
      - (algebraMap ℝ A (2 / 3) * algebraMap ℝ A (1 / 2)) * sq

/-- the lifted column t is the value of its code -/
theorem liftC_code (h : E.Ok) (h0 : E.Sl v0) {z : I → A} (hz : APt L E v0 z) {t : ℕ} (ht : t < (lay E N).N1 + (lay E N).S.card + 100 + 1) {P : ℤ → A × A}
    (ev : ∀ m : ℕ, m ≤ (lay E N).N1 + 100 → P (2 * m) = ptA (m : A)) (Pz : ∀ j : Jc I K R, P (2 * (pl j : ℤ) + 1) = ptA ((pl j : A) + z (E.nm j))) :
    P (xi (col (lay E N).N1 (Xv E N v0) t)) = ptA (liftC E N v0 z t) := by
  have O := lay_ok E N h
  have f0 := fv_fr E h0.bd
  have t0 : t < nn (lay E N).N1 (Xv E N v0) := by simp only [nn, card_XS f0]; exact ht
  have cd := (col_code f0 O.slt t0).2
  have cy : ∀ y : Lw E, col (lay E N).N1 (Xv E N y.1) t = vl (fv E y.1) (xi (col (lay E N).N1 (Xv E N v0) t)) := fun y => by
    have fε := fv_fr E y.2.1
    rw [cd_eq f0 fε O.slt ht]
    exact (col_code fε O.slt (by simp only [nn, card_XS fε]; exact ht)).1
  have L0 := liftC_ev ((vals (N := N) h h0 hz).1 t ht)
  generalize xi (col (lay E N).N1 (Xv E N v0) t) = y at *
  rcases cd with ⟨m, h1, rfl⟩ | ⟨p, hp, rfl⟩
  · have k := L0.uniq hz.res (van_pt h0 hz) ((ev_const (m : ℝ)).congr fun y => by rw [cy y, vl_even]; simp)
    rw [ev m h1, k, map_natCast]
  · obtain ⟨j, rfl⟩ := mem_pl E N hp
    have k := L0.uniq hz.res (van_pt h0 hz) (((ev_const (pl j : ℝ)).add (ev_coord (E.nm j))).congr fun y => by rw [cy y, vl_odd, fv_pl]; simp)
    rw [Pz j, k, map_natCast]

/-! ## The end -/

/-- FROM THE INTEGER POINTS TO THE A-POINT -/
theorem pt_of_int (h : E.Ok) (h0 : E.Sl v0) (n0 : E.Nr v0) {X : VV (Qc' I K R ⊕ R) (lay E N).N1 (lay E N).M1 (lay E N).S.card → Fin 5 → A}
    {a : ZMod ((lay E N).N1 + (lay E N).S.card + 100 + 1) → A × A} {G : VV (Qc' I K R ⊕ R) (lay E N).N1 (lay E N).M1 (lay E N).S.card → Fin 5 → A}
    (e : Eqv L (fun v => (Pm (thC (lay_grid N h h0 n0).1 (lay_grid N h h0 n0).2.1)).map (algebraMap ℝ A) *ᵥ G v) X)
    (rG : ∀ v, ∃ ρ : ℝ, 0 < ρ ∧ L.pv (G v) = ρ • gv (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) v)
    (ra : ∀ t, L.π (a t).1 = col (lay E N).N1 (Xv E N v0) t.val)
    (ha : ∀ t, ∀ k : ℕ, col (lay E N).N1 (Xv E N v0) t.val = k → a t = ((k : A), (k : A) ^ 2))
    (kG : ∀ t r, okc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) t r → ∀ v, Incc (lay E N).N1 (lay E N).M1 (lay E N).S.card (Xv E N v0) (Cv E N v0) t r v →
      ![1, (a t).1, (a t).2, (r.val : A), (r.val : A) ^ 2] ⬝ᵥ G v = 0) :
    ∃ z : I → A, APt L E v0 z ∧ Eqv L (XZ (N := N) h h0 n0 z) X := by
  have O := lay_ok E N h
  have V := lay_val E N h h0 n0
  obtain ⟨sys, hc, Gr⟩ := lay_grid N h h0 n0
  have hu : ∀ i : Qc' I K R ⊕ R, IsUnit (G (.inr (.inr (.inl i))) 2) := fun i => by
    obtain ⟨ρ, p, q⟩ := rG (.inr (.inr (.inl i)))
    refine L.unit ?_
    have k : L.π (G (.inr (.inr (.inl i))) 2) = ρ * (Cv E N v0 i).la := congrFun q 2
    rw [k]
    exact (mul_pos p (Gr.pos (.inl i)).1).ne'
  obtain ⟨P, HP, aP⟩ := planarA (L := L) O V a (fun i => G (.inr (.inr (.inl i)))) hu ra ha fun i t r o F0 => by
    rw [← cv_dot]; exact kG t r o (.inr (.inr (.inl i))) F0
  obtain ⟨z, hz, Pz⟩ := solveA N h h0 HP
  have l0 : v0 ∈ Lw E := ⟨h0.bd, h0.ln⟩
  have at' : ∀ t, a t = ptA (liftC E N v0 z t.val) := fun t => (aP t).trans (liftC_code h h0 hz (ZMod.val_lt t) HP.ev Pz)
  have cmp := compA sys hc Gr (liftC_res hz l0) (liftE_res hz l0) (rimA_ok h h0 n0 hz) rG fun t r o v hi => by
    have k := kG t r o v hi
    rw [at' t] at k
    exact k
  refine ⟨z, hz, (Eqv.equivalence L _ _).trans ?_ e⟩
  choose u hu1 hu2 using cmp
  refine ⟨LinearEquiv.refl A _, u, fun v => ⟨hu1 v, ?_⟩⟩
  rw [LinearEquiv.refl_apply, ← Matrix.mulVec_smul, ← hu2 v]
  rfl

theorem surjS_of_int (N : ℕ) (h : E.Ok) (h0 : E.Sl v0) (n0 : E.Nr v0) (H : IntA N h h0 n0) : SurjS N h h0 n0 := by
  intro A _ _ L X hX
  obtain ⟨a, Y, D, -, e⟩ := H A L X hX
  exact pt_of_int h h0 n0 (G := Y) e (fun v => ⟨1, one_pos, by rw [one_smul]; exact D.resY v⟩) D.res1 D.int fun t r o v hi => D.van t r v o hi

/-- THE BIJECTION AT v0, UNDER IntA: for every A the A-points of the step system with residue v0 are in bijection with Def(A) of the polytope of v0 -/
theorem endS_of_int (N : ℕ) (h : E.Ok) (h0 : E.Sl v0) (n0 : E.Nr v0) (H : IntA N h h0 n0) (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) :
    Function.Bijective (pmap (L := L) (N := N) h h0 n0) :=
  endS N h h0 n0 (surjS_of_int N h h0 n0 H) A L

end

end

end PT4.LocSb
