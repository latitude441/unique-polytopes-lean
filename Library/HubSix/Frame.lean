/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.HubSix.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

OBJECTS. Fix n. A combinatorial table gives points s_0, ..., s_14, A_k for 2k <= n+1 and Z_k for 2k <= n, and forms f_0, ..., f_20, L_k, M_k and one or two last forms that depend on the parity of n, and says which point is on which form. Real n x h means that x assigns a vector of R^5 to each point and h a form (a vector, with the dot product) to each form name, such that for all present points v and forms f the value h_f . x_v is >= 0, and it is 0 exactly if v is on f in the table. Pm a b means that a is a positive multiple of b.

Real.pull. For a linear automorphism g of R^5 the pulled form h_f o g has at g^(-1) x_v the value h_f(x_v). So all signs and zeros are the same.

Real.basis. Scale the vectors of A_0, Z_0, A_1, Z_1, A_2 such that the form f_4 has the value 1 at each of them, and call the scaled vectors by the same names. Two independent forms vanish at the four points s_2, s_3, A_0, Z_0; the common kernel has dimension 3, so there is a linear relation between the four vectors. As s_2, s_3 are on f_4 and the two others have the value 1, it follows that Z_0 - A_0 is a combination of the vectors of s_2 and s_3. In the same way Z_1 - A_1 is a combination of the vectors of s_2, s_3, and A_1 - Z_0 and A_2 - Z_1 are combinations of the vectors of s_0, s_1. (Lean lemmas rel, relL, relM.) The values of the forms f_7, f_5, f_12, f_19, f_4 at A_2 - Z_1, Z_1 - A_1, A_1 - Z_0, Z_0 - A_0, A_0 form a triangular pattern with non-zero diagonal, so these five vectors are a basis. Let g be the automorphism with g(e_0) = A_0, g(e_1) = Z_0 - A_0, g(e_2) = Z_1 - A_1, g(e_3) = A_1 - Z_0, g(e_4) = A_2 - Z_1. Then g^(-1) sends A_0 to e_0, Z_0 to e_0 + e_1, A_1 to e_0 + e_1 + e_3, Z_1 to e_0 + e_1 + e_2 + e_3 and A_2 to the sum of all five; the original vectors are positive multiples. If a vector B is orthogonal to g^(-1) x(s_2) and g^(-1) x(s_3), it is orthogonal to their combinations e_1 = g^(-1)(Z_0 - A_0) and e_2 = g^(-1)(Z_1 - A_1), so B_1 = B_2 = 0. The same with s_0, s_1 gives B_3 = B_4 = 0.

=== STATEMENTS
* Real.pull : If x and h are a realization of the table for n (all present points and forms have h_f . x_v >= 0, with 0 exactly at the incidences), then for each linear automorphism g of R^5 the points g^(-1) x_v and the forms v -> h_f . g(v) are a realization of the same table.
  Reader verdict: FAITHFUL
* Real.basis : Let n >= 6 and let x, h be a realization of the table for n. There is a linear automorphism g of R^5 such that g^(-1) x(A_0), g^(-1) x(Z_0), g^(-1) x(A_1), g^(-1) x(Z_1), g^(-1) x(A_2) are positive multiples of (1,0,0,0,0), (1,1,0,0,0), (1,1,0,1,0), (1,1,1,1,0), (1,1,1,1,1); each vector B that is orthogonal to g^(-1) x(s_2) and g^(-1) x(s_3) has B_1 = B_2 = 0; and each B that is orthogonal to g^(-1) x(s_0) and g^(-1) x(s_1) has B_3 = B_4 = 0 (coordinates are numbered from 0).
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4
namespace HubS
open HubN

section
variable {n : ℕ} {x : V → E5} {h : F → E5}

theorem Real.pull (R : Real n x h) (g : E5 ≃ₗ[ℝ] E5) : Real n (fun v => g.symm (x v)) (fun f => Z.pull g (h f)) := by
  intro f v hf hv
  have e : Z.pull g (h f) ⬝ᵥ g.symm (x v) = h f ⬝ᵥ x v := by rw [← Z.pull_dot, LinearEquiv.apply_symm_apply]
  show 0 ≤ Z.pull g (h f) ⬝ᵥ g.symm (x v) ∧ (Z.pull g (h f) ⬝ᵥ g.symm (x v) = 0 ↔ _)
  rw [e]; exact R f v hf hv

/-- two forms with a triangular pattern -/
theorem Real.if2 (R : Real n x h) (g1 g2 : F) (v1 v2 : V) (hg : OkF n g1 ∧ OkF n g2) (hv : Ok n v1 ∧ Ok n v2)
    (i : (Inc n g1 v1, Inc n g2 v1, Inc n g2 v2) = (false, true, false)) : LinearIndependent ℝ ![h g1, h g2] := by
  simp only [Prod.mk.injEq] at i
  obtain ⟨i1, i2, i3⟩ := i
  refine Z.li2 (p := x v1) ?_ ?_ (Z.ne_of_dot' (R.p g2 v2 hg.2 hv.2 i3))
  · rw [dotProduct_comm]; exact (R.p g1 v1 hg.1 hv.1 i1).ne'
  · rw [dotProduct_comm]; exact R.z g2 v1 hg.2 hv.1 i2

theorem Real.relL (R : Real n x h) (a b w w' : V) (f g : F) (hv : Ok n a ∧ Ok n b) (hw : Ok n w ∧ Ok n w') (hf : OkF n f ∧ OkF n g)
    (i0 : (Inc n (.f 4) a, Inc n (.f 4) b) = (false, false))
    (i : (Inc n f (.s 0), Inc n f (.s 1), Inc n f a, Inc n f b, Inc n f w, Inc n f w') = (true, true, true, true, true, false))
    (j : (Inc n g (.s 0), Inc n g (.s 1), Inc n g a, Inc n g b, Inc n g w) = (true, true, true, true, false)) :
    ∃ p q : ℝ, nm h x b - nm h x a = p • x (.s 0) + q • x (.s 1) := by
  simp only [Prod.mk.injEq] at i j i0
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := i
  obtain ⟨j1, j2, j3, j4, j5⟩ := j
  have o0 : Ok n (.s 0) := by ok
  have o1 : Ok n (.s 1) := by ok
  have o4 : OkF n (.f 4) := by ok
  have hi := R.iv3 a (.s 0) (.s 1) (.f 4) (.f 2) (.f 0) ⟨hv.1, o0, o1⟩ (by ok) (by rw [i0.1]; rfl)
  have hi' : LinearIndependent ℝ ![x (.s 0), x (.s 1), x a] := by
    have := hi.comp ![1, 2, 0] (by decide)
    convert this using 1
    funext k; fin_cases k <;> rfl
  exact rel hi' (LinearIndependent.pair_symm_iff.mp (R.if2 g f w w' ⟨hf.2, hf.1⟩ hw (by rw [j5, i5, i6])))
    (R.z f _ hf.1 o0 i1) (R.z f _ hf.1 o1 i2) (R.z f _ hf.1 hv.1 i3) (R.z f _ hf.1 hv.2 i4)
    (R.z g _ hf.2 o0 j1) (R.z g _ hf.2 o1 j2) (R.z g _ hf.2 hv.1 j3) (R.z g _ hf.2 hv.2 j4)
    (R.z (.f 4) _ o4 o0 rfl) (R.z (.f 4) _ o4 o1 rfl) (R.p (.f 4) _ o4 hv.1 i0.1) (R.p (.f 4) _ o4 hv.2 i0.2)

theorem Real.relM (R : Real n x h) (a b w w' : V) (f g : F) (hv : Ok n a ∧ Ok n b) (hw : Ok n w ∧ Ok n w') (hf : OkF n f ∧ OkF n g)
    (i0 : (Inc n (.f 4) a, Inc n (.f 4) b) = (false, false))
    (i : (Inc n f (.s 2), Inc n f (.s 3), Inc n f a, Inc n f b, Inc n f w, Inc n f w') = (true, true, true, true, true, false))
    (j : (Inc n g (.s 2), Inc n g (.s 3), Inc n g a, Inc n g b, Inc n g w) = (true, true, true, true, false)) :
    ∃ p q : ℝ, nm h x b - nm h x a = p • x (.s 2) + q • x (.s 3) := by
  simp only [Prod.mk.injEq] at i j i0
  obtain ⟨i1, i2, i3, i4, i5, i6⟩ := i
  obtain ⟨j1, j2, j3, j4, j5⟩ := j
  have o0 : Ok n (.s 2) := by ok
  have o1 : Ok n (.s 3) := by ok
  have o4 : OkF n (.f 4) := by ok
  have hi := R.iv3 a (.s 2) (.s 3) (.f 4) (.f 19) (.f 11) ⟨hv.1, o0, o1⟩ (by ok) (by rw [i0.1]; rfl)
  have hi' : LinearIndependent ℝ ![x (.s 2), x (.s 3), x a] := by
    have := hi.comp ![1, 2, 0] (by decide)
    convert this using 1
    funext k; fin_cases k <;> rfl
  exact rel hi' (LinearIndependent.pair_symm_iff.mp (R.if2 g f w w' ⟨hf.2, hf.1⟩ hw (by rw [j5, i5, i6])))
    (R.z f _ hf.1 o0 i1) (R.z f _ hf.1 o1 i2) (R.z f _ hf.1 hv.1 i3) (R.z f _ hf.1 hv.2 i4)
    (R.z g _ hf.2 o0 j1) (R.z g _ hf.2 o1 j2) (R.z g _ hf.2 hv.1 j3) (R.z g _ hf.2 hv.2 j4)
    (R.z (.f 4) _ o4 o0 rfl) (R.z (.f 4) _ o4 o1 rfl) (R.p (.f 4) _ o4 hv.1 i0.1) (R.p (.f 4) _ o4 hv.2 i0.2)

/-- first coordinates: five chain points are the standard frame, and the frame vectors 1,2 lie in l', 3,4 in l -/
theorem Real.basis (R : Real n x h) (hn : 6 ≤ n) : ∃ g : E5 ≃ₗ[ℝ] E5,
    Pm (g.symm (x (.A 0))) ![1, 0, 0, 0, 0] ∧ Pm (g.symm (x (.Z 0))) ![1, 1, 0, 0, 0] ∧ Pm (g.symm (x (.A 1))) ![1, 1, 0, 1, 0] ∧
    Pm (g.symm (x (.Z 1))) ![1, 1, 1, 1, 0] ∧ Pm (g.symm (x (.A 2))) ![1, 1, 1, 1, 1] ∧
    (∀ B : E5, B ⬝ᵥ g.symm (x (.s 2)) = 0 → B ⬝ᵥ g.symm (x (.s 3)) = 0 → B 1 = 0 ∧ B 2 = 0) ∧
    (∀ B : E5, B ⬝ᵥ g.symm (x (.s 0)) = 0 → B ⬝ᵥ g.symm (x (.s 1)) = 0 → B 3 = 0 ∧ B 4 = 0) := by
  have o4 : OkF n (.f 4) := by ok
  have hA0 := R.p (.f 4) (.A 0) o4 (by ok) rfl
  have hZ0 := R.p (.f 4) (.Z 0) o4 (by ok) rfl
  have hA1 := R.p (.f 4) (.A 1) o4 (by ok) rfl
  have hZ1 := R.p (.f 4) (.Z 1) o4 (by ok) rfl
  have hA2 := R.p (.f 4) (.A 2) o4 (by ok) rfl
  obtain ⟨p1, q1, e1⟩ := R.relM (.A 0) (.Z 0) (.A 1) (.s 0) (.f 7) (.f 12) (by ok) (by ok) (by ok) rfl rfl rfl
  obtain ⟨p2, q2, e2⟩ := R.relL (.Z 0) (.A 1) (.A 0) (.Z 1) (.f 5) (.f 6) (by ok) (by ok) (by ok) rfl rfl rfl
  obtain ⟨p3, q3, e3⟩ := R.relM (.A 1) (.Z 1) (.A 0) (.s 0) (.f 7) (.f 8) (by ok) (by ok) (by ok) rfl rfl rfl
  obtain ⟨p4, q4, e4⟩ := R.relL (.Z 1) (.A 2) (.Z 0) (.A 0) (.f 6) (.L 1) (by ok) (by ok) (by ok) rfl rfl rfl
  have nz : ∀ f v, OkF n f → Ok n v → Inc n f v = true → h f ⬝ᵥ nm h x v = 0 := by
    intro f v hf hv i; rw [nm, dotProduct_smul, R.z f v hf hv i, smul_zero]
  have np : ∀ f v, OkF n f → Ok n v → Inc n f v = false → 0 < h (.f 4) ⬝ᵥ x v → 0 < h f ⬝ᵥ nm h x v := by
    intro f v hf hv i h0; rw [nm, dotProduct_smul, smul_eq_mul]; exact mul_pos (inv_pos.mpr h0) (R.p f v hf hv i)
  -- the frame
  have hli : LinearIndependent ℝ ![nm h x (.A 2) - nm h x (.Z 1), nm h x (.Z 1) - nm h x (.A 1), nm h x (.A 1) - nm h x (.Z 0),
      nm h x (.Z 0) - nm h x (.A 0), nm h x (.A 0)] := by
    refine Z.tri _ ![h (.f 7), h (.f 5), h (.f 12), h (.f 19), h (.f 4)] (fun i => ?_) (fun i j hij => ?_)
    · fin_cases i
      · show h (.f 7) ⬝ᵥ (nm h x (.A 2) - nm h x (.Z 1)) ≠ 0
        rw [dotProduct_sub, nz (.f 7) (.Z 1) (by ok) (by ok) rfl, sub_zero]; exact (np (.f 7) (.A 2) (by ok) (by ok) rfl hA2).ne'
      · show h (.f 5) ⬝ᵥ (nm h x (.Z 1) - nm h x (.A 1)) ≠ 0
        rw [dotProduct_sub, nz (.f 5) (.A 1) (by ok) (by ok) rfl, sub_zero]; exact (np (.f 5) (.Z 1) (by ok) (by ok) rfl hZ1).ne'
      · show h (.f 12) ⬝ᵥ (nm h x (.A 1) - nm h x (.Z 0)) ≠ 0
        rw [dotProduct_sub, nz (.f 12) (.Z 0) (by ok) (by ok) rfl, sub_zero]; exact (np (.f 12) (.A 1) (by ok) (by ok) rfl hA1).ne'
      · show h (.f 19) ⬝ᵥ (nm h x (.Z 0) - nm h x (.A 0)) ≠ 0
        rw [dotProduct_sub, nz (.f 19) (.A 0) (by ok) (by ok) rfl, sub_zero]; exact (np (.f 19) (.Z 0) (by ok) (by ok) rfl hZ0).ne'
      · exact (np (.f 4) (.A 0) (by ok) (by ok) rfl hA0).ne'
    · fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | (show h _ ⬝ᵥ (nm h x _ - nm h x _) = 0
           rw [dotProduct_sub, nz _ _ (by ok) (by ok) rfl, nz _ _ (by ok) (by ok) rfl, sub_zero])
        | (show h _ ⬝ᵥ nm h x _ = 0
           exact nz _ _ (by ok) (by ok) rfl)
  have hb : LinearIndependent ℝ ![nm h x (.A 0), nm h x (.Z 0) - nm h x (.A 0), nm h x (.Z 1) - nm h x (.A 1), nm h x (.A 1) - nm h x (.Z 0),
      nm h x (.A 2) - nm h x (.Z 1)] := by
    have := hli.comp ![4, 3, 1, 2, 0] (by decide)
    convert this using 1
    funext k; fin_cases k <;> rfl
  obtain ⟨g, hg⟩ := Z.exists_frame hb
  have gs : ∀ v P, g P = nm h x v → 0 < h (.f 4) ⬝ᵥ x v → Pm (g.symm (x v)) P := by
    intro v P e h0
    refine ⟨h (.f 4) ⬝ᵥ x v, h0, ?_⟩
    rw [LinearEquiv.symm_apply_eq, map_smul, e, nm, smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
  refine ⟨g, gs _ _ ?_ hA0, gs _ _ ?_ hZ0, gs _ _ ?_ hA1, gs _ _ ?_ hZ1, gs _ _ ?_ hA2, fun B b1 b2 => ?_, fun B b1 b2 => ?_⟩
  · rw [hg]; simp
  · rw [hg]; simp
  · rw [hg]; simp
  · rw [hg]; simp; abel
  · rw [hg]; simp; abel
  · have g1 : g ![0, 1, 0, 0, 0] = p1 • x (.s 2) + q1 • x (.s 3) := by rw [hg, ← e1]; simp
    have g2 : g ![0, 0, 1, 0, 0] = p3 • x (.s 2) + q3 • x (.s 3) := by rw [hg, ← e3]; simp
    have k1 := congrArg (fun y => B ⬝ᵥ g.symm y) g1
    have k2 := congrArg (fun y => B ⬝ᵥ g.symm y) g2
    simp only [LinearEquiv.symm_apply_apply, map_add, map_smul, dotProduct_add, dotProduct_smul, b1, b2, smul_zero, add_zero, dot5c'] at k1 k2
    constructor <;> linarith
  · have g1 : g ![0, 0, 0, 1, 0] = p2 • x (.s 0) + q2 • x (.s 1) := by rw [hg, ← e2]; simp
    have g2 : g ![0, 0, 0, 0, 1] = p4 • x (.s 0) + q4 • x (.s 1) := by rw [hg, ← e4]; simp
    have k1 := congrArg (fun y => B ⬝ᵥ g.symm y) g1
    have k2 := congrArg (fun y => B ⬝ᵥ g.symm y) g2
    simp only [LinearEquiv.symm_apply_apply, map_add, map_smul, dotProduct_add, dotProduct_smul, b1, b2, smul_zero, add_zero, dot5c'] at k1 k2
    constructor <;> linarith
end

end HubS
end PT4
