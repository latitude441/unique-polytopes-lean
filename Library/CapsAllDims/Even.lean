/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.Cross
public import Library.CapsAllDims.Glue
public import Library.CapsAllDims.Kernel
public import Library.CapsAllDims.EndLibrary

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. Let m >= 1, k = m + 1, theta = 2 pi / n, and S = (R^2)^k x R, the space of homogeneous coordinates of R^(2k). The cells are the k-tuples t = (t_0, ..., t_m) of residues modulo n, and the form of t is T_t(y) = h - sum over l of (cos(t_l theta) y_(l,0) + sin(t_l theta) y_(l,1)). The family gd consists of
(1) the vertices p(l,j) of a regular n-gon in each of the k planes;
(2) the forced caps of the pairs: for each l = 1, ..., m, each of eight kinds and each row r, a cap in the 5-dimensional subspace that belongs to the planes 0 and l. The eight kinds are three dominoes D with the classes 0, 5, 10, three dominoes D' with the classes 18, 23, 28, a cross X with the class 35 and a cross X' with the class 45; the centre is the pair cell (3r + class, r);
(3) the given general caps w_a, a in an index set.
A cell is valid if none of its pair cells (t_0,t_l) is in the hole of a forced cap and T_t(w_a) >= 0 for all a. The hypothesis AdmE on the general caps says: each w_a has a positive last coordinate; T_t(w_a) < 0 for some cell t; no cell is negative at two different general caps; if T_t(w_a) < 0, then each difference t_0 - 3 t_l is the residue of an integer from 52 to n - 5; and a vector that is 0 under T_t for each valid cell t with T_t(w_a) = 0 is a multiple of w_a.
HPoly says that the vectors span S, that one linear form is positive at all of them, and that each of them is alone in the zero set of a linear form that is positive at the others. So the points on these rays are the vertices of a polytope of dimension 2k. HPU says that for each real space E' of the same dimension and each family x' in E' with the following property there are a linear isomorphism g from S to E' and factors c_a > 0 with x'_a = c_a g(gd_a): for each linear form H that is >= 0 at the family gd there is a linear form H' that is >= 0 at x' and has the same zeros.

gd_nonneg. If t is valid, then T_t >= 0 at the whole family: bs_nonneg for the kinds (1) and (2), and the definition of valid for (3).

sep_even. A vector y with T_t(y) = 0 for all valid cells t is 0. By kernel_even (a vector that is 0 under all valid forms that are 0 at a member of the family is a multiple of this member), y is a multiple of p(0,0) and also of p(1,0). These lie in different planes, so y = 0 by two_planes.

hpu_even. Let x' be a family in E' as in HPU. For each valid cell t the form T_t is >= 0 on the family, so there is a form F_t on E' that is >= 0 at x' and has the same zeros.
Step 1. By pair_even, for each pair (0,l) there are an injective linear map g_l from R^5 to E' and positive factors such that x' at the vectors of this pair is the positive multiple of the image under g_l of the corresponding vector of the 4-dimensional model. By glue_pairs these maps agree up to positive factors on the common plane, and they glue to one linear map G from S to E' such that x'_a = C_a G(gd_a), C_a > 0, for all members of kinds (1) and (2).
Step 2. Let t be valid. The form F_t composed with G is >= 0 at each polygon vertex and has the zeros of T_t there, because C_a > 0. By form_pos it is mu_t T_t with mu_t = F_t(G(ctr)) > 0, where ctr = (0; 1).
Step 3. G is injective: if G(y) = 0, then mu_t T_t(y) = 0, so T_t(y) = 0 for each valid t, and y = 0 by sep_even. The two spaces have the same dimension 2k + 1 (finrank_Sp), so G is an isomorphism.
Step 4. Apply last_step to the valid forms T_t, the family gd, the isomorphism G and the forms F_t. Its hypotheses are kernel_even, gd_nonneg, the fact that no member of the family is 0 under all valid forms (it would be 0 by sep_even, but by hpoly_even some linear form is positive at it), Step 2 and the choice of F_t. The conclusion x'_a = c_a G(gd_a) with c_a > 0 for all a is HPU.

even_main, even_poly. HPoly is hpoly_even, and HPU is hpu_even.

=== STATEMENTS
* even_poly : Let n >= 55 be a natural number such that 3 is invertible modulo n, let m >= 1, and let w be a family (over any index set) of vectors of S = (R^2)^(m+1) x R that is admissible in the sense AdmE: every w_a has a positive last coordinate; for every a some cell t (an (m+1)-tuple of residues modulo n) has T_t(w_a) < 0; T_t(w_a) < 0 and T_t(w_b) < 0 imply a = b; T_t(w_a) < 0 implies that for each l = 1, ..., m the residue t_0 - 3 t_l is the class of an integer c with 52 <= c and c + 5 <= n; and for every a, every x in S with T_t(x) = 0 for each valid cell t with T_t(w_a) = 0 is a real multiple of w_a. Then the family gd, made of all vertices of the m + 1 regular n-gons, all forced caps of the m pairs (0,l), and all w_a, has these two properties. HPoly: the vectors span S, some linear form is positive at all of them, and for each of them some linear form is 0 at it and positive at all others. HPU: for each finite-dimensional real vector space E' with dim E' = dim S and each family x' in E' over the same index set such that for each linear form H on S with H >= 0 at all vectors of gd there is a linear form H' on E' with H' >= 0 at all x' and the same zeros, there are a linear isomorphism g from S to E' and real numbers k_i > 0 with x'_i = k_i g(gd_i) for all i. The statement is about vectors in homogeneous coordinates (dimension 2m + 3), not about points of R^(2m+2); the index set of w is not assumed to be finite.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.Dim
open PT4.Cap PT4.Cap.Ker

namespace End
section
variable {m n : ℕ} [NeZero n] {κ : Type}

theorem gd_nonneg (hn : 55 ≤ n) (hm : 1 ≤ m) {w : κ → Sp (m + 1)} (t : Ce (m + 1) n) (ht : Vl w t) (a : Vd m n κ) : 0 ≤ TT t (gd n w a) := by
  rcases a with a | a
  · exact bs_nonneg (by omega) hm t ht.1 a
  · exact ht.2 a

/-- the valid forms separate the vectors -/
theorem sep_even (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1)} (hw : AdmE n w) (y : Sp (m + 1)) (h : ∀ t : Ce (m + 1) n, Vl w t → TT t y = 0) : y = 0 := by
  obtain ⟨r, hr⟩ := kernel_even hn h3 hm hw (.inl (.inl (0, 0))) y fun t ht _ => h t ht
  obtain ⟨s, hs⟩ := kernel_even hn h3 hm hw (.inl (.inl ((⟨0, hm⟩ : Fin m).succ, 0))) y fun t ht _ => h t ht
  exact two_planes (i := 0) (j := (⟨0, hm⟩ : Fin m).succ) (Fin.succ_ne_zero _).symm 0 0 r s y hr hs

theorem hpu_even (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1)} (hw : AdmE n w) : PU6.HPU (gd n w) := by
  intro E' _ _ _ hd x' hF
  have key : ∀ t : Ce (m + 1) n, ∃ F : Dual ℝ E', Vl w t → ∀ a, 0 ≤ F (x' a) ∧ (F (x' a) = 0 ↔ TT t (gd n w a) = 0) := by
    intro t
    by_cases ht : Vl w t
    · obtain ⟨F, h⟩ := hF (TT t) (fun a => gd_nonneg hn hm t ht a)
      exact ⟨F, fun _ => h⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose F H using key
  have hd' : finrank ℝ E' = 2 * (m + 1) + 1 := by rw [hd, finrank_Sp]
  -- the pairs and the gluing
  choose g c hg hc using fun l : Fin m => pair_even hn h3 hd' (fun a => x' (.inl a)) F (fun t ht a => H t (BC.vl hn hm hw ht) (.inl a)) l
  obtain ⟨G, C, hC⟩ := glue_pairs (by omega) hm (fun a => x' (.inl a)) g c hg hc
  -- the forms at the glued map
  have hmul : ∀ t, Vl w t → 0 < F t (G (ctrS (m + 1))) ∧ ∀ y, F t (G y) = F t (G (ctrS (m + 1))) * TT t y := by
    intro t ht
    refine form_pos (by omega) t ((F t).comp G) (fun l j => ?_) 0
    have h1 := H t ht (.inl (.inl (l, j)))
    have h2 := hC (.inl (l, j))
    have h3 : F t (x' (.inl (.inl (l, j)))) = C (.inl (l, j)) * F t (G (pv l j)) := by
      have := congrArg (F t) h2.2
      rwa [map_smul, smul_eq_mul] at this
    rw [h3] at h1
    exact ⟨(mul_nonneg_iff_of_pos_left h2.1).1 h1.1, fun e => h1.2.1 (by rw [show F t (G (pv l j)) = 0 from e, mul_zero]),
      fun e => (mul_eq_zero.1 (h1.2.2 e)).resolve_left h2.1.ne'⟩
  have inj : Function.Injective G := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    refine sep_even hn h3 hm hw y fun t ht => ?_
    have := (hmul t ht).2 y
    rw [hy, map_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left (hmul t ht).1.ne'
  let Θ : Sp (m + 1) ≃ₗ[ℝ] E' := LinearEquiv.ofInjectiveOfFinrankEq G inj (by rw [hd', finrank_Sp])
  obtain ⟨k, hk⟩ := last_step (fun t => TT t) (Vl w) (gd n w) (fun a y h => kernel_even hn h3 hm hw a y h) (fun t ht a => gd_nonneg hn hm t ht a)
    (fun a => by
      by_contra hcon
      push Not at hcon
      obtain ⟨l, hl⟩ := (hpoly_even hn h3 hm hw).pos
      have := hl a
      rw [sep_even hn h3 hm hw _ hcon, map_zero] at this
      exact lt_irrefl _ this) Θ F (fun t => F t (G (ctrS (m + 1)))) (fun t ht => (hmul t ht).1) (fun t ht y => (hmul t ht).2 y) x' H
  exact ⟨Θ, k, hk⟩

/-- **Rigidity for d = 2k.** -/
theorem even_main (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) (w : κ → Sp (m + 1)) (hw : AdmE n w) : PU6.HPoly (gd n w) ∧ PU6.HPU (gd n w) :=
  ⟨hpoly_even hn h3 hm hw, hpu_even hn h3 hm hw⟩

end
end End
end PT4.Dim

namespace PT4.Dim
open PT4.Cap

/-- **Theorem 2, d = 2k**: the capped free sum of k = m + 1 regular n-gons is a projectively unique polytope. -/
theorem even_poly {n : ℕ} [NeZero n] {m : ℕ} {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) (w : κ → Sp (m + 1)) (hw : AdmE n w) : PU6.HPoly (gd n w) ∧ PU6.HPU (gd n w) :=
  End.even_main hn h3 hm w hw

end PT4.Dim

#print axioms PT4.Dim.even_poly
