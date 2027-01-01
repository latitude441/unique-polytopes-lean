/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.FlagCountExact

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The polytopes P(a,b) are rational, and each integer occurs for a rational polytope

HAND PROOF. The polytope `P(a,b)` has the vertices `y / H(y)`, where `y` runs through the coefficient vectors in `R^5` of the functions of the paper: the products of two neighbouring linear factors `(x - x_t)(x - x_(t+1))` for the
columns and for the rows, and the caps. `H` is a sum of values of these functions at open cells and at the points `s_nu`. All columns and rows are integers, because the set `Y` is empty. The caps of the completion have rational
coefficients, and so do the six caps of each copy of the gadget; the points `s_nu` have rational coordinates. So `H(y)` and all coordinates of the vertices (in the chart where the first coordinate of a function is replaced by `H`) are rational.
The rest is `every_integer` of the module FlagCountExact.

PRINTED TEXT.
Proposition 12.7:
(a) For $P(a,b)$ we have $f_0=6ab+102a+84b+1201$ and
$$4(f_0+f_3)-f_{03}=ab-102a-84b-1190=(a-84)(b-102)-9758 .$$
(b) For each integer $z$ there is a projectively unique $4$-polytope that is not a pyramid, has a realization over $\mathbb{Q}$ and has $4(f_0+f_3)-f_{03}=z$.

STATEMENTS.
* `every_integer_rational` : part (b), as printed. The definitions are those of `UniquePolytopes.Challenge`. The field `Q` is the least subfield of `R`, written `⊥`.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed statement.
* `every_integer_rational` : SAME, for part (b). STRONGER than Theorem 1.5 (a).
-/

namespace UniquePolytopes.Strength

open Module PT4.Red PT4.Arith PT4.Acn PT4.PapForm PL.U3

theorem ofNat_in (L : Subfield ℝ) (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : ℝ) ∈ L := by
  have := natCast_mem L (OfNat.ofNat n)
  rwa [Nat.cast_ofNat] at this

macro "inL" : tactic => `(tactic| repeat' first
  | assumption
  | exact zero_mem _
  | exact one_mem _
  | exact natCast_mem _ _
  | exact intCast_mem _ _
  | exact ofNat_in _ _
  | apply add_mem
  | apply sub_mem
  | apply neg_mem
  | apply mul_mem
  | apply div_mem
  | apply inv_mem
  | apply pow_mem)

/-- the five numbers of an ellipse are in `L` -/
def InL (L : Subfield ℝ) (w : Ell) : Prop := w.la ∈ L ∧ w.mu ∈ L ∧ w.rho ∈ L ∧ w.c ∈ L ∧ w.d ∈ L

theorem InL.vec {L : Subfield ℝ} {w : Ell} (h : InL L w) (k : Fin 5) : w.vec k ∈ L := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  fin_cases k <;> simp only [Ell.vec, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> inL

theorem cap_in (L : Subfield ℝ) (a b : ℕ) {w : Ell} (hw : w ∈ CCab a b) : InL L w := by
  rcases hw with h | ⟨g, rfl⟩
  · rcases h with ⟨j, -, -, h⟩ | ⟨t, h1, h2, h⟩ | h | h | h
    · rcases h with ⟨s, -, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, rfl⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [eD, eD', eX'] <;> inL
    · have c1 : col (17 * a + 1) ∅ (t - 1) ∈ L := by rw [col0 (by omega)]; exact natCast_mem _ _
      have c2 : col (17 * a + 1) ∅ t ∈ L := by rw [col0 (by omega)]; exact natCast_mem _ _
      have c3 : col (17 * a + 1) ∅ (t + 1) ∈ L := by rw [col0 (by omega)]; exact natCast_mem _ _
      rcases h with ⟨s, -, rfl⟩ | ⟨i, -, ⟨-, rfl⟩ | ⟨-, -, rfl⟩⟩ <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [Dcol, eC, eD, eX] <;> inL
    all_goals subst h; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> inL
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp only [gad, PT4.Acn.mk] <;> inL

theorem side_in (L : Subfield ℝ) {n : ℕ} {f : ℕ → ℝ} (hf : ∀ t < n, f t ∈ L) {i : ℕ} (hi : i < n) (k : Fin 3) : side n f i k ∈ L := by
  have a := hf i hi
  have c := hf 0 (by omega)
  unfold side
  split_ifs with h
  · have b := hf (i + 1) h
    fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> inL
  · fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> inL

theorem vec8_in (L : Subfield ℝ) (a b : ℕ) (y : NmP a b) (k : Fin 5) : vec8 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) y k ∈ L := by
  rcases y with t | r | w
  · have s := side_in L (n := nn (17 * a + 1) ∅) (f := col (17 * a + 1) ∅) (fun t ht => by rw [col0 ht]; exact natCast_mem _ _) (ZMod.val_lt t)
    have s0 := s 0; have s1 := s 1; have s2 := s 2
    fin_cases k <;> simp only [vec8, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> inL
  · have s := side_in L (n := mm (14 * b + 1)) (f := row) (fun t _ => natCast_mem L t) (ZMod.val_lt r)
    have s0 := s 0; have s1 := s 1; have s2 := s 2
    fin_cases k <;> simp only [vec8, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> inL
  · exact (cap_in L a b w.2).vec k

theorem fn_in (L : Subfield ℝ) {e : Fin 5 → ℝ} (he : ∀ k, e k ∈ L) {x z : ℝ} (hx : x ∈ L) (hz : z ∈ L) : fn e x z ∈ L := by
  have := he 0; have := he 1; have := he 2; have := he 3; have := he 4
  unfold fn; inL

theorem H_in (L : Subfield ℝ) (a b : ℕ) {e : Fin 5 → ℝ} (he : ∀ k, e k ∈ L) : H a b e ∈ L := by
  classical
  unfold H
  refine add_mem (sum_mem fun t _ => sum_mem fun r _ => ?_) (sum_mem fun i _ => sum_mem fun j _ => sum_mem fun ν _ => ?_)
  · split_ifs
    · exact fn_in L he (by rw [col0 (ZMod.val_lt t)]; exact natCast_mem _ _) (natCast_mem L _)
    · exact zero_mem _
  · have h1 : tt ν ∈ L := by unfold tt; inL
    have h2 := fn_in L he (intCast_mem L (kC i ν)) (intCast_mem L (lC j ν))
    have h3 := fn_in L he (add_mem (intCast_mem L (kC i ν)) (one_mem L)) (intCast_mem L (lC j ν))
    unfold edgeVal; inL

/-- `P(a,b)` has a realization over each subfield -/
theorem exists_rational (L : Subfield ℝ) (a b : ℕ) : ∃ P : NmP a b → Fin 4 → ℝ, IsPab a b P ∧ ∀ y k, P y k ∈ L := by
  let ψ : (Fin 5 → ℝ) →ₗ[ℝ] (ℝ × (Fin 4 → ℝ)) := (HL a b).prod (LinearMap.pi fun k : Fin 4 => LinearMap.proj k.succ)
  have inj : Function.Injective ψ := by
    rw [injective_iff_map_eq_zero]
    intro e he
    have h1 : HL a b e = 0 := congrArg Prod.fst he
    have h2 : ∀ k : Fin 4, e k.succ = 0 := fun k => congrFun (congrArg Prod.snd he) k
    have h3 : e = e 0 • Pi.single 0 1 := by
      ext i
      refine Fin.cases ?_ (fun k => ?_) i
      · simp
      · rw [h2 k]; simp
    have h4 : e 0 = 0 := by
      rw [h3, map_smul, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_right (H_one_pos (a := a) (b := b)).ne'
    rw [h3, h4, zero_smul]
  let Θ := LinearEquiv.ofInjectiveOfFinrankEq ψ inj (by simp [Module.finrank_prod])
  let x := vec8 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b)
  refine ⟨fun y => (H a b (x y))⁻¹ • (Θ (x y)).2, ⟨Θ, fun e => rfl, fun y => Prod.ext ?_ ?_⟩, fun y k => ?_⟩
  · show H a b (x y) = H a b (x y) * 1
    rw [mul_one]
  · show (Θ (x y)).2 = H a b (x y) • (H a b (x y))⁻¹ • (Θ (x y)).2
    rw [smul_smul, mul_inv_cancel₀ (H_vec_pos y).ne', one_smul]
  · show (H a b (x y))⁻¹ * x y k.succ ∈ L
    exact mul_mem (inv_mem (H_in L a b (vec8_in L a b y))) (vec8_in L a b y _)

open UniquePolytopes.Challenge in
/-- **Every integer occurs for a rational polytope.** For each integer `z` there is a projectively unique `4`-polytope that is not a pyramid, has a realization over `ℚ` and has
`4 (f_0 + f_3) - f_03 = z`. -/
theorem every_integer_rational (z : ℤ) : ∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ), IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ IsPyramid v ∧
    HasRealizationOver v ⊥ ∧ 4 * ((f0 v : ℤ) + f3 v) - f03 v = z := by
  classical
  have key : ∀ a b : ℕ, ∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ), IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ IsPyramid v ∧
      HasRealizationOver v ⊥ ∧ 4 * ((f0 v : ℤ) + f3 v) - f03 v = (a * b : ℤ) - 102 * a - 84 * b - 1190 := by
    intro a b
    obtain ⟨-, h⟩ := prop_acnunique a b
    obtain ⟨P, hP, hr⟩ := exists_rational ⊥ a b
    obtain ⟨h1, h2, h3⟩ := h P hP
    have : Finite (NmP a b) := Nat.finite_of_card_ne_zero (by rw [(prop_acncount a b hP).1.1]; omega)
    let : Fintype (NmP a b) := Fintype.ofFinite _
    refine ⟨NmP a b, inferInstance, P, h1, h2, fun k => h3 ((Solution.isPyramid_iff P h1).1 k), ⟨_, inferInstance, P, h1, ⟨Equiv.refl _, fun Z => by simp⟩, hr⟩, ?_⟩
    rw [← flag_exact a b hP]
    have e : ∀ Z : Set (NmP a b), PT4Fin.IsFacet P Z ↔ _ := PT4Fin.isFacet_iff P h1
    have e1 : f3 P = Nat.card {Z : Set (NmP a b) // PT4Fin.IsFacet P Z} := (Nat.card_congr (Equiv.subtypeEquivRight e)).symm
    have e2 : f03 P = Nat.card {p : {Z : Set (NmP a b) // PT4Fin.IsFacet P Z} × NmP a b // p.2 ∈ p.1.1} :=
      (Nat.card_congr (((Equiv.subtypeEquivRight e).prodCongr (Equiv.refl _)).subtypeEquiv fun _ => Iff.rfl)).symm
    rw [e1, e2]; rfl
  by_cases hz : -9860 ≤ z
  · obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = z + 9860 := ⟨(z + 9860).toNat, by omega⟩
    obtain ⟨ι, f, v, h1, h2, h3, h5, h4⟩ := key 85 b
    exact ⟨ι, f, v, h1, h2, h3, h5, by rw [h4, hb]; push_cast; ring⟩
  · obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = -z - 9656 := ⟨(-z - 9656).toNat, by omega⟩
    obtain ⟨ι, f, v, h1, h2, h3, h5, h4⟩ := key 83 b
    exact ⟨ι, f, v, h1, h2, h3, h5, by rw [h4, hb]; push_cast; ring⟩

end UniquePolytopes.Strength

#print axioms UniquePolytopes.Strength.every_integer_rational
