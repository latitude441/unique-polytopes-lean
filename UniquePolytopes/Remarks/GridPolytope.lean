/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GridForms.Model
public import Library.GridLayout.Completion

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Section 8, after Lemma 8.1: the polytope `P(C)`.

HAND PROOF. If `w' = k w`, then `k > 0`, because both leading factors are positive, so the caps have the same hole. The holes are disjoint and not empty, a contradiction. Let `S` be the
set of the values at the open cells; it is finite. The functions `v_t`, `u_r` are nonnegative at all cells and the caps are nonnegative at open cells. By (G1) the rim cells of
`w` are open. So a function that is 0 at all points of `S` where `w` is 0 is 0 on the rim of `w`, and it is a multiple of `w`, because `w` is rigid. So Lemma 8.1 applies and gives
the polytope. Two polytopes of this kind are both images of the same functions under linear bijections, up to positive factors. So they are projectively equivalent
with the same labels, and they have the same type.

FIDELITY. Printed: "If (G1) and (G2) hold and all caps in $\cC$ are rigid, then we can take for $S$ the values at the open cells. Two caps with disjoint holes that are not empty
are not proportional. In this case we write $P(\cC)$ for the polytope. Its type is determined by the columns, the rows and $\cC$."
Lean (`grid_polytope`): `n, m ≥ 5` columns and rows in increasing order, `C` a finite set of caps with (G1), (G2), all rigid. Then `S` is finite, all its forms are nonnegative at the
functions of the vertices, and the common kernel of the forms of `S` that are 0 at a cap `w` is the span of `w`; a model exists, its points are different and it has
`n + m + |C|` vertices; two models are projectively equivalent and combinatorially equivalent with the same labels. `not_proportional` is the second sentence, under (G1). `IsModel` is the
statement of Lemma 8.1 (`lem_model` in `Statements.lean`).

Fidelity (verdict of a reader who did not write the file): `grid_polytope` SAME; `not_proportional` WEAKER: it assumes all of (G1). Missing is the case in which only the holes are not empty and disjoint and
a rim cell is not open. Where the paper uses the sentence, (G1) holds. The theorem `disjoint_holes_not_proportional` of the module `DisjointHoles` has the sentence as printed.
-/

namespace UniquePolytopes.Text
open Module PT4.Arith PT4.PapForm
variable {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set Ell}

/-- the value at the point `(a,b)`, as a linear form on the functions `f(x) + g(z)` -/
def valueAt (a b : ℝ) : Dual ℝ (Fin 5 → ℝ) where
  toFun e := fn e a b
  map_add' e e' := by simp only [fn, Pi.add_apply]; ring
  map_smul' k e := by simp only [fn, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

/-- Two caps with disjoint holes that are not empty are not proportional. -/
theorem not_proportional (hc : ∀ w ∈ CC, IsCap w) (g1 : G1 n m x z CC) : ∀ w ∈ CC, ∀ w' ∈ CC, w ≠ w' → ∀ k : ℝ, w'.vec ≠ k • w.vec := by
  intro w hw w' hw' hne k h
  have e : ∀ a b, w'.F a b = k * w.F a b := fun a b => by
    rw [← fn_vec, h, ← fn_vec]; simp only [fn, Pi.smul_apply, smul_eq_mul]; ring
  have hk : 0 < k := by
    have h1 : w'.la = k * w.la := congrFun h 2
    have := (hc w' hw').1
    rw [h1] at this
    by_contra h2
    exact absurd this (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h2) (hc w hw).1.le))
  obtain ⟨t, r, ht, hr, h1⟩ := g1.1 w hw
  exact g1.2.1 w hw w' hw' hne t r ht hr ⟨h1, by rw [e]; exact mul_neg_of_pos_of_neg hk h1⟩

/-- If (G1) and (G2) hold and all caps are rigid, then the values at the open cells serve as the set `S` of Lemma 8.1. So the polytope `P(C)` exists, and
the columns, the rows and `C` determine it up to a projective map, so they determine its type. -/
theorem grid_polytope (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (fin : CC.Finite)
    (hc : ∀ w ∈ CC, IsCap w) (g1 : G1 n m x z CC) (g2 : G2 n m x z CC) (rig : ∀ w ∈ CC, Rigid n m x z w) :
    (let S : Set (Dual ℝ (Fin 5 → ℝ)) := {ψ | ∃ t r, t < n ∧ r < m ∧ OpenC x z CC t r ∧ ψ = valueAt (x t) (z r)};
      S.Finite ∧ (∀ ψ ∈ S, ∀ y, 0 ≤ ψ (vec8 n m x z CC y)) ∧
        ∀ w ∈ CC, (⨅ ψ ∈ {ψ ∈ S | ψ w.vec = 0}, LinearMap.ker ψ) = Submodule.span ℝ {w.vec}) ∧
    (∃ p, IsModel n m x z CC p ∧ Function.Injective p ∧ Nat.card (Nm n m CC) = n + m + CC.ncard) ∧
    ∀ p q : Nm n m CC → Fin 4 → ℝ, IsModel n m x z CC p → IsModel n m x z CC q → PU6.IsProjIso p q (Equiv.refl _) ∧ PU6.IsCombIso p q (Equiv.refl _) := by
  set S : Set (Dual ℝ (Fin 5 → ℝ)) := {ψ | ∃ t r, t < n ∧ r < m ∧ OpenC x z CC t r ∧ ψ = valueAt (x t) (z r)} with hS
  have finS : S.Finite := by
    refine ((Set.finite_lt_nat n).prod (Set.finite_lt_nat m)).image (fun p : ℕ × ℕ => (valueAt (x p.1) (z p.2) : Dual ℝ (Fin 5 → ℝ))) |>.subset ?_
    rintro ψ ⟨t, r, ht, hr, -, rfl⟩
    exact ⟨(t, r), ⟨ht, hr⟩, rfl⟩
  have nonneg : ∀ ψ ∈ S, ∀ y, 0 ≤ ψ (vec8 n m x z CC y) := by
    rintro ψ ⟨t, r, ht, hr, ho, rfl⟩ y
    have := (val8 hn hm hx hz (t : ZMod n) (r : ZMod m) (by rw [ZMod.val_natCast_of_lt ht, ZMod.val_natCast_of_lt hr]; exact ho) y).1
    rw [ZMod.val_natCast_of_lt ht, ZMod.val_natCast_of_lt hr] at this
    exact this
  have ker : ∀ w ∈ CC, ∀ e, (∀ ψ ∈ S, ψ w.vec = 0 → ψ e = 0) → ∃ k : ℝ, e = k • w.vec := fun w hw e h =>
    rig w hw e fun t r ht hr h0 => h (valueAt (x t) (z r)) ⟨t, r, ht, hr, g1.2.2 w hw t r ht hr h0, rfl⟩ ((fn_vec w _ _).trans h0)
  refine ⟨⟨finS, nonneg, fun w hw => ?_⟩, ?_, fun p q hp hq => ?_⟩
  · ext e
    simp only [Submodule.mem_iInf, Submodule.mem_span_singleton, Set.mem_sep_iff, LinearMap.mem_ker]
    constructor
    · intro h
      obtain ⟨k, hk⟩ := ker w hw e fun ψ h1 h2 => h ψ ⟨h1, h2⟩
      exact ⟨k, hk.symm⟩
    · rintro ⟨k, rfl⟩ ψ ⟨-, h⟩
      rw [map_smul, h, smul_zero]
  · exact lemma_8_1 hn hm hx hz fin hc g2 (not_proportional hc g1) S finS (fun t r ht hr ho => ⟨_, ⟨t, r, ht, hr, ho, rfl⟩, fun _ => rfl⟩) nonneg ker
  · have h : PU6.IsProjIso p q (Equiv.refl _) := by
      obtain ⟨-, ⟨Θ, l, h1⟩, -⟩ := hp
      obtain ⟨-, ⟨Θ', l', h2⟩, -⟩ := hq
      refine ⟨Θ.symm.trans Θ', fun y => (l y)⁻¹ * l' y, fun y => ⟨mul_pos (inv_pos.2 (h1 y).1) (h2 y).1, ?_⟩⟩
      have e : ((1, p y) : ℝ × (Fin 4 → ℝ)) = (l y)⁻¹ • Θ (vec8 n m x z CC y) := by
        rw [(h1 y).2, smul_smul, inv_mul_cancel₀ (h1 y).1.ne', one_smul]
      rw [e, map_smul, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, (h2 y).2, smul_smul]; rfl
    exact ⟨h, PT4.PapLay.proj_comb h⟩

end UniquePolytopes.Text
#print axioms UniquePolytopes.Text.grid_polytope
