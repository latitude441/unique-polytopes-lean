/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GridLayout.Definitions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Section 11, first paragraph: translation by an integer.

HAND PROOF. The value of the translated cap at `(x + a, z)` is the value of the cap at `(x, z)`. So holes and rims are the same sets of pairs (number of the column, number of the row).
A function `f(x) + g(z)` in the space of the caps goes to such a function under `x ↦ x + a`, so rigid caps go to rigid caps. For (A4) replace the points `α_x` by their images under
the inverse of the affine map `τ(x,y) = (x + a, y + 2ax + a²)`. It takes convex polygons to convex polygons, affine functions to affine functions and `(k,k²)` to `(k+a,(k+a)²)`. The
converse follows with `-a`.

FIDELITY. Printed: "At the end we translate all columns and all caps by one integer $a$, so that the first column is $0$. Then we replace the points $\alpha_x$ by their images under the
affine map $(x,y)\mapsto(x+a,\,y+2ax+a^2)$, which maps $(k,k^2)$ to $(k+a,(k+a)^2)$. Holes, rims, rigid caps and the condition (A4) are preserved."
Lean (`translation`): for each integer `a`, the hole cells and the rim cells have the same numbers; `IsCap` and `Rigid` hold for the translated cap if and only if they hold for the
cap; the condition `FixesColumns` holds after the translation if and only if it holds before; `τ` maps `(t,t²)` to `(t+a,(t+a)²)` for each real `t`. `FixesColumns` is (A4) for
integer columns that can start at any integer: points `α_x` that form a convex polygon in the order of the columns, with `α_k = (k,k²)` at the integer columns, and that fit all caps,
satisfy `α_x = (x,x²)` at each column.

Fidelity (verdict of a reader who did not write the file): `translation` SAME.
-/

namespace UniquePolytopes.Text
open PT4.Arith PT4.PapLay

/-- the cap `w` translated by `a` in the direction of the columns -/
def shiftCap (a : ℝ) (w : Ell) : Ell := ⟨w.la, w.mu, w.rho, w.c + a, w.d⟩

theorem shift_F (a : ℝ) (w : Ell) (x z : ℝ) : (shiftCap a w).F (x + a) z = w.F x z := by
  simp only [shiftCap, Ell.F]; ring

/-- the affine map `(x,y) ↦ (x + a, y + 2ax + a²)` -/
def tau (a : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + a, p.2 + 2 * a * p.1 + a ^ 2)

/-- condition (A4) for columns `x 0 < … < x (n-1)` of which the integers can start anywhere: the integer columns fix the other columns -/
def FixesColumns (n m : ℕ) (x z : ℕ → ℝ) (C : Set Ell) : Prop :=
  ∀ α : ℝ → ℝ × ℝ, ConvexPolygon n (fun t => α (x t)) → (∀ t < n, ∀ k : ℤ, x t = k → α (x t) = (x t, x t ^ 2)) →
    (∀ w ∈ C, Fits n m x z α w) → ∀ t < n, α (x t) = (x t, x t ^ 2)

variable {n m : ℕ} {x z : ℕ → ℝ}

theorem fixes_shift (a : ℤ) (C : Set Ell) (h : FixesColumns n m x z C) : FixesColumns n m (fun t => x t + a) z (shiftCap a '' C) := by
  intro α h1 h2 h3 t ht
  have key := h (fun y => tau (-a) (α (y + a))) (fun s hs => ?_) (fun s hs k hk => ?_) (fun w hw => ?_) t ht
  · have e1 := congrArg Prod.fst key
    have e2 := congrArg Prod.snd key
    simp only [tau] at e1 e2
    refine Prod.ext (by simp only; linarith) ?_
    simp only
    have e3 : (α (x t + a)).1 = x t + a := by linarith
    rw [e3] at e2; linear_combination e2
  · obtain ⟨p, q, r, h4⟩ := h1 s hs
    refine ⟨p + q * a + r * a ^ 2, q + 2 * a * r, r, fun u hu => ?_⟩
    have h5 := h4 u hu
    have e : p + q * a + r * a ^ 2 + (q + 2 * a * r) * (tau (-a) (α (x u + a))).1 + r * (tau (-a) (α (x u + a))).2 =
        p + q * (α (x u + a)).1 + r * (α (x u + a)).2 := by simp only [tau]; ring
    simp only at h5 ⊢
    rw [e]; exact h5
  · have := h2 s hs (k + a) (by push_cast; rw [hk])
    simp only [this, tau]
    refine Prod.ext (by simp) (by simp only; ring)
  · obtain ⟨f, g, h4, u, hu, r, hr, h5⟩ := h3 _ ⟨w, hw, rfl⟩
    have e : ∀ y : ℝ, aff ![f 0 + f 1 * a + f 2 * a ^ 2, f 1 + 2 * a * f 2, f 2] (tau (-a) (α (y + a))) = aff f (α (y + a)) := fun y => by
      simp only [aff, tau, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    refine ⟨![f 0 + f 1 * a + f 2 * a ^ 2, f 1 + 2 * a * f 2, f 2], g, fun s hs r hr h0 => ?_, u, hu, r, hr, ?_⟩
    all_goals beta_reduce
    · rw [e]; exact h4 s hs r hr (by rw [shift_F]; exact h0)
    · rw [e]; exact h5

/-- A translation of the columns and the caps by an integer preserves holes, rims, rigid caps and the condition (A4). The map `tau` is affine and
maps `(k,k²)` to `(k+a,(k+a)²)`. -/
theorem translation (n m : ℕ) (x z : ℕ → ℝ) (a : ℤ) :
    (∀ w : Ell, {p : ℕ × ℕ | p.1 < n ∧ p.2 < m ∧ (shiftCap a w).F (x p.1 + a) (z p.2) < 0} = {p | p.1 < n ∧ p.2 < m ∧ w.F (x p.1) (z p.2) < 0} ∧
      {p : ℕ × ℕ | p.1 < n ∧ p.2 < m ∧ (shiftCap a w).F (x p.1 + a) (z p.2) = 0} = {p | p.1 < n ∧ p.2 < m ∧ w.F (x p.1) (z p.2) = 0} ∧
      (IsCap (shiftCap a w) ↔ IsCap w) ∧ (Rigid n m (fun t => x t + a) z (shiftCap a w) ↔ Rigid n m x z w)) ∧
    (∀ C : Set Ell, FixesColumns n m (fun t => x t + a) z (shiftCap a '' C) ↔ FixesColumns n m x z C) ∧
    (∀ t : ℝ, tau a (t, t ^ 2) = (t + a, (t + a) ^ 2)) := by
  have rig : ∀ (a : ℝ) (x : ℕ → ℝ) (w : Ell), Rigid n m x z w → Rigid n m (fun t => x t + a) z (shiftCap a w) := by
    intro a x w h e he
    obtain ⟨k, hk⟩ := h ![e 0 + e 1 * a + e 2 * a ^ 2, e 1 + 2 * a * e 2, e 2, e 3, e 4] fun t ht r hr h0 => by
      have := he t ht r hr (by rw [shift_F]; exact h0)
      simp only [ev, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at this ⊢
      linear_combination this
    refine ⟨k, fun y s => ?_⟩
    have h1 := hk (y - a) s
    have h2 := shift_F a w (y - a) s
    rw [sub_add_cancel] at h2
    rw [h2, ← h1]
    simp only [ev, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have back : ∀ w : Ell, shiftCap (-(a : ℝ)) (shiftCap a w) = w := fun w => by
    obtain ⟨l, u, r, c, d⟩ := w; simp [shiftCap]
  have hx : (fun t => x t + (a : ℝ) + -(a : ℝ)) = x := by funext t; ring
  refine ⟨fun w => ⟨by ext p; simp only [shift_F], by ext p; simp only [shift_F], Iff.rfl, fun h => ?_, rig a x w⟩, fun C => ⟨fun h => ?_, fixes_shift a C⟩, fun t => ?_⟩
  · have := rig (-(a : ℝ)) _ _ h
    rw [back] at this
    simpa only [hx] using this
  · have := fixes_shift (-a) _ h
    rw [Set.image_image] at this
    simp only [Int.cast_neg, back, Set.image_id'] at this
    simpa only [hx] using this
  · simp only [tau]; refine Prod.ext rfl (by simp only; ring)

end UniquePolytopes.Text
#print axioms UniquePolytopes.Text.translation
