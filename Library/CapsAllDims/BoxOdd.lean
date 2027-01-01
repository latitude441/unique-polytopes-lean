/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.Box

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. The notation is that of the even case: Sp k = (R^2)^k x R, cells t in (Z/n)^k, the form TT_t(y, h) = h - sum_i (cos(t_i th) y_i(0) + sin(t_i th) y_i(1)) with th = 2 pi/n, the box of the cells c + a with |a_i| < 150 k q, and the 2k cells pc(l, b) at c plus or minus 100 k q in the place l, plus offsets of absolute value at most q. In the odd case the space is Sp k x R with elements (x, s). A signed cell is (t, b). Its form is TO_(t,false)(x, s) = TT_t(x) and TO_(t,true)(x, s) = TT_t(x) + s.

box_odd. By box_even there is a vector w0 in Sp k with TT_c(w0) = -1, positive height, TT = 0 at the 2k cells pc(l, b), every x with TT = 0 at these cells a multiple of w0, the positivity of the plane parts in the box, and TT_(c+a)(w0) < 0 for all a with |a_i| <= q. Put r = -TT_(c+e')(w0). As |e'_i| <= q, r > 0. Let w = (w0, r).
Then TO_(pc(l,b),false)(w) = TT_(pc(l,b))(w0) = 0 and TO_(c+e',true)(w) = TT_(c+e')(w0) + r = 0.
Kernel: if (x, s) has the value 0 at these 2k + 1 signed cells, then x = m w0 for a real m, and s = -TT_(c+e')(x) = m r. So (x, s) = m w. A vector that is 0 at all signed cells where w is 0 is 0 at these 2k + 1 cells, so it is a multiple of w too.
Height: 2 h + r > 0, since the height h of w0 and r are positive.
Box: if TO_(t,false)(w) <= 0, then TT_t(w0) <= 0. If TO_(t,true)(w) <= 0, then TT_t(w0) <= -r < 0. In both cases t is in the box by box_even.
The positivity of the plane parts is that of w0.

=== STATEMENTS
* box_odd : Let n >= 1, k >= 1, q >= 1 with 6300 k^2 q <= n, c a cell in (Z/n)^k, e integer offsets with all |e(l,b,i)| <= q, and e' an integer vector with all |e'_i| <= q. Then there is w = (w0, r) in ((R^2)^k x R) x R, w0 = (y, h), with these properties. (a) TT_c(w0) = -1, 2 h + r > 0, r > 0, the cell t of every signed cell (t, b) with TO_(t,b)(w) <= 0 lies in the box with centre c and half side 150 k q (strict inequality), and each x with TO_s(x) = 0 for all signed cells s with TO_s(w) = 0 is a real multiple of w. (b) TO_(pc(l,b),false)(w) = 0 for all l and b, that is, TT is 0 at w0 for the 2k cells pc(l,b). (c) TO_(c+e',true)(w) = 0, that is, TT_(c+e')(w0) + r = 0. (d) Each x in ((R^2)^k x R) x R that has the value 0 at the 2k + 1 signed cells in (b) and (c) is a real multiple of w. (e) For every cell t in the box and every i, cos(t_i th) y_i(0) + sin(t_i th) y_i(1) > 0. Here th = 2 pi/n, TO_(t,false)(x, s) = TT_t(x) and TO_(t,true)(x, s) = TT_t(x) + s.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.Dim
open PT4.Cap

/-- (C1'). Text, Lemma 5, from (C1). -/
theorem box_odd {k n : ℕ} [NeZero n] (hk : 1 ≤ k) (q : ℕ) (hq : 1 ≤ q) (hqn : 6300 * k ^ 2 * q ≤ n) (c : Ce k n) (e : Of k) (he : Small q e) (e' : Fin k → ℤ) (he' : ∀ i, |e' i| ≤ q) :
    ∃ w : Sp k × ℝ, InBxO q c w ∧ (∀ l b, TO (pc q c e l b, false) w = 0) ∧ TO (fun i => c i + (e' i : ZMod n), true) w = 0 ∧
      (∀ x : Sp k × ℝ, (∀ l b, TO (pc q c e l b, false) x = 0) → TO (fun i => c i + (e' i : ZMod n), true) x = 0 → ∃ r : ℝ, x = r • w) ∧
      ∀ t : Ce k n, Bx q c t → ∀ i, 0 < dt (t i) (w.1.1 i) := by
  obtain ⟨w0, hw, zero, kern, pos, near⟩ := box_even hk q hq hqn c e he
  obtain ⟨r, hr⟩ : ∃ r, r = -TT (fun i => c i + (e' i : ZMod n)) w0 := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact neg_pos.2 (near e' he')
  have z1 : ∀ l b, TO (pc q c e l b, false) (w0, r) = 0 := fun l b => by rw [TO_false]; exact zero l b
  have z2 : TO (fun i => c i + (e' i : ZMod n), true) (w0, r) = 0 := by rw [TO_true, hr]; exact add_neg_cancel _
  have kr : ∀ x : Sp k × ℝ, (∀ l b, TO (pc q c e l b, false) x = 0) → TO (fun i => c i + (e' i : ZMod n), true) x = 0 → ∃ s : ℝ, x = s • (w0, r) := by
    intro x h1 h2
    obtain ⟨s, hs⟩ := kern x.1 fun l b => by rw [← TO_false]; exact h1 l b
    refine ⟨s, Prod.ext hs ?_⟩
    rw [TO_true, hs, map_smul, smul_eq_mul] at h2
    show x.2 = s * r
    rw [hr]; linarith
  refine ⟨(w0, r), ⟨hw.ctr, ?_, r0, ?_, fun x hx => kr x (fun l b => hx _ (z1 l b)) (hx _ z2)⟩, z1, z2, kr, pos⟩
  · show 0 < 2 * w0.2 + r
    linarith [hw.ht]
  · rintro ⟨t, b⟩ ht
    refine hw.box t ?_
    cases b
    · rwa [TO_false] at ht
    · rw [TO_true] at ht
      change TT t w0 + r ≤ 0 at ht
      linarith

end PT4.Dim

#print axioms PT4.Dim.box_odd
