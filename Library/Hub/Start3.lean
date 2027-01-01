/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Hub.Start2

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. Sg(H, D, s) is the list of the sign conditions for three real parameters H, D, s that hold for every realization of the incidence table of the hub polytopes:
  D > 0,  s > 0,  H > 0,  H - 1 - s (D^2 + 1) > 0,  (H + D)^2 - D > 0,  H (H + D) - D > 0,  H (H + D)^2 - 2 H D - D^2 > 0.
St1(n, x, H, D, s) is a structure that collects the result of the first stage of the determination of a realization x in the coordinates of the frame: the frame condition Fr, the sign conditions Sg(H, D, s), the positions of all chain points A_k (2k <= n + 1) and Z_k (2k <= n) as positive multiples of PA(H + D, D, k) and PZ(H + D, D, k), and the positions of the points s 0, s 1, s 2, s 4, ..., s 8 as positive multiples of explicit vectors in H, D, s; the point s 3 is a positive multiple of (0, -K, 1, 0, 0) for some real K. This file only defines the structure.

Sg.w0. As s > 0 and D^2 + 1 > 0, the product s (D^2 + 1) is positive. The fourth condition says H - 1 > s (D^2 + 1). So H - 1 > 0.

=== STATEMENTS
* Sg.w0 : Let H, D, s be real numbers with 0 < D, 0 < s, 0 < H, 0 < H - 1 - s (D^2 + 1), 0 < (H + D)^2 - D, 0 < H (H + D) - D and 0 < H (H + D)^2 - 2 H D - D^2. Then 0 < H - 1.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4

namespace HubN

/-- the signs that every realization gives -/
structure Sg (H D s : ℝ) : Prop where
  D0 : 0 < D
  s0 : 0 < s
  H0 : 0 < H
  X0 : 0 < H - 1 - s * (D ^ 2 + 1)
  R0 : 0 < (H + D) ^ 2 - D
  G0 : 0 < H * (H + D) - D
  J0 : 0 < H * (H + D) ^ 2 - 2 * H * D - D ^ 2

theorem Sg.w0 {H D s : ℝ} (S : Sg H D s) : 0 < H - 1 := by
  have h1 := S.X0
  have : 0 < s * (D ^ 2 + 1) := mul_pos S.s0 (by positivity)
  linarith

section

variable {n : ℕ} {x : V → E5} {h : F → E5}

/-- everything that stage 1 gives, in the coordinates of the frame -/
structure St1 (n : ℕ) (x : V → E5) (H D s : ℝ) : Prop where
  fr : Fr x
  sg : Sg H D s
  chA : ∀ k, 2 * k ≤ n + 1 → Pm (x (.A k)) (PA (H + D) D k)
  chZ : ∀ k, 2 * k ≤ n → Pm (x (.Z k)) (PZ (H + D) D k)
  p0 : Pm (x (.s 0)) (pt0 H D s)
  p1 : Pm (x (.s 1)) (pt1 H D s)
  p2 : Pm (x (.s 2)) (pt2 H D s)
  p3 : ∃ K, Pm (x (.s 3)) ![0, -K, 1, 0, 0]
  p4 : Pm (x (.s 4)) (pt4 H D s)
  p5 : Pm (x (.s 5)) (pt5 H D s)
  p6 : Pm (x (.s 6)) (pt6 H D s)
  p7 : Pm (x (.s 7)) (pt7 H D s)
  p8 : Pm (x (.s 8)) (pt8 H D s)

end

end HubN

end PT4
