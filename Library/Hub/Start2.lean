/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Hub.Start1
public import Library.Hub.Points

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

This file defines a few vectors of R^5 that depend polynomially on real parameters H, D, t, K, and it proves two short lemmas on signs.

Definitions. Wt(H,D,t) = (H+D)^2*(t-H-D) + (H+D)^2 - D*(t-H-D) - D + D^3. The vectors q4(H,D,t), q5(H,D,t,K), q6(H,D,t,K) are candidates for points of a configuration, and u12(H,D,t), u11(H,D,t,K) are candidates for two of its forms. The file proves nothing about them.
Notation. For f, u in R^5 the relation Pm(f, u) says that f = c*u with a real number c > 0. The product u.P is the standard scalar product of R^5.

kill. Let f = c*u. Then f.P = c*(u.P) = c*0 = 0.
killp. Let f = c*u with c > 0 and u.P > 0. Then f.P = c*(u.P) > 0.

=== STATEMENTS
* kill : For f, u, P in R^5: if f is a positive real multiple of u and u.P = 0, then f.P = 0 (standard scalar product).
  Reader verdict: FAITHFUL
* killp : For f, u, P in R^5: if f is a positive real multiple of u and u.P > 0, then f.P > 0 (standard scalar product).
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4

namespace HubN

section

variable {n : ℕ} {x : V → E5} {h : F → E5}

def Wt (H D t : ℝ) : ℝ := (H + D) ^ 2 * (t - H - D) + (H + D) ^ 2 - D * (t - H - D) - D + D ^ 3

/-- y4 in terms of H, D and t -/
def q4 (H D t : ℝ) : E5 := ![(H - 1) * ((H + D) ^ 2 - D), -Wt H D t, 0, -(Wt H D t + H * D ^ 2), D ^ 2]

/-- the form G2 -/
def u12 (H D t : ℝ) : E5 := ![0, 0, 0, D ^ 2, Wt H D t + H * D ^ 2]

/-- the form G1 -/
def u11 (H D t K : ℝ) : E5 := ![D ^ 2, -D ^ 2, -D ^ 2 * K, D ^ 2 * K,
  K * (Wt H D t + H * D ^ 2) - ((H + D) ^ 2 * (t - H - D) + H * (H + D) ^ 2 - D * (t - H - D) - H * D + D ^ 3)]

def q5 (H D t K : ℝ) : E5 := ![(H - 1) * ((H + D) ^ 2 - D) - D ^ 2 * (H - K), -(Wt H D t + H * D ^ 2), D ^ 2, -(Wt H D t + H * D ^ 2), D ^ 2]

def q6 (H D t K : ℝ) : E5 := ![D ^ 2 * (H - K),
  H^3*D + 2*H^2*D^2 - H^3*t - 2*H^2*D*t - H*D^2*t - H*D^2*K + H*D*t - D^2*K,
  -H^4 - 3*H^3*D - 2*H^2*D^2 + H^3*t + 2*H^2*D*t + H*D^2*t + H^3*K + 3*H^2*D*K + 2*H*D^2*K - H^2*t*K - 2*H*D*t*K - D^2*t*K + H^3 + 2*H^2*D
    + 2*H*D^2 + H^2*t + H*D*t + D^2*t - H^2*K - 3*H*D*K - 3*D^2*K + D*t*K - H*D + D^2 - D*t + D*K,
  D ^ 2 * (H - K), D ^ 2 * (H - K)]

theorem kill {f u P : E5} (k : Pm f u) (e : u ⬝ᵥ P = 0) : f ⬝ᵥ P = 0 := by
  obtain ⟨c, _, rfl⟩ := k
  rw [smul_dotProduct, e, smul_zero]

theorem killp {f u P : E5} (k : Pm f u) (e : 0 < u ⬝ᵥ P) : 0 < f ⬝ᵥ P := by
  obtain ⟨c, hc, rfl⟩ := k
  rw [smul_dotProduct, smul_eq_mul]; exact mul_pos hc e

end

end HubN

end PT4
