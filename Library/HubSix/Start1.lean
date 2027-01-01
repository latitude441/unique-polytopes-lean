/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.HubSix.Chain

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

OBJECTS. n is a natural number. A fixed finite table names vertices (the names A i, Z i, s i and some others) and facets (the names f i, k i, y i, Om i and some others). It says which names are present for n, and which vertex lies on which facet. A REALIZATION of the table consists of a vector x_v in R^5 for each vertex and a vector h_f in R^5 for each facet, such that for each present facet f and each present vertex v the scalar product h_f . x_v is >= 0, and it is 0 exactly when the table says that v lies on f. "u is a positive multiple of P" is written u ~ P. The normalization FRAME says
x_A0 ~ (1,0,0,0,0), x_Z0 ~ (1,1,0,0,0), x_A1 ~ (1,1,0,1,0), x_Z1 ~ (1,1,1,1,0), x_A2 ~ (1,1,1,1,1),
and it says that each vector B with B.x_s2 = B.x_s3 = 0 has B_1 = B_2 = 0, and that each B with B.x_s0 = B.x_s1 = 0 has B_3 = B_4 = 0 (coordinates are numbered 0,...,4).

TOOLS. Independence: vectors x_v1, x_v2, x_v3 are independent if there are facets g1, g2, g3 with a triangular pattern of incidences, that is, g1 is not zero at v1 and is zero at v2 and v3, g2 is not zero at v2 and is zero at v3, and g3 is not zero at v3. The same holds for four vectors (Real.iv3, Real.iv4). Plane step (Real.plane): let the facets f and g contain the four vertices v, a, b, c, let x_a, x_b, x_c be independent, let f contain a vertex that g does not contain, and let some vertex be off f. Then h_f and h_g are independent, their common kernel has dimension three, x_a, x_b, x_c are a basis of it, and each linear form that is zero at a, b, c is zero at v. Form step (Real.fstep): if four independent vertices lie on f, a vector U is zero at the four, and U and h_f are both positive at one further vertex, then h_f ~ U, because the vectors that are zero at the four vertices form a line.

1. Real.hexa. The vertices s1, s2, s4, s5, s9, s10 lie on the two facets f4 and Om; s0 lies on f4 and not on Om, and A0 is not on f4. The three vertices s1, s2, s4 are independent by the triangular pattern. So the plane step, used three times, gives that a form C that is zero at s1, s2, s4 is zero at s5, s9 and s10.

2. Real.f0. The facet f0 contains A0, A1, A2 and s0, which are independent, and does not contain Z0. The vector U = (0,1,H,-1,-H) has U.A0 = 0, U.A1 = 1-1 = 0, U.A2 = 1+H-1-H = 0, U.s0 = H-H = 0 and U.Z0 = 1 > 0. The form step gives h_f0 ~ U.

3. Real.step1. The vertices Z0, Z1, Z2 and s4 lie on the two facets f2 and f3, and Z2, Z1, Z0 are independent. So by the plane step each form that is zero at Z0, Z1, Z2 is zero at s4. The forms (1,-1,0,0,-D) and (0,0,1,-1,-T) are zero at the three points. The forms of f4, f5, f6, f7 are known from the frame: they are positive multiples of (1,0,0,0,0), (0,0,1,0,0), (1,-1,0,0,0), (0,0,0,0,1). The vertex s4 lies on f4 and f5 and not on f7, so its coordinates 0 and 2 are zero and its coordinate 4 is positive. With the two equations, x_s4 ~ (0,-D,0,-T,1). The vertex s4 is on f0, so by 2: -D+T-H = 0, that is, T = H+D. It is not on f6, so the value D of (1,-1,0,0,0) is positive.

4. Real.step2. The vertices A0, A1, A2 and s5 lie on f1 and f0, and A2, A1, A0 are independent. The forms (0,1,0,-1,0) and (0,0,1,0,-1) are zero at A0, A1, A2, so they are zero at s5: the coordinates 1 and 3 are equal, and the coordinates 2 and 4 are equal. s5 is on f4 and not on f5, so its coordinate 0 is zero and its coordinate 2 is positive. Division by the coordinate 2 gives (0,-t,1,-t,1), where -t is the quotient of the coordinates 1 and 2.

5. Real.step3. By 2 the form of f0 is U = (0,1,H,-1,-H) up to a positive factor. It is positive at s1 and s2, which are not on f0: U.(0,0,0,-E,1) = E-H > 0 and U.(0,-K,1,0,0) = H-K > 0. The facet f2 contains the independent vertices Z0, Z1, Z2, s1 and not s0. The vector G = (T-E, -(T-E), -D, D, DE) is zero at the four points, and its value at (0,0,0,-H,1) is D(E-H) > 0. The form step gives h_f2 ~ G. The vertices A0 and s2 are not on f2, so T-E > 0 and K(T-E)-D > 0. For the equation take C = (0, T-E, K(T-E), -D, -DE). It is zero at s1 (DE-DE), at s2 (-K(T-E)+K(T-E)) and at s4 (-D(T-E)+DT-DE = 0). By 1 it is zero at s5, and C.(0,-t,1,-t,1) = -t(T-E)+K(T-E)+Dt-DE = (T-E)(K-t)+D(t-E). This is the last claim.

=== STATEMENTS
* Real.hexa : For each realization (x, h) of the table for n and each vector C in R^5: if C.x_s1 = C.x_s2 = C.x_s4 = 0, then C.x_s5 = C.x_s9 = C.x_s10 = 0. There is no condition on n in this statement.
  Reader verdict: FAITHFUL
* Real.f0 : Let n >= 6, let (x, h) be a realization of the table that has the frame, and let H be real with x_s0 a positive multiple of (0,0,0,-H,1). Then h_f0 is a positive multiple of (0,1,H,-1,-H).
  Reader verdict: FAITHFUL
* Real.step1 : Let n >= 6, let (x, h) be a realization with the frame, and let T, D, H be real with x_Z2 a positive multiple of (1, 1-D, 1+T, 1, 1) and x_s0 a positive multiple of (0,0,0,-H,1). Then x_s4 is a positive multiple of (0,-D,0,-T,1), T = H+D, and D > 0.
  Reader verdict: FAITHFUL
* Real.step2 : Let n >= 6 and let (x, h) be a realization with the frame. Then there is a real t such that x_s5 is a positive multiple of (0,-t,1,-t,1).
  Reader verdict: FAITHFUL
* Real.step3 : Let n >= 6, let (x, h) be a realization with the frame, and let T, D, H, E, K, t be real with T = H+D, D > 0, and with x_Z2, x_s0, x_s1, x_s2, x_s4, x_s5 positive multiples of (1,1-D,1+T,1,1), (0,0,0,-H,1), (0,0,0,-E,1), (0,-K,1,0,0), (0,-D,0,-T,1), (0,-t,1,-t,1) in this order. Then E-H > 0, H-K > 0, T-E > 0, K(T-E)-D > 0, and (T-E)(K-t) + D(t-E) = 0.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4
namespace HubS
open HubN

section
variable {n : ℕ} {x : V → E5} {h : F → E5}

/-- the vertices y3, y7, y8 lie in the plane of h2, k1, y2 -/
theorem Real.hexa (R : Real n x h) (C : E5) (c1 : C ⬝ᵥ x (.s 1) = 0) (c2 : C ⬝ᵥ x (.s 2) = 0) (c4 : C ⬝ᵥ x (.s 4) = 0) :
    C ⬝ᵥ x (.s 5) = 0 ∧ C ⬝ᵥ x (.s 9) = 0 ∧ C ⬝ᵥ x (.s 10) = 0 := by
  have li := R.iv3 (.s 2) (.s 1) (.s 4) (.f 2) (.f 0) (.f 1) (by ok) (by ok) rfl
  exact ⟨R.plane (v := .s 5) (w := .s 0) (w' := .A 0) (f := .f 4) (g := .Om) li (by ok) (by ok) (by ok) rfl rfl c2 c1 c4,
    R.plane (v := .s 9) (w := .s 0) (w' := .A 0) (f := .f 4) (g := .Om) li (by ok) (by ok) (by ok) rfl rfl c2 c1 c4,
    R.plane (v := .s 10) (w := .s 0) (w' := .A 0) (f := .f 4) (g := .Om) li (by ok) (by ok) (by ok) rfl rfl c2 c1 c4⟩

/-- the form FA1 -/
theorem Real.f0 (R : Real n x h) (hn : 6 ≤ n) (B : Fr x) {H : ℝ} (k0 : Pm (x (.s 0)) ![0, 0, 0, -H, 1]) : Pm (h (.f 0)) ![0, 1, H, -1, -H] :=
  R.fstep (R.iv4 (.A 0) (.A 1) (.A 2) (.s 0) (.f 6) (.L 1) (.f 4) (.f 1) (by ok) (by ok) rfl) (by ok) (by ok) (v0 := .Z 0) (by ok) rfl
    B.A0 B.A1 B.A2 k0 B.Z0 (by simp) (by simp) (by simp) (by simp) (by simp)

/-- STEP 1: y2 and the first condition -/
theorem Real.step1 (R : Real n x h) (hn : 6 ≤ n) (B : Fr x) {T D H : ℝ} (c2 : Pm (x (.Z 2)) (PZ T D 2)) (k0 : Pm (x (.s 0)) ![0, 0, 0, -H, 1]) :
    Pm (x (.s 4)) ![0, -D, 0, -T, 1] ∧ T = H + D ∧ 0 < D := by
  have iZ := R.iv3 (.Z 2) (.Z 1) (.Z 0) (.f 6) (.f 5) (.f 4) (by ok) (by ok) rfl
  rw [PZ2] at c2
  have key : ∀ C : E5, C ⬝ᵥ x (.Z 0) = 0 → C ⬝ᵥ x (.Z 1) = 0 → C ⬝ᵥ x (.Z 2) = 0 → C ⬝ᵥ x (.s 4) = 0 := fun C a0 a1 a2 =>
    R.plane (v := .s 4) (w := .s 1) (w' := .s 0) (f := .f 2) (g := .f 3) iZ (by ok) (by ok) (by ok) rfl rfl a2 a1 a0
  have h1 := key ![1, -1, 0, 0, -D] (B.Z0.zero' (by simp)) (B.Z1.zero' (by simp)) (c2.zero' (by simp; try ring))
  have h2 := key ![0, 0, 1, -1, -T] (B.Z0.zero' (by simp)) (B.Z1.zero' (by simp)) (c2.zero' (by simp; try ring))
  have e4 : x (.s 4) ⬝ᵥ h (.f 4) = 0 := by rw [dotProduct_comm]; exact R.z (.f 4) (.s 4) (by ok) (by ok) rfl
  have e5 : x (.s 4) ⬝ᵥ h (.f 5) = 0 := by rw [dotProduct_comm]; exact R.z (.f 5) (.s 4) (by ok) (by ok) rfl
  have e7 : 0 < x (.s 4) ⬝ᵥ h (.f 7) := by rw [dotProduct_comm]; exact R.p (.f 7) (.s 4) (by ok) (by ok) rfl
  have u0 := (R.f4 hn B).zero e4
  have u2 := (R.f5 hn B).zero e5
  have u4 := (R.f7 hn B).pos e7
  rw [dot5c] at h1 h2
  rw [dot5c'] at u0 u2 u4
  have v4 : 0 < x (.s 4) 4 := by linarith
  have k4 : Pm (x (.s 4)) ![0, -D, 0, -T, 1] := ⟨x (.s 4) 4, v4, ext5 (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp; linarith) (by simp)⟩
  have z := (R.f0 hn B k0)
  have z1 : x (.s 4) ⬝ᵥ h (.f 0) = 0 := by rw [dotProduct_comm]; exact R.z (.f 0) (.s 4) (by ok) (by ok) rfl
  have z2 := z.zero z1
  rw [dotProduct_comm] at z2
  have z3 := k4.zero z2
  have p := k4.pos (R.p (.f 6) (.s 4) (by ok) (by ok) rfl)
  rw [dotProduct_comm] at p
  have p' := (R.f6 hn B).pos p
  simp at z3 p'
  exact ⟨k4, by linarith, p'⟩

/-- STEP 2: y3 -/
theorem Real.step2 (R : Real n x h) (hn : 6 ≤ n) (B : Fr x) : ∃ t : ℝ, Pm (x (.s 5)) ![0, -t, 1, -t, 1] := by
  have iA := R.iv3 (.A 2) (.A 1) (.A 0) (.f 7) (.f 12) (.f 4) (by ok) (by ok) rfl
  have key : ∀ C : E5, C ⬝ᵥ x (.A 0) = 0 → C ⬝ᵥ x (.A 1) = 0 → C ⬝ᵥ x (.A 2) = 0 → C ⬝ᵥ x (.s 5) = 0 := fun C c0 c1 c2 =>
    R.plane (v := .s 5) (w := .s 10) (w' := .s 0) (f := .f 1) (g := .f 0) iA (by ok) (by ok) (by ok) rfl rfl c2 c1 c0
  have h1 := key ![0, 1, 0, -1, 0] (B.A0.zero' (by simp)) (B.A1.zero' (by simp)) (B.A2.zero' (by simp))
  have h2 := key ![0, 0, 1, 0, -1] (B.A0.zero' (by simp)) (B.A1.zero' (by simp)) (B.A2.zero' (by simp))
  have e4 : x (.s 5) ⬝ᵥ h (.f 4) = 0 := by rw [dotProduct_comm]; exact R.z (.f 4) (.s 5) (by ok) (by ok) rfl
  have e5 : 0 < x (.s 5) ⬝ᵥ h (.f 5) := by rw [dotProduct_comm]; exact R.p (.f 5) (.s 5) (by ok) (by ok) rfl
  have u0 := (R.f4 hn B).zero e4
  have u2 := (R.f5 hn B).pos e5
  rw [dot5c] at h1 h2
  rw [dot5c'] at u0 u2
  have v2 : 0 < x (.s 5) 2 := by linarith
  refine ⟨-(x (.s 5) 1) / x (.s 5) 2, x (.s 5) 2, v2, ext5 (by simp; linarith) ?_ (by simp) ?_ (by simp; linarith)⟩
  · simp; field_simp
  · simp; field_simp; linarith

/-- STEP 3: the numbers of h2 and k1 -/
theorem Real.step3 (R : Real n x h) (hn : 6 ≤ n) (B : Fr x) {T D H E K t : ℝ} (hT : T = H + D) (hD : 0 < D) (c2 : Pm (x (.Z 2)) (PZ T D 2))
    (k0 : Pm (x (.s 0)) ![0, 0, 0, -H, 1]) (k1 : Pm (x (.s 1)) ![0, 0, 0, -E, 1]) (k2 : Pm (x (.s 2)) ![0, -K, 1, 0, 0])
    (k4 : Pm (x (.s 4)) ![0, -D, 0, -T, 1]) (k5 : Pm (x (.s 5)) ![0, -t, 1, -t, 1]) :
    0 < E - H ∧ 0 < H - K ∧ 0 < T - E ∧ 0 < K * (T - E) - D ∧ (T - E) * (K - t) + D * (t - E) = 0 := by
  rw [PZ2] at c2
  have p0 := R.f0 hn B k0
  have q1 : 0 < E - H := by
    have p := k1.pos (R.p (.f 0) (.s 1) (by ok) (by ok) rfl)
    rw [dotProduct_comm] at p; have := p0.pos p; simp at this; linarith
  have q2 : 0 < H - K := by
    have p := k2.pos (R.p (.f 0) (.s 2) (by ok) (by ok) rfl)
    rw [dotProduct_comm] at p; have := p0.pos p; simp at this; linarith
  have f2 : Pm (h (.f 2)) ![T - E, -(T - E), -D, D, D * E] := by
    refine R.fstep (R.iv4 (.Z 0) (.Z 1) (.Z 2) (.s 1) (.L 1) (.L 2) (.f 4) (.f 0) (by ok) (by ok) rfl) (by ok) (by ok) (v0 := .s 0) (by ok) rfl
      B.Z0 B.Z1 c2 k1 k0 (by simp) (by simp) (by simp; try ring) (by simp; try ring) ?_
    have : 0 < D * (E - H) := mul_pos hD q1
    simp; linarith
  have q3 : 0 < T - E := by
    have p := B.A0.pos (R.p (.f 2) (.A 0) (by ok) (by ok) rfl)
    rw [dotProduct_comm] at p; have := f2.pos p; simp at this; linarith
  have q4 : 0 < K * (T - E) - D := by
    have p := k2.pos (R.p (.f 2) (.s 2) (by ok) (by ok) rfl)
    rw [dotProduct_comm] at p; have := f2.pos p; simp at this; linarith
  refine ⟨q1, q2, q3, q4, ?_⟩
  have e := (R.hexa ![0, T - E, K * (T - E), -D, -(D * E)] (k1.zero' (by simp; try ring)) (k2.zero' (by simp; try ring))
    (k4.zero' (by simp; try ring))).1
  have := k5.zero e
  simp at this
  linarith
end

end HubS
end PT4
