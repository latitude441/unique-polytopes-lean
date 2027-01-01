/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Hub.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. The vectors are in R^5 with coordinates 0, 1, 2, 3, 4, and u . v is the standard dot product. For real T and D the file defines the partial sums sg(k) = c_0 + ... + c_(k-1) in R^2, where c_0 = (1,0), c_1 = (0,1), c_(k+1) = T c_k - D c_(k-1), by the recursion sg(0) = (0,0), sg(k+1) = (1 - D sg(k)_2, sg(k)_1 + T sg(k)_2). It also defines the chain points PA(k) = (1, sg(k), sg(k)) and PZ(k) = (1, sg(k+1), sg(k)). These definitions are used in other files; the four statements below do not depend on them.

dot5c, dot5c'. The dot product of two vectors of R^5 is the sum of the five products of the coordinates; one of the vectors is written with its five entries.

ext5. Two vectors with the same five coordinates are equal.

rel. Let u1, u2, a be independent and f, g independent, and let f and g be 0 at u1, u2, a and b. The common zero space of f and g has dimension 3, and u1, u2, a is a basis of it, so b = p u1 + q u2 + r a (this is the lemma in_plane). Let phi be 0 at u1 and u2 and positive at a and b. Then phi . b = r (phi . a). Division of b by phi . b gives b/(phi . b) = (p/(phi . b)) u1 + (q/(phi . b)) u2 + a/(phi . a). So b/(phi . b) - a/(phi . a) is a combination of u1 and u2.

=== STATEMENTS
* dot5c : For real a, b, c, d, e and v in R^5: (a, b, c, d, e) . v = a v_0 + b v_1 + c v_2 + d v_3 + e v_4.
  Reader verdict: FAITHFUL
* dot5c' : For real a, b, c, d, e and v in R^5: v . (a, b, c, d, e) = v_0 a + v_1 b + v_2 c + v_3 d + v_4 e.
  Reader verdict: FAITHFUL
* ext5 : If u and v in R^5 have equal coordinates 0, 1, 2, 3 and 4, then u = v.
  Reader verdict: FAITHFUL
* rel : Let u1, u2, a, b, f, g, phi be vectors of R^5 such that u1, u2, a are linearly independent, f, g are linearly independent, f and g have dot product 0 with each of u1, u2, a, b, phi . u1 = 0, phi . u2 = 0, phi . a > 0 and phi . b > 0. Then there are real p, q with (phi . b)^(-1) b - (phi . a)^(-1) a = p u1 + q u2.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4

namespace HubN

/-- c_0 + .. + c_(k-1), where c_0 = (1,0), c_1 = (0,1), c_(k+1) = T c_k - D c_(k-1) -/
def sg (T D : ℝ) : ℕ → ℝ × ℝ
  | 0 => (0, 0)
  | k + 1 => (1 - D * (sg T D k).2, (sg T D k).1 + T * (sg T D k).2)

def PA (T D : ℝ) (k : ℕ) : E5 := ![1, (sg T D k).1, (sg T D k).2, (sg T D k).1, (sg T D k).2]

def PZ (T D : ℝ) (k : ℕ) : E5 := ![1, (sg T D (k + 1)).1, (sg T D (k + 1)).2, (sg T D k).1, (sg T D k).2]

/-- closes pattern goals with a variable index -/
macro "pat" : tactic => `(tactic| first | rfl | (simp [Inc, tS, tA, tZ]; done) | (simp [Inc, tS, tA, tZ]; omega))

theorem dot5c (a b c d e : ℝ) (v : E5) : (![a, b, c, d, e] : E5) ⬝ᵥ v = a * v 0 + b * v 1 + c * v 2 + d * v 3 + e * v 4 := by
  rw [Z.dot5]; rfl

theorem dot5c' (a b c d e : ℝ) (v : E5) : v ⬝ᵥ (![a, b, c, d, e] : E5) = v 0 * a + v 1 * b + v 2 * c + v 3 * d + v 4 * e := by
  rw [Z.dot5]; rfl

theorem ext5 {u v : E5} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) (h4 : u 4 = v 4) : u = v := by
  funext i; fin_cases i <;> assumption

section

variable {n : ℕ} {x : V → E5} {h : F → E5}

/-- four coplanar vectors u1, u2, a, b with u1, u2 at height 0: the difference of a and b at height 1 is a combination of u1 and u2 -/
theorem rel {u1 u2 a b f g φ : E5} (hi : LinearIndependent ℝ ![u1, u2, a]) (hf : LinearIndependent ℝ ![f, g])
    (f1 : f ⬝ᵥ u1 = 0) (f2 : f ⬝ᵥ u2 = 0) (fa : f ⬝ᵥ a = 0) (fb : f ⬝ᵥ b = 0) (g1 : g ⬝ᵥ u1 = 0) (g2 : g ⬝ᵥ u2 = 0) (ga : g ⬝ᵥ a = 0)
    (gb : g ⬝ᵥ b = 0) (p1 : φ ⬝ᵥ u1 = 0) (p2 : φ ⬝ᵥ u2 = 0) (pa : 0 < φ ⬝ᵥ a) (pb : 0 < φ ⬝ᵥ b) :
    ∃ p q : ℝ, (φ ⬝ᵥ b)⁻¹ • b - (φ ⬝ᵥ a)⁻¹ • a = p • u1 + q • u2 := by
  obtain ⟨p, q, r, e⟩ := Z.in_plane hi hf f1 f2 fa fb g1 g2 ga gb
  have h1 : φ ⬝ᵥ b = r * (φ ⬝ᵥ a) := by
    rw [e, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul, p1, p2]; simp
  refine ⟨(φ ⬝ᵥ b)⁻¹ * p, (φ ⬝ᵥ b)⁻¹ * q, ?_⟩
  have h2 : (φ ⬝ᵥ b)⁻¹ * r = (φ ⬝ᵥ a)⁻¹ := by
    have := pa.ne'; have := pb.ne'
    field_simp; exact h1.symm
  have h3 : (φ ⬝ᵥ b)⁻¹ • b = ((φ ⬝ᵥ b)⁻¹ * p) • u1 + ((φ ⬝ᵥ b)⁻¹ * q) • u2 + ((φ ⬝ᵥ b)⁻¹ * r) • a := by
    have e' := congrArg (fun y => (φ ⬝ᵥ b)⁻¹ • y) e
    simp only [smul_add, smul_smul] at e'
    exact e'
  rw [h3, h2]; abel

/-- a chain point at height 1 -/
noncomputable def nm (h : F → E5) (x : V → E5) (v : V) : E5 := (h (.f 4) ⬝ᵥ x v)⁻¹ • x v

end

end HubN

end PT4
