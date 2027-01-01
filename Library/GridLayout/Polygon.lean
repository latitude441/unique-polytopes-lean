/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GridLayout.Definitions
public import Library.NumberFields.Reduct

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. ConvexPolygon n p says that the points p_0, ..., p_(n-1) of R^2 are the vertices of a convex polygon in this cyclic order: for each t < n there is an affine function that is >= 0 at all p_s, s < n, and 0 exactly for s = t and s = t + 1 modulo n. det3(p, q, r) = (q1 - p1)(r2 - p2) - (q2 - p2)(r1 - p1) is the orientation of a triangle; it does not change under a cyclic exchange of p, q, r. pt(t) = (t, t^2).

ConvexPolygon.inj. Let n >= 3 and p_i = p_j. The function of the side i is 0 at p_i, so also at p_j, and j = i or j = i + 1 modulo n. In the same way i = j or i = j + 1 modulo n. If j is not i, then i = i + 2 modulo n, which is false for n >= 3.

side_sign. Let t + 1 < n and let L be the affine function of the side t. L is 0 at p_t and p_(t+1), which are different. So L is proportional to the function r -> det3(p_t, p_(t+1), r), with some factor kappa. For s different from t and t + 1, L(p_s) > 0. So kappa det3(p_t, p_(t+1), p_s) > 0.

all_sides. One factor kappa works for all sides with t + 1 < n. This is an induction on t. Let kappa work for t, and let mu work for t + 1. The triangle p_t, p_(t+1), p_(t+2) occurs for both, and det3 is invariant under the cyclic exchange. So kappa det3 > 0 and mu det3 > 0 for the same number det3, and kappa and mu have the same sign. So kappa works for t + 1 too.

orientation. There is one kappa with kappa det3(p_i, p_j, p_k) > 0 for all i < j < k < n. This is an induction on k for fixed i < j. For k = j + 1 it is all_sides for the side j and the point i. For the step from k to k + 1: if j = i + 1, it is all_sides for the side i. If not, use the identity, with q = i + 1,
  det3(i,q,k) det3(i,j,k+1) = det3(i,q,j) det3(i,k,k+1) + det3(i,q,k+1) det3(i,j,k).
After the multiplication with kappa^2 all factors on the right side are positive, by all_sides and by the induction hypothesis. The first factor on the left is positive too. So kappa det3(i, j, k+1) > 0.

positive. The columns x_0 < ... < x_(n-1) contain the three numbers k, k + 1, k + 2, and the polygon points at these columns are pt(k), pt(k+1), pt(k+2). For them det3 = 2 > 0. So kappa > 0 in 'orientation', and all triangles over three columns in increasing order have a positive det3. (The three columns are different, so n >= 3.)

polygon_of_Poly. The condition Poly uses residues modulo n as indices and the pair t, t + 1. For s, t < n the residues of s and t are equal exactly for s = t, and the residue of s is that of t + 1 exactly for s = (t + 1) modulo n. So Poly gives ConvexPolygon for the points a_0, ..., a_(n-1).

=== STATEMENTS
* ConvexPolygon.inj : Let n >= 3 and let p_0, ..., p_(n-1) in R^2 satisfy ConvexPolygon: for each t < n there are real a, b, c such that for all s < n, a + b (p_s)_1 + c (p_s)_2 >= 0, with equality if and only if s = t or s = (t + 1) mod n. If i, j < n and p_i = p_j, then i = j.
  Reader verdict: FAITHFUL
* positive : Let x_0 < ... < x_(n-1) be real numbers and alpha a function from R to R^2 such that the points alpha(x_0), ..., alpha(x_(n-1)) satisfy ConvexPolygon. Let k be a real number and t0, t1, t2 < n with x_(t0) = k, x_(t1) = k + 1, x_(t2) = k + 2, alpha(k) = (k, k^2), alpha(k+1) = (k+1, (k+1)^2) and alpha(k+2) = (k+2, (k+2)^2). Then for all i < j < l < n, det3(alpha(x_i), alpha(x_j), alpha(x_l)) > 0, where det3(p, q, r) = (q1 - p1)(r2 - p2) - (q2 - p2)(r1 - p1).
  Reader verdict: FAITHFUL
* polygon_of_Poly : Let n >= 1 and let a be a family of points of R^2 indexed by the residues modulo n such that for each residue i there are real u, v, w with u + v (a_t)_1 + w (a_t)_2 >= 0 for all residues t, with equality if and only if t = i or t = i + 1. Then the points a_0, ..., a_(n-1) satisfy ConvexPolygon: for each t < n there are real numbers u, v, w such that for all s < n the value u + v (a_s)_1 + w (a_s)_2 is >= 0, and it is 0 if and only if s = t or s = (t + 1) mod n.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

namespace PT4.PapLay

open PT4.Arith (Ell pt aff nn mm col)

/-- orientation of the triangle p q r -/
def det3 (p q r : ℝ × ℝ) : ℝ := (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

theorem det3_cyc (p q r : ℝ × ℝ) : det3 p q r = det3 q r p := by simp only [det3]; ring

theorem succ_mod {n t : ℕ} (h : t + 1 < n) : (t + 1) % n = t + 1 := Nat.mod_eq_of_lt h

theorem next2_ne {n t : ℕ} (hn : 3 ≤ n) (ht : t < n) : ((t + 1) % n + 1) % n ≠ t := by
  rcases Nat.lt_or_ge (t + 1) n with h | h
  · rw [succ_mod h]
    rcases Nat.lt_or_ge (t + 1 + 1) n with h' | h'
    · rw [succ_mod h']; omega
    · have : t + 1 + 1 = n := by omega
      rw [this, Nat.mod_self]; omega
  · have : t + 1 = n := by omega
    rw [this, Nat.mod_self, succ_mod (by omega)]; omega

/-- the vertices are pairwise different -/
theorem ConvexPolygon.inj {n : ℕ} (hn : 3 ≤ n) {p : ℕ → ℝ × ℝ} (h : ConvexPolygon n p) {i j : ℕ} (hi : i < n) (hj : j < n) (e : p i = p j) : i = j := by
  obtain ⟨a, b, c, H⟩ := h i hi
  have z1 : a + b * (p j).1 + c * (p j).2 = 0 := by rw [← e]; exact (H i hi).2.2 (Or.inl rfl)
  rcases (H j hj).2.1 z1 with e1 | e1
  · exact e1.symm
  · obtain ⟨a', b', c', H'⟩ := h j hj
    have z2 : a' + b' * (p i).1 + c' * (p i).2 = 0 := by rw [e]; exact (H' j hj).2.2 (Or.inl rfl)
    rcases (H' i hi).2.1 z2 with e2 | e2
    · exact e2
    · rw [e1] at e2; exact absurd e2.symm (next2_ne hn hi)

/-- one side: the determinant has one sign -/
theorem side_sign {n : ℕ} (hn : 3 ≤ n) {p : ℕ → ℝ × ℝ} (h : ConvexPolygon n p) {t : ℕ} (ht : t + 1 < n) :
    ∃ κ : ℝ, ∀ s < n, s ≠ t → s ≠ t + 1 → 0 < κ * det3 (p t) (p (t + 1)) (p s) := by
  obtain ⟨a, b, c, H⟩ := h t (by omega)
  rw [succ_mod ht] at H
  have z1 := (H t (by omega)).2.2 (Or.inl rfl)
  have z2 := (H (t + 1) ht).2.2 (Or.inr rfl)
  have ne : p t ≠ p (t + 1) := fun e => by have := h.inj hn (by omega) ht e; omega
  obtain ⟨u, hu⟩ : ∃ u, u = (p (t + 1)).1 - (p t).1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (p (t + 1)).2 - (p t).2 := ⟨_, rfl⟩
  have pos : 0 < u ^ 2 + v ^ 2 := by
    by_contra k
    have u0 : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    have v0 : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v]
    exact ne (Prod.ext (by linarith) (by linarith))
  have o : b * u + c * v = 0 := by rw [hu, hv]; linear_combination z2 - z1
  refine ⟨(c * u - b * v) / (u ^ 2 + v ^ 2), fun s hs h1 h2 => ?_⟩
  have g : 0 < a + b * (p s).1 + c * (p s).2 := lt_of_le_of_ne (H s hs).1 fun e => ((H s hs).2.1 e.symm).elim h1 h2
  have e : (c * u - b * v) / (u ^ 2 + v ^ 2) * det3 (p t) (p (t + 1)) (p s) = a + b * (p s).1 + c * (p s).2 := by
    rw [div_mul_eq_mul_div, div_eq_iff pos.ne']
    simp only [det3, ← hu, ← hv]
    linear_combination (-(u ^ 2 + v ^ 2)) * z1 + ((p s).1 - (p t).1) * (-u) * o + ((p s).2 - (p t).2) * (-v) * o
  rw [e]; exact g

/-- all sides together -/
theorem all_sides {n : ℕ} (hn : 3 ≤ n) {p : ℕ → ℝ × ℝ} (h : ConvexPolygon n p) :
    ∃ κ : ℝ, ∀ t, t + 1 < n → ∀ s < n, s ≠ t → s ≠ t + 1 → 0 < κ * det3 (p t) (p (t + 1)) (p s) := by
  obtain ⟨κ, hκ⟩ := side_sign hn h (t := 0) (by omega)
  refine ⟨κ, fun t => ?_⟩
  induction t with
  | zero => exact fun _ => hκ
  | succ t ih =>
    intro ht s hs h1 h2
    obtain ⟨μ, hμ⟩ := side_sign hn h ht
    have a := ih (by omega) (t + 2) ht (by omega) (by omega)
    have b := hμ t (by omega) (by omega) (by omega)
    rw [← det3_cyc] at b
    have c := hμ s hs h1 h2
    have d : 0 < κ * μ := by
      have := mul_pos a b
      by_contra k
      have e : κ * det3 (p t) (p (t + 1)) (p (t + 2)) * (μ * det3 (p t) (p (t + 1)) (p (t + 1 + 1))) = κ * μ * det3 (p t) (p (t + 1)) (p (t + 2)) ^ 2 := by ring
      rw [e] at this
      nlinarith [sq_nonneg (det3 (p t) (p (t + 1)) (p (t + 2)))]
    have m2 : 0 < μ ^ 2 := by
      have : μ ≠ 0 := by rintro rfl; simp at d
      positivity
    have e : κ * det3 (p (t + 1)) (p (t + 1 + 1)) (p s) * μ ^ 2 = κ * μ * (μ * det3 (p (t + 1)) (p (t + 1 + 1)) (p s)) := by ring
    have := mul_pos d c
    rw [← e] at this
    exact (pos_iff_pos_of_mul_pos this).2 m2

/-- ORIENTATION: all triangles with i < j < k have the same orientation -/
theorem orientation {n : ℕ} (hn : 3 ≤ n) {p : ℕ → ℝ × ℝ} (h : ConvexPolygon n p) :
    ∃ κ : ℝ, ∀ i j k, i < j → j < k → k < n → 0 < κ * det3 (p i) (p j) (p k) := by
  obtain ⟨κ, H⟩ := all_sides hn h
  refine ⟨κ, fun i j k hij hjk => ?_⟩
  induction k, hjk using Nat.le_induction with
  | base =>
    intro hk
    rw [det3_cyc]
    exact H j hk i (by omega) (by omega) (by omega)
  | succ k hk ih =>
    intro hk'
    have hjk : j < k := hk
    by_cases e : j = i + 1
    · subst e; exact H i (by omega) (k + 1) hk' (by omega) (by omega)
    have a1 := H i (by omega) k (by omega) (by omega) (by omega)
    have a2 := H i (by omega) j (by omega) (by omega) (by omega)
    have a3 := H k hk' i (by omega) (by omega) (by omega)
    rw [← det3_cyc] at a3
    have a4 := H i (by omega) (k + 1) hk' (by omega) (by omega)
    have a5 := ih (by omega)
    have id : κ * det3 (p i) (p (i + 1)) (p k) * (κ * det3 (p i) (p j) (p (k + 1))) =
        κ * det3 (p i) (p (i + 1)) (p j) * (κ * det3 (p i) (p k) (p (k + 1))) + κ * det3 (p i) (p (i + 1)) (p (k + 1)) * (κ * det3 (p i) (p j) (p k)) := by
      simp only [det3]; ring
    have : 0 < κ * det3 (p i) (p (i + 1)) (p k) * (κ * det3 (p i) (p j) (p (k + 1))) := by rw [id]; positivity
    exact (pos_iff_pos_of_mul_pos this).1 a1

/-- the points of (A4): all triangles over columns y1 < y2 < y3 have the positive orientation -/
theorem positive {n : ℕ} {x : ℕ → ℝ} (hx : ∀ a b, a < b → b < n → x a < x b) {α : ℝ → ℝ × ℝ} (h : ConvexPolygon n (fun t => α (x t)))
    {t₀ t₁ t₂ : ℕ} {k : ℝ} (h0 : t₀ < n) (h1 : t₁ < n) (h2 : t₂ < n) (e0 : x t₀ = k) (e1 : x t₁ = k + 1) (e2 : x t₂ = k + 2)
    (a0 : α k = pt k) (a1 : α (k + 1) = pt (k + 1)) (a2 : α (k + 2) = pt (k + 2)) {i j l : ℕ} (hij : i < j) (hjl : j < l) (hl : l < n) :
    0 < det3 (α (x i)) (α (x j)) (α (x l)) := by
  have lt : ∀ {a b}, a < n → b < n → x a < x b → a < b := by
    intro a b ha hb h
    rcases Nat.lt_trichotomy a b with c | c | c
    · exact c
    · subst c; exact absurd h (lt_irrefl _)
    · exact absurd (hx b a c ha) (by linarith)
  have l1 : t₀ < t₁ := lt h0 h1 (by linarith)
  have l2 : t₁ < t₂ := lt h1 h2 (by linarith)
  obtain ⟨κ, H⟩ := orientation (by omega) h
  have a := H t₀ t₁ t₂ l1 l2 h2
  simp only [e0, e1, e2, a0, a1, a2] at a
  have e : det3 (pt k) (pt (k + 1)) (pt (k + 2)) = 2 := by simp only [det3, pt]; ring
  rw [e] at a
  have b := H i j l hij hjl hl
  have κ0 : 0 < κ := by linarith
  exact (pos_iff_pos_of_mul_pos b).1 κ0

/-- the polygon condition of the reduction theorem and the printed one -/
theorem polygon_of_Poly {n : ℕ} [NeZero n] {a : ZMod n → ℝ × ℝ} (h : PT4.Red.Poly a) : ConvexPolygon n (fun t => a (t : ZMod n)) := by
  intro t ht
  obtain ⟨u, v, w, H⟩ := h (t : ZMod n)
  refine ⟨u, v, w, fun s hs => ⟨(H s).1, (H s).2.trans ?_⟩⟩
  have e1 : ((s : ZMod n) = (t : ZMod n)) ↔ s = t := by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht]
  have e2 : ((s : ZMod n) = (t : ZMod n) + 1) ↔ s = (t + 1) % n := by
    have : ((t : ZMod n) + 1) = ((t + 1 : ℕ) : ZMod n) := by push_cast; rfl
    rw [this, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hs]
  rw [e1, e2]

end PT4.PapLay
