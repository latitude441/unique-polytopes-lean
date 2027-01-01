/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LinkedCaps.Defs
public import Library.Caps.Levels

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. This is a step in the proof of projective uniqueness for the polytopes over two regular n-gons in Section 5 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization".

Objects. Let n >= 10, h = 2 pi/n, and A(k) = cos(h/2) - cos(kh - h/2) for k in Z/n. E is a real vector space of dimension 5, V_i and U_j (i, j in Z/n) are vectors of E, and F_(t,r) (t, r in Z/n) are linear forms on E. Some cells (t, r) are called valid. The side condition for V says the following. (1) For a valid cell (t, r) the values F_(t,r)(V_i) are >= 0, with the value 0 exactly for t = i or t = i + 1, and the values F_(t,r)(U_j) are >= 0, with the value 0 exactly for r = j or r = j + 1. (2) For each j there is an i' such that there are two domino caps with the centres (i', j) and (i' + 3, j). (3) For each i there is a domino cap with the centre (i, j) for some j. (4) For each i there is a plus cap with the centre (i, j) for some j. A domino cap with the centre (i, j) is a vector W such that the cells (i-1, j), (i+2, j), (i, j+-1), (i+1, j+-1) are valid, and at the valid cells F_(t,r)(W) >= 0 with the value 0 exactly at these six cells. A plus cap is the same with the six cells (i-2, j), (i+2, j), (i-1, j+-1), (i+1, j+-1). The side condition for U is the same with the columns and the rows exchanged.

Step 1. For x in the span of the V_i the quotient F_(t,r)(x)/F_(t,r)(o) at a valid cell depends only on the column t (col_prop). Call it L(x)(t). In the same way the quotient depends only on the row for x in the span of the U_j. The map L is linear in x, and L(o) = 1. As the two spans together give E, each vector W has the values F_(t,r)(W) = F_(t,r)(o) (f(t) + g(r)) at the valid cells, with f = L(y) for some y in the span of the V_i and with some function g.

Step 2. L(V_i)(t) >= 0, with the value 0 exactly for t = i and t = i + 1. The vector o is a combination of V_(i-1), V_i, V_(i+1). The coefficient of V_(i+1) is not 0: at a valid cell in the column i the forms of V_(i-1) and V_i are 0, and F(o) > 0. So V_(i+1) can be replaced by o, and each f in the image of L has the form f = a + b L(V_i) + c L(V_(i-1)).

Step 3. Take a domino cap at (i, j) with W as in step 1. Its zeros give f(i) = f(i+1) and f(i-1) = f(i+2). In f = a + b L(V_i) + c L(V_(i-1)) the functions L(V_i) are 0 at i and i+1, L(V_(i-1)) is 0 at i and not 0 at i+1. So c = 0. If b = 0, then f is constant, and W is 0 at all valid cells of the row j; by (2) the three cells (i'-1, j), (i'+2, j), (i'+5, j) are valid for some i', and they are different, because n >= 10. So there is a valid cell (t, j) with t not i-1 and not i+2, a contradiction. So L(V_i)(i-1) = L(V_i)(i+2).

Step 4. Take a plus cap at (i, j). Its zeros give a function f in the image of L with f(i-1) = f(i+1) and f(i-2) = f(i+2). It is not constant, for the same reason as in step 3.

Step 5. By the lemma on regular polygons (polygon), functions L(V_i) with these zeros and signs, with step 2, with L(V_i)(i-1) = L(V_i)(i+2) for all i and with the functions of step 4 satisfy L(V_i)(t) = s_i A(t - i) with s_i > 0. Multiplication by F_(t,r)(o) gives the claim.

=== STATEMENTS
* levels : Let n >= 10, let E be a real vector space of dimension 5, V_i and U_j vectors of E (i, j in Z/n), F_(t,r) linear forms on E (t, r in Z/n) and "valid" a relation on the cells (t, r). Suppose: the side condition holds for V, and it holds for U with the columns and rows exchanged. (The side condition for V: at each valid cell F_(t,r)(V_i) >= 0 with the value 0 exactly if t is i or i + 1, and F_(t,r)(U_j) >= 0 with the value 0 exactly if r is j or j + 1; for each j there is an i' such that there are two domino caps with the centres (i', j) and (i' + 3, j); for each i there is a domino cap and a plus cap with a centre in the column i. A cap with the centre (i, j) is a vector W such that its six cells are valid, F_(t,r)(W) >= 0 at all valid cells, and the value is 0 exactly at the six cells: (i-1, j), (i+2, j), (i, j+1), (i, j-1), (i+1, j+1), (i+1, j-1) for a domino cap and (i-2, j), (i+2, j), (i-1, j+1), (i-1, j-1), (i+1, j+1), (i+1, j-1) for a plus cap.) Suppose also: for all j, k the vector U_k is a linear combination of U_(j-1), U_j, U_(j+1), and for all i, k the vector V_k is a linear combination of V_(i-1), V_i, V_(i+1); o is a vector in the span of all V_i and in the span of all U_j, with F_(t,r)(o) > 0 at all valid cells; each vector of E is a sum of a vector in the span of the V_i and a vector in the span of the U_j. Then for each i in Z/n there is s > 0 such that F_(t,r)(V_i) = F_(t,r)(o) s A(t - i) for all valid cells (t, r), where A(k) = cos(pi/n) - cos(2 pi k/n - pi/n).
  Reader verdict: FAITHFUL
-/

/-! # Linked caps: levels

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module

namespace PT4.Lnk

open PT4.Cap

section

variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {V U : ZMod n → E} {F : ZMod n → ZMod n → Dual ℝ E} {ok : ZMod n → ZMod n → Prop}

theorem levels [NeZero n] [FiniteDimensional ℝ E] (hn : 10 ≤ n) (hd : finrank ℝ E = 5) (h : Side V U F ok) (h' : Side U V (fun r t => F t r) (fun r t => ok t r))
    (pU : ∀ j k : ZMod n, ∃ a b c : ℝ, U k = a • U (j - 1) + b • U j + c • U (j + 1))
    (pV : ∀ i k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1))
    (o : E) (o1 : o ∈ Submodule.span ℝ (Set.range V)) (o2 : o ∈ Submodule.span ℝ (Set.range U)) (o3 : ∀ t r, ok t r → 0 < F t r o)
    (o4 : ∀ x : E, ∃ y ∈ Submodule.span ℝ (Set.range V), ∃ w ∈ Submodule.span ℝ (Set.range U), x = y + w) :
    ∀ i, ∃ s : ℝ, 0 < s ∧ ∀ t r, ok t r → F t r (V i) = F t r o * (s * A (t - i)) := by
  have e1 : ∀ t, ∃ r, ok t r := fun t => by obtain ⟨j, hj, _⟩ := h.dom1 t; exact ⟨_, hj.2.2.1⟩
  have e2 : ∀ r, ∃ t, ok t r := fun r => by obtain ⟨j, hj, _⟩ := h'.dom1 r; exact ⟨_, hj.2.2.1⟩
  choose ρ hρ using e1
  choose σ hσ using e2
  have cV : ∀ t r, ok t r → ∀ y ∈ Submodule.span ℝ (Set.range V), F t r y = F t r o * (F t (ρ t) y / F t (ρ t) o) := by
    intro t r h1 y hy
    have a := col_prop h.fv pV o1 t r (ρ t) h1 (hρ t) hy
    have b := (o3 _ _ (hρ t)).ne'
    field_simp; linarith
  have cU : ∀ t r, ok t r → ∀ y ∈ Submodule.span ℝ (Set.range U), F t r y = F t r o * (F (σ r) r y / F (σ r) r o) := by
    intro t r h1 y hy
    have a : F t r y * F (σ r) r o = F (σ r) r y * F t r o :=
      col_prop (F := fun r t => F t r) (ok := fun r t => ok t r) h'.fv pU o2 r t (σ r) h1 (hσ r) hy
    have b := (o3 _ _ (hσ r)).ne'
    field_simp; linarith
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : E →ₗ[ℝ] (ZMod n → ℝ), ∀ y t, Λ y t = F t (ρ t) y / F t (ρ t) o :=
    ⟨LinearMap.pi (fun t => (F t (ρ t) o)⁻¹ • F t (ρ t)), fun y t => by simp [div_eq_inv_mul]⟩
  have hLS : ∀ k, Λ (V k) ∈ (Submodule.span ℝ (Set.range V)).map Λ := fun k => Submodule.mem_map_of_mem (Submodule.subset_span ⟨k, rfl⟩)
  have h0 : ∀ k t, 0 ≤ Λ (V k) t ∧ (Λ (V k) t = 0 ↔ t = k ∨ t = k + 1) := by
    intro k t
    have a := h.fv t (ρ t) (hρ t) k
    have b := o3 _ _ (hρ t)
    rw [hΛ]
    exact ⟨div_nonneg a.1 b.le, by rw [div_eq_zero_iff, or_iff_left b.ne', a.2]⟩
  have hone : ∀ t, Λ o t = 1 := fun t => by rw [hΛ]; exact div_self (o3 _ _ (hρ t)).ne'
  have h3 : ∀ i, ∀ f ∈ (Submodule.span ℝ (Set.range V)).map Λ, ∃ a b c : ℝ, ∀ t, f t = a + b * Λ (V i) t + c * Λ (V (i - 1)) t := by
    rintro i f ⟨y, hy, rfl⟩
    obtain ⟨a, b, c, e⟩ := comb3 i (pV i) hy
    obtain ⟨a0, b0, c0, e0⟩ := comb3 i (pV i) o1
    have hc : c0 ≠ 0 := by
      intro hc
      have a1 := o3 i (ρ i) (hρ i)
      rw [col_val h.fv (hρ i) e0, hc, zero_mul] at a1
      exact lt_irrefl _ a1
    have ey : y = (c / c0) • o + (b - c * b0 / c0) • V i + (a - c * a0 / c0) • V (i - 1) := by
      rw [e, e0]
      match_scalars <;> field_simp <;> ring
    refine ⟨c / c0, b - c * b0 / c0, a - c * a0 / c0, fun t => ?_⟩
    rw [ey, map_add, map_add, map_smul, map_smul, map_smul]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hone, mul_one]
  have split : ∀ W : E, ∃ f ∈ (Submodule.span ℝ (Set.range V)).map Λ, ∃ g : ZMod n → ℝ, ∀ t r, ok t r → F t r W = F t r o * (f t + g r) := by
    intro W
    obtain ⟨y, hy, w, hw, e⟩ := o4 W
    refine ⟨Λ y, Submodule.mem_map_of_mem hy, fun r => F (σ r) r w / F (σ r) r o, fun t r h1 => ?_⟩
    rw [e, map_add, cV t r h1 y hy, cU t r h1 w hw, hΛ]; ring
  have zer : ∀ {t r : ZMod n} {W : E} {a : ℝ}, ok t r → F t r W = F t r o * a → F t r W = 0 → a = 0 := by
    intro t r W a h1 h2 h3
    rw [h2] at h3
    exact (mul_eq_zero.1 h3).resolve_left (o3 t r h1).ne'
  have hC : ∀ i, Λ (V i) (i - 1) = Λ (V i) (i + 2) := by
    intro i
    obtain ⟨j, ⟨c1, c2, c3, c4, c5, c6⟩, W, hW⟩ := h.dom1 i
    obtain ⟨f, hf, g, hg⟩ := split W
    have y1 := zer c1 (hg _ _ c1) ((hW _ _ c1).2.2 (Or.inl ⟨rfl, Or.inl rfl⟩))
    have y2 := zer c2 (hg _ _ c2) ((hW _ _ c2).2.2 (Or.inl ⟨rfl, Or.inr rfl⟩))
    have y3 := zer c3 (hg _ _ c3) ((hW _ _ c3).2.2 (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))
    have y4 := zer c4 (hg _ _ c4) ((hW _ _ c4).2.2 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩))
    obtain ⟨t, ht, t1, t2⟩ := h.avoid hn j (i - 1) (i + 2)
    have small : ∀ m : ℕ, 0 < m → m < n → (m : ZMod n) ≠ 0 := fun m h1 h2 h => by
      have := (ZMod.natCast_eq_zero_iff m n).1 h
      exact absurd (Nat.le_of_dvd h1 this) (by omega)
    have hjj : ¬ (j = j + 1 ∨ j = j - 1) := by
      rintro (e | e)
      · exact small 1 one_pos (by omega) (by rw [Nat.cast_one]; exact (left_eq_add.1 e))
      · exact small 1 one_pos (by omega) (by rw [Nat.cast_one]; exact (sub_eq_self.1 e.symm))
    have y5 : f t + g j ≠ 0 := by
      intro e
      have a1 := hg t j ht
      rw [e, mul_zero] at a1
      rcases (hW t j ht).2.1 a1 with ⟨_, a2 | a2⟩ | ⟨a2, _⟩
      · exact t1 a2
      · exact t2 a2
      · exact hjj a2
    obtain ⟨a, b, c, e⟩ := h3 i f hf
    have v1 : Λ (V i) i = 0 := (h0 i i).2.2 (Or.inl rfl)
    have v2 : Λ (V i) (i + 1) = 0 := (h0 i (i + 1)).2.2 (Or.inr rfl)
    have v3 : Λ (V (i - 1)) i = 0 := (h0 (i - 1) i).2.2 (Or.inr (by ring))
    have v4 : Λ (V (i - 1)) (i + 1) ≠ 0 := by
      intro hh
      rcases (h0 (i - 1) (i + 1)).2.1 hh with e | e
      · exact small 2 two_pos (by omega) (by push_cast; linear_combination e)
      · exact small 1 one_pos (by omega) (by push_cast; linear_combination e)
    have w1 : c = 0 := by
      have b1 := e i
      have b2 := e (i + 1)
      rw [v1, v3] at b1
      rw [v2] at b2
      have b3 : c * Λ (V (i - 1)) (i + 1) = 0 := by linarith
      exact (mul_eq_zero.1 b3).resolve_right v4
    have w2 : b ≠ 0 := by
      intro hb
      have b1 := e t
      have b2 := e (i - 1)
      rw [w1, hb] at b1 b2
      apply y5
      linarith
    have b1 := e (i - 1)
    have b2 := e (i + 2)
    rw [w1] at b1 b2
    have b3 : b * (Λ (V i) (i - 1) - Λ (V i) (i + 2)) = 0 := by linarith
    exact sub_eq_zero.1 ((mul_eq_zero.1 b3).resolve_left w2)
  have hX : ∀ i, ∃ f ∈ (Submodule.span ℝ (Set.range V)).map Λ, f (i - 1) = f (i + 1) ∧ f (i - 2) = f (i + 2) ∧ ¬ ∀ t t', f t = f t' := by
    intro i
    obtain ⟨j, ⟨c1, c2, c3, c4, c5, c6⟩, W, hW⟩ := h.plus i
    obtain ⟨f, hf, g, hg⟩ := split W
    have y1 := zer c1 (hg _ _ c1) ((hW _ _ c1).2.2 (Or.inl ⟨rfl, Or.inl rfl⟩))
    have y2 := zer c2 (hg _ _ c2) ((hW _ _ c2).2.2 (Or.inl ⟨rfl, Or.inr rfl⟩))
    have y3 := zer c3 (hg _ _ c3) ((hW _ _ c3).2.2 (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))
    have y4 := zer c4 (hg _ _ c4) ((hW _ _ c4).2.2 (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩))
    refine ⟨f, hf, by linarith, by linarith, fun hcon => ?_⟩
    obtain ⟨t, ht, t1, t2⟩ := h.avoid hn j (i - 2) (i + 2)
    have small : ∀ m : ℕ, 0 < m → m < n → (m : ZMod n) ≠ 0 := fun m h1 h2 h => by
      have := (ZMod.natCast_eq_zero_iff m n).1 h
      exact absurd (Nat.le_of_dvd h1 this) (by omega)
    have a1 := hg t j ht
    rw [hcon t (i - 2), y1, mul_zero] at a1
    rcases (hW t j ht).2.1 a1 with ⟨_, a2 | a2⟩ | ⟨a2 | a2, _⟩
    · exact t1 a2
    · exact t2 a2
    · exact small 1 one_pos (by omega) (by rw [Nat.cast_one]; exact (left_eq_add.1 a2))
    · exact small 1 one_pos (by omega) (by rw [Nat.cast_one]; exact (sub_eq_self.1 a2.symm))
  intro i
  obtain ⟨s, hs, hs2⟩ := polygon (by omega) _ (fun k => Λ (V k)) hLS h0 h3 hC hX i
  refine ⟨s, hs, fun t r h1 => ?_⟩
  rw [cV t r h1 (V i) (Submodule.subset_span ⟨i, rfl⟩), ← hs2 t]
  show _ = _ * Λ (V i) t
  rw [hΛ]

end

end PT4.Lnk
