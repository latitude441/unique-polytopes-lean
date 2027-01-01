/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Caps.Defs
public import Library.Caps.Polygon

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. n is an integer and all indices are residues modulo n. E is a real vector space with vectors V_i and U_j and with linear forms F_(t,r). A relation "valid" on pairs (t,r) is given. The hypothesis Side(V, U, F, valid) says the following.
(1) For each valid (t,r) and each i, F_(t,r)(V_i) >= 0, with the value 0 exactly if t = i or t = i+1. For each j, F_(t,r)(U_j) >= 0, with the value 0 exactly if r = j or r = j+1.
(2) A domino with the centre (i,j) means: the six cells (i-1,j), (i+2,j), (i,j+1), (i+1,j+1), (i,j-1), (i+1,j-1) are valid, and there is a vector W on which every valid form is >= 0, with the value 0 exactly at these cells. For each j there are three dominos in the row j whose first coordinates are pairwise at distance at least 3. For each i there is a domino with the first coordinate i.
(3) A plus with the centre (i,j) means the same for the six cells (i-2,j), (i+2,j), (i-1,j+1), (i+1,j+1), (i-1,j-1), (i+1,j-1). For each i there is a plus with the first coordinate i.
A(k) = cos(pi/n) - cos(a_k - pi/n), where a_k = 2 pi k/n for the representative 0 <= k < n.

comb3. If every V_k is a combination of V_(i-1), V_i, V_(i+1), then every vector of the span of the V_k is one. This is an induction over the span: it holds for the generators and for 0, and it is kept by sums and multiples.

col_val. Let (t,r) be valid. The form F_(t,r) is 0 at V_(t-1) and at V_t. So its value at a*V_(t-1) + b*V_t + c*V_(t+1) is c*F_(t,r)(V_(t+1)).

col_prop. Let (t,r) and (t,r') be valid, and let y and o be in the span of the V. Write both as combinations of V_(t-1), V_t, V_(t+1) (comb3), with last coefficients c and c0. By col_val both sides of F_(t,r)(y)*F_(t,r')(o) = F_(t,r')(y)*F_(t,r)(o) are c*c0*F_(t,r)(V_(t+1))*F_(t,r')(V_(t+1)).

third. For each row j and two columns a, b there is a valid cell (t,j) with t different from a and b. The three dominos of the row j give valid cells (i_1 - 1, j), (i_2 - 1, j), (i_3 - 1, j) with three different columns, and two columns cannot exclude all three.

levels. Every column t and every row r has a valid cell (from the dominos on both sides); choose valid cells (t, rho(t)) and (sigma(r), r).
Step 1. For y in the span of V put l_t(y) = F_(t,rho(t))(y)/F_(t,rho(t))(o). By col_prop, F_(t,r)(y) = F_(t,r)(o)*l_t(y) for each valid (t,r). In the same way, for y in the span of U, F_(t,r)(y) = F_(t,r)(o)*m_r(y).
Step 2. Let L(y) be the function t -> l_t(y) and let S be the image of the span of V under L. Put L_k = L(V_k). Then L_k(t) >= 0, with 0 exactly if t = k or t = k+1, and L(o) is the constant 1.
Step 3. Each f in S has the form f = a + b*L_i + c*L_(i-1). Indeed y and o are combinations of V_(i-1), V_i, V_(i+1). The last coefficient of o is not 0, since F_(i,rho(i))(o) > 0 is a multiple of it by col_val. So y is a combination of o, V_i and V_(i-1).
Step 4. Every W in E is y + w with y in the span of V and w in the span of U. So there are f in S and a function g of the row with F_(t,r)(W) = F_(t,r)(o)*(f(t) + g(r)) on the valid cells. If the left side is 0, then f(t) + g(r) = 0.
Step 5. L_i(i-1) = L_i(i+2) for each i. Take a domino W with the centre (i,j), and f, g as in Step 4. Its zeros give f(i-1) = f(i+2) = -g(j) and f(i) = f(i+1) = -g(j+1). Write f = a + b*L_i + c*L_(i-1). L_i is 0 at i and i+1, and L_(i-1) is 0 at i but not at i+1 (here n >= 10 is used). So f(i) = f(i+1) gives c = 0. If b = 0, then f is constant and f(t) + g(j) = 0 for all t. By third there is a valid (t,j) with t different from i-1 and i+2, and W is not 0 there. This is a contradiction, so b is not 0, and f(i-1) = f(i+2) gives the claim.
Step 6. For each i there is a function f in S that is not constant and has f(i-1) = f(i+1) and f(i-2) = f(i+2). Take f from a plus W with the centre (i,j). Its zeros give the two equalities. If f is constant, then W is 0 at all valid cells of the row j, against third.
Step 7. The lemma polygon (Library.Caps.Polygon) applies to S and the L_k with the properties of the Steps 2, 3, 5, 6. It gives for each i a number s > 0 with L_i(t) = s*A(t-i) for all t. With Step 1, F_(t,r)(V_i) = F_(t,r)(o)*s*A(t-i) for all valid (t,r).

The other results of the file.
In every realization the normalized forms take the values of the regular polygon at the polygon vertices.
VV = span of the V_i. A form of column t kills V_(t-1), V_t, so on VV it is a multiple of the coefficient at V_(t+1): two forms of one column are proportional on VV, and after division by the value at o they agree: l_t. The same for rows on UU: m_r. S = the functions t -> l_t(y), y in VV. o has a coefficient not 0 at V_(i+1), so o, V_i, V_(i-1) span VV; so f = a + b L_i + c L_(i-1) for f in S. For a cap W = y + w: F(t,r) W = F(t,r) o (f(t) + g(r)). A domino gives f(i) = f(i+1), f(i-1) = f(i+2), and f is not constant, because row j has three different valid columns and only two of them can carry W. So c = 0, b /= 0 and L_i(i-1) = L_i(i+2). A plus gives the f of `polygon`.

=== STATEMENTS
* comb3 : Let n be a natural number, E a real vector space, V : Z/n -> E, and i in Z/n. Suppose that for every k in Z/n there are real a, b, c with V_k = a*V_(i-1) + b*V_i + c*V_(i+1). Then for every y in the span of all V_k there are real a, b, c with y = a*V_(i-1) + b*V_i + c*V_(i+1).
  Reader verdict: FAITHFUL
* col_val : Let V : Z/n -> E, let F_(t,r) be linear forms on E for t, r in Z/n, and let valid be a relation on pairs (t,r). Suppose that for all valid (t,r) and all i, F_(t,r)(V_i) >= 0, and F_(t,r)(V_i) = 0 if and only if t = i or t = i+1. If (t,r) is valid and y = a*V_(t-1) + b*V_t + c*V_(t+1) with real a, b, c, then F_(t,r)(y) = c*F_(t,r)(V_(t+1)).
  Reader verdict: FAITHFUL
* col_prop : Let V, F and valid be as in col_val, with the same hypothesis on the signs and zeros of F_(t,r)(V_i). Suppose that for all i and k in Z/n the vector V_k is a real combination of V_(i-1), V_i, V_(i+1). Let o and y be in the span of all V_k, and let (t,r) and (t,r') be valid. Then F_(t,r)(y)*F_(t,r')(o) = F_(t,r')(y)*F_(t,r)(o).
  Reader verdict: FAITHFUL
* levels : Let n >= 10, let E be a real vector space of dimension 5, let V, U : Z/n -> E, let F_(t,r) be linear forms on E, and let valid be a relation on pairs (t,r). Suppose that Side holds for (V, U, F, valid) and for the exchanged data (U, V, (r,t) -> F_(t,r), (r,t) -> valid(t,r)). Side is: the sign and zero pattern of the forms of valid cells at the V_i (0 exactly for t = i or t = i+1) and at the U_j (0 exactly for r = j or r = j+1), three dominos in each row j with first coordinates pairwise different and not at distance 1 or 2, a domino with first coordinate i for each i, and a plus with first coordinate i for each i. Suppose that for all j, k the vector U_k is a real combination of U_(j-1), U_j, U_(j+1), and that for all i, k the vector V_k is a real combination of V_(i-1), V_i, V_(i+1). Let o be in the span of the V and in the span of the U with F_(t,r)(o) > 0 for all valid (t,r), and suppose that every x in E is a sum of a vector of the span of the V and a vector of the span of the U. Then for every i there is a real s > 0 such that for all valid (t,r), F_(t,r)(V_i) = F_(t,r)(o)*(s*A(t-i)), where A(k) = cos(pi/n) - cos(2 pi k/n - pi/n) with the representative 0 <= k < n. The conclusion is stated for the V only. The dimension 5 is a hypothesis that the proof does not use.
  Reader verdict: FAITHFUL
* third : Three different valid columns in a row: one of them avoids two given columns
-/

/-! # Caps: levels

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module

namespace PT4.Cap

section

variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {V U : ZMod n → E} {F : ZMod n → ZMod n → Dual ℝ E} {ok : ZMod n → ZMod n → Prop}

/-- each vector of the span is a combination of three consecutive ones -/
theorem comb3 (i : ZMod n) (pV : ∀ k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1)) {y : E}
    (hy : y ∈ Submodule.span ℝ (Set.range V)) : ∃ a b c : ℝ, y = a • V (i - 1) + b • V i + c • V (i + 1) := by
  induction hy using Submodule.span_induction with
  | mem x hx => obtain ⟨k, rfl⟩ := hx; exact pV k
  | zero => exact ⟨0, 0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, b, c, e⟩ := hx
    obtain ⟨a', b', c', e'⟩ := hy
    exact ⟨a + a', b + b', c + c', by rw [e, e']; module⟩
  | smul r x _ hx =>
    obtain ⟨a, b, c, e⟩ := hx
    exact ⟨r * a, r * b, r * c, by rw [e]; module⟩

/-- the value of a form of column t on the span of the V -/
theorem col_val (fv : ∀ t r, ok t r → ∀ i, 0 ≤ F t r (V i) ∧ (F t r (V i) = 0 ↔ t = i ∨ t = i + 1)) {t r : ZMod n} (h1 : ok t r) {y : E} {a b c : ℝ}
    (e : y = a • V (t - 1) + b • V t + c • V (t + 1)) : F t r y = c * F t r (V (t + 1)) := by
  have z1 : F t r (V (t - 1)) = 0 := (fv t r h1 _).2.2 (Or.inr (by ring))
  have z2 : F t r (V t) = 0 := (fv t r h1 _).2.2 (Or.inl rfl)
  rw [e]; simp [z1, z2]

/-- two forms of one column are proportional on the span of the V -/
theorem col_prop (fv : ∀ t r, ok t r → ∀ i, 0 ≤ F t r (V i) ∧ (F t r (V i) = 0 ↔ t = i ∨ t = i + 1))
    (pV : ∀ i k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1)) {o : E} (o1 : o ∈ Submodule.span ℝ (Set.range V))
    (t r r' : ZMod n) (h1 : ok t r) (h2 : ok t r') {y : E} (hy : y ∈ Submodule.span ℝ (Set.range V)) :
    F t r y * F t r' o = F t r' y * F t r o := by
  obtain ⟨a, b, c, e⟩ := comb3 t (pV t) hy
  obtain ⟨a0, b0, c0, e0⟩ := comb3 t (pV t) o1
  rw [col_val fv h1 e, col_val fv h2 e, col_val fv h1 e0, col_val fv h2 e0]
  ring

/-- three different valid columns in a row: one of them avoids two given columns -/
theorem third (h : Side V U F ok) (j a b : ZMod n) : ∃ t, ok t j ∧ t ≠ a ∧ t ≠ b := by
  obtain ⟨i₁, i₂, i₃, f1, f2, f3, d1, d2, d3⟩ := h.dom3 j
  have n1 : i₁ - 1 ≠ i₂ - 1 := fun e => f1.1 (sub_left_injective e)
  have n2 : i₁ - 1 ≠ i₃ - 1 := fun e => f2.1 (sub_left_injective e)
  have n3 : i₂ - 1 ≠ i₃ - 1 := fun e => f3.1 (sub_left_injective e)
  by_cases c1 : i₁ - 1 ≠ a ∧ i₁ - 1 ≠ b
  · exact ⟨_, d1.1.1, c1⟩
  by_cases c2 : i₂ - 1 ≠ a ∧ i₂ - 1 ≠ b
  · exact ⟨_, d2.1.1, c2⟩
  refine ⟨_, d3.1.1, fun e => ?_, fun e => ?_⟩
  · have a1 : i₁ - 1 = b := by by_contra hh; exact c1 ⟨fun e' => n2 (e'.trans e.symm), hh⟩
    have a2 : i₂ - 1 = b := by by_contra hh; exact c2 ⟨fun e' => n3 (e'.trans e.symm), hh⟩
    exact n1 (a1.trans a2.symm)
  · have a1 : i₁ - 1 = a := by by_contra hh; exact c1 ⟨hh, fun e' => n2 (e'.trans e.symm)⟩
    have a2 : i₂ - 1 = a := by by_contra hh; exact c2 ⟨hh, fun e' => n3 (e'.trans e.symm)⟩
    exact n1 (a1.trans a2.symm)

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
    obtain ⟨t, ht, t1, t2⟩ := third h j (i - 1) (i + 2)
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
    obtain ⟨t, ht, t1, t2⟩ := third h j (i - 2) (i + 2)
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

end PT4.Cap
