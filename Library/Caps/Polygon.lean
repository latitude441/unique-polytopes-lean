/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Caps.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. n is a natural number with n >= 7, and all indices are residues modulo n. For a residue t write val(t) for its representative in 0, ..., n-1. Put th = 2*pi/n, ang(t) = val(t)*th, and A(t) = cos(th/2) - cos(ang(t) - th/2). S is a real vector space of functions f on Z/n. For each residue k there is a function L_k in S. The hypotheses of polygon are:
(h0) L_k(t) >= 0 for all t, and L_k(t) = 0 exactly for t = k and t = k+1.
(h3) For each i, every f in S has the form f = a + b*L_i + c*L_{i-1} with real numbers a, b, c.
(hC) L_i(i-1) = L_i(i+2) for each i.
(hX) For each i there is an f in S that is not constant and has f(i-1) = f(i+1) and f(i-2) = f(i+2).
The conclusion is that each L_k is a positive multiple of the function t -> A(t-k). So the values L_k(t) are, up to one positive factor for each k, those of the side lines of a regular n-gon at its vertices.

The auxiliary sequence. For a real number a let hs_a(0) = 0, hs_a(1) = 1, hs_a(k+2) = a*hs_a(k+1) - hs_a(k) (hs, hs_two).
hs_sin: if sin(x) is not 0, then hs_a(k) = sin(k*x)/sin(x) for a = 2*cos(x). This is an induction on k, for k and k+1 together, with sin(y+x) + sin(y-x) = 2*cos(x)*sin(y).
hs_unique: let m > 0, let hs_a(j) > 0 and hs_b(j) > 0 for 1 <= j <= m, and let hs_a(m+1) = hs_b(m+1) = 0. Then a = b. Indeed, induction on k gives hs_b(k+1)*hs_a(k) - hs_b(k)*hs_a(k+1) = (b-a) * sum_{j=1..k} hs_a(j)*hs_b(j). For k = m the left side is 0 and the sum is positive.
const_of_step: a function g on Z/n with g(i) = g(i-1) for all i is constant.

Proof of polygon.
Step 1, a recursion with one constant. Fix i. The values of L_i at i-1, i, i+1, i+2 are u, 0, 0, u by (h0) and (hC), and L_{i-1} is 0 at i-1 and i and positive at i+1 and i+2. With f = a + b*L_i + c*L_{i-1} we get f(i+2) - f(i-1) = c*L_{i-1}(i+2) and f(i+1) - f(i) = c*L_{i-1}(i+1). So for all f in S
  f(i+2) - f(i-1) = la_i * (f(i+1) - f(i)),   la_i = L_{i-1}(i+2) / L_{i-1}(i+1).
Step 2, la_i does not depend on i. Take f from (hX) for i. The recursions for i and for i-1 are f(i+2) - f(i-1) = la_i*(f(i+1) - f(i)) and f(i+1) - f(i-2) = la_{i-1}*(f(i) - f(i-1)). With f(i-1) = f(i+1) and f(i-2) = f(i+2) their sum gives (la_i - la_{i-1})*(f(i+1) - f(i)) = 0. If la_i were different from la_{i-1}, then f(i+1) = f(i), and the recursion for i gives f(i+2) = f(i-1) = f(i+1). So f has one value at i, i+1, i+2, and the recursion carries this value to all residues. Then f is constant, against (hX). By const_of_step all la_i are equal to one number l0. The recursion for i = 0 and f = L_{-1} is L_{-1}(2) = l0*L_{-1}(1) with positive values on both sides, so l0 > 0. Put ka = sqrt(l0+1) > 0, so l0 = ka^2 - 1.
Step 3, the product formula. For all i and all m >= 0
  L_i(i+m+1) = L_i(i+2) * hs_ka(m+1) * hs_ka(m) / ka.
For m = 0 both sides are 0, for m = 1 both are L_i(i+2) since hs_ka(2) = ka, and for m = 2 the recursion gives L_i(i+3) = l0*L_i(i+2) = (ka^2 - 1)*L_i(i+2). The induction step carries three consecutive cases and uses L_i(i+m+3) = L_i(i+m) + (ka^2 - 1)*(L_i(i+m+2) - L_i(i+m+1)) together with the recursion of hs_ka.
Step 4, the value of ka. By (h0), L_0(m) > 0 for 2 <= m <= n-1. So the product formula shows, by induction, hs_ka(j) > 0 for 1 <= j <= n-1. For m = n-1 the left side is L_0(0) = 0, so hs_ka(n) = 0. Put x = pi/n. By hs_sin the number 2*cos(x) has the same two properties, since sin(j*x) > 0 for 0 < j < n and sin(n*x) = 0. By hs_unique with m = n-1, ka = 2*cos(x).
Step 5, the normal form. Let t = k + j with j = val(t-k). For j = 0 both L_k(t) and A(0) are 0. For j = m+1 the product formula and hs_sin give L_k(t) = L_k(k+2) * sin((m+1)*x)*sin(m*x) / (sin(x)^2 * ka), and A(t-k) = cos(x) - cos((2m+1)*x) = 2*sin((m+1)*x)*sin(m*x). So L_k(t) = s*A(t-k) with s = L_k(k+2)/(2*sin(x)^2*ka) > 0, and s depends only on k.

The other results of the file.
The level functions of a closed convex polygon with "each edge parallel to the next diagonal" and "each short diagonal parallel to the next long one" are those of the regular n-gon.
For f in S write f = a + b L_i + c L_(i-1). At i-1, i, i+1, i+2 this gives f(i+2) - f(i-1) = la_i (f(i+1) - f(i)), la_i = L_(i-1)(i+2)/L_(i-1)(i+1) > 0. For the f of hX at i the two equations at i and i-1 give (la_i - la_(i-1)) (f(i+1) - f(i)) = 0, and f(i+1) = f(i) makes f constant; so la is constant. With ka = sqrt(la+1) and h(0) = 0, h(1) = 1, h(k+2) = ka h(k+1) - h(k): L_i(i+k+1) = L_i(i+2) h(k+1) h(k)/ka. So h > 0 at 1, .., n-1 and h(n) = 0. Two such values ka, ka' are equal: the Casoratian h'(k+1)h(k) - h'(k)h(k+1) is (ka' - ka) Sum h h', and it is 0 at k = n-1. The value 2 cos(th/2) with h(k) = sin(k th/2)/sin(th/2) is one of them.

Notes on the statements. Nothing on polytopes is used.

=== STATEMENTS
* polygon : Let n be a natural number with n >= 7 (n is also assumed to be non-zero as an instance). Let S be a linear subspace of the space of all functions Z/n -> R, and for each residue k let L_k be a function in S. Assume: (h0) for all residues k, t, L_k(t) >= 0, and L_k(t) = 0 if and only if t = k or t = k+1; (h3) for each residue i and each f in S there are real numbers a, b, c with f(t) = a + b*L_i(t) + c*L_{i-1}(t) for all t; (hC) for each i, L_i(i-1) = L_i(i+2); (hX) for each i there is an f in S with f(i-1) = f(i+1) and f(i-2) = f(i+2) that is not constant. Then for each residue k there is a real number s > 0 with L_k(t) = s*A(t-k) for all t, where A(u) = cos(pi/n) - cos(val(u)*2*pi/n - pi/n) and val(u) in {0, ..., n-1} represents u. The factor s can depend on k. The constant functions are not assumed to be in S.
  Reader verdict: FAITHFUL
* hs_unique : Only one value closes at m + 1 without a zero before
-/

/-! # Caps: polygon

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module

namespace PT4.Cap

/-- the half-angle recursion -/
noncomputable def hs (ka : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | (k + 2) => ka * hs ka (k + 1) - hs ka k

theorem hs_two (ka : ℝ) (k : ℕ) : hs ka (k + 2) = ka * hs ka (k + 1) - hs ka k := rfl

/-- only one value closes at m + 1 without a zero before -/
theorem hs_unique (m : ℕ) (a b : ℝ) (hm : 0 < m) (ha : ∀ k, k < m → 0 < hs a (k + 1)) (hb : ∀ k, k < m → 0 < hs b (k + 1))
    (a0 : hs a (m + 1) = 0) (b0 : hs b (m + 1) = 0) : a = b := by
  have key : ∀ k, hs b (k + 1) * hs a k - hs b k * hs a (k + 1) = (b - a) * ∑ j ∈ Finset.range k, hs a (j + 1) * hs b (j + 1) := by
    intro k
    induction k with
    | zero => simp [hs]
    | succ k ih => rw [Finset.sum_range_succ, mul_add, ← ih, hs_two, hs_two]; ring
  have h1 := key m
  rw [a0, b0] at h1
  have h2 : 0 < ∑ j ∈ Finset.range m, hs a (j + 1) * hs b (j + 1) :=
    Finset.sum_pos (fun j hj => mul_pos (ha j (Finset.mem_range.1 hj)) (hb j (Finset.mem_range.1 hj))) ⟨0, Finset.mem_range.2 hm⟩
  have h3 : (b - a) * ∑ j ∈ Finset.range m, hs a (j + 1) * hs b (j + 1) = 0 := by rw [← h1]; ring
  rcases mul_eq_zero.1 h3 with h | h
  · linarith
  · exact absurd h h2.ne'

theorem hs_sin (x : ℝ) (hx : Real.sin x ≠ 0) (k : ℕ) : hs (2 * Real.cos x) k = Real.sin (k * x) / Real.sin x := by
  have key : ∀ k : ℕ, hs (2 * Real.cos x) k = Real.sin (k * x) / Real.sin x ∧
      hs (2 * Real.cos x) (k + 1) = Real.sin ((k + 1 : ℕ) * x) / Real.sin x := by
    intro k
    induction k with
    | zero => constructor <;> simp [hs, hx]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hs_two, ih.1, ih.2]
      have e1 : ((k + 1 + 1 : ℕ) : ℝ) * x = ((k + 1 : ℕ) : ℝ) * x + x := by push_cast; ring
      have e2 : (k : ℝ) * x = ((k + 1 : ℕ) : ℝ) * x - x := by push_cast; ring
      rw [e1, e2, Real.sin_add, Real.sin_sub]
      field_simp
      ring
  exact (key k).1

theorem const_of_step {n : ℕ} [NeZero n] (g : ZMod n → ℝ) (h : ∀ i, g i = g (i - 1)) (i : ZMod n) : g i = g 0 := by
  have key : ∀ m : ℕ, g (m : ZMod n) = g 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [h ((m + 1 : ℕ) : ZMod n)]
      push_cast
      rw [add_sub_cancel_right]
      exact ih
  have := key i.val
  rwa [ZMod.natCast_zmod_val] at this

theorem polygon {n : ℕ} [NeZero n] (hn : 7 ≤ n) (S : Submodule ℝ (ZMod n → ℝ)) (L : ZMod n → ZMod n → ℝ) (hL : ∀ k, L k ∈ S)
    (h0 : ∀ k t, 0 ≤ L k t ∧ (L k t = 0 ↔ t = k ∨ t = k + 1))
    (h3 : ∀ i, ∀ f ∈ S, ∃ a b c : ℝ, ∀ t, f t = a + b * L i t + c * L (i - 1) t)
    (hC : ∀ i, L i (i - 1) = L i (i + 2))
    (hX : ∀ i, ∃ f ∈ S, f (i - 1) = f (i + 1) ∧ f (i - 2) = f (i + 2) ∧ ¬ ∀ t t', f t = f t') :
    ∀ k, ∃ s : ℝ, 0 < s ∧ ∀ t, L k t = s * A (t - k) := by
  have small : ∀ m : ℕ, 0 < m → m < n → (m : ZMod n) ≠ 0 := fun m h1 h2 h => by
    have := (ZMod.natCast_eq_zero_iff m n).1 h
    exact absurd (Nat.le_of_dvd h1 this) (by omega)
  have z1 : ∀ i, L i i = 0 := fun i => (h0 i i).2.2 (Or.inl rfl)
  have z2 : ∀ i, L i (i + 1) = 0 := fun i => (h0 i (i + 1)).2.2 (Or.inr rfl)
  have z3 : ∀ i, L (i - 1) i = 0 := fun i => (h0 (i - 1) i).2.2 (Or.inr (by ring))
  have pos : ∀ i, ∀ m : ℕ, 2 ≤ m → m < n → 0 < L i (i + m) := by
    intro i m h1 h2
    refine lt_of_le_of_ne (h0 i _).1 (fun e => ?_)
    rcases (h0 i _).2.1 e.symm with h | h
    · exact small m (by omega) h2 (by simpa using h)
    · have h4 : (m : ZMod n) = 1 := add_left_cancel h
      have h5 : ((m - 1 : ℕ) : ZMod n) = 0 := by rw [Nat.cast_sub (by omega), Nat.cast_one, h4, sub_self]
      exact small (m - 1) (by omega) (by omega) h5
  have p1 : ∀ i, 0 < L (i - 1) (i + 1) := fun i => by
    have := pos (i - 1) 2 le_rfl (by omega)
    rwa [show i - 1 + ((2 : ℕ) : ZMod n) = i + 1 by push_cast; ring] at this
  have p2 : ∀ i, 0 < L (i - 1) (i + 2) := fun i => by
    have := pos (i - 1) 3 (by omega) (by omega)
    rwa [show i - 1 + ((3 : ℕ) : ZMod n) = i + 2 by push_cast; ring] at this
  -- the recursion
  obtain ⟨la, hla⟩ : ∃ la : ZMod n → ℝ, ∀ i, ∀ f ∈ S, f (i + 2) - f (i - 1) = la i * (f (i + 1) - f i) := by
    refine ⟨fun i => L (i - 1) (i + 2) / L (i - 1) (i + 1), fun i f hf => ?_⟩
    obtain ⟨a, b, c, e⟩ := h3 i f hf
    rw [e (i + 2), e (i - 1), e (i + 1), e i, z1 i, z2 i, z3 i, z1 (i - 1), hC i]
    have := (p1 i).ne'
    field_simp
    ring
  have hc : ∀ i, la i = la (i - 1) := by
    intro i
    obtain ⟨f, hf, e1, e2, e3⟩ := hX i
    have r1 := hla i f hf
    have r2 := hla (i - 1) f hf
    rw [show i - 1 + 2 = i + 1 by ring, show i - 1 - 1 = i - 2 by ring, show i - 1 + 1 = i by ring] at r2
    by_contra hne
    have h4 : (la i - la (i - 1)) * (f (i + 1) - f i) = 0 := by
      rw [e1] at r1 r2
      rw [e2] at r2
      linear_combination (-1 : ℝ) * r1 + (-1 : ℝ) * r2
    have h5 : f (i + 1) - f i = 0 := (mul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hne)
    rw [h5, mul_zero] at r1
    have key : ∀ m : ℕ, f (i + m) = f i ∧ f (i + m + 1) = f i ∧ f (i + m + 2) = f i := by
      intro m
      induction m with
      | zero =>
        simp only [Nat.cast_zero, add_zero]
        exact ⟨trivial, by linarith, by linarith⟩
      | succ m ih =>
        obtain ⟨a1, a2, a3⟩ := ih
        have r := hla (i + m + 1) f hf
        rw [show i + (m : ZMod n) + 1 - 1 = i + m by ring, show i + (m : ZMod n) + 1 + 1 = i + m + 2 by ring, a1, a2, a3, sub_self, mul_zero] at r
        have e4 : i + ((m + 1 : ℕ) : ZMod n) = i + m + 1 := by push_cast; ring
        rw [e4, show i + (m : ZMod n) + 1 + 1 = i + m + 2 by ring]
        exact ⟨a2, a3, by linarith⟩
    refine e3 (fun t t' => ?_)
    have a := (key (t - i).val).1
    have b := (key (t' - i).val).1
    rw [ZMod.natCast_zmod_val, add_sub_cancel] at a b
    rw [a, b]
  have hl0 : ∀ i, la i = la 0 := const_of_step la hc
  obtain ⟨l0, hl1⟩ : ∃ l0, l0 = la 0 := ⟨_, rfl⟩
  have rec0 : ∀ i, ∀ f ∈ S, f (i + 2) - f (i - 1) = l0 * (f (i + 1) - f i) := fun i f hf => by rw [hla i f hf, hl0 i, hl1]
  have lpos : 0 < l0 := by
    have r := rec0 0 _ (hL (0 - 1))
    rw [z1 (0 - 1), z3 0, sub_zero, sub_zero] at r
    by_contra hneg
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (p1 0).le
    linarith [p2 0]
  obtain ⟨ka, hka⟩ : ∃ ka, ka = Real.sqrt (l0 + 1) := ⟨_, rfl⟩
  have ka2 : l0 = ka ^ 2 - 1 := by rw [hka, Real.sq_sqrt (by linarith)]; ring
  have kap : 0 < ka := by rw [hka]; exact Real.sqrt_pos.2 (by linarith)
  -- the product formula
  have form : ∀ i, ∀ m : ℕ, L i (i + ((m + 1 : ℕ) : ZMod n)) = L i (i + 2) * (hs ka (m + 1) * hs ka m) / ka := by
    intro i
    have arec : ∀ m : ℕ, L i (i + ((m + 3 : ℕ) : ZMod n)) = L i (i + (m : ZMod n)) +
        l0 * (L i (i + ((m + 2 : ℕ) : ZMod n)) - L i (i + ((m + 1 : ℕ) : ZMod n))) := by
      intro m
      have r := rec0 (i + m + 1) _ (hL i)
      rw [show i + (m : ZMod n) + 1 - 1 = i + m by ring] at r
      rw [show i + ((m + 3 : ℕ) : ZMod n) = i + m + 1 + 2 by push_cast; ring, show i + ((m + 2 : ℕ) : ZMod n) = i + m + 1 + 1 by push_cast; ring,
        show i + ((m + 1 : ℕ) : ZMod n) = i + m + 1 by push_cast; ring]
      linarith
    have a0 : L i (i + ((0 : ℕ) : ZMod n)) = 0 := by simpa using z1 i
    have a1 : L i (i + ((1 : ℕ) : ZMod n)) = 0 := by simpa using z2 i
    have a2 : L i (i + ((2 : ℕ) : ZMod n)) = L i (i + 2) := by norm_num
    have key : ∀ m : ℕ, L i (i + ((m + 1 : ℕ) : ZMod n)) = L i (i + 2) * (hs ka (m + 1) * hs ka m) / ka ∧
        L i (i + ((m + 1 + 1 : ℕ) : ZMod n)) = L i (i + 2) * (hs ka (m + 1 + 1) * hs ka (m + 1)) / ka ∧
        L i (i + ((m + 1 + 1 + 1 : ℕ) : ZMod n)) = L i (i + 2) * (hs ka (m + 1 + 1 + 1) * hs ka (m + 1 + 1)) / ka := by
      intro m
      induction m with
      | zero =>
        refine ⟨?_, ?_, ?_⟩
        · show L i (i + ((1 : ℕ) : ZMod n)) = _
          rw [a1]; simp [hs]
        · show L i (i + ((2 : ℕ) : ZMod n)) = _
          rw [a2]; simp only [hs]; field_simp; ring
        · show L i (i + ((0 + 3 : ℕ) : ZMod n)) = _
          rw [arec 0]
          show L i (i + ((0 : ℕ) : ZMod n)) + l0 * (L i (i + ((2 : ℕ) : ZMod n)) - L i (i + ((1 : ℕ) : ZMod n))) = _
          rw [a0, a1, a2, ka2]; simp only [hs]; field_simp; ring
      | succ m ih =>
        obtain ⟨b1, b2, b3⟩ := ih
        refine ⟨b2, b3, ?_⟩
        have r := arec (m + 1)
        rw [show m + 1 + 3 = m + 1 + 1 + 1 + 1 by ring, show m + 1 + 2 = m + 1 + 1 + 1 by ring, b1, b2, b3, ka2] at r
        rw [r]
        have e1 : hs ka (m + 1 + 1) = ka * hs ka (m + 1) - hs ka m := rfl
        have e2 : hs ka (m + 1 + 1 + 1) = ka * hs ka (m + 1 + 1) - hs ka (m + 1) := rfl
        have e3 : hs ka (m + 1 + 1 + 1 + 1) = ka * hs ka (m + 1 + 1 + 1) - hs ka (m + 1 + 1) := rfl
        rw [e3, e2, e1]; field_simp; ring
    exact fun m => (key m).1
  -- the closing value
  have hy : ∀ i, 0 < L i (i + 2) := fun i => by simpa using pos i 2 le_rfl (by omega)
  have hpos : ∀ k, k < n - 1 → 0 < hs ka (k + 1) := by
    intro k
    induction k with
    | zero => intro _; simp [hs]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := pos 0 (k + 1 + 1) (by omega) (by omega)
      rw [form 0 (k + 1)] at h2
      have h4 : 0 < L 0 (0 + 2) * (hs ka (k + 1 + 1) * hs ka (k + 1)) := by
        by_contra h
        exact absurd h2 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h) kap.le))
      have h5 : 0 < hs ka (k + 1 + 1) * hs ka (k + 1) := (mul_pos_iff_of_pos_left (hy 0)).1 h4
      exact (mul_pos_iff_of_pos_right h1).1 h5
  have hzero : hs ka (n - 1 + 1) = 0 := by
    have h1 := form 0 (n - 1)
    rw [show n - 1 + 1 = n by omega, ZMod.natCast_self, add_zero, z1 0] at h1
    have h2 : 0 < hs ka (n - 1) := by
      have := hpos (n - 2) (by omega)
      rwa [show n - 2 + 1 = n - 1 by omega] at this
    have h4 : L 0 (0 + 2) * (hs ka n * hs ka (n - 1)) = 0 := by
      have := (div_eq_zero_iff.1 h1.symm).resolve_right kap.ne'
      exact this
    rw [show n - 1 + 1 = n by omega]
    rcases mul_eq_zero.1 h4 with h | h
    · exact absurd h (hy 0).ne'
    · exact (mul_eq_zero.1 h).resolve_right h2.ne'
  -- the model value
  obtain ⟨x, hx⟩ : ∃ x, x = th n / 2 := ⟨_, rfl⟩
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hxn : (n : ℝ) * x = Real.pi := by rw [hx, th]; field_simp
  have hx0 : 0 < x := by
    by_contra h
    have := mul_nonpos_of_nonneg_of_nonpos hnr.le (not_lt.1 h)
    linarith [Real.pi_pos]
  have sinp : ∀ k : ℕ, 0 < k → k < n → 0 < Real.sin (k * x) := by
    intro k h1 h2
    have h1' : (0 : ℝ) < k := by exact_mod_cast h1
    have h2' : (k : ℝ) < n := by exact_mod_cast h2
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by rw [← hxn]; exact mul_lt_mul_of_pos_right h2' hx0)
  have sx : 0 < Real.sin x := by simpa using sinp 1 (by omega) (by omega)
  have hk0 : ka = 2 * Real.cos x := by
    refine hs_unique (n - 1) _ _ (by omega) hpos (fun k hk => ?_) hzero ?_
    · rw [hs_sin x sx.ne']
      exact div_pos (sinp (k + 1) (by omega) (by omega)) sx
    · rw [hs_sin x sx.ne', show n - 1 + 1 = n by omega, hxn, Real.sin_pi, zero_div]
  -- the normal form
  intro k
  refine ⟨L k (k + 2) / (2 * Real.sin x ^ 2 * ka), div_pos (hy k) (by positivity), fun t => ?_⟩
  have ht : t = k + (((t - k).val : ℕ) : ZMod n) := by rw [ZMod.natCast_zmod_val, add_sub_cancel]
  have hA : A (t - k) = Real.cos x - Real.cos (((t - k).val : ℝ) * (2 * x) - x) := by
    have : th n = 2 * x := by rw [hx]; ring
    rw [A, ang, this]; congr 2 <;> ring
  rw [hA]
  rcases hm : (t - k).val with _ | m
  · rw [hm, Nat.cast_zero, add_zero] at ht
    rw [ht, z1 k]; simp
  · rw [hm] at ht
    rw [ht, form k m, hk0, hs_sin x sx.ne', hs_sin x sx.ne']
    have e1 : ((m + 1 : ℕ) : ℝ) * (2 * x) - x = ((m + 1 : ℕ) : ℝ) * x + (m : ℝ) * x := by push_cast; ring
    have e2 : x = ((m + 1 : ℕ) : ℝ) * x - (m : ℝ) * x := by push_cast; ring
    have e3 : Real.cos x - Real.cos (((m + 1 : ℕ) : ℝ) * (2 * x) - x) = 2 * (Real.sin (((m + 1 : ℕ) : ℝ) * x) * Real.sin ((m : ℝ) * x)) := by
      rw [e1, Real.cos_add]
      conv_lhs => rw [e2]
      rw [Real.cos_sub]
      have e4 : ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) * x - (m : ℝ) * x) = ((m + 1 : ℕ) : ℝ) * x := by rw [← e2]
      have e5 : (m : ℝ) * (((m + 1 : ℕ) : ℝ) * x - (m : ℝ) * x) = (m : ℝ) * x := by rw [← e2]
      try rw [e4, e5]
      ring
    rw [e3]
    have hc0 : Real.cos x ≠ 0 := by
      intro h
      rw [hk0, h, mul_zero] at kap
      exact lt_irrefl _ kap
    have := sx.ne'
    field_simp

end PT4.Cap
