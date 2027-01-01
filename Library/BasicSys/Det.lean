/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.BasicSys.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE VALUES OF THE NAMES ARE FORCED. A finite set M of polynomials (the names) with values in (0,1) on S; v respects M if it satisfies all three-term sums (modulo 1) and all square rules that hold on S between members of M. Tools: the constants j/9 and 2^-i are forced, v is additive on small polynomials, and the square rule gives squares.
Sums 1/9+1/9=2/9, 2/9+2/9=4/9, 4/9+4/9=8/9, 8/9+8/9=7/9+1, 7/9+7/9=5/9+1, 5/9+5/9=1/9+1 force 1/9. For a small polynomial F the names j/9 + F (j = 1..8) have the values j/9 + al(F), and al is additive. The square rule for p = 2/3 + F, q = 5/9 + 8F/3 + F^2/2 gives al(8F/3 + F^2/2) = 8 al(F)/3 + al(F)^2/2.

Notes on the statements. No statement of this file is an end statement.

=== STATEMENTS
* Resp, cst, shift, al_add, al_sq, half : Let S be a set of real points and M a finite set of polynomials over Q (the names). A function v on polynomials respects M (`Resp S M v`) if v is in (0,1) on M and satisfies each sum a + b = c + g (g = 0 or 1) and each square step that holds on S between members of M. If M has the eight names j/9 (j = 1..8), then v(j/9) = j/9 (`Resp.cst`). If M also has the eight names j/9 + F, then v(j/9 + F) = j/9 + al(F) with one number al(F) (`Resp.shift`). al(H) = al(F) + al(G) if H = F + G on S (`Resp.al_add`). If |F| < 1/1000 and G = 8F/3 + F^2/2 on S, then al(G) = 8 al(F)/3 + al(F)^2/2 (`Resp.al_sq`). If M has 11/18 and 2^-1, .., 2^-n, then v(2^-k) = 2^-k for k = 1..n (`Resp.half`). In each case the eight names of the polynomials that occur are in M (for `al_sq` also those of -F).
-/

/-! # Basic sys: det

An extract: this file holds only the declarations that the theorems of this repository use. -/

open MvPolynomial

namespace PT4.Ari

variable {s : Type*}

section ev

variable (y : s → ℝ) (f g : MvPolynomial s ℚ)

@[simp] theorem ev_add : ev y (f + g) = ev y f + ev y g := by simp [ev]

@[simp] theorem ev_mul : ev y (f * g) = ev y f * ev y g := by simp [ev]

@[simp] theorem ev_neg : ev y (-f) = -ev y f := by simp [ev]

@[simp] theorem ev_pow (n : ℕ) : ev y (f ^ n) = ev y f ^ n := by simp [ev]

@[simp] theorem ev_zero : ev y 0 = 0 := by simp [ev]

@[simp] theorem ev_one : ev y 1 = 1 := by simp [ev]

@[simp] theorem ev_C (c : ℚ) : ev y (C c) = (c : ℝ) := by simp [ev]

@[simp] theorem ev_X (i : s) : ev y (X i) = y i := by simp [ev]

end ev

/-- p is near 2/3 on S, q is its square partner, and m = 1 - p follows from two sums in M -/
def SqOn (S : Set (s → ℝ)) (M : Finset (MvPolynomial s ℚ)) (p m q : MvPolynomial s ℚ) : Prop :=
  (∀ y ∈ S, |ev y p - 2 / 3| < 1 / 1000 ∧ 2 * (ev y q + 3) = (ev y p + 2) ^ 2) ∧ ∃ a ∈ M, ∃ t ∈ M, ∀ y ∈ S, ev y p + ev y t = ev y a + 1 ∧ ev y a + ev y m = ev y t

/-- v satisfies all steps that hold on S between members of M -/
structure Resp (S : Set (s → ℝ)) (M : Finset (MvPolynomial s ℚ)) (v : MvPolynomial s ℚ → ℝ) : Prop where
  rg : ∀ p ∈ M, 0 < v p ∧ v p < 1
  ln : ∀ a ∈ M, ∀ b ∈ M, ∀ c ∈ M, ∀ g : ℤ, (g = 0 ∨ g = 1) → (∀ y ∈ S, ev y a + ev y b = ev y c + g) → v a + v b = v c + g
  sq : ∀ p ∈ M, ∀ m ∈ M, ∀ q ∈ M, SqOn S M p m q → 2 * (v q + 3) = (v p + 2) ^ 2

theorem Resp.mono {S : Set (s → ℝ)} {M M' : Finset (MvPolynomial s ℚ)} {v} (h : Resp S M' v) (k : M ⊆ M') : Resp S M v :=
  ⟨fun p hp => h.rg p (k hp), fun a ha b hb c hc => h.ln a (k ha) b (k hb) c (k hc),
    fun p hp m hm q hq ⟨z, a, ha, t, ht, w⟩ => h.sq p (k hp) m (k hm) q (k hq) ⟨z, a, k ha, t, k ht, w⟩⟩

/-- the name j/9 + F -/
noncomputable def nm (j : ℕ) (F : MvPolynomial s ℚ) : MvPolynomial s ℚ := C ((j : ℚ) / 9) + F

theorem ev_nm (y : s → ℝ) (j : ℕ) (F : MvPolynomial s ℚ) : ev y (nm j F) = j / 9 + ev y F := by simp [nm]

open scoped Classical in
/-- the eight names of F -/
noncomputable def Nn (F : MvPolynomial s ℚ) : Finset (MvPolynomial s ℚ) := (Finset.Icc 1 8).image fun j => nm j F

theorem mem_Nn {F p : MvPolynomial s ℚ} : p ∈ Nn F ↔ ∃ j, 1 ≤ j ∧ j ≤ 8 ∧ nm j F = p := by simp [Nn, and_assoc]

theorem nm_mem {F : MvPolynomial s ℚ} {j : ℕ} (h : 1 ≤ j) (h' : j ≤ 8) : nm j F ∈ Nn F := mem_Nn.2 ⟨j, h, h', rfl⟩

theorem Nn_rg {F p : MvPolynomial s ℚ} {y : s → ℝ} (h : |ev y F| < 1 / 9) (hp : p ∈ Nn F) : 0 < ev y p ∧ ev y p < 1 := by
  obtain ⟨j, h1, h2, rfl⟩ := mem_Nn.1 hp
  have a : (1 : ℝ) ≤ j := by exact_mod_cast h1
  have b : (j : ℝ) ≤ 8 := by exact_mod_cast h2
  rw [ev_nm]; rw [abs_lt] at h
  constructor <;> linarith [h.1, h.2]

/-- the value of v at the small polynomial F -/
noncomputable def al (v : MvPolynomial s ℚ → ℝ) (F : MvPolynomial s ℚ) : ℝ := v (nm 1 F) - 1 / 9

section

variable {S : Set (s → ℝ)} {M : Finset (MvPolynomial s ℚ)} {v : MvPolynomial s ℚ → ℝ} (R : Resp S M v)

include R

theorem Resp.rel {F G H : MvPolynomial s ℚ} (hF : Nn F ⊆ M) (hG : Nn G ⊆ M) (hH : Nn H ⊆ M) (e : ∀ y ∈ S, ev y H = ev y F + ev y G)
    (i j k g : ℕ) (hi : 1 ≤ i ∧ i ≤ 8) (hj : 1 ≤ j ∧ j ≤ 8) (hk : 1 ≤ k ∧ k ≤ 8) (_hg : g = 0 ∨ g = 1) (h : i + j = k + 9 * g) :
    v (nm i F) + v (nm j G) = v (nm k H) + g := by
  have := R.ln _ (hF (nm_mem hi.1 hi.2)) _ (hG (nm_mem hj.1 hj.2)) _ (hH (nm_mem hk.1 hk.2)) (g : ℤ) (by omega) (fun y hy => by
    rw [ev_nm, ev_nm, ev_nm, e y hy]
    have : (i : ℝ) + j = k + 9 * g := by exact_mod_cast h
    push_cast; linarith)
  exact_mod_cast this

theorem Resp.cst (h0 : Nn 0 ⊆ M) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 8) : v (nm j 0) = j / 9 := by
  have r := fun i j k g => R.rel h0 h0 h0 (fun y _ => by simp) i j k g
  have a1 := r 1 1 2 0 (by omega) (by omega) (by omega) (by omega) (by omega)
  have a2 := r 2 2 4 0 (by omega) (by omega) (by omega) (by omega) (by omega)
  have a3 := r 4 4 8 0 (by omega) (by omega) (by omega) (by omega) (by omega)
  have a4 := r 8 8 7 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  have a5 := r 7 7 5 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  have a6 := r 5 5 1 1 (by omega) (by omega) (by omega) (by omega) (by omega)
  have a7 := r 1 2 3 0 (by omega) (by omega) (by omega) (by omega) (by omega)
  have a8 := r 2 4 6 0 (by omega) (by omega) (by omega) (by omega) (by omega)
  push_cast at a1 a2 a3 a4 a5 a6 a7 a8
  interval_cases j <;> push_cast <;> linarith

theorem Resp.shift (h0 : Nn 0 ⊆ M) {F : MvPolynomial s ℚ} (hF : Nn F ⊆ M) {j : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ 8) : v (nm j F) = j / 9 + al v F := by
  unfold al
  rcases Nat.lt_or_ge 1 j with h | h
  · have a := R.rel hF h0 hF (fun y _ => by simp) 1 (j - 1) j 0 (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [R.cst h0 (by omega) (by omega), Nat.cast_sub h1] at a
    push_cast at a; linarith
  · obtain rfl : j = 1 := by omega
    push_cast; ring

theorem Resp.al_zero (h0 : Nn 0 ⊆ M) : al v 0 = 0 := by unfold al; rw [R.cst h0 le_rfl (by omega)]; push_cast; ring

theorem Resp.al_add (h0 : Nn 0 ⊆ M) {F G H : MvPolynomial s ℚ} (hF : Nn F ⊆ M) (hG : Nn G ⊆ M) (hH : Nn H ⊆ M) (e : ∀ y ∈ S, ev y H = ev y F + ev y G) :
    al v H = al v F + al v G := by
  have a := R.rel hF hG hH e 1 1 2 0 (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [R.shift h0 hF le_rfl (by omega), R.shift h0 hG le_rfl (by omega), R.shift h0 hH (by omega) (by omega)] at a
  push_cast at a; linarith

theorem Resp.al_nat (h0 : Nn 0 ⊆ M) {F : MvPolynomial s ℚ} {n : ℕ} (hF : ∀ k ≤ n, Nn (C (k : ℚ) * F) ⊆ M) (hn : 1 ≤ n) : ∀ k ≤ n, al v (C (k : ℚ) * F) = k * al v F := by
  have h1 : Nn F ⊆ M := by have := hF 1 hn; simpa using this
  intro k
  induction k with
  | zero => intro _; simp [R.al_zero h0]
  | succ k ih =>
    intro hk
    rw [R.al_add h0 (hF k (by omega)) h1 (hF (k + 1) hk) (fun y _ => by simp; ring), ih (by omega)]; push_cast; ring

theorem Resp.al_two (h0 : Nn 0 ⊆ M) {F : MvPolynomial s ℚ} {n : ℕ} (hF : ∀ k ≤ n, Nn (C ((2 : ℚ) ^ k) * F) ⊆ M) : ∀ k ≤ n, al v (C ((2 : ℚ) ^ k) * F) = 2 ^ k * al v F := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk
    rw [R.al_add h0 (hF k (by omega)) (hF k (by omega)) (hF (k + 1) hk) (fun y _ => by simp; ring), ih (by omega)]; ring

theorem Resp.al_sq (h0 : Nn 0 ⊆ M) {F G : MvPolynomial s ℚ} (hF : Nn F ⊆ M) (hF' : Nn (-F) ⊆ M) (hG : Nn G ⊆ M)
    (e : ∀ y ∈ S, |ev y F| < 1 / 1000 ∧ ev y G = 8 / 3 * ev y F + ev y F ^ 2 / 2) : al v G = 8 / 3 * al v F + al v F ^ 2 / 2 := by
  have a := R.sq (nm 6 F) (hF (nm_mem (by omega) (by omega))) (nm 3 (-F)) (hF' (nm_mem (by omega) (by omega))) (nm 5 G) (hG (nm_mem (by omega) (by omega)))
    ⟨fun y hy => by
      obtain ⟨u, w⟩ := e y hy
      rw [ev_nm, ev_nm, w]; push_cast
      exact ⟨by rw [show (6 : ℝ) / 9 + ev y F - 2 / 3 = ev y F by ring]; exact u, by ring⟩,
     nm 3 F, hF (nm_mem (by omega) (by omega)), nm 6 0, h0 (nm_mem (by omega) (by omega)), fun y _ => by
      rw [ev_nm, ev_nm, ev_nm, ev_nm, ev_neg, ev_zero]; push_cast; constructor <;> ring⟩
  rw [R.shift h0 hF (by omega) (by omega), R.shift h0 hG (by omega) (by omega)] at a
  push_cast at a; linarith

theorem Resp.half (h0 : Nn 0 ⊆ M) (h' : C (11 / 18 : ℚ) ∈ M) {n : ℕ} (hF : ∀ k, 1 ≤ k → k ≤ n → (C ((1 / 2 : ℚ) ^ k) : MvPolynomial s ℚ) ∈ M) :
    ∀ k, 1 ≤ k → k ≤ n → v (C ((1 / 2 : ℚ) ^ k)) = (1 / 2) ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro hn
    have m1 := h0 (nm_mem (F := (0 : MvPolynomial s ℚ)) (le_refl 1) (by omega))
    have a := R.ln _ m1 _ (hF 1 le_rfl hn) _ h' 0 (by omega) (fun y _ => by rw [ev_nm, ev_C, ev_C, ev_zero]; push_cast; norm_num)
    have b := R.ln _ h' _ (hF 1 le_rfl hn) _ m1 1 (by omega) (fun y _ => by rw [ev_nm, ev_C, ev_C, ev_zero]; push_cast; norm_num)
    push_cast at a b ⊢; linarith
  | succ k hk ih =>
    intro hn
    have a := R.ln _ (hF (k + 1) (by omega) hn) _ (hF (k + 1) (by omega) hn) _ (hF k hk (by omega)) 0 (by omega) (fun y _ => by rw [ev_C, ev_C]; push_cast; ring)
    rw [ih (by omega)] at a; push_cast at a
    rw [show ((1 : ℝ) / 2) ^ (k + 1) = (1 / 2) ^ k / 2 by ring]; linarith

end

end PT4.Ari
