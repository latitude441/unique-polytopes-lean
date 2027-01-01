/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Rational.BasicFunctions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Rational.LargeNumbers

The infinite family with 58 rows and `m ≥ 71` columns. The counts are `3m + 63 + j`, `j = 0, 1, 2`.

CREDIT. The integer grid, the quadratic functions with a centre, the five special functions and the main steps of the reconstruction are due to A. S. Ziegler,
*Infinitely many projectively unique polytopes in every dimension at least four*, preprint, version 1, 27 December 2026, doi:10.5281/zenodo.25697872, Sections 2 and 3.
There the points of the grid are the vertices. Here, as in Section 14 of the paper, the functions are the vertices and the points of the grid are linear forms.
-/

namespace RatPU

/-! ### The centres -/

/-- the centre rows of the columns 3 to 134 (the last row of Table 14.2) -/
def tabB : List ℤ := [
  87, 77, 39, 48, 59, 29, 68, 98, 4, 89, 79, 38, 113, 13, 22, 69, 103, 50, 94, 3, 85, 31,
  112, 12, 75, 21, 41, 100, 66, 86, 51, 111, 5, 30, 14, 40, 101, 76, 92, 49, 67, 58, 23, 110,
  7, 32, 83, 99, 43, 74, 62, 16, 109, 52, 25, 90, 6, 34, 81, 72, 63, 108, 15, 24, 97, 53,
  36, 88, 78, 64, 106, 10, 20, 97, 45, 33, 54, 84, 73, 107, 8, 17, 96, 42, 27, 55, 82, 70,
  105, 5, 18, 95, 44, 28, 56, 80, 65, 104, 9, 19, 91, 37, 46, 113, 80, 60, 102, 71, 26, 11,
  93, 47, 35, 111, 61, 102, 76, 20, 5, 85, 46, 35, 111, 57, 66, 75, 15, 24, 88, 44, 33, 97]
def ixB (a : ℤ) : ℤ := if a < 126 then a - 3 else 123 + (a - 126) % 9
/-- the centre row of the column value `a`; period 9 from `a = 126` -/
def bb (a : ℤ) : ℤ := tabB.getD (ixB a).toNat 0
/-- the further centres -/
def Ex (j : ℕ) : Finset (ℤ × ℤ) := if j = 0 then ∅ else if j = 1 then {(20, 59)} else {(20, 59), (60, 43)}
def Os (m : ℤ) (j : ℕ) : Finset (ℤ × ℤ) := (Finset.Icc 3 (2 * m - 3)).image (fun a => (a, bb a)) ∪ Ex j

def rngB (a : ℤ) (k : ℕ) (p : ℤ → Bool) : Bool := (List.range k).all fun i => p (a + (i : ℤ))
theorem rngB_spec {a : ℤ} {k : ℕ} {p : ℤ → Bool} (h : rngB a k p = true) (x : ℤ) (h1 : a ≤ x) (h2 : x < a + k) : p x = true := by
  simp only [rngB, List.all_eq_true, List.mem_range] at h
  have := h (x - a).toNat (by omega)
  rwa [show a + (((x - a).toNat : ℕ) : ℤ) = x by omega] at this

/-- nine or more apart -/
def ap (x y : ℤ) : Bool := decide (x + 9 ≤ y) || decide (y + 9 ≤ x)
theorem ap_spec {x y : ℤ} (h : ap x y = true) : x + 9 ≤ y ∨ y + 9 ≤ x := by simpa [ap] using h

theorem chk_range : rngB 3 132 (fun a => decide (3 ≤ bb a) && decide (bb a ≤ 113)) = true := by decide +kernel
theorem chk_mid : rngB 126 9 (fun a => decide (15 ≤ bb a) && decide (bb a ≤ 101)) = true := by decide +kernel
theorem chk_sep : rngB 3 132 (fun a => rngB 1 8 fun d => ap (bb a) (bb (a + d))) = true := by decide +kernel
theorem chk_ex1 : rngB 3 132 (fun a => ap a 20 || ap (bb a) 59) = true := by decide +kernel
theorem chk_ex2 : rngB 3 132 (fun a => ap a 60 || ap (bb a) 43) = true := by decide +kernel
theorem chk_all : rngB 3 111 (fun b => (List.range 132).any fun i => bb (3 + (i : ℤ)) == b) = true := by decide +kernel

theorem bb_per {a a' : ℤ} (h : 126 ≤ a) (h' : 126 ≤ a') (e : a % 9 = a' % 9) : bb a = bb a' := by
  have : ixB a = ixB a' := by
    unfold ixB
    split_ifs <;> omega
  unfold bb; rw [this]

/-- the representative of `a` in `3..134` -/
theorem bb_rep (a : ℤ) (h : 126 ≤ a) : ∃ r, 126 ≤ r ∧ r < 135 ∧ a % 9 = r % 9 ∧ bb a = bb r :=
  ⟨126 + (a - 126) % 9, by omega, by omega, by omega, bb_per h (by omega) (by omega)⟩

theorem bb_range (a : ℤ) (h : 3 ≤ a) : 3 ≤ bb a ∧ bb a ≤ 113 := by
  have K : ∀ r, 3 ≤ r → r < 135 → 3 ≤ bb r ∧ bb r ≤ 113 := fun r h1 h2 => by
    simpa using rngB_spec chk_range r h1 (by omega)
  rcases lt_or_ge a 126 with h1 | h1
  · exact K a h (by omega)
  · obtain ⟨r, r1, r2, -, e⟩ := bb_rep a h1
    rw [e]; exact K r (by omega) r2

theorem bb_mid (a : ℤ) (h : 126 ≤ a) : 15 ≤ bb a ∧ bb a ≤ 101 := by
  obtain ⟨r, r1, r2, -, e⟩ := bb_rep a h
  rw [e]; simpa using rngB_spec chk_mid r r1 (by omega)

theorem bb_sep (a d : ℤ) (h : 3 ≤ a) (h1 : 1 ≤ d) (h2 : d ≤ 8) : bb a + 9 ≤ bb (a + d) ∨ bb (a + d) + 9 ≤ bb a := by
  have K : ∀ r, 3 ≤ r → r < 135 → bb r + 9 ≤ bb (r + d) ∨ bb (r + d) + 9 ≤ bb r := fun r r1 r2 =>
    ap_spec (rngB_spec (rngB_spec chk_sep r r1 (by omega)) d h1 (by omega))
  rcases lt_or_ge a 126 with h3 | h3
  · exact K a h (by omega)
  · obtain ⟨r, r1, r2, r3, e⟩ := bb_rep a h3
    rw [e, bb_per (a := a + d) (a' := r + d) (by omega) (by omega) (by omega)]
    exact K r (by omega) r2

theorem ex_cases {j : ℕ} {c : ℤ × ℤ} (h : c ∈ Ex j) : c = (20, 59) ∨ c = (60, 43) := by
  unfold Ex at h
  split_ifs at h
  · simp at h
  · exact Or.inl (by simpa using h)
  · simpa using h

theorem mem_Os {m : ℤ} {j : ℕ} {c : ℤ × ℤ} (h : c ∈ Os m j) :
    (3 ≤ c.1 ∧ c.1 ≤ 2 * m - 3 ∧ c.2 = bb c.1) ∨ c = (20, 59) ∨ c = (60, 43) := by
  rcases Finset.mem_union.1 h with h | h
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 h
    have := Finset.mem_Icc.1 ha
    exact Or.inl ⟨this.1, this.2, rfl⟩
  · exact Or.inr (ex_cases h)

/-- apart by nine or more in one coordinate -/
def Apart (c c' : ℤ × ℤ) : Prop := c.1 + 9 ≤ c'.1 ∨ c'.1 + 9 ≤ c.1 ∨ c.2 + 9 ≤ c'.2 ∨ c'.2 + 9 ≤ c.2
theorem Apart.symm {c c' : ℤ × ℤ} (h : Apart c c') : Apart c' c := by unfold Apart at *; omega

theorem ex_apart (a : ℤ) (h : 3 ≤ a) : Apart (a, bb a) (20, 59) ∧ Apart (a, bb a) (60, 43) := by
  unfold Apart
  dsimp only
  rcases lt_or_ge a 135 with h1 | h1
  · have e1 := rngB_spec chk_ex1 a h (by omega)
    have e2 := rngB_spec chk_ex2 a h (by omega)
    simp only [Bool.or_eq_true] at e1 e2
    constructor
    · rcases e1 with e | e <;> have := ap_spec e <;> omega
    · rcases e2 with e | e <;> have := ap_spec e <;> omega
  · omega

theorem Os_apart {m : ℤ} {j : ℕ} {c c' : ℤ × ℤ} (h : c ∈ Os m j) (h' : c' ∈ Os m j) (hne : c ≠ c') : Apart c c' := by
  have B : ∀ a a' : ℤ, 3 ≤ a → a < a' → Apart (a, bb a) (a', bb a') := fun a a' h1 h2 => by
    unfold Apart; dsimp only
    rcases lt_or_ge a' (a + 9) with h3 | h3
    · have := bb_sep a (a' - a) h1 (by omega) (by omega)
      rw [show a + (a' - a) = a' by ring] at this
      omega
    · omega
  obtain ⟨a, b⟩ := c
  obtain ⟨a', b'⟩ := c'
  rcases mem_Os h with ⟨h1, h2, h3⟩ | h1 | h1 <;> rcases mem_Os h' with ⟨h1', h2', h3'⟩ | h1' | h1'
  · dsimp only at *
    subst h3 h3'
    rcases lt_trichotomy a a' with q | q | q
    · exact B a a' h1 q
    · exact absurd (by rw [q]) hne
    · exact (B a' a h1' q).symm
  · dsimp only at *; rw [h1', h3]; exact (ex_apart a h1).1
  · dsimp only at *; rw [h1', h3]; exact (ex_apart a h1).2
  · dsimp only at *; rw [h1, h3']; exact (ex_apart a' h1').1.symm
  · exact absurd (h1.trans h1'.symm) hne
  · rw [h1, h1']; unfold Apart; norm_num
  · dsimp only at *; rw [h1, h3']; exact (ex_apart a' h1').2.symm
  · rw [h1, h1']; unfold Apart; norm_num
  · exact absurd (h1.trans h1'.symm) hne

/-! ### Signs of the forms -/
theorem sqk {X k : ℤ} (hk : 0 ≤ k) (h : k ≤ X ∨ X ≤ -k) : k ^ 2 ≤ X ^ 2 := by
  rcases h with h | h <;> nlinarith

/-- an ordinary form is positive at a doubled distance of five or more from its centre in one coordinate -/
theorem far (c s : ℤ × ℤ) (h : (5 ≤ 2 * s.1 - c.1 ∨ 2 * s.1 - c.1 ≤ -5) ∨ (5 ≤ 2 * s.2 - c.2 ∨ 2 * s.2 - c.2 ≤ -5)) :
    0 ≤ ord c ⬝ᵥ site s := by
  unfold ord
  rw [ev_mixed]
  have p1 := sq_nonneg (2 * s.1 - c.1)
  have p2 := sq_nonneg (2 * s.2 - c.2)
  have q : 5 ^ 2 ≤ (2 * s.1 - c.1) ^ 2 ∨ 5 ^ 2 ≤ (2 * s.2 - c.2) ^ 2 := h.imp (sqk (by norm_num)) (sqk (by norm_num))
  generalize (2 * s.1 - c.1) ^ 2 = X at *
  generalize (2 * s.2 - c.2) ^ 2 = Z at *
  unfold dl
  rcases rr_cases c.1 with ⟨r1, -⟩ | ⟨r1, -⟩ <;> rcases rr_cases c.2 with ⟨r2, -⟩ | ⟨r2, -⟩ <;> rw [r1, r2] <;> omega

/-- the three special forms that are negative only near the first columns -/
def Lft (s : ℤ × ℤ) : Prop := 0 ≤ X1 ⬝ᵥ site s ∧ 0 ≤ Y1 ⬝ᵥ site s ∧ 0 ≤ Y2 58 ⬝ᵥ site s
/-- the two special forms that are negative only near the last columns -/
def Rgt (m : ℤ) (s : ℤ × ℤ) : Prop := 0 ≤ X2 m ⬝ᵥ site s ∧ 0 ≤ Zf m 58 ⬝ᵥ site s

theorem spec_nn {m : ℤ} {s : ℤ × ℤ} (h : Lft s) (h' : Rgt m s) : ∀ f ∈ spec m 58, 0 ≤ f ⬝ᵥ site s := by
  intro f hf
  simp only [spec, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  exacts [h.1, h'.1, h.2.1, h.2.2, h'.2]

theorem lft_of {s : ℤ × ℤ} (h : 11 ≤ 2 * s.1) : Lft s := by
  unfold Lft X1 Y1 Y2
  rw [ev_mixed, ev_mixed, ev_mixed]
  have a := sqk (X := 2 * s.1 - 1) (k := 10) (by norm_num) (Or.inl (by omega))
  have b := sqk (X := 2 * s.1 - -1) (k := 12) (by norm_num) (Or.inl (by omega))
  have c := sq_nonneg (2 * s.2 - -1)
  have d := sq_nonneg (2 * s.2 - 17)
  have e := sq_nonneg (2 * s.2 - (2 * 58 - 2))
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem rgt_of {m : ℤ} {s : ℤ × ℤ} (h : 2 * s.1 ≤ 2 * m - 13 ∨ (11 ≤ 2 * s.2 ∧ 2 * s.2 ≤ 105)) : Rgt m s := by
  unfold Rgt X2 Zf
  rw [ev_mixed, ev_mixed]
  have a := sq_nonneg (2 * s.1 - (2 * m - 2))
  have b := sq_nonneg (2 * s.1 - (2 * m + 1))
  have c := sq_nonneg (2 * s.2 - -1)
  have d := sq_nonneg (2 * s.2 - (2 * 58 + 1))
  rcases h with h | ⟨h, h'⟩
  · have a := sqk (X := 2 * s.1 - (2 * m - 2)) (k := 11) (by norm_num) (Or.inr (by omega))
    have b := sqk (X := 2 * s.1 - (2 * m + 1)) (k := 12) (by norm_num) (Or.inr (by omega))
    constructor <;> linarith
  · have c := sqk (X := 2 * s.2 - -1) (k := 12) (by norm_num) (Or.inl (by omega))
    have d := sqk (X := 2 * s.2 - (2 * 58 + 1)) (k := 12) (by norm_num) (Or.inr (by omega))
    constructor <;> linarith

/-! ### The sites -/
/-- all grid sites at which no ordinary and no special form is negative -/
def Sm (m : ℤ) (O : Finset (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {s | (0 ≤ s.1 ∧ s.1 ≤ m ∧ 0 ≤ s.2 ∧ s.2 ≤ 58) ∧ (∀ c ∈ O, 0 ≤ ord c ⬝ᵥ site s) ∧ ∀ f ∈ spec m 58, 0 ≤ f ⬝ᵥ site s}

theorem Os_cen {m : ℤ} (hm : 71 ≤ m) {j : ℕ} {c : ℤ × ℤ} (h : c ∈ Os m j) : 3 ≤ c.1 ∧ c.1 ≤ 2 * m - 3 ∧ 3 ≤ c.2 ∧ c.2 ≤ 113 := by
  rcases mem_Os h with ⟨h1, h2, h3⟩ | rfl | rfl
  · have := bb_range c.1 h1
    omega
  · dsimp only; omega
  · dsimp only; omega

theorem corner {m : ℤ} (hm : 71 ≤ m) {j : ℕ} {c : ℤ × ℤ} (hc : c ∈ Os m j) {i k : ℤ} (hik : (i = 0 ∧ k = 2) ∨ (i = 2 ∧ k = 0)) {σ τ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) (hτ : τ = 1 ∨ τ = -1) (hL : Lft ((c.1 + σ * (rr c.1 + i)) / 2, (c.2 + τ * (rr c.2 + k)) / 2)) :
    ((c.1 + σ * (rr c.1 + i)) / 2, (c.2 + τ * (rr c.2 + k)) / 2) ∈ Sm m (Os m j) := by
  have hx := half c.1 σ i hσ (by omega)
  have hz := half c.2 τ k hτ (by omega)
  have h0 : ord c ⬝ᵥ site ((c.1 + σ * (rr c.1 + i)) / 2, (c.2 + τ * (rr c.2 + k)) / 2) = 0 := by
    rcases hik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [add_zero]; exact ord_zero1 c σ τ hσ hτ
    · rw [add_zero (rr c.2)]; exact ord_zero2 c σ τ hσ hτ
  generalize (c.1 + σ * (rr c.1 + i)) / 2 = x at *
  generalize (c.2 + τ * (rr c.2 + k)) / 2 = z at *
  have ce := Os_cen hm hc
  have X : -4 ≤ 2 * x - c.1 ∧ 2 * x - c.1 ≤ 4 ∧ 0 ≤ x ∧ x ≤ m := by
    rcases rr_cases c.1 with ⟨r, r'⟩ | ⟨r, r'⟩ <;> rw [r] at hx <;> rcases hσ with rfl | rfl <;> omega
  have Z : -4 ≤ 2 * z - c.2 ∧ 2 * z - c.2 ≤ 4 ∧ 0 ≤ z ∧ z ≤ 58 := by
    rcases rr_cases c.2 with ⟨r, r'⟩ | ⟨r, r'⟩ <;> rw [r] at hz <;> rcases hτ with rfl | rfl <;> omega
  refine ⟨⟨X.2.2.1, X.2.2.2, Z.2.2.1, Z.2.2.2⟩, fun c' hc' => ?_, spec_nn hL (rgt_of ?_)⟩
  · by_cases e : c = c'
    · rw [← e, h0]
    · have := Os_apart hc hc' e
      unfold Apart at this
      exact far _ _ (by dsimp only; omega)
  · dsimp only
    rcases mem_Os hc with ⟨h1, h2, h3⟩ | rfl | rfl
    · rcases lt_or_ge c.1 126 with h | h
      · left; omega
      · have := bb_mid c.1 h
        right; omega
    · left; dsimp only at X; omega
    · left; dsimp only at X; omega

/-! ### Three of four corners -/
def sg4 : List (ℤ × ℤ) := [(1, 1), (1, -1), (-1, 1), (-1, -1)]
def lftB (x z : ℤ) : Bool :=
  decide (0 ≤ 5 * (2 * x - 1) ^ 2 + 1 * (2 * z - -1) ^ 2 - 126) && decide (0 ≤ 1 * (2 * x - -1) ^ 2 + 5 * (2 * z - 17) ^ 2 - 126) &&
    decide (0 ≤ 4 * (2 * x - -1) ^ 2 + 5 * (2 * z - (2 * 58 - 2)) ^ 2 - 504)
theorem lftB_spec {x z : ℤ} (h : lftB x z = true) : Lft (x, z) := by
  simp only [lftB, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold Lft X1 Y1 Y2
  rw [ev_mixed, ev_mixed, ev_mixed]
  exact ⟨h.1.1, h.1.2, h.2⟩
def lowB (i k a : ℤ) : Bool :=
  sg4.any fun q => sg4.all fun r => r == q || lftB ((a + r.1 * (rr a + i)) / 2) ((bb a + r.2 * (rr (bb a) + k)) / 2)
theorem chk_low1 : rngB 3 12 (lowB 0 2) = true := by decide +kernel
theorem chk_low2 : rngB 3 12 (lowB 2 0) = true := by decide +kernel

theorem three_ok {m : ℤ} (hm : 71 ≤ m) {j : ℕ} {c : ℤ × ℤ} (hc : c ∈ Os m j) {i k : ℤ} (hik : (i = 0 ∧ k = 2) ∨ (i = 2 ∧ k = 0)) :
    Three (Sm m (Os m j)) c.1 c.2 (rr c.1 + i) (rr c.2 + k) := by
  rcases lt_or_ge c.1 15 with h | h
  · have hb : 3 ≤ c.1 ∧ c.2 = bb c.1 := by
      rcases mem_Os hc with ⟨h1, h2, h3⟩ | rfl | rfl
      · exact ⟨h1, h3⟩
      · norm_num at h
      · norm_num at h
    have L : lowB i k c.1 = true := by
      rcases hik with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact rngB_spec chk_low1 _ hb.1 (by omega)
      · exact rngB_spec chk_low2 _ hb.1 (by omega)
    simp only [lowB, List.any_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at L
    obtain ⟨q, hq, H⟩ := L
    have hq' : (q.1 = 1 ∨ q.1 = -1) ∧ (q.2 = 1 ∨ q.2 = -1) := by
      simp only [sg4, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> decide
    refine ⟨q.1, q.2, hq'.1, hq'.2, fun σ τ h1 h2 hne => corner hm hc hik h1 h2 ?_⟩
    have hs : (σ, τ) ∈ sg4 := by rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide
    have := lftB_spec ((H _ hs).resolve_left hne)
    rw [hb.2]; exact this
  · refine ⟨1, 1, Or.inl rfl, Or.inl rfl, fun σ τ h1 h2 _ => corner hm hc hik h1 h2 (lft_of ?_)⟩
    have hx := half c.1 σ i h1 (by omega)
    dsimp only
    rcases rr_cases c.1 with ⟨r, r'⟩ | ⟨r, r'⟩ <;> rw [r] at hx ⊢ <;> rcases h1 with rfl | rfl <;> omega

theorem three_col {S : Set (ℤ × ℤ)} {a b u v : ℤ} (h : Three S a b u v) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) : ∃ z, ((a + σ * u) / 2, z) ∈ S := by
  obtain ⟨σ₀, τ₀, -, h2, H⟩ := h
  refine ⟨_, H σ (-τ₀) hσ (by omega) fun e => ?_⟩
  have := congrArg Prod.snd e
  dsimp only at this; omega
theorem three_row {S : Set (ℤ × ℤ)} {a b u v : ℤ} (h : Three S a b u v) {τ : ℤ} (hτ : τ = 1 ∨ τ = -1) : ∃ x, (x, (b + τ * v) / 2) ∈ S := by
  obtain ⟨σ₀, τ₀, h1, -, H⟩ := h
  refine ⟨_, H (-σ₀) τ (by omega) hτ fun e => ?_⟩
  have := congrArg Prod.fst e
  dsimp only at this; omega

/-- each column is a corner column of some centre value -/
theorem pick {m : ℤ} (hm : 11 ≤ m) {x : ℤ} (h1 : 0 ≤ x) (h2 : x ≤ m) :
    ∃ a σ e, 3 ≤ a ∧ a ≤ 2 * m - 3 ∧ (σ = 1 ∨ σ = -1) ∧ (e = 0 ∨ e = 2) ∧ (a + σ * (rr a + e)) / 2 = x := by
  rcases eq_or_ne x 0 with h | h
  · exact ⟨3, -1, 2, by omega, by omega, by omega, by omega, by rw [h]; decide⟩
  · rcases lt_or_ge x (m - 1) with h' | h'
    · exact ⟨2 * x + 1, -1, 0, by omega, by omega, by omega, by omega, by unfold rr; omega⟩
    · rcases eq_or_ne x m with h'' | h''
      · exact ⟨2 * m - 3, 1, 2, by omega, by omega, by omega, by omega, by unfold rr; omega⟩
      · exact ⟨2 * m - 3, 1, 0, by omega, by omega, by omega, by omega, by unfold rr; omega⟩

/-! ### The required sites -/
def reqL : List (ℤ × ℤ) := [(0, 5), (1, 5), (2, 4), (3, 0), (5, 8), (5, 9), (4, 10), (0, 11), (5, 58), (5, 56), (4, 54), (0, 52)]
def ordB (c s : ℤ × ℤ) : Bool := decide (0 ≤ dl c.2 * (2 * s.1 - c.1) ^ 2 + dl c.1 * (2 * s.2 - c.2) ^ 2 -
  (dl c.2 * rr c.1 ^ 2 + dl c.1 * rr c.2 ^ 2 + dl c.2 * dl c.1))
theorem ordB_spec {c s : ℤ × ℤ} (h : ordB c s = true) : 0 ≤ ord c ⬝ᵥ site s := by
  unfold ord; rw [ev_mixed]; exact of_decide_eq_true h
theorem chk_req : rngB 3 12 (fun a => reqL.all fun s => ordB (a, bb a) s) = true := by decide +kernel
theorem chk_reqL : (reqL.all fun s => decide (0 ≤ s.1) && decide (s.1 ≤ 5) && decide (0 ≤ s.2) && decide (s.2 ≤ 58) && lftB s.1 s.2) = true := by
  decide +kernel

theorem req_left {m : ℤ} (hm : 71 ≤ m) {j : ℕ} {s : ℤ × ℤ} (hs : s ∈ reqL) : s ∈ Sm m (Os m j) := by
  have b := List.all_eq_true.1 chk_reqL s hs
  simp only [Bool.and_eq_true, decide_eq_true_eq] at b
  obtain ⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩ := b
  refine ⟨⟨b1, by omega, b3, b4⟩, fun c hc => ?_, spec_nn (lftB_spec b5) (rgt_of (Or.inl (by omega)))⟩
  rcases lt_or_ge c.1 15 with h | h
  · rcases mem_Os hc with ⟨h1, h2, h3⟩ | rfl | rfl
    · have := List.all_eq_true.1 (rngB_spec chk_req c.1 h1 (by omega)) s hs
      rw [← h3] at this
      exact ordB_spec this
    · norm_num at h
    · norm_num at h
  · exact far _ _ (Or.inl (Or.inr (by omega)))

/-- a site in the last seven columns and in the first six or the last six rows is far from all centres -/
theorem req_right {m : ℤ} (hm : 71 ≤ m) {j : ℕ} {s : ℤ × ℤ} (h1 : m - 6 ≤ s.1) (h2 : s.1 ≤ m) (h3 : (0 ≤ s.2 ∧ s.2 ≤ 5) ∨ (53 ≤ s.2 ∧ s.2 ≤ 58))
    (hR : Rgt m s) : s ∈ Sm m (Os m j) := by
  refine ⟨⟨by omega, h2, by omega, by omega⟩, fun c hc => far _ _ ?_, spec_nn (lft_of (by omega)) hR⟩
  rcases mem_Os hc with ⟨h1, h2, h3⟩ | rfl | rfl
  · rcases lt_or_ge c.1 126 with h | h
    · left; left; omega
    · have := bb_mid c.1 h
      right; omega
  · left; left; dsimp only; omega
  · left; left; dsimp only; omega

theorem req_ok {m : ℤ} (hm : 71 ≤ m) {j : ℕ} : ∀ s ∈ req m 58, s ∈ Sm m (Os m j) := by
  have R : ∀ x z : ℤ, m - 6 ≤ x → x ≤ m → ((0 ≤ z ∧ z ≤ 5) ∨ (53 ≤ z ∧ z ≤ 58)) → 0 ≤ 5 * (2 * x - (2 * m - 2)) ^ 2 + 4 * (2 * z - -1) ^ 2 - 504 →
      0 ≤ 1 * (2 * x - (2 * m + 1)) ^ 2 + 1 * (2 * z - (2 * 58 + 1)) ^ 2 - 130 → (x, z) ∈ Sm m (Os m j) := fun x z h1 h2 h3 h4 h5 =>
    req_right hm h1 h2 h3 (by unfold Rgt X2 Zf; rw [ev_mixed, ev_mixed]; exact ⟨h4, h5⟩)
  intro s hs
  simp only [req, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact req_left hm (by decide)
  · exact req_left hm (by decide)
  · exact req_left hm (by decide)
  · exact req_left hm (by decide)
  · exact R _ _ (by omega) (by omega) (by omega) (by ring_nf; norm_num) (by ring_nf; norm_num)
  · exact R _ _ (by omega) (by omega) (by omega) (by ring_nf; norm_num) (by ring_nf; norm_num)
  · exact R _ _ (by omega) (by omega) (by omega) (by ring_nf; norm_num) (by ring_nf; norm_num)
  · exact R _ _ (by omega) (by omega) (by omega) (by ring_nf; norm_num) (by ring_nf; norm_num)
  · exact req_left hm (by decide)
  · exact req_left hm (by decide)
  · exact req_left hm (by decide)
  · exact req_left hm (by decide)
  · exact req_left hm (by decide)
  · exact req_left hm (by decide)
  · exact req_left hm (by decide)
  · exact req_left hm (by decide)
  · exact R _ _ (by omega) (by omega) (by omega) (by ring_nf; norm_num) (by ring_nf; norm_num)
  · exact R _ _ (by omega) (by omega) (by omega) (by ring_nf; norm_num) (by ring_nf; norm_num)
  · exact R _ _ (by omega) (by omega) (by omega) (by ring_nf; norm_num) (by ring_nf; norm_num)
  · exact R _ _ (by omega) (by omega) (by omega) (by ring_nf; norm_num) (by ring_nf; norm_num)

/-! ### The family -/
theorem Os_A {m : ℤ} {j : ℕ} {a : ℤ} (h1 : 3 ≤ a) (h2 : a ≤ 2 * m - 3) : (a, bb a) ∈ Os m j :=
  Finset.mem_union_left _ (Finset.mem_image.2 ⟨a, Finset.mem_Icc.2 ⟨h1, h2⟩, rfl⟩)

theorem Os_B {m : ℤ} (hm : 71 ≤ m) {j : ℕ} {b : ℤ} (h1 : 3 ≤ b) (h2 : b ≤ 113) : ∃ a, (a, b) ∈ Os m j := by
  have := rngB_spec chk_all b h1 (by omega)
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at this
  obtain ⟨i, hi, e⟩ := this
  exact ⟨3 + i, e ▸ Os_A (by omega) (by omega)⟩

theorem Os_card {m : ℤ} (hm : 71 ≤ m) {j : ℕ} (hj : j ≤ 2) : ((Os m j).card : ℤ) = 2 * m - 5 + j := by
  have dj : Disjoint ((Finset.Icc 3 (2 * m - 3)).image fun a => (a, bb a)) (Ex j) := by
    rw [Finset.disjoint_left]
    intro c hc hc'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
    have := ex_apart a (Finset.mem_Icc.1 ha).1
    unfold Apart at this
    rcases ex_cases hc' with e | e <;> rw [Prod.mk.injEq] at e <;> dsimp only at this <;> omega
  have ce : (Ex j).card = j := by interval_cases j <;> decide
  rw [Os, Finset.card_union_of_disjoint dj, Finset.card_image_of_injective _ fun a a' e => congrArg Prod.fst e, Int.card_Icc, ce]
  push_cast
  rw [Int.toNat_of_nonneg (by omega)]; ring

/-- the family is admissible -/
theorem fam_adm {m : ℤ} (hm : 71 ≤ m) (j : ℕ) : Adm m 58 (Os m j) (Sm m (Os m j)) where
  hm := by omega
  hn := by norm_num
  box := fun s hs => hs.1
  col := fun x h1 h2 => by
    obtain ⟨a, σ, e, a1, a2, hσ, he, rfl⟩ := pick (by omega) h1 h2
    exact three_col (three_ok hm (Os_A (j := j) a1 a2) (i := e) (k := 2 - e) (by omega)) hσ
  row := fun z h1 h2 => by
    obtain ⟨b, τ, e, b1, b2, hτ, he, rfl⟩ := pick (m := 58) (by norm_num) h1 h2
    obtain ⟨a, ha⟩ := Os_B hm (j := j) b1 (by omega)
    exact three_row (three_ok hm ha (i := 2 - e) (k := e) (by omega)) hτ
  cen := fun c hc => by have := Os_cen hm hc; omega
  cenA := fun a h1 h2 => ⟨_, Os_A h1 h2⟩
  cenB := fun b h1 h2 => Os_B hm h1 (by omega)
  rect1 := fun c hc => by have := three_ok hm hc (i := 0) (k := 2) (by omega); rwa [add_zero] at this
  rect2 := fun c hc => by have := three_ok hm hc (i := 2) (k := 0) (by omega); rwa [add_zero (rr c.2)] at this
  sp := req_ok hm
  nnO := fun c hc s hs => hs.2.1 c hc
  nnS := fun f hf s hs => hs.2.2 f hf

/-- Every vertex number from 276 on has its data.

Source: Proposition 14.5 (c), and the last case in the proof of Theorem 1.1.

Hand proof. Take `n = 58`, `m ≥ 71`, `j ∈ {0, 1, 2}`. The centres are `(a, b(a))`, `3 ≤ a ≤ 2m - 3`, where `b` is a table up to `a = 134` and has
period 9 from `a = 126`, and the first `j` of the two further centres `(20, 59)`, `(60, 43)`. `S` is the set of all grid sites at which no
ordinary and no special form is negative.
1. An ordinary form is nonnegative at a site at doubled distance 5 or more from its centre in one coordinate: its value is at least
   `25 dl - (dl rr² + dl' rr'² + dl dl') ≥ 0` in the four parity cases.
2. Two different centres differ by 9 or more in one coordinate. For `|a - a'| ≤ 8` this is a finite check of `b`, by the period. A corner of a
   rectangle is at doubled distance 4 or less from its own centre in each coordinate. So it is a zero of its own form and is 5 or more from
   every other centre.
3. `X1`, `Y1`, `Y2` are nonnegative at `2x ≥ 11`. The corners of a centre with `a ≥ 15` are there. For `3 ≤ a ≤ 14` a finite check finds at most
   one corner of each rectangle at which one of the three is negative.
4. `X2` and `Z` are nonnegative at `2x ≤ 2m - 13` and at `11 ≤ 2z ≤ 105`. A centre with `a < 126` has its corners in the first region
   (`2x ≤ 129 ≤ 2m - 13`). A centre with `a ≥ 126` has `15 ≤ b ≤ 101`, so its corners are in the second region.
5. By 1 to 4 at least three corners of each rectangle are in `S`. So `S` meets both corner columns and both corner rows of each rectangle, and
   these are all columns `0..m` and all rows `0..58`, because every `a` in `3..2m-3` and every `b` in `3..113` occurs.
6. Required sites. Those of `X1`, `Y1`, `Y2` have `x ≤ 5`: they are far from the centres with `a ≥ 15`, and the others are a finite check. Those of
   `X2` and `Z` have `x ≥ m - 6` and `z ≤ 5` or `z ≥ 53`: they are far from every centre by the bounds of 4.
7. The number of centres is `2m - 5 + j`, so `B0_adm` gives `m + 58 + 10 + 2m - 5 + j = 3m + 63 + j` forms. With `m = (v - 63) / 3` and
   `j = (v - 63) mod 3` this is `v`, and `v ≥ 276` gives `m ≥ 71`.

Fidelity. `Has v` is the definition in `Library.Rational.Defs`. The finite checks are `decide +kernel` on lists of integers;
no compiled code is used. -/
theorem partB_family_proved (v : ℕ) (h : 276 ≤ v) : Has v := by
  obtain ⟨m, j, hm, hj, e⟩ : ∃ (m : ℤ) (j : ℕ), 71 ≤ m ∧ j ≤ 2 ∧ 3 * m + 63 + j = v :=
    ⟨((v - 63) / 3 : ℕ), (v - 63) % 3, by omega, by omega, by omega⟩
  obtain ⟨H, -, hD, hc⟩ := B0_adm m 58 _ _ (fam_adm hm j)
  rw [Os_card hm hj] at hc
  exact ⟨m, 58, _, _, H, fam_adm hm j, hD, by omega⟩

end RatPU
