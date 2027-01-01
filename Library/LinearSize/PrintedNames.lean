/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GridLayout.FieldSystem

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Names and caps with bounds, for a system of equations with one solution

HAND PROOF. Let θ_i be finitely many real numbers between 14/5 and 16/5, and let K be a field that contains them. A name is a function f of parameters τ_i; its number is f(θ). It has the five columns f(θ) + k for k = 0, ..., 4. A state is a list S of caps, all with the centre row 0, and a list X of columns; the integers between -60 and 60 are columns too.
A column is known with the function f if under the hypotheses of (A4) its point is (f(τ), f(τ)²), where τ_i is the value of the column θ_i.
(1) Chord caps with bounds (`chordb`). Let x + y = u + v with |x-u|, |x-v| ≥ 1/2, and let all four numbers be between -50 and 50. In the chord cap one pair is in the row d and the other pair in the rows d ± 1. The region w ≤ 0 is in the rows with (z-d)² ≤ ρ/μ, where μ is the product |x-u| |x-v| ≥ 1/4 and ρ ≤ 2500. So 10001 rows on each side are enough for each such cap.
(2) A step (`viaTwo`). Let x be a column, a = u + i with |x-a| ≥ 1/2, and let y be one of five known columns with the distance 1. Exclude the offsets with |y-x| < 1/2, |y-a| < 1/2 or |y-(2a-x)| < 1/2; these are at most three. For the two offsets that remain take the chord caps for {x, y} and {a, x+y-a}. The point of x is then on two lines with different directions, so it is known.
This gives the names f + g (`Gt.add`: the partners y are integers), f - g (`Gt.sub`: the partners y are the translates of g) and the translates 2, 3, 4 of a name whose translates 0, 1 are known (`ofPair`). Each column costs two caps.
(3) A new column R ≥ 14/5 (`newptb`): for an integer R no cap is needed. Otherwise the three caps for {j-1, R+1}, {j, R}, j = 0, 1, 2, give r with the points of r and r+1 at R and R+1. Here the two numbers are 1 and R+1-j > 1.
(4) The square cap for p between 14/5 and 16/5 (`squarePair`): it has μ = 1, ρ/μ = 25 + λ(p²/4+1)² and λ = 48/(p(p²-4)) between 12/5 and 5. So H(p) = p²/2 is known (`Gt.half`).
(5) For |F| ≤ 1/5 and p = 3 + F we have F² = 2(H(p) - 3p) + 9. So F² is known after a bounded number of steps (`Gt.sq`).
Each rule gives a bound c for the number of the new caps and of the new columns, and the bounds add up.

FIDELITY. This is the printed list of steps in the proof of the proposition on systems with one solution, with the printed caps, the printed choice of the offsets and the printed bound 1/4 for the denominator. A name that is used several times may be formed several times; then its caps occur several times, in different rows. This changes the constant only. -/

namespace PT4.OneSol

open PT4.PapSys (LocW Hyp chord_parW sqc_relW)
open PT4.Fld (pt Ell aff OK chord chord_F chord_ok sqc sqc_F sqc_rim sqc_ok lemS lemC)

/-! ## 1. States -/

/-- the columns: the integers from -60 to 60 and the numbers in the list X -/
def Bs (X : List ℝ) : Set ℝ := {x | x ∈ X ∨ ∃ k : ℤ, |k| ≤ 60 ∧ x = k}

theorem Bs_mono {X X' : List ℝ} (h : X ⊆ X') : Bs X ⊆ Bs X' := fun _ hx => hx.imp (fun a => h a) id

theorem Bs_int (X : List ℝ) {k : ℤ} (h : |k| ≤ 60) : (k : ℝ) ∈ Bs X := Or.inr ⟨k, h, rfl⟩

/-- a cap whose region w ≤ 0 is in a bounded set of rows and columns -/
structure OKb (w : Ell) (B : Set ℝ) : Prop where
  ok : OK w B
  row : w.rho / w.mu + 1 ≤ (10001 : ℕ)
  col : w.rho / w.la + 1 + w.c ≤ (2600 : ℕ)

theorem OKb.mono {w : Ell} {B B' : Set ℝ} (h : OKb w B) (hB : B ⊆ B') : OKb w B' := ⟨h.ok.mono hB, h.row, h.col⟩

section
variable {ι : Type} (θ : ι → ℝ) (K : Subfield ℝ)

/-- the column f(θ) has the value f(τ), where τ_i is the value of the column θ_i -/
def EvM (S : List Ell) (X : List ℝ) (f : (ι → ℝ) → ℝ) : Prop :=
  ∀ (A : Set ℝ) (a : ℝ → ℝ × ℝ) (τ : ι → ℝ), Hyp S (Bs X) A a → (∀ i, a (θ i) = pt (τ i) ∧ a (θ i + 1) = pt (τ i + 1)) → a (f θ) = pt (f τ)

/-- a state: all caps have the bounds, each column is in K and has a function, and the columns θ_i and θ_i + 1 are there -/
structure St (S : List Ell) (X : List ℝ) : Prop where
  ok : ∀ w ∈ S, OKb w (Bs X)
  col : ∀ x ∈ X, |x| ≤ 50 ∧ x ∈ K ∧ ∃ f, f θ = x ∧ EvM θ S X f
  base : ∀ i, θ i ∈ X ∧ θ i + 1 ∈ X

/-- the column f(θ) is known -/
def Kw (S : List Ell) (X : List ℝ) (f : (ι → ℝ) → ℝ) : Prop := f θ ∈ Bs X ∧ EvM θ S X f

/-- the five translates of a name are known -/
def F5 (S : List Ell) (X : List ℝ) (f : (ι → ℝ) → ℝ) : Prop := ∀ k : ℕ, k ≤ 4 → Kw θ S X fun τ => f τ + k

/-- a larger state with at most c new caps and at most c new columns -/
structure Ex (c : ℕ) (S : List Ell) (X : List ℝ) (S' : List Ell) (X' : List ℝ) : Prop where
  st : St θ K S' X'
  sS : S ⊆ S'
  sX : X ⊆ X'
  lS : S'.length ≤ S.length + c
  lX : X'.length ≤ X.length + c

/-- from each state the name f can be formed with at most c new caps and at most c new columns -/
def Gt (c : ℕ) (f : (ι → ℝ) → ℝ) : Prop := ∀ S X, St θ K S X → ∃ S' X', Ex θ K c S X S' X' ∧ F5 θ S' X' f

variable {θ K} {S S' S'' : List Ell} {X X' X'' : List ℝ} {f g : (ι → ℝ) → ℝ} {c c' : ℕ}

theorem EvM.mono (h : EvM θ S X f) (hS : S ⊆ S') (hX : X ⊆ X') : EvM θ S' X' f := fun A a τ H => h A a τ (H.mono hS (Bs_mono hX))

theorem Kw.mono (h : Kw θ S X f) (hS : S ⊆ S') (hX : X ⊆ X') : Kw θ S' X' f := ⟨Bs_mono hX h.1, h.2.mono hS hX⟩

theorem F5.mono (h : F5 θ S X f) (hS : S ⊆ S') (hX : X ⊆ X') : F5 θ S' X' f := fun k hk => (h k hk).mono hS hX

theorem Kw.congr (h : Kw θ S X f) (e : ∀ τ, f τ = g τ) : Kw θ S X g := by obtain rfl : f = g := funext e; exact h

theorem F5.congr (h : F5 θ S X f) (e : ∀ τ, f τ = g τ) : F5 θ S X g := by obtain rfl : f = g := funext e; exact h

theorem Gt.congr (h : Gt θ K c f) (e : ∀ τ, f τ = g τ) : Gt θ K c g := by obtain rfl : f = g := funext e; exact h

theorem F5.zero (h : F5 θ S X f) : Kw θ S X f := (h 0 (Nat.zero_le _)).congr fun τ => by simp

theorem Ex.refl (h : St θ K S X) : Ex θ K 0 S X S X := ⟨h, List.Subset.refl _, List.Subset.refl _, le_rfl, le_rfl⟩

theorem Ex.trans (h : Ex θ K c S X S' X') (h' : Ex θ K c' S' X' S'' X'') : Ex θ K (c + c') S X S'' X'' :=
  ⟨h'.st, List.Subset.trans h.sS h'.sS, List.Subset.trans h.sX h'.sX, by have := h.lS; have := h'.lS; omega, by have := h.lX; have := h'.lX; omega⟩

theorem Ex.le (h : Ex θ K c S X S' X') (hc : c ≤ c') : Ex θ K c' S X S' X' := ⟨h.st, h.sS, h.sX, h.lS.trans (by omega), h.lX.trans (by omega)⟩

theorem Gt.le (h : Gt θ K c f) (hc : c ≤ c') : Gt θ K c' f := fun S X s => by
  obtain ⟨S', X', e, k⟩ := h S X s; exact ⟨S', X', e.le hc, k⟩

theorem Kw.int (S : List Ell) (X : List ℝ) {k : ℤ} (h : |k| ≤ 60) : Kw θ S X fun _ => (k : ℝ) := ⟨Bs_int X h, fun _ _ _ H _ => H.2.2.1 k (H.1 (Bs_int X h))⟩

theorem Gt.int {k : ℤ} (h : |k| ≤ 50) : Gt θ K 0 fun _ => (k : ℝ) := fun S X s => ⟨S, X, Ex.refl s, fun j hj =>
  (Kw.int S X (k := k + j) (by rw [abs_le] at h ⊢; omega)).congr fun τ => by push_cast; ring⟩

/-! ## 2. Chord caps with bounds -/

theorem chb {x y u v : ℝ} (h : x + y = u + v) (hm : 1 / 4 ≤ ((x - y) ^ 2 - (u - v) ^ 2) / 4) (bx : |x| ≤ 50) (b_y : |y| ≤ 50) {X : List ℝ} (mx : x ∈ Bs X) (my : y ∈ Bs X) (mu : u ∈ Bs X) (mv : v ∈ Bs X) : OKb (chord x y u v) (Bs X) := by
  rw [abs_le] at bx b_y
  have hn : 0 < (chord x y u v).F (60 : ℤ) 0 := by rw [chord_F]; push_cast; nlinarith [mul_pos (show (0 : ℝ) < 60 - x by linarith) (show (0 : ℝ) < 60 - y by linarith)]
  have r1 : (x - y) ^ 2 / 4 ≤ 2500 := by nlinarith [mul_nonneg (show (0 : ℝ) ≤ 100 - (x - y) by linarith) (show (0 : ℝ) ≤ 100 + (x - y) by linarith)]
  have r0 : 0 ≤ (x - y) ^ 2 / 4 := by positivity
  refine ⟨chord_ok h (by linarith) hn (by rintro _ (rfl | rfl | rfl | rfl | rfl); exacts [mx, my, mu, mv, Bs_int X (by norm_num)]), ?_, ?_⟩
  · show (x - y) ^ 2 / 4 / (((x - y) ^ 2 - (u - v) ^ 2) / 4) + 1 ≤ _
    have : (x - y) ^ 2 / 4 / (((x - y) ^ 2 - (u - v) ^ 2) / 4) ≤ 10000 := by rw [div_le_iff₀ (by linarith)]; linarith
    push_cast; linarith
  · show (x - y) ^ 2 / 4 / 1 + 1 + (x + y) / 2 ≤ _
    rw [div_one]; push_cast; linarith

/-- for two pairs with the same sum and the distances |x-u|, |x-v| ≥ 1/2 there is a chord cap with the bounds; it makes the two lines parallel -/
theorem chordb {x y u v : ℝ} (h : x + y = u + v) (h1 : 1 / 2 ≤ |x - u|) (h2 : 1 / 2 ≤ |x - v|) (bx : |x| ≤ 50) (b_y : |y| ≤ 50) (bu : |u| ≤ 50) (bv : |v| ≤ 50) {X : List ℝ} (mx : x ∈ Bs X) (my : y ∈ Bs X) (mu : u ∈ Bs X) (mv : v ∈ Bs X) :
    ∃ w, OKb w (Bs X) ∧ ∀ (A : Set ℝ) (a : ℝ → ℝ × ℝ), Bs X ⊆ A → LocW A a w → ((a y).1 - (a x).1) * ((a v).2 - (a u).2) = ((a y).2 - (a x).2) * ((a v).1 - (a u).1) := by
  have e : ((x - y) ^ 2 - (u - v) ^ 2) / 4 = (x - u) * (x - v) := by have : y = u + v - x := by linarith
                                                                     subst this; ring
  have q : 1 / 4 ≤ |(x - u) * (x - v)| := by rw [abs_mul]; nlinarith
  rcases le_or_gt 0 ((x - u) * (x - v)) with s | s
  · rw [abs_of_nonneg s] at q
    refine ⟨chord x y u v, chb h (by rw [e]; exact q) bx b_y mx my mu mv, fun A a hA L => chord_parW h ?_ L⟩
    rintro _ (rfl | rfl | rfl | rfl); exacts [hA mx, hA my, hA mu, hA mv]
  · rw [abs_of_neg s] at q
    refine ⟨chord u v x y, chb h.symm (by linarith) bu bv mu mv mx my, fun A a hA L => ?_⟩
    have := chord_parW h.symm (by rintro _ (rfl | rfl | rfl | rfl); exacts [hA mu, hA mv, hA mx, hA my]) L
    linarith

/-- three excluded places leave at least two of the five offsets -/
theorem two_off (y p q r : ℝ) : ∃ i j : ℕ, i ≤ 4 ∧ j ≤ 4 ∧ i ≠ j ∧ (1 / 2 ≤ |y + i - p| ∧ 1 / 2 ≤ |y + i - q| ∧ 1 / 2 ≤ |y + i - r|) ∧ 1 / 2 ≤ |y + j - p| ∧ 1 / 2 ≤ |y + j - q| ∧ 1 / 2 ≤ |y + j - r| := by
  classical
  have far : ∀ (l : ℕ) (p : ℝ), (l : ℤ) ≠ round (p - y) → 1 / 2 ≤ |y + l - p| := fun l p h => by
    have a : (1 : ℝ) ≤ |(l : ℝ) - round (p - y)| := by exact_mod_cast Int.one_le_abs (sub_ne_zero.2 h)
    have b := abs_sub_round (p - y)
    have c : |(l : ℝ) - round (p - y)| ≤ |y + l - p| + |p - y - round (p - y)| := by
      have : (l : ℝ) - round (p - y) = (y + l - p) + (p - y - round (p - y)) := by ring
      rw [this]; exact abs_add_le _ _
    linarith
  let bad := (Finset.range 5).filter fun l : ℕ => (l : ℤ) ∈ ({round (p - y), round (q - y), round (r - y)} : Finset ℤ)
  have hb : bad.card ≤ 3 := (Finset.card_le_card_of_injOn (fun l : ℕ => (l : ℤ)) (fun l hl => (Finset.mem_filter.1 hl).2) fun c _ d _ h => Int.ofNat.inj h).trans Finset.card_le_three
  have hg : 1 < (Finset.range 5 \ bad).card := by
    have h := Finset.le_card_sdiff bad (Finset.range 5)
    rw [Finset.card_range] at h; omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 hg
  have ok : ∀ l ∈ Finset.range 5 \ bad, l ≤ 4 ∧ 1 / 2 ≤ |y + l - p| ∧ 1 / 2 ≤ |y + l - q| ∧ 1 / 2 ≤ |y + l - r| := fun l hl => by
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.1 hl
    have h3 : (l : ℤ) ∉ ({round (p - y), round (q - y), round (r - y)} : Finset ℤ) := fun h => h2 (Finset.mem_filter.2 ⟨h1, h⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h3
    exact ⟨by have := Finset.mem_range.1 h1; omega, far l p h3.1, far l q h3.2.1, far l r h3.2.2⟩
  exact ⟨i, j, (ok i hi).1, (ok j hj).1, hij, (ok i hi).2, (ok j hj).2⟩

theorem ne_of_half {a b : ℝ} (h : 1 / 2 ≤ |a - b|) : a ≠ b := fun e => by rw [e, sub_self, abs_zero] at h; norm_num at h

/-- the functions of two known columns with different numbers have different values -/
theorem val_ne {A : Set ℝ} {a : ℝ → ℝ × ℝ} {τ : ι → ℝ} (H : Hyp S (Bs X) A a) (g₀ : ∀ i, a (θ i) = pt (τ i) ∧ a (θ i + 1) = pt (τ i + 1)) (hf : Kw θ S X f) (hg : Kw θ S X g) (h : f θ ≠ g θ) : f τ ≠ g τ := fun e =>
  h (H.2.1.1 (H.1 hf.1) (H.1 hg.1) (by rw [hf.2 A a τ H g₀, hg.2 A a τ H g₀, e]))

/-- A STEP: two chord caps for {x, y}, {a, x + y - a}, with two of the five offsets of y -/
theorem viaTwo (s : St θ K S X) {φ ψ η : (ι → ℝ) → ℝ} (ha : Kw θ S X ψ) (hne : 1 / 2 ≤ |φ θ - ψ θ|) (hK : φ θ ∈ K) (bx : |φ θ| ≤ 50) (ba : |ψ θ| ≤ 50)
    (hy : ∀ l : ℕ, l ≤ 4 → Kw θ S X (fun τ => η τ + l) ∧ |η θ + l| ≤ 50) (hb : ∀ l : ℕ, l ≤ 4 → Kw θ S X (fun τ => φ τ + (η τ + l) - ψ τ) ∧ |φ θ + (η θ + l) - ψ θ| ≤ 50) :
    ∃ S' X', Ex θ K 2 S X S' X' ∧ Kw θ S' X' φ := by
  obtain ⟨i, j, hi, hj, hij, ⟨p1, p2, p3⟩, q1, q2, q3⟩ := two_off (η θ) (φ θ) (ψ θ) (2 * ψ θ - φ θ)
  have sX : X ⊆ X ++ [φ θ] := List.subset_append_left _ _
  have mx : φ θ ∈ Bs (X ++ [φ θ]) := Or.inl (by simp)
  have e2 : ∀ l : ℕ, |φ θ - (φ θ + (η θ + l) - ψ θ)| = |η θ + l - ψ θ| := fun l => by rw [abs_sub_comm]; congr 1; ring
  obtain ⟨w1, o1, r1⟩ := chordb (X := X ++ [φ θ]) (x := φ θ) (y := η θ + i) (u := ψ θ) (v := φ θ + (η θ + i) - ψ θ) (by ring) hne (by rw [e2]; exact p2) bx (hy i hi).2 ba (hb i hi).2 mx (Bs_mono sX (hy i hi).1.1) (Bs_mono sX ha.1) (Bs_mono sX (hb i hi).1.1)
  obtain ⟨w2, o2, r2⟩ := chordb (X := X ++ [φ θ]) (x := φ θ) (y := η θ + j) (u := ψ θ) (v := φ θ + (η θ + j) - ψ θ) (by ring) hne (by rw [e2]; exact q2) bx (hy j hj).2 ba (hb j hj).2 mx (Bs_mono sX (hy j hj).1.1) (Bs_mono sX ha.1) (Bs_mono sX (hb j hj).1.1)
  have sS : S ⊆ S ++ [w1, w2] := List.subset_append_left _ _
  have key : EvM θ (S ++ [w1, w2]) (X ++ [φ θ]) φ := fun A a τ H g₀ => by
    have H' : Hyp S (Bs X) A a := H.mono sS (Bs_mono sX)
    have k1 := r1 A a H.1 (H.2.2.2 w1 (by simp))
    have k2 := r2 A a H.1 (H.2.2.2 w2 (by simp))
    have v1 := (hy i hi).1.2 A a τ H' g₀; have v2 := (hb i hi).1.2 A a τ H' g₀; have v3 := (hy j hj).1.2 A a τ H' g₀; have v4 := (hb j hj).1.2 A a τ H' g₀; have v5 := ha.2 A a τ H' g₀
    simp only at v1 v2 v3 v4
    rw [v1, v2, v5] at k1
    rw [v3, v4, v5] at k2
    have a1 := val_ne H' g₀ ha (hb i hi).1 fun e => ne_of_half p3 (by linarith)
    have a2 := val_ne H' g₀ ha (hb j hj).1 fun e => ne_of_half q3 (by linarith)
    have a3 := val_ne H' g₀ (hy i hi).1 (hy j hj).1 fun e => hij (by exact_mod_cast add_left_cancel e)
    exact lemS k1 k2 a1 a2 a3 (by ring) (by ring)
  refine ⟨S ++ [w1, w2], X ++ [φ θ], ⟨⟨fun w hw => ?_, fun x hx => ?_, fun i => ⟨sX (s.base i).1, sX (s.base i).2⟩⟩, sS, sX, by simp, by simp⟩, mx, key⟩
  · rcases List.mem_append.1 hw with hw | hw
    · exact (s.ok w hw).mono (Bs_mono sX)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact o1
      · exact o2
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨c1, c2, f, c3, c4⟩ := s.col x hx
      exact ⟨c1, c2, f, c3, c4.mono sS sX⟩
    · obtain rfl := List.mem_singleton.1 hx
      exact ⟨bx, hK, φ, rfl, key⟩

/-- the columns one after the other -/
theorem each (P : List Ell → List ℝ → Prop) (mono : ∀ {S X S' X'}, S ⊆ S' → X ⊆ X' → P S X → P S' X') (h : ∀ k : ℕ, k ≤ 4 → ∀ S X, St θ K S X → P S X → ∃ S' X', Ex θ K 2 S X S' X' ∧ Kw θ S' X' fun τ => f τ + k)
    (s : St θ K S X) (p : P S X) : ∃ S' X', Ex θ K 10 S X S' X' ∧ F5 θ S' X' f := by
  suffices H : ∀ m : ℕ, m ≤ 5 → ∃ S' X', Ex θ K (2 * m) S X S' X' ∧ ∀ k < m, Kw θ S' X' fun τ => f τ + k by
    obtain ⟨S', X', e, k⟩ := H 5 le_rfl
    exact ⟨S', X', e, fun j hj => k j (by omega)⟩
  intro m
  induction m with
  | zero => exact fun _ => ⟨S, X, Ex.refl s, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | succ m ih =>
    intro hm
    obtain ⟨S', X', e, k⟩ := ih (by omega)
    obtain ⟨S'', X'', e', k'⟩ := h m (by omega) S' X' e.st (mono e.sS e.sX p)
    refine ⟨S'', X'', (e.trans e').le (by omega), fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with q | rfl
    · exact (k j q).mono e'.sS e'.sX
    · exact k'

/-- one of the translates u, u + 1 is far from x -/
theorem first_off (u x : ℝ) : ∃ i : ℕ, i ≤ 1 ∧ 1 / 2 ≤ |x - (u + i)| := by
  by_cases h : 1 / 2 ≤ |x - (u + (0 : ℕ))|
  · exact ⟨0, by omega, h⟩
  · refine ⟨1, le_rfl, ?_⟩
    rw [not_le, abs_lt] at h
    push_cast at h ⊢
    rw [abs_sub_comm]
    exact le_trans (by linarith [h.1, h.2]) (le_abs_self _)

theorem mem_K (s : St θ K S X) {x : ℝ} (h : x ∈ Bs X) : x ∈ K := by
  rcases h with h | ⟨k, -, rfl⟩
  · exact (s.col x h).2.1
  · exact intCast_mem K k

/-- a sum of two names: for x = u + v + k and a = u + i the partners are the integers y = i - k + l -/
theorem F5.add (s : St θ K S X) (hf : F5 θ S X f) (hg : F5 θ S X g) (b1 : |f θ| ≤ 40) (b2 : |g θ| ≤ 40) (b3 : |f θ + g θ| ≤ 40) : ∃ S' X', Ex θ K 10 S X S' X' ∧ F5 θ S' X' fun τ => f τ + g τ := by
  rw [abs_le] at b1 b2 b3
  refine each (fun S X => F5 θ S X f ∧ F5 θ S X g) (fun hS hX h => ⟨h.1.mono hS hX, h.2.mono hS hX⟩) (fun k hk S X s h => ?_) s ⟨hf, hg⟩
  obtain ⟨hf, hg⟩ := h
  obtain ⟨i, hi, hne⟩ := first_off (f θ) (f θ + g θ + k)
  have k4 : (k : ℝ) ≤ 4 := by exact_mod_cast hk
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have i4 : (i : ℝ) ≤ 1 := by exact_mod_cast hi
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have l4 : ∀ {l : ℕ}, l ≤ 4 → (l : ℝ) ≤ 4 := fun h => by exact_mod_cast h
  refine viaTwo s (φ := fun τ => f τ + g τ + k) (ψ := fun τ => f τ + i) (η := fun _ => (i : ℝ) - k) (hf i (by omega)) hne ?_ (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (fun l hl => ⟨?_, ?_⟩) fun l hl => ⟨?_, ?_⟩
  · exact add_mem (add_mem (mem_K s hf.zero.1) (mem_K s hg.zero.1)) (natCast_mem K k)
  · exact (Kw.int S X (k := (i : ℤ) - k + l) (by rw [abs_le]; omega)).congr fun τ => by push_cast; ring
  · have := l4 hl; have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  · exact (hg l hl).congr fun τ => by ring
  · have := l4 hl; have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith

/-- a difference of two names: for x = u - v + k and a = u + i the partners are y = v + l, and b = k + l - i is an integer -/
theorem F5.sub (s : St θ K S X) (hf : F5 θ S X f) (hg : F5 θ S X g) (b1 : |f θ| ≤ 40) (b2 : |g θ| ≤ 40) (b3 : |f θ - g θ| ≤ 40) : ∃ S' X', Ex θ K 10 S X S' X' ∧ F5 θ S' X' fun τ => f τ - g τ := by
  rw [abs_le] at b1 b2 b3
  refine each (fun S X => F5 θ S X f ∧ F5 θ S X g) (fun hS hX h => ⟨h.1.mono hS hX, h.2.mono hS hX⟩) (fun k hk S X s h => ?_) s ⟨hf, hg⟩
  obtain ⟨hf, hg⟩ := h
  obtain ⟨i, hi, hne⟩ := first_off (f θ) (f θ - g θ + k)
  have k4 : (k : ℝ) ≤ 4 := by exact_mod_cast hk
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have i4 : (i : ℝ) ≤ 1 := by exact_mod_cast hi
  have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  have l4 : ∀ {l : ℕ}, l ≤ 4 → (l : ℝ) ≤ 4 := fun h => by exact_mod_cast h
  refine viaTwo s (φ := fun τ => f τ - g τ + k) (ψ := fun τ => f τ + i) (η := g) (hf i (by omega)) hne ?_ (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (fun l hl => ⟨hg l hl, ?_⟩) fun l hl => ⟨?_, ?_⟩
  · exact add_mem (sub_mem (mem_K s hf.zero.1) (mem_K s hg.zero.1)) (natCast_mem K k)
  · have := l4 hl; have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  · exact (Kw.int S X (k := (k : ℤ) + l - i) (by rw [abs_le]; omega)).congr fun τ => by push_cast; ring
  · have := l4 hl; have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith

/-- the columns s and s + 1 give s + 2, s + 3, s + 4, by the rule for the sum s + 0 with i = 0 -/
theorem ofPair (s : St θ K S X) (h0 : Kw θ S X f) (h1 : Kw θ S X fun τ => f τ + 1) (b1 : |f θ| ≤ 40) : ∃ S' X', Ex θ K 10 S X S' X' ∧ F5 θ S' X' f := by
  rw [abs_le] at b1
  refine each (fun S X => Kw θ S X f ∧ Kw θ S X fun τ => f τ + 1) (fun hS hX h => ⟨h.1.mono hS hX, h.2.mono hS hX⟩) (fun k hk S X s h => ?_) s ⟨h0, h1⟩
  obtain ⟨h0, h1⟩ := h
  rcases Nat.lt_or_ge k 2 with k2 | k2
  · refine ⟨S, X, (Ex.refl s).le (by omega), ?_⟩
    interval_cases k
    · exact h0.congr fun τ => by simp
    · exact h1.congr fun τ => by simp
  have k4 : (k : ℝ) ≤ 4 := by exact_mod_cast hk
  have k0 : (2 : ℝ) ≤ k := by exact_mod_cast k2
  have l4 : ∀ {l : ℕ}, l ≤ 4 → (l : ℝ) ≤ 4 := fun h => by exact_mod_cast h
  refine viaTwo s (φ := fun τ => f τ + k) (ψ := f) (η := fun _ => -(k : ℝ)) h0 ?_ ?_ (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (fun l hl => ⟨?_, ?_⟩) fun l hl => ⟨?_, ?_⟩
  · exact le_trans (by linarith) (le_abs_self _)
  · exact add_mem (mem_K s h0.1) (natCast_mem K k)
  · exact (Kw.int S X (k := -(k : ℤ) + l) (by rw [abs_le]; omega)).congr fun τ => by push_cast; ring
  · have := l4 hl; have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  · exact (Kw.int S X (k := (l : ℤ)) (by rw [abs_le]; omega)).congr fun τ => by push_cast; ring
  · have := l4 hl; have l0 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith

/-! ## 3. New columns and squares -/

/-- the caps for a new column R, or no cap if R is an integer -/
theorem newptb {R : ℝ} (h1 : 14 / 5 ≤ R) (h2 : R ≤ 40) {X : List ℝ} (m0 : R ∈ Bs X) (m1 : R + 1 ∈ Bs X) :
    ∃ T : List Ell, T.length ≤ 3 ∧ (∀ w ∈ T, OKb w (Bs X)) ∧ ∀ (A : Set ℝ) (a : ℝ → ℝ × ℝ), Hyp T (Bs X) A a → ∃ r, a R = pt r ∧ a (R + 1) = pt (r + 1) := by
  by_cases hs : ∃ n : ℤ, R = n
  · obtain ⟨n, rfl⟩ := hs
    refine ⟨[], by simp, by simp, fun A a H => ⟨n, H.2.2.1 n (H.1 m0), ?_⟩⟩
    have := H.2.2.1 (n + 1) (by push_cast; exact H.1 m1)
    push_cast at this; exact this
  have mi : ∀ j : ℤ, |j| ≤ 60 → (j : ℝ) ∈ Bs X := fun j h => Bs_int X h
  have ex : ∀ j : ℕ, j < 3 → ∃ w, OKb w (Bs X) ∧ ∀ (A : Set ℝ) (a : ℝ → ℝ × ℝ), Bs X ⊆ A → LocW A a w →
      ((a (R + 1)).1 - (a (j - 1)).1) * ((a R).2 - (a j).2) = ((a (R + 1)).2 - (a (j - 1)).2) * ((a R).1 - (a j).1) := fun j hj => by
    have j2 : (j : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 hj
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
    refine chordb (x := (j : ℝ) - 1) (y := R + 1) (u := (j : ℝ)) (v := R) (by ring) ?_ ?_ ?_ ?_ ?_ ?_ ?_ m1 ?_ m0
    · rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    · rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> linarith
    · have := mi ((j : ℤ) - 1) (by rw [abs_le]; omega); push_cast at this; exact this
    · have := mi (j : ℤ) (by rw [abs_le]; omega); push_cast at this; exact this
  obtain ⟨w0, o0, p0⟩ := ex 0 (by omega); obtain ⟨w1, o1, p1⟩ := ex 1 (by omega); obtain ⟨w2, o2, p2⟩ := ex 2 (by omega)
  refine ⟨[w0, w1, w2], by simp, fun w hw => ?_, fun A a H => ⟨(a R).1, lemC fun j hj => ?_⟩⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    exacts [o0, o1, o2]
  · have q0 := p0 A a H.1 (H.2.2.2 _ (by simp)); have q1 := p1 A a H.1 (H.2.2.2 _ (by simp)); have q2 := p2 A a H.1 (H.2.2.2 _ (by simp))
    have z0 := H.2.2.1 (-1) (H.1 (mi _ (by norm_num))); have z1 := H.2.2.1 0 (H.1 (mi _ (by norm_num))); have z2 := H.2.2.1 1 (H.1 (mi _ (by norm_num))); have z3 := H.2.2.1 2 (H.1 (mi _ (by norm_num)))
    push_cast at q0 q1 q2 z0 z1 z2 z3
    rcases hj with rfl | rfl | rfl
    · rw [zero_sub, z0, z1] at q0; rw [zero_sub]; exact q0
    · rw [sub_self, z1, z2] at q1; rw [sub_self]; exact q1
    · rw [show (2 : ℝ) - 1 = 1 by norm_num, z2, z3] at q2; rw [show (2 : ℝ) - 1 = 1 by norm_num]; exact q2

theorem sqcb {P : ℝ} (h1 : 14 / 5 ≤ P) (h2 : P ≤ 16 / 5) {X : List ℝ} (m1 : P ^ 2 / 2 + 1 ∈ Bs X) (m2 : P + 1 ∈ Bs X) (m3 : -P + 1 ∈ Bs X) : OKb (sqc P) (Bs X) := by
  have p2 : P ^ 2 ≤ 256 / 25 := by nlinarith
  have p2' : 196 / 25 ≤ P ^ 2 := by nlinarith
  have h0 : 0 < P * (P ^ 2 - 4) := mul_pos (by linarith) (by linarith)
  have hb : P * (P ^ 2 - 4) ≤ 20 := by nlinarith
  have hb' : 48 / 5 ≤ P * (P ^ 2 - 4) := by nlinarith
  have la : 12 / 5 ≤ 48 / (P * (P ^ 2 - 4)) := by rw [le_div_iff₀ h0]; linarith
  have la' : 48 / (P * (P ^ 2 - 4)) ≤ 5 := by rw [div_le_iff₀ h0]; linarith
  have hn : 0 < (sqc P).F (60 : ℤ) 0 := by
    rw [sqc_F]; push_cast
    have : 2000 ≤ (60 - P ^ 2 / 4) ^ 2 - (P ^ 2 / 4 + 1) ^ 2 := by nlinarith
    nlinarith
  have r0 : (P ^ 2 / 4 + 1) ^ 2 ≤ 16 := by nlinarith
  have r1 : 0 ≤ (P ^ 2 / 4 + 1) ^ 2 := sq_nonneg _
  refine ⟨sqc_ok (by linarith) hn (by rintro _ (rfl | rfl | rfl | rfl | rfl); exacts [by have := Bs_int X (k := -1) (by norm_num); push_cast at this; exact this, m1, m2, m3, Bs_int X (by norm_num)]), ?_, ?_⟩
  · simp only [sqc, div_one]; push_cast; nlinarith
  · simp only [sqc]
    generalize 48 / (P * (P ^ 2 - 4)) = q at la la'
    have a : (q * (P ^ 2 / 4 + 1) ^ 2 + 25) / q ≤ 100 := by rw [div_le_iff₀ (by linarith)]; nlinarith
    have a' : (25 + q * (P ^ 2 / 4 + 1) ^ 2) / q ≤ 100 := by rw [div_le_iff₀ (by linarith)]; nlinarith
    push_cast; first | linarith | nlinarith

/-- the square cap for p between 14/5 and 16/5, and the three caps for p²/2 if this number is not an integer; the columns p²/2 and p²/2 + 1 get their values at the same time -/
theorem squarePair (s : St θ K S X) (h1 : 14 / 5 ≤ f θ) (h2 : f θ ≤ 16 / 5) (hp : Kw θ S X fun τ => f τ + 1) (hm : Kw θ S X fun τ => -f τ + 1) :
    ∃ S' X', Ex θ K 4 S X S' X' ∧ Kw θ S' X' (fun τ => f τ ^ 2 / 2) ∧ Kw θ S' X' fun τ => f τ ^ 2 / 2 + 1 := by
  have p2 : f θ ^ 2 ≤ 256 / 25 := by nlinarith
  have p2' : 196 / 25 ≤ f θ ^ 2 := by nlinarith
  let X' := X ++ [f θ ^ 2 / 2, f θ ^ 2 / 2 + 1]
  have sX : X ⊆ X' := List.subset_append_left _ _
  have m0 : f θ ^ 2 / 2 ∈ Bs X' := Or.inl (by simp [X'])
  have m1 : f θ ^ 2 / 2 + 1 ∈ Bs X' := Or.inl (by simp [X'])
  obtain ⟨T, T3, Tok, Tr⟩ := newptb (R := f θ ^ 2 / 2) (by linarith) (by linarith) m0 m1
  have o := sqcb h1 h2 m1 (Bs_mono sX hp.1) (Bs_mono sX hm.1)
  let S' := S ++ sqc (f θ) :: T
  have sS : S ⊆ S' := List.subset_append_left _ _
  have sT : T ⊆ S' := fun w hw => by simp [S', hw]
  have vals : ∀ (A : Set ℝ) (a : ℝ → ℝ × ℝ) (τ : ι → ℝ), Hyp S' (Bs X') A a → (∀ i, a (θ i) = pt (τ i) ∧ a (θ i + 1) = pt (τ i + 1)) → a (f θ ^ 2 / 2) = pt (f τ ^ 2 / 2) ∧ a (f θ ^ 2 / 2 + 1) = pt (f τ ^ 2 / 2 + 1) := fun A a τ H g₀ => by
    have H' : Hyp S (Bs X) A a := H.mono sS (Bs_mono sX)
    obtain ⟨r, r0, r1⟩ := Tr A a (H.mono sT subset_rfl)
    have mm : (-1 : ℝ) ∈ A := H.1 (by have := Bs_int X' (k := -1) (by norm_num); push_cast at this; exact this)
    have am := H.2.2.1 (-1) (by push_cast; exact mm)
    push_cast at am
    have ne : r + 1 ≠ -1 := fun e => by
      have bad := H.2.1.1 (H.1 m1) mm (by rw [r1, e, am])
      nlinarith
    have q := sqc_relW (P := f θ) (by linarith) (A := A) (a := a) (p := f τ) (r := r) (by rintro _ (rfl | rfl | rfl | rfl); exacts [mm, H.1 m1, H'.1 hp.1, H'.1 hm.1]) (H.2.2.2 _ (by simp [S'])) am r1 (hp.2 A a τ H' g₀) (hm.2 A a τ H' g₀) ne
    rw [← q]; exact ⟨r0, r1⟩
  have e0 : EvM θ S' X' fun τ => f τ ^ 2 / 2 := fun A a τ H g₀ => (vals A a τ H g₀).1
  have e1 : EvM θ S' X' fun τ => f τ ^ 2 / 2 + 1 := fun A a τ H g₀ => (vals A a τ H g₀).2
  have fK : f θ ∈ K := by have := sub_mem (mem_K s hp.1) (one_mem K); simpa using this
  have rK : f θ ^ 2 / 2 ∈ K := div_mem (pow_mem fK 2) (ofNat_mem K 2)
  refine ⟨S', X', ⟨⟨fun w hw => ?_, fun x hx => ?_, fun i => ⟨sX (s.base i).1, sX (s.base i).2⟩⟩, sS, sX, by simp only [S', List.length_append, List.length_cons]; omega, by simp [X']⟩, ⟨m0, e0⟩, ⟨m1, e1⟩⟩
  · rcases List.mem_append.1 hw with hw | hw
    · exact (s.ok w hw).mono (Bs_mono sX)
    · rcases List.mem_cons.1 hw with rfl | hw
      · exact o
      · exact Tok w hw
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨c1, c2, f, c3, c4⟩ := s.col x hx
      exact ⟨c1, c2, f, c3, c4.mono sS sX⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨by rw [abs_le]; constructor <;> linarith, rK, _, rfl, e0⟩
      · exact ⟨by rw [abs_le]; constructor <;> linarith, add_mem rK (one_mem K), _, rfl, e1⟩

/-! ## 4. The rules with their costs -/

theorem Gt.base (i : ι) (h : |θ i| ≤ 40) : Gt θ K 10 fun τ => τ i := fun _ _ s =>
  ofPair s ⟨Or.inl (s.base i).1, fun _ _ _ _ g₀ => (g₀ i).1⟩ ⟨Or.inl (s.base i).2, fun _ _ _ _ g₀ => (g₀ i).2⟩ h

theorem Gt.add (hf : Gt θ K c f) (hg : Gt θ K c' g) (b1 : |f θ| ≤ 40) (b2 : |g θ| ≤ 40) (b3 : |f θ + g θ| ≤ 40) : Gt θ K (c + c' + 10) fun τ => f τ + g τ := fun S X s => by
  obtain ⟨S1, X1, e1, k1⟩ := hf S X s
  obtain ⟨S2, X2, e2, k2⟩ := hg S1 X1 e1.st
  obtain ⟨S3, X3, e3, k3⟩ := F5.add e2.st (k1.mono e2.sS e2.sX) k2 b1 b2 b3
  exact ⟨S3, X3, (e1.trans e2).trans e3, k3⟩

theorem Gt.sub (hf : Gt θ K c f) (hg : Gt θ K c' g) (b1 : |f θ| ≤ 40) (b2 : |g θ| ≤ 40) (b3 : |f θ - g θ| ≤ 40) : Gt θ K (c + c' + 10) fun τ => f τ - g τ := fun S X s => by
  obtain ⟨S1, X1, e1, k1⟩ := hf S X s
  obtain ⟨S2, X2, e2, k2⟩ := hg S1 X1 e1.st
  obtain ⟨S3, X3, e3, k3⟩ := F5.sub e2.st (k1.mono e2.sS e2.sX) k2 b1 b2 b3
  exact ⟨S3, X3, (e1.trans e2).trans e3, k3⟩

/-- the square cap for p = f(θ) needs the names p and -p = 0 - p -/
theorem Gt.half (hf : Gt θ K c f) (h1 : 14 / 5 ≤ f θ) (h2 : f θ ≤ 16 / 5) : Gt θ K (c + 24) fun τ => f τ ^ 2 / 2 := fun S X s => by
  have b : |f θ| ≤ 40 := by rw [abs_le]; constructor <;> linarith
  have p2 : f θ ^ 2 ≤ 256 / 25 := by nlinarith
  obtain ⟨S1, X1, e1, k1⟩ := hf S X s
  obtain ⟨S0, X0, e0, k0⟩ := Gt.int (k := 0) (by norm_num) S1 X1 e1.st
  obtain ⟨S2, X2, e2, k2⟩ := F5.sub e0.st k0 (k1.mono e0.sS e0.sX) (by simp) b (by simpa using b)
  have k2' : F5 θ S2 X2 fun τ => -f τ := k2.congr fun τ => by simp
  have k1' := (k1.mono e0.sS e0.sX).mono e2.sS e2.sX
  obtain ⟨S3, X3, e3, k3, k4⟩ := squarePair e2.st h1 h2 ((k1' 1 (by omega)).congr fun τ => by simp) ((k2' 1 (by omega)).congr fun τ => by simp)
  obtain ⟨S4, X4, e4, k5⟩ := ofPair e3.st k3 k4 (by rw [abs_le]; constructor <;> nlinarith)
  exact ⟨S4, X4, (((e1.trans e0).trans e2).trans e3).trans e4, k5⟩

/-- F² = 2(H(p) - 3p) + 9 for p = 3 + F, |F| ≤ 1/5 -/
theorem Gt.sq (hf : Gt θ K c fun τ => 3 + f τ) (h : |f θ| ≤ 1 / 5) : Gt θ K (8 * c + 200) fun τ => f τ ^ 2 := by
  rw [abs_le] at h
  have f2 : f θ ^ 2 ≤ 1 / 25 := by nlinarith
  have f0 : 0 ≤ f θ ^ 2 := sq_nonneg _
  have H := hf.half (by linarith) (by linarith)
  have d := hf.add hf (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
  have t := d.add hf (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> linarith)
  have m := H.sub t (by rw [abs_le]; constructor <;> nlinarith) (by rw [abs_le]; constructor <;> linarith) (by rw [abs_le]; constructor <;> nlinarith)
  have m2 := m.add m (by rw [abs_le]; constructor <;> nlinarith) (by rw [abs_le]; constructor <;> nlinarith) (by rw [abs_le]; constructor <;> nlinarith)
  have r := m2.add (Gt.int (k := 9) (by norm_num)) (by rw [abs_le]; constructor <;> nlinarith) (by norm_num) (by push_cast; rw [abs_le]; constructor <;> nlinarith)
  exact (r.congr fun τ => by push_cast; ring).le (by omega)

/-- finitely many names, one after the other -/
theorem gets (L : List ((ι → ℝ) → ℝ)) (h : ∀ f ∈ L, Gt θ K c f) (s : St θ K S X) : ∃ S' X', Ex θ K (c * L.length) S X S' X' ∧ ∀ f ∈ L, Kw θ S' X' f := by
  induction L generalizing S X with
  | nil => exact ⟨S, X, Ex.refl s, by simp⟩
  | cons f L ih =>
    obtain ⟨S1, X1, e1, k1⟩ := h f (by simp) S X s
    obtain ⟨S2, X2, e2, k2⟩ := ih (fun g hg => h g (by simp [hg])) e1.st
    refine ⟨S2, X2, (e1.trans e2).le (by rw [List.length_cons, Nat.mul_succ]; omega), fun g hg => ?_⟩
    rcases List.mem_cons.1 hg with rfl | hg
    · exact k1.zero.mono e2.sS e2.sX
    · exact k2 g hg

end

end PT4.OneSol
