/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.LocalSystems.SquareForm

/-! # Names, their columns, and the equations that the chords force

HAND PROOF. Names: the unknowns z of the system, a number κ = 1/J, -p_a for a in S, (j+1)κ for j < J - 1, κ + m p_a for m ≤ K, and the partial sums κ + ε₁z₁ + ... + ε_j z_j of each linear equation. The number J ≥ 2 is chosen such that no name has an integer as its number.
Each name i has the two columns i° = s_i + t_i and i° + 1. Names with one group have the same integer t; the groups are far apart. The integers in a window around the columns are used too. Let points α_c over a ring A be given such that integer columns are good with their number, good columns with different numbers have values whose difference is a unit,
and α_{c₂} - α_{c₁} and α_{c₄} - α_{c₃} are parallel for four columns with c₁ + c₂ = c₃ + c₄ for which the equation holds for the values at all solutions.
(1) The pairs {j-1, s+1}, {j, s} for three consecutive integers j < s make the columns s, s+1 of an unknown and of κ good, with values s', s'+1: the determinant is a polynomial in j of degree 2 that is 0 at three consecutive integers.
(2) If α_c is on two lines with the directions (1, y₁'+y₂') and (1, z₁'+z₂') through good points with values y', z', where y₁'+y₂'-y' = z₁'+z₂'-z' = t and y'-z' is a unit, then α_c = (t, t²). So the columns of the other names are good, by induction along the list, and the value is given by the same expression.
(3) The pair {(J-1)κ, κ} with two integers gives Jκ' = 1, and the pair {last partial sum, integer}, {κ, integer} gives the linear equation.

FIDELITY. This is the printed construction, with these small changes: the partial sums run to the end of the equation, and κ + 0 occurs as the first name of each list. The columns are not translated afterwards; they are chosen large. -/

open PT4.LocSch PT4.LocSco

namespace PT4.LocSys

/-! ## 1. Algebra -/

section
variable {A : Type} [CommRing A] [Algebra ℝ A]

/-- the vectors a - b and c - d are parallel -/
def Crs (a b c d : A × A) : Prop := (b.1 - a.1) * (d.2 - c.2) = (b.2 - a.2) * (d.1 - c.1)

theorem int_unit (n : ℤ) (h : n ≠ 0) : IsUnit (n : A) := by
  have := (isUnit_iff_ne_zero.2 (show (n : ℝ) ≠ 0 by exact_mod_cast h)).map (algebraMap ℝ A); rwa [map_intCast] at this

theorem crs_new {x y : A × A} (n : A) (h : ∀ j : ℕ, j < 3 → Crs (A := A) (n + (j : A), (n + (j : A)) ^ 2) y (n + (j : A) + 1, (n + (j : A) + 1) ^ 2) x) : x = (x.1, x.1 ^ 2) ∧ y = (x.1 + 1, (x.1 + 1) ^ 2) := by
  have u2 : IsUnit (2 : A) := by have := int_unit (A := A) 2 (by norm_num); exact_mod_cast this
  obtain ⟨a, b⟩ := x; obtain ⟨a₁, b₁⟩ := y
  have h0 := h 0 (by norm_num); have h1 := h 1 (by norm_num); have h2 := h 2 (by norm_num)
  simp only [Crs, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at h0 h1 h2
  have e1 : a₁ = a + 1 := by
    refine sub_eq_zero.1 (u2.mul_left_cancel (a := (2 : A)) ?_)
    linear_combination -(h0 - 2 * h1 + h2)
  subst e1
  have e2 : b₁ = b + 2 * a + 1 := by linear_combination h1 - h0
  subst e2
  have e3 : b = a ^ 2 := u2.mul_left_cancel (by linear_combination h0)
  subst e3
  exact ⟨rfl, Prod.ext rfl (by simp only; ring)⟩

theorem crs_line {x : A × A} {y a b : A} (u : IsUnit (a - b)) (h : Crs x (y, y ^ 2) (a, a ^ 2) (b, b ^ 2)) : x.2 - y ^ 2 = (x.1 - y) * (a + b) := by
  simp only [Crs] at h
  exact u.mul_left_cancel (by linear_combination -h)

theorem crs_two {x : A × A} {t y z a b a' b' : A} (uy : IsUnit (y - z)) (u : IsUnit (a - b)) (u' : IsUnit (a' - b')) (h : Crs x (y, y ^ 2) (a, a ^ 2) (b, b ^ 2)) (h' : Crs x (z, z ^ 2) (a', a' ^ 2) (b', b' ^ 2))
    (e : t + y = a + b) (e' : t + z = a' + b') : x = (t, t ^ 2) := by
  have k := crs_line u h; have k' := crs_line u' h'
  rw [← e] at k; rw [← e'] at k'
  have x1 : x.1 = t := uy.mul_left_cancel (by linear_combination k' - k)
  exact Prod.ext x1 (by rw [x1] at k; simp only; linear_combination k)

theorem crs_sum {x y a b : A} (u : IsUnit (a - b)) (u' : IsUnit (x - y)) (h : Crs (x, x ^ 2) (y, y ^ 2) (a, a ^ 2) (b, b ^ 2)) : x + y = a + b := by
  have k := crs_line u h
  exact u'.mul_left_cancel (by simp only at k; linear_combination k)

end

/-! ## 2. Lists of signed unknowns -/

/-- the sign -/
def sg {A : Type} [CommRing A] (b : Bool) : A := if b then 1 else -1

/-- the value of a list of signed unknowns -/
def ls {A : Type} [CommRing A] {U : Type} (l : List (Bool × U)) (z : U → A) : A := (l.map fun q => sg q.1 * z q.2).sum

theorem ls_append {A : Type} [CommRing A] {U : Type} (l l' : List (Bool × U)) (z : U → A) : ls (l ++ l') z = ls l z + ls l' z := by simp [ls]

/-- a linear form with integer coefficients is the value of a list -/
theorem exists_ls {U : Type} [Fintype U] (c : U → ℤ) : ∃ l : List (Bool × U), ∀ {A : Type} [CommRing A] (z : U → A), ls l z = ∑ u, (c u : A) * z u := by
  classical
  suffices H : ∀ s : Finset U, ∃ l : List (Bool × U), ∀ {A : Type} [CommRing A] (z : U → A), ls l z = ∑ u ∈ s, (c u : A) * z u from H Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨[], fun z => by simp [ls]⟩
  | insert u s hu ih =>
    obtain ⟨l, hl⟩ := ih
    refine ⟨List.replicate (c u).natAbs (decide (0 ≤ c u), u) ++ l, fun {A} _ z => ?_⟩
    rw [ls_append, hl, Finset.sum_insert hu]
    congr 1
    simp only [ls, List.map_replicate, List.sum_replicate, nsmul_eq_mul]
    rcases le_or_gt 0 (c u) with h | h
    · have : ((c u).natAbs : A) = (c u : A) := by rw [← Int.cast_natCast, Int.natAbs_of_nonneg h]
      simp [sg, h, this]
    · have : ((c u).natAbs : A) = -(c u : A) := by rw [← Int.cast_natCast, ← Int.cast_neg]; congr 1; omega
      simp [sg, not_le.2 h, this]

/-! ## 3. Names -/

section
variable {I K : Type} (G : NSys I K) (J Kn : ℕ)

/-- the unknowns -/
abbrev Zt : Type := I ⊕ {a // a ∈ G.S}

variable (l : K → List (Bool × Zt G))

/-- the names -/
inductive Nm
  | z (i : Zt G)
  | kap
  | neg (a : {a // a ∈ G.S})
  | kj (j : Fin (J - 1))
  | kp (a : I) (m : Fin (Kn + 1))
  | ps (e : K) (j : Fin ((l e).length + 1))

instance [Finite I] [Finite K] : Finite (Nm G J Kn l) := by
  let f : Nm G J Kn l → (Zt G ⊕ Unit) ⊕ {a // a ∈ G.S} ⊕ Fin (J - 1) ⊕ (I × Fin (Kn + 1)) ⊕ (Σ e : K, Fin ((l e).length + 1)) := fun x => match x with
    | .z i => .inl (.inl i)
    | .kap => .inl (.inr ())
    | .neg a => .inr (.inl a)
    | .kj j => .inr (.inr (.inl j))
    | .kp a m => .inr (.inr (.inr (.inl (a, m))))
    | .ps e j => .inr (.inr (.inr (.inr ⟨e, j⟩)))
  refine Finite.of_injective f fun x y h => ?_
  cases x <;> cases y <;> simp_all [f]

variable {G J Kn l}

/-- the value of a name -/
def nv {A : Type} [CommRing A] (k : A) (z : Zt G → A) : Nm G J Kn l → A
  | .z i => z i
  | .kap => k
  | .neg a => -z (.inl a.1)
  | .kj j => ((j : ℕ) + 1) * k
  | .kp a m => k + (m : ℕ) * z (.inl a)
  | .ps e j => k + ls ((l e).take j) z

/-- the columns: two for each name, and the integers -/
abbrev Cl' (G : NSys I K) (J Kn : ℕ) (l : K → List (Bool × Zt G)) : Type := Nm G J Kn l × ℕ ⊕ ℤ

/-- the value of a column -/
def cv {A : Type} [CommRing A] (t : Nm G J Kn l → ℤ) (k : A) (z : Zt G → A) : Cl' G J Kn l → A
  | .inl (i, e) => nv k z i + (t i : A) + (e : A)
  | .inr n => (n : A)

/-- a solution, with κ = 1/J -/
def Sol' (G : NSys I K) [Fintype I] (J : ℕ) {A : Type} [CommRing A] [Algebra ℝ A] (k : A) (z : Zt G → A) : Prop := k = algebraMap ℝ A (1 / J) ∧ G.Sol (fun a => z (.inl a)) fun a => z (.inr a)

/-- c₁ + c₂ = c₃ + c₄ holds for the values at each solution -/
def Snd [Fintype I] (t : Nm G J Kn l → ℤ) (c₁ c₂ c₃ c₄ : Cl' G J Kn l) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℝ A] (k : A) (z : Zt G → A), Sol' G J k z → cv t k z c₁ + cv t k z c₂ = cv t k z c₃ + cv t k z c₄

/-- the columns that are used: the second number is 0 or 1, and the integers are between W.1 and W.2 -/
def Val (W : ℤ × ℤ) : Cl' G J Kn l → Prop
  | .inl (_, e) => e ≤ 1
  | .inr n => W.1 ≤ n ∧ n ≤ W.2

end

/-! ## 4. The choice of the integers -/

/-- the numbers of the names and the integers t: no number of a column of a name is an integer, different columns have different numbers, all columns are between T and T + M, and there is room -/
structure Pos {N : Type} (s : N → ℝ) (t : N → ℤ) (T M : ℤ) (W : ℤ × ℤ) : Prop where
  ni : ∀ i, NI (s i)
  inj : ∀ i j, i ≠ j → ∀ e e' : ℕ, e ≤ 1 → e' ≤ 1 → s i + t i + e ≠ s j + t j + e'
  lo : ∀ i, (T : ℝ) + 1 < s i + t i
  hi : ∀ i, s i + t i + 1 < T + M
  lt : ∀ i, T < t i
  ht : ∀ i, t i < T + M
  room : 5 * M + 10 ≤ T
  M0 : 0 < M
  W0 : W.1 ≤ T - 2 * M
  W1 : T + 3 * M ≤ W.2

section
variable {I K : Type} [Fintype I] {G : NSys I K} {J Kn : ℕ} {l : K → List (Bool × Zt G)}
variable {A : Type} [CommRing A] [Algebra ℝ A]

/-- the number of a column -/
noncomputable abbrev rc (t : Nm G J Kn l → ℤ) (ζ : Zt G → ℝ) : Cl' G J Kn l → ℝ := cv t (1 / J : ℝ) ζ

/-- the hypotheses on the points: integer columns are good with their number, values of good columns with different numbers differ by a unit, and the chords for all equations that hold at the solutions -/
structure Reg (t : Nm G J Kn l → ℤ) (ζ : Zt G → ℝ) (W : ℤ × ℤ) (α : ℝ → A × A) : Prop where
  int : ∀ n : ℤ, W.1 ≤ n → n ≤ W.2 → α n = ((n : A), (n : A) ^ 2)
  un : ∀ c c' : Cl' G J Kn l, Val W c → Val W c' → rc t ζ c ≠ rc t ζ c' → ∀ y y' : A, α (rc t ζ c) = (y, y ^ 2) → α (rc t ζ c') = (y', y' ^ 2) → IsUnit (y - y')
  crs : ∀ c₁ c₂ c₃ c₄ : Cl' G J Kn l, Val W c₁ → Val W c₂ → Val W c₃ → Val W c₄ → rc t ζ c₁ + rc t ζ c₂ = rc t ζ c₃ + rc t ζ c₄ → rc t ζ c₁ ≠ rc t ζ c₂ → rc t ζ c₁ ≠ rc t ζ c₃ → rc t ζ c₁ ≠ rc t ζ c₄ → rc t ζ c₃ ≠ rc t ζ c₄ →
    Snd t c₁ c₂ c₃ c₄ → Crs (α (rc t ζ c₁)) (α (rc t ζ c₂)) (α (rc t ζ c₃)) (α (rc t ζ c₄))

variable {t : Nm G J Kn l → ℤ} {ζ : Zt G → ℝ} {T M : ℤ} {W : ℤ × ℤ} {α : ℝ → A × A}

/-- the column c is good with the value of its expression -/
def Gd (t : Nm G J Kn l → ℤ) (ζ : Zt G → ℝ) (α : ℝ → A × A) (k : A) (z : Zt G → A) (c : Cl' G J Kn l) : Prop := α (rc t ζ c) = (cv t k z c, cv t k z c ^ 2)

theorem gd_int (H : Reg t ζ W α) (k : A) (z : Zt G → A) {n : ℤ} (h : Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr n)) : Gd t ζ α k z (.inr n) := H.int n h.1 h.2

/-- two chords make a column good -/
theorem gd_two (H : Reg t ζ W α) {k : A} {z : Zt G → A} {c₁ c₂ c₃ c₄ d₂ d₃ d₄ : Cl' G J Kn l} (v₁ : Val W c₁) (g₂ : Val W c₂ ∧ Gd t ζ α k z c₂) (g₃ : Val W c₃ ∧ Gd t ζ α k z c₃) (g₄ : Val W c₄ ∧ Gd t ζ α k z c₄)
    (h₂ : Val W d₂ ∧ Gd t ζ α k z d₂) (h₃ : Val W d₃ ∧ Gd t ζ α k z d₃) (h₄ : Val W d₄ ∧ Gd t ζ α k z d₄)
    (e : ∀ (A : Type) [CommRing A] (k : A) (z : Zt G → A), cv t k z c₁ + cv t k z c₂ = cv t k z c₃ + cv t k z c₄) (e' : ∀ (A : Type) [CommRing A] (k : A) (z : Zt G → A), cv t k z c₁ + cv t k z d₂ = cv t k z d₃ + cv t k z d₄)
    (n12 : rc t ζ c₁ ≠ rc t ζ c₂) (n13 : rc t ζ c₁ ≠ rc t ζ c₃) (n14 : rc t ζ c₁ ≠ rc t ζ c₄) (n34 : rc t ζ c₃ ≠ rc t ζ c₄)
    (m12 : rc t ζ c₁ ≠ rc t ζ d₂) (m13 : rc t ζ c₁ ≠ rc t ζ d₃) (m14 : rc t ζ c₁ ≠ rc t ζ d₄) (m34 : rc t ζ d₃ ≠ rc t ζ d₄) (n22 : rc t ζ c₂ ≠ rc t ζ d₂) : Gd t ζ α k z c₁ := by
  have q := H.crs c₁ c₂ c₃ c₄ v₁ g₂.1 g₃.1 g₄.1 (e ℝ _ _) n12 n13 n14 n34 fun A _ _ k z _ => e A k z
  have q' := H.crs c₁ d₂ d₃ d₄ v₁ h₂.1 h₃.1 h₄.1 (e' ℝ _ _) m12 m13 m14 m34 fun A _ _ k z _ => e' A k z
  rw [g₂.2, g₃.2, g₄.2] at q
  rw [h₂.2, h₃.2, h₄.2] at q'
  exact crs_two (H.un _ _ g₂.1 h₂.1 n22 _ _ g₂.2 h₂.2) (H.un _ _ g₃.1 g₄.1 n34 _ _ g₃.2 g₄.2) (H.un _ _ h₃.1 h₄.1 m34 _ _ h₃.2 h₄.2) q q' (e A k z) (e' A k z)

/-- both columns of a name are good -/
def Gn (t : Nm G J Kn l → ℤ) (ζ : Zt G → ℝ) (α : ℝ → A × A) (k : A) (z : Zt G → A) (i : Nm G J Kn l) : Prop := ∀ e : ℕ, e ≤ 1 → Gd t ζ α k z (.inl (i, e))

theorem nm_ne_int (P : Pos (nv (1 / J : ℝ) ζ) t T M W) (i : Nm G J Kn l) (e : ℕ) (n : ℤ) : rc t ζ (.inl (i, e)) ≠ rc t ζ (.inr n) := fun h => P.ni i (n - t i - e) (by
  have h : nv (1 / J : ℝ) ζ i + (t i : ℝ) + (e : ℝ) = n := h
  push_cast; linarith)

theorem nm_ne (P : Pos (nv (1 / J : ℝ) ζ) t T M W) {i j : Nm G J Kn l} (h : i ≠ j) {e e' : ℕ} (he : e ≤ 1) (he' : e' ≤ 1) : rc t ζ (.inl (i, e)) ≠ rc t ζ (.inl (j, e')) := P.inj i j h e e' he he'

theorem int_ne {m n : ℤ} (h : m ≠ n) : rc t ζ (.inr m) ≠ rc t ζ (.inr n) := fun e => h (by have e : (m : ℝ) = n := e; exact_mod_cast e)

/-- a sum of two names -/
theorem gn_add (P : Pos (nv (1 / J : ℝ) ζ) t T M W) (H : Reg t ζ W α) {k : A} {z : Zt G → A} {i u v : Nm G J Kn l} (iu : i ≠ u) (iv : i ≠ v) (uv : u ≠ v) (e : ∀ (A : Type) [CommRing A] (k : A) (z : Zt G → A), nv k z i = nv k z u + nv k z v)
    (gu : Gn t ζ α k z u) (gv : Gn t ζ α k z v) : Gn t ζ α k z i := by
  intro ε hε
  have a1 := P.lt i; have a2 := P.lt u; have a3 := P.lt v; have b1 := P.ht i; have b2 := P.ht u; have b3 := P.ht v; have c := P.room; have d := P.W1; have d0 := P.W0; have m0 := P.M0
  have V : ∀ δ : ℕ, δ ≤ 1 → Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr (t u + t v - t i + δ - ε)) := fun δ hδ => by constructor <;> omega
  exact gd_two H (c₂ := .inr (t u + t v - t i + (0 : ℕ) - ε)) (d₂ := .inr (t u + t v - t i + (1 : ℕ) - ε)) (c₃ := .inl (u, 0)) (d₃ := .inl (u, 0)) (c₄ := .inl (v, 0)) (d₄ := .inl (v, 1)) hε ⟨V 0 (by norm_num), gd_int H _ _ (V 0 (by norm_num))⟩
    ⟨Nat.zero_le _, gu 0 (Nat.zero_le _)⟩ ⟨Nat.zero_le _, gv 0 (Nat.zero_le _)⟩ ⟨V 1 le_rfl, gd_int H _ _ (V 1 le_rfl)⟩ ⟨Nat.zero_le _, gu 0 (Nat.zero_le _)⟩ ⟨le_rfl, gv 1 le_rfl⟩
    (fun A _ k z => by simp only [cv, e A k z]; push_cast; ring) (fun A _ k z => by simp only [cv, e A k z]; push_cast; ring)
    (nm_ne_int P _ _ _) (nm_ne P iu hε (Nat.zero_le _)) (nm_ne P iv hε (Nat.zero_le _)) (nm_ne P uv (Nat.zero_le _) (Nat.zero_le _))
    (nm_ne_int P _ _ _) (nm_ne P iu hε (Nat.zero_le _)) (nm_ne P iv hε le_rfl) (nm_ne P uv (Nat.zero_le _) le_rfl) (int_ne (by push_cast; omega))

/-- a difference of two names -/
theorem gn_sub (P : Pos (nv (1 / J : ℝ) ζ) t T M W) (H : Reg t ζ W α) {k : A} {z : Zt G → A} {i u v : Nm G J Kn l} (iu : i ≠ u) (iv : i ≠ v) (uv : u ≠ v) (e : ∀ (A : Type) [CommRing A] (k : A) (z : Zt G → A), nv k z i = nv k z u - nv k z v)
    (gu : Gn t ζ α k z u) (gv : Gn t ζ α k z v) : Gn t ζ α k z i := by
  intro ε hε
  have a1 := P.lt i; have a2 := P.lt u; have a3 := P.lt v; have b1 := P.ht i; have b2 := P.ht u; have b3 := P.ht v; have c := P.room; have d := P.W1; have d0 := P.W0; have m0 := P.M0
  have V : ∀ δ : ℕ, δ ≤ 1 → Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr (t i + t v - t u + δ + ε)) := fun δ hδ => by constructor <;> omega
  exact gd_two H (c₄ := .inr (t i + t v - t u + (0 : ℕ) + ε)) (d₄ := .inr (t i + t v - t u + (1 : ℕ) + ε)) (c₃ := .inl (u, 0)) (d₃ := .inl (u, 0)) (c₂ := .inl (v, 0)) (d₂ := .inl (v, 1)) hε
    ⟨Nat.zero_le _, gv 0 (Nat.zero_le _)⟩ ⟨Nat.zero_le _, gu 0 (Nat.zero_le _)⟩ ⟨V 0 (by norm_num), gd_int H _ _ (V 0 (by norm_num))⟩ ⟨le_rfl, gv 1 le_rfl⟩ ⟨Nat.zero_le _, gu 0 (Nat.zero_le _)⟩ ⟨V 1 le_rfl, gd_int H _ _ (V 1 le_rfl)⟩
    (fun A _ k z => by simp only [cv, e A k z]; push_cast; ring) (fun A _ k z => by simp only [cv, e A k z]; push_cast; ring)
    (nm_ne P iv hε (Nat.zero_le _)) (nm_ne P iu hε (Nat.zero_le _)) (nm_ne_int P _ _ _) (nm_ne_int P _ _ _)
    (nm_ne P iv hε le_rfl) (nm_ne P iu hε (Nat.zero_le _)) (nm_ne_int P _ _ _) (nm_ne_int P _ _ _) (fun h => by
      have h : nv (1 / J : ℝ) ζ v + (t v : ℝ) + ((0 : ℕ) : ℝ) = nv (1 / J : ℝ) ζ v + (t v : ℝ) + ((1 : ℕ) : ℝ) := h
      push_cast at h; linarith)

/-- a copy of a name -/
theorem gn_copy (P : Pos (nv (1 / J : ℝ) ζ) t T M W) (H : Reg t ζ W α) {k : A} {z : Zt G → A} {i u : Nm G J Kn l} (iu : i ≠ u) (e : ∀ (A : Type) [CommRing A] (k : A) (z : Zt G → A), nv k z i = nv k z u) (gu : Gn t ζ α k z u) : Gn t ζ α k z i := by
  intro ε hε
  have a1 := P.lt i; have a2 := P.lt u; have b1 := P.ht i; have b2 := P.ht u; have c := P.room; have d := P.W1; have d0 := P.W0; have m0 := P.M0
  have V : ∀ δ : ℕ, δ ≤ 1 → Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr (t u + T - t i + δ - ε)) := fun δ hδ => by constructor <;> omega
  have V' : ∀ δ : ℕ, δ ≤ 1 → Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr (T + δ)) := fun δ hδ => by constructor <;> omega
  exact gd_two H (c₂ := .inr (t u + T - t i + (0 : ℕ) - ε)) (d₂ := .inr (t u + T - t i + (1 : ℕ) - ε)) (c₃ := .inl (u, 0)) (d₃ := .inl (u, 0)) (c₄ := .inr (T + (0 : ℕ))) (d₄ := .inr (T + (1 : ℕ))) hε ⟨V 0 (by norm_num), gd_int H _ _ (V 0 (by norm_num))⟩
    ⟨Nat.zero_le _, gu 0 (Nat.zero_le _)⟩ ⟨V' 0 (by norm_num), gd_int H _ _ (V' 0 (by norm_num))⟩ ⟨V 1 le_rfl, gd_int H _ _ (V 1 le_rfl)⟩ ⟨Nat.zero_le _, gu 0 (Nat.zero_le _)⟩ ⟨V' 1 le_rfl, gd_int H _ _ (V' 1 le_rfl)⟩
    (fun A _ k z => by simp only [cv, e A k z]; push_cast; ring) (fun A _ k z => by simp only [cv, e A k z]; push_cast; ring)
    (nm_ne_int P _ _ _) (nm_ne P iu hε (Nat.zero_le _)) (nm_ne_int P _ _ _) (nm_ne_int P _ _ _)
    (nm_ne_int P _ _ _) (nm_ne P iu hε (Nat.zero_le _)) (nm_ne_int P _ _ _) (nm_ne_int P _ _ _) (int_ne (by push_cast; omega))

/-- the negative of a name -/
theorem gn_neg (P : Pos (nv (1 / J : ℝ) ζ) t T M W) (H : Reg t ζ W α) {k : A} {z : Zt G → A} {i v : Nm G J Kn l} (iv : i ≠ v) (e : ∀ (A : Type) [CommRing A] (k : A) (z : Zt G → A), nv k z i = -nv k z v) (gv : Gn t ζ α k z v) : Gn t ζ α k z i := by
  intro ε hε
  have a1 := P.lt i; have a3 := P.lt v; have b1 := P.ht i; have b3 := P.ht v; have c := P.room; have d := P.W1; have d0 := P.W0; have m0 := P.M0
  have V : ∀ δ : ℕ, δ ≤ 1 → Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr (t i + t v - T + δ + ε)) := fun δ hδ => by constructor <;> omega
  have V' : Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr T) := by constructor <;> omega
  exact gd_two H (c₄ := .inr (t i + t v - T + (0 : ℕ) + ε)) (d₄ := .inr (t i + t v - T + (1 : ℕ) + ε)) (c₃ := .inr T) (d₃ := .inr T) (c₂ := .inl (v, 0)) (d₂ := .inl (v, 1)) hε
    ⟨Nat.zero_le _, gv 0 (Nat.zero_le _)⟩ ⟨V', gd_int H _ _ V'⟩ ⟨V 0 (by norm_num), gd_int H _ _ (V 0 (by norm_num))⟩ ⟨le_rfl, gv 1 le_rfl⟩ ⟨V', gd_int H _ _ V'⟩ ⟨V 1 le_rfl, gd_int H _ _ (V 1 le_rfl)⟩
    (fun A _ k z => by simp only [cv, e A k z]; push_cast; ring) (fun A _ k z => by simp only [cv, e A k z]; push_cast; ring)
    (nm_ne P iv hε (Nat.zero_le _)) (nm_ne_int P _ _ _) (nm_ne_int P _ _ _) (int_ne (by push_cast; omega))
    (nm_ne P iv hε le_rfl) (nm_ne_int P _ _ _) (nm_ne_int P _ _ _) (int_ne (by push_cast; omega)) (fun h => by
      have h : nv (1 / J : ℝ) ζ v + (t v : ℝ) + ((0 : ℕ) : ℝ) = nv (1 / J : ℝ) ζ v + (t v : ℝ) + ((1 : ℕ) : ℝ) := h
      push_cast at h; linarith)

/-- a name without conditions gets a value -/
theorem gn_new (P : Pos (nv (1 / J : ℝ) ζ) t T M W) (H : Reg t ζ W α) (i : Nm G J Kn l) : ∃ y : A, ∀ e : ℕ, e ≤ 1 → α (rc t ζ (.inl (i, e))) = (y + (t i : A) + (e : A), (y + (t i : A) + (e : A)) ^ 2) := by
  have a1 := P.lt i; have b1 := P.ht i; have c := P.room; have d := P.W1; have d0 := P.W0; have m0 := P.M0
  have key := crs_new (x := α (rc t ζ (.inl (i, 0)))) (y := α (rc t ζ (.inl (i, 1)))) (T : A) fun j hj => by
    have V : Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr (T + j)) := by constructor <;> omega
    have V' : Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr (T + j + 1)) := by constructor <;> omega
    have := H.crs (.inr (T + j)) (.inl (i, 1)) (.inr (T + j + 1)) (.inl (i, 0)) V le_rfl V' (Nat.zero_le _) (by simp only [cv]; push_cast; ring) (nm_ne_int P _ _ _).symm (int_ne (by omega)) (nm_ne_int P _ _ _).symm (nm_ne_int P _ _ _).symm
      (fun A _ _ k z _ => by simp only [cv]; push_cast; ring)
    have g1 : α (rc t ζ (.inr (T + j))) = (((T + j : ℤ) : A), ((T + j : ℤ) : A) ^ 2) := H.int _ V.1 V.2
    have g2 : α (rc t ζ (.inr (T + j + 1))) = (((T + j + 1 : ℤ) : A), ((T + j + 1 : ℤ) : A) ^ 2) := H.int _ V'.1 V'.2
    rw [g1, g2] at this
    simpa using this
  refine ⟨(α (rc t ζ (.inl (i, 0)))).1 - (t i : A), fun e he => ?_⟩
  interval_cases e
  · rw [key.1]; simp
  · rw [key.2]; simp

/-- ALL COLUMNS ARE GOOD, AND THE VALUES COME FROM A SOLUTION of the linear equations -/
theorem force (P : Pos (nv (1 / J : ℝ) ζ) t T M W) (H : Reg t ζ W α) (hJ : 2 ≤ J) (hζ : G.Sol (fun a => ζ (.inl a)) fun a => ζ (.inr a))
    (hl : ∀ e, ∀ {A : Type} [CommRing A] (z : Zt G → A), ls (l e) z = ∑ a, (G.cp e a : A) * z (.inl a) + ∑ a, (G.cr e a : A) * z (.inr a)) :
    ∃ z : Zt G → A, (∀ c, Val W c → Gd t ζ α (algebraMap ℝ A (1 / J)) z c) ∧ ∀ e, ∑ a, (G.cp e a : A) * z (.inl a) + ∑ a, (G.cr e a : A) * z (.inr a) = (G.n0 e : A) := by
  have m0 := P.M0; have rm := P.room; have W1 := P.W1; have W0 := P.W0
  choose y hy using gn_new P H
  let k : A := y .kap
  let z : Zt G → A := fun i => y (.z i)
  have gk : Gn t ζ α k z .kap := hy _
  have gz : ∀ i, Gn t ζ α k z (.z i) := fun i => hy _
  have gneg : ∀ a, Gn t ζ α k z (.neg a) := fun a => gn_neg P H (v := .z (.inl a.1)) (by simp) (fun A _ k z => rfl) (gz _)
  have gkj : ∀ n : ℕ, ∀ h : n < J - 1, Gn t ζ α k z (.kj ⟨n, h⟩) := fun n => by
    induction n with
    | zero => exact fun h => gn_copy P H (u := .kap) (by simp) (fun A _ k z => by simp [nv]) gk
    | succ n ih => exact fun h => gn_add P H (u := .kj ⟨n, by omega⟩) (v := .kap) (by simp) (by simp) (by simp) (fun A _ k z => by simp only [nv]; push_cast; ring) (ih _) gk
  have gkp : ∀ a, ∀ n : ℕ, ∀ h : n < Kn + 1, Gn t ζ α k z (.kp a ⟨n, h⟩) := fun a n => by
    induction n with
    | zero => exact fun h => gn_copy P H (u := .kap) (by simp) (fun A _ k z => by simp [nv]) gk
    | succ n ih => exact fun h => gn_add P H (u := .kp a ⟨n, by omega⟩) (v := .z (.inl a)) (by simp) (by simp) (by simp) (fun A _ k z => by simp only [nv]; push_cast; ring) (ih _) (gz _)
  have gps : ∀ e, ∀ n : ℕ, ∀ h : n < (l e).length + 1, Gn t ζ α k z (.ps e ⟨n, h⟩) := fun e n => by
    induction n with
    | zero => exact fun h => gn_copy P H (u := .kap) (by simp) (fun A _ k z => by simp [nv, ls]) gk
    | succ n ih =>
      intro h
      have hn : n < (l e).length := by omega
      have tk : ∀ {A : Type} [CommRing A] (z : Zt G → A), ls ((l e).take (n + 1)) z = ls ((l e).take n) z + sg ((l e)[n]).1 * z ((l e)[n]).2 := fun z => by
        rw [List.take_succ_eq_append_getElem hn, ls_append]; simp [ls]
      cases b : ((l e)[n]).1 with
      | true => exact gn_add P H (u := .ps e ⟨n, by omega⟩) (v := .z ((l e)[n]).2) (by simp) (by simp) (by simp) (fun A _ k z => by simp only [nv, tk, b, sg]; simp; ring) (ih _) (gz _)
      | false => exact gn_sub P H (u := .ps e ⟨n, by omega⟩) (v := .z ((l e)[n]).2) (by simp) (by simp) (by simp) (fun A _ k z => by simp only [nv, tk, b, sg]; simp; ring) (ih _) (gz _)
  have J0 : (J : ℝ) ≠ 0 := by have : 0 < J := by omega
                              positivity
  have hk : k = algebraMap ℝ A (1 / J) := by
    have jj : J - 2 < J - 1 := by omega
    set i : Nm G J Kn l := .kj ⟨J - 2, jj⟩ with hi
    have cJ : ∀ {A : Type} [CommRing A], ((J - 2 : ℕ) : A) + 1 + 1 = J := fun {A} _ => by
      have : J - 2 + 1 + 1 = J := by omega
      exact_mod_cast congrArg (Nat.cast (R := A)) this
    have a1 := P.lt i; have a2 := P.lt .kap; have b1 := P.ht i; have b2 := P.ht .kap
    have V : Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr T) := by constructor <;> omega
    have V' : Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr (t i + t .kap + 1 - T)) := by constructor <;> omega
    have sn : ∀ {A : Type} [CommRing A] (k : A) (z : Zt G → A), (J : A) * k = 1 → cv t k z (.inl (i, 0)) + cv t k z (.inl (.kap, 0)) = cv t k z (.inr T) + cv t k z (.inr (t i + t .kap + 1 - T)) := fun k z h => by
      simp only [cv, nv, hi]; push_cast; rw [← cJ] at h; linear_combination h
    have q := H.crs (.inl (i, 0)) (.inl (.kap, 0)) (.inr T) (.inr (t i + t .kap + 1 - T)) (Nat.zero_le _) (Nat.zero_le _) V V' (sn _ _ (by field_simp)) (nm_ne P (by simp [hi]) (Nat.zero_le _) (Nat.zero_le _)) (nm_ne_int P _ _ _) (nm_ne_int P _ _ _)
      (int_ne (by omega)) (fun A _ _ k z h => sn k z (by rw [h.1, ← map_natCast (algebraMap ℝ A) J, ← map_mul, mul_one_div_cancel J0, map_one]))
    have g1 := gkj _ jj 0 (Nat.zero_le _); have g2 := gk 0 (Nat.zero_le _); have g3 := gd_int H k z V; have g4 := gd_int H k z V'
    have u1 := H.un _ _ V V' (int_ne (by omega)) _ _ g3 g4
    have u2 := H.un (.inl (i, 0)) (.inl (.kap, 0)) (Nat.zero_le _) (Nat.zero_le _) (nm_ne P (by simp [hi]) (Nat.zero_le _) (Nat.zero_le _)) _ _ g1 g2
    unfold Gd at g1 g2 g3 g4
    rw [g1, g2, g3, g4] at q
    have s := crs_sum u1 u2 q
    have s' : (J : A) * k = 1 := by simp only [cv, nv] at s; push_cast at s; rw [← cJ]; linear_combination s
    have ex : (J : A) * algebraMap ℝ A (1 / J) = 1 := by rw [← map_natCast (algebraMap ℝ A) J, ← map_mul, mul_one_div_cancel J0, map_one]
    exact (IsUnit.of_mul_eq_one _ s').mul_left_cancel (s'.trans ex.symm)
  refine ⟨z, fun c hc => ?_, fun e => ?_⟩
  · rw [← hk]
    rcases c with ⟨i, ε⟩ | n
    · cases i with
      | z i => exact gz i ε hc
      | kap => exact gk ε hc
      | neg a => exact gneg a ε hc
      | kj j => exact gkj j.1 j.2 ε hc
      | kp a m => exact gkp a m.1 m.2 ε hc
      | ps e j => exact gps e j.1 j.2 ε hc
    · exact gd_int H k z hc
  · rw [← hl]
    have jj : (l e).length < (l e).length + 1 := Nat.lt_succ_self _
    set i : Nm G J Kn l := .ps e ⟨_, jj⟩ with hi
    have a1 := P.lt i; have a2 := P.lt .kap; have b1 := P.ht i; have b2 := P.ht .kap
    have r1 := P.lo i; have r2 := P.hi i; have r3 := P.lo .kap; have r4 := P.hi .kap
    have eζ : ls (l e) ζ = G.n0 e := by rw [hl]; exact hζ.2 e
    have ni : nv (1 / J : ℝ) ζ i = 1 / J + G.n0 e := by rw [hi]; simp only [nv, List.take_length, eζ]
    rw [ni] at r1 r2
    have r3 : (T : ℝ) + 1 < 1 / J + t .kap := r3
    have r4 : (1 / J : ℝ) + t .kap + 1 < T + M := r4
    have w1 : -M < G.n0 e + t i - t .kap := by have : (-M : ℝ) < G.n0 e + t i - t .kap := by linarith
                                               exact_mod_cast this
    have w2 : G.n0 e + t i - t .kap < M := by have : (G.n0 e + t i - t .kap : ℝ) < M := by linarith
                                              exact_mod_cast this
    have V : Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr T) := by constructor <;> omega
    have V' : Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr (T + (G.n0 e + t i - t .kap))) := by constructor <;> omega
    have sn : ∀ {A : Type} [CommRing A] (k : A) (z : Zt G → A), ls (l e) z = (G.n0 e : A) → cv t k z (.inl (i, 0)) + cv t k z (.inr T) = cv t k z (.inl (.kap, 0)) + cv t k z (.inr (T + (G.n0 e + t i - t .kap))) := fun k z h => by
      simp only [cv, nv, hi, List.take_length, h]; push_cast; ring
    have q := H.crs (.inl (i, 0)) (.inr T) (.inl (.kap, 0)) (.inr (T + (G.n0 e + t i - t .kap))) (Nat.zero_le _) V (Nat.zero_le _) V' (sn _ _ eζ) (nm_ne_int P _ _ _) (nm_ne P (by simp [hi]) (Nat.zero_le _) (Nat.zero_le _)) (nm_ne_int P _ _ _) (nm_ne_int P _ _ _)
      (fun A _ _ k z h => sn k z (by rw [hl]; exact h.2.2 e))
    have g1 := gps e _ jj 0 (Nat.zero_le _); have g2 := gk 0 (Nat.zero_le _); have g3 := gd_int H k z V; have g4 := gd_int H k z V'
    have u1 := H.un (.inl (.kap, 0)) _ (Nat.zero_le _) V' (nm_ne_int P _ _ _) _ _ g2 g4
    have u2 := H.un (.inl (i, 0)) _ (Nat.zero_le _) V (nm_ne_int P _ _ _) _ _ g1 g3
    unfold Gd at g1 g2 g3 g4
    rw [g1, g2, g3, g4] at q
    have s := crs_sum u1 u2 q
    simp only [cv, nv, List.take_length] at s; push_cast at s; linear_combination s

end

end PT4.LocSys
