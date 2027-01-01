/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalSystems.SquareForm

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Names, their columns, and the equations that the chords force

HAND PROOF. Names: the unknowns z of the system, a number κ = 1/J, -p_a for a in S, κ_j = jκ for 0 < j < J, κ + m p_a for 0 < m ≤ K, and the partial sums s_j = κ + ε₁z₁ + ... + ε_j z_j, 0 < j < q, of each linear equation with q terms. The number J ≥ 2 is chosen such that no name has an integer as its number.
Each name i has the two columns i° = s_i + t_i and i° + 1. Names with one group have the same integer t; the groups are far apart. The integers in a window around the columns are used too.
The chords are the printed ones (`Pc`, `pq`): three for each of the names p_a, r_a and κ; four for each other name, which is a sum u + v, a difference u - v, κ + 0 or 0 - p_a of names before it (`fm`); one for κ_(J-1) and κ; and one for each linear equation.
Let points α_c over a ring A be given such that integer columns are good with their number, good columns with different numbers have values whose difference is a unit,
and α_{c₂} - α_{c₁} and α_{c₄} - α_{c₃} are parallel for the four columns {c₁, c₂}, {c₃, c₄} of each printed chord.
(1) The pairs {j-1, s+1}, {j, s} for three consecutive integers j < s make the columns s, s+1 of an unknown and of κ good, with values s', s'+1: the determinant is a polynomial in j of degree 2 that is 0 at three consecutive integers.
(2) If α_c is on two lines with the directions (1, y₁'+y₂') and (1, z₁'+z₂') through good points with values y', z', where y₁'+y₂'-y' = z₁'+z₂'-z' = t and y'-z' is a unit, then α_c = (t, t²). So the columns of the other names are good, by induction along the list, and the value is given by the same expression.
(3) The pair {(J-1)κ, κ} with two integers gives Jκ' = 1. The chord of an equation has the pairs {κ, n}, {u, v} for ε_q = 1 and {κ, v}, {u, n} for ε_q = -1, where u = s_(q-1) and v = z_q. It gives the linear equation. An equation without terms is 0 = 0, and an equation with one term does not occur, since no z is an integer.

FIDELITY. This is the printed construction, with the printed names and the printed chords and no others. The columns are not translated afterwards; they are chosen large. Where the print says "any integer", an integer to the left of all columns of names is taken. -/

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

/-- the names that are not unknowns and not κ: -p_a for a in S, κ_(j+1) for j < J - 1, κ + (m+1) p_a for m < K, and s_(j+1) for j < q - 1 -/
abbrev Cn : Type := {a // a ∈ G.S} ⊕ Fin (J - 1) ⊕ I × Fin Kn ⊕ Σ e : K, Fin ((l e).length - 1)

/-- the names -/
inductive Nm
  | z (i : Zt G)
  | kap
  | neg (a : {a // a ∈ G.S})
  | kj (j : Fin (J - 1))
  | kp (a : I) (m : Fin Kn)
  | ps (e : K) (j : Fin ((l e).length - 1))

variable {G J Kn l}

/-- the unknowns and κ as names -/
def nz : Option (Zt G) → Nm G J Kn l
  | none => .kap
  | some i => .z i

/-- the other names -/
def nmc : Cn G J Kn l → Nm G J Kn l
  | .inl a => .neg a
  | .inr (.inl j) => .kj j
  | .inr (.inr (.inl q)) => .kp q.1 q.2
  | .inr (.inr (.inr q)) => .ps q.1 q.2

theorem nm_cases (i : Nm G J Kn l) : (∃ u, nz u = i) ∨ ∃ u, nmc u = i := by
  cases i with
  | z i => exact Or.inl ⟨some i, rfl⟩
  | kap => exact Or.inl ⟨none, rfl⟩
  | neg a => exact Or.inr ⟨.inl a, rfl⟩
  | kj j => exact Or.inr ⟨.inr (.inl j), rfl⟩
  | kp a m => exact Or.inr ⟨.inr (.inr (.inl (a, m))), rfl⟩
  | ps e j => exact Or.inr ⟨.inr (.inr (.inr ⟨e, j⟩)), rfl⟩

instance [Finite I] [Finite K] : Finite (Nm G J Kn l) :=
  Finite.of_surjective (Sum.elim nz nmc : Option (Zt G) ⊕ Cn G J Kn l → Nm G J Kn l) fun i => by
    rcases nm_cases i with ⟨u, h⟩ | ⟨u, h⟩
    · exact ⟨.inl u, h⟩
    · exact ⟨.inr u, h⟩

/-- the value of a name -/
def nv {A : Type} [CommRing A] (k : A) (z : Zt G → A) : Nm G J Kn l → A
  | .z i => z i
  | .kap => k
  | .neg a => -z (.inl a.1)
  | .kj j => ((j : ℕ) + 1) * k
  | .kp a m => k + ((m : ℕ) + 1) * z (.inl a)
  | .ps e j => k + ls ((l e).take (j + 1)) z

/-- how a name is formed: u + v, u - v, u + 0, 0 - v -/
inductive Fm (G : NSys I K) (J Kn : ℕ) (l : K → List (Bool × Zt G))
  | add (u v : Nm G J Kn l)
  | sub (u v : Nm G J Kn l)
  | copy (u : Nm G J Kn l)
  | neg (v : Nm G J Kn l)

/-- the name s_j; s_0 = κ -/
def sj (e : K) : (j : ℕ) → j < (l e).length → Nm G J Kn l
  | 0, _ => .kap
  | j + 1, h => .ps e ⟨j, by omega⟩

/-- s_j + ε z or s_j - z, by the sign -/
def sgf (b : Bool) (u v : Nm G J Kn l) : Fm G J Kn l := if b then .add u v else .sub u v

/-- the printed list: -p_a = 0 - p_a, κ_1 = κ + 0, κ_(j+1) = κ_j + κ, κ + p_a = κ + p_a, κ + (m+1)p_a = (κ + m p_a) + p_a, s_(j+1) = s_j ± z -/
def fm : Cn G J Kn l → Fm G J Kn l
  | .inl a => .neg (.z (.inl a.1))
  | .inr (.inl ⟨0, _⟩) => .copy .kap
  | .inr (.inl ⟨n + 1, h⟩) => .add (.kj ⟨n, by omega⟩) .kap
  | .inr (.inr (.inl (a, ⟨0, _⟩))) => .add .kap (.z (.inl a))
  | .inr (.inr (.inl (a, ⟨n + 1, h⟩))) => .add (.kp a ⟨n, by omega⟩) (.z (.inl a))
  | .inr (.inr (.inr ⟨e, j⟩)) => sgf ((l e)[(j : ℕ)]'(by have := j.isLt; omega)).1 (sj e j (by have := j.isLt; omega)) (.z ((l e)[(j : ℕ)]'(by have := j.isLt; omega)).2)

/-- the name i is formed by f, and the names in f and i are different -/
def Fok (i : Nm G J Kn l) : Fm G J Kn l → Prop
  | .add u v => i ≠ u ∧ i ≠ v ∧ u ≠ v ∧ ∀ (A : Type) [CommRing A] (k : A) (z : Zt G → A), nv k z i = nv k z u + nv k z v
  | .sub u v => i ≠ u ∧ i ≠ v ∧ u ≠ v ∧ ∀ (A : Type) [CommRing A] (k : A) (z : Zt G → A), nv k z i = nv k z u - nv k z v
  | .copy u => i ≠ u ∧ ∀ (A : Type) [CommRing A] (k : A) (z : Zt G → A), nv k z i = nv k z u
  | .neg v => i ≠ v ∧ ∀ (A : Type) [CommRing A] (k : A) (z : Zt G → A), nv k z i = -nv k z v

theorem ls_take {A : Type} [CommRing A] {U : Type} (l : List (Bool × U)) (n : ℕ) (h : n < l.length) (z : U → A) : ls (l.take (n + 1)) z = ls (l.take n) z + sg l[n].1 * z l[n].2 := by
  rw [List.take_succ_eq_append_getElem h, ls_append]; simp [ls]

theorem nv_sj {A : Type} [CommRing A] (k : A) (z : Zt G → A) (e : K) (j : ℕ) (h : j < (l e).length) : nv k z (sj e j h : Nm G J Kn l) = k + ls ((l e).take j) z := by
  cases j with
  | zero => simp [sj, nv, ls]
  | succ j => rfl

theorem sj_ne_z (e : K) (j : ℕ) (h : j < (l e).length) (i : Zt G) : (sj e j h : Nm G J Kn l) ≠ .z i := by cases j <;> simp [sj]

theorem ps_ne_sj (e : K) (j : ℕ) (h : j < (l e).length) (h' : j < (l e).length - 1) : (.ps e ⟨j, h'⟩ : Nm G J Kn l) ≠ sj e j h := by cases j <;> simp [sj]

theorem fm_ok : ∀ i : Cn G J Kn l, Fok (nmc i) (fm i)
  | .inl a => ⟨by simp [nmc], fun A _ k z => rfl⟩
  | .inr (.inl ⟨0, _⟩) => ⟨by simp [nmc], fun A _ k z => by simp [nmc, nv]⟩
  | .inr (.inl ⟨n + 1, h⟩) => ⟨by simp [nmc], by simp [nmc], by simp, fun A _ k z => by simp only [nmc, nv]; push_cast; ring⟩
  | .inr (.inr (.inl (a, ⟨0, _⟩))) => ⟨by simp [nmc], by simp [nmc], by simp, fun A _ k z => by simp [nmc, nv]⟩
  | .inr (.inr (.inl (a, ⟨n + 1, h⟩))) => ⟨by simp [nmc], by simp [nmc], by simp, fun A _ k z => by simp only [nmc, nv]; push_cast; ring⟩
  | .inr (.inr (.inr ⟨e, j⟩)) => by
    have hj : (j : ℕ) < (l e).length := by have := j.isLt; omega
    have n1 : (nmc (.inr (.inr (.inr ⟨e, j⟩))) : Nm G J Kn l) ≠ sj e j hj := ps_ne_sj e j hj j.isLt
    have n2 : (nmc (.inr (.inr (.inr ⟨e, j⟩))) : Nm G J Kn l) ≠ .z ((l e)[(j : ℕ)]).2 := by simp [nmc]
    have n3 : (sj e j hj : Nm G J Kn l) ≠ .z ((l e)[(j : ℕ)]).2 := sj_ne_z _ _ _ _
    have q : ∀ (A : Type) [CommRing A] (k : A) (z : Zt G → A), nv k z (nmc (.inr (.inr (.inr ⟨e, j⟩))) : Nm G J Kn l) = nv k z (sj e j hj : Nm G J Kn l) + sg ((l e)[(j : ℕ)]).1 * z ((l e)[(j : ℕ)]).2 := fun A _ k z => by
      rw [nv_sj]; show k + ls ((l e).take (j + 1)) z = _; rw [ls_take _ _ hj]; ring
    show Fok _ (sgf _ _ _)
    cases b : ((l e)[(j : ℕ)]).1 with
    | true => exact ⟨n1, n2, n3, fun A _ k z => by rw [q, b]; simp [sg, nv]⟩
    | false => exact ⟨n1, n2, n3, fun A _ k z => by rw [q, b]; simp only [sg, nv]; simp; ring⟩

variable (G J Kn l)

/-- the columns: two for each name, and the integers -/
abbrev Cl' : Type := Nm G J Kn l × ℕ ⊕ ℤ

/-- four columns {c₁, c₂}, {c₃, c₄} -/
abbrev Qd : Type := Cl' G J Kn l × Cl' G J Kn l × Cl' G J Kn l × Cl' G J Kn l

/-- THE PRINTED LIST OF THE CHORDS: three for each unknown and for κ (none), four for each other name, one for κ_(J-1) and κ, and one for each linear equation with at least two terms -/
abbrev Pc : Type := Option (Zt G) × Fin 3 ⊕ Cn G J Kn l × Fin 2 × Fin 2 ⊕ {_u : Unit // 2 ≤ J} ⊕ {e : K // 2 ≤ (l e).length}

variable {G J Kn l}

/-- the four chords of a name i that is formed by f, for ε, δ in {0, 1}:
for a sum {i°+ε, n+δ-ε}, {u°, v°+δ} with n = u°+v°-i°; for a difference {i°+ε, v°+δ}, {u°, n+ε+δ} with n = i°+v°-u°. For κ + 0 the integer T is v°, and for 0 - p_a it is u°. -/
def fq (t : Nm G J Kn l → ℤ) (T : ℤ) (i : Nm G J Kn l) (ε δ : ℕ) : Fm G J Kn l → Qd G J Kn l
  | .add u v => (.inl (i, ε), .inr (t u + t v - t i + δ - ε), .inl (u, 0), .inl (v, δ))
  | .sub u v => (.inl (i, ε), .inl (v, δ), .inl (u, 0), .inr (t i + t v - t u + δ + ε))
  | .copy u => (.inl (i, ε), .inr (t u + T - t i + δ - ε), .inl (u, 0), .inr (T + δ))
  | .neg v => (.inl (i, ε), .inl (v, δ), .inr T, .inr (t i + t v - T + δ + ε))

/-- the chord of an equation with the sign b of the last term, u = s_(q-1) and the last unknown v: {κ°, n}, {u°, v°} for the sign +, and {κ°, v°}, {u°, n} for the sign - -/
def eqq (t : Nm G J Kn l → ℤ) (n0 : ℤ) (b : Bool) (u v : Nm G J Kn l) : Qd G J Kn l :=
  if b then (.inl (.kap, 0), .inr (t u + t v - t .kap + n0), .inl (u, 0), .inl (v, 0)) else (.inl (.kap, 0), .inl (v, 0), .inl (u, 0), .inr (t .kap + t v - t u - n0))

/-- THE FOUR COLUMNS OF EACH PRINTED CHORD -/
def pq (t : Nm G J Kn l → ℤ) (T : ℤ) : Pc G J Kn l → Qd G J Kn l
  | .inl (i, j) => (.inr (T + (j : ℕ)), .inl (nz i, 1), .inr (T + (j : ℕ) + 1), .inl (nz i, 0))
  | .inr (.inl (i, ε, δ)) => fq t T (nmc i) ε δ (fm i)
  | .inr (.inr (.inl h)) => (.inl (.kj ⟨J - 2, by have := h.2; omega⟩, 0), .inl (.kap, 0), .inr T, .inr (t (.kj ⟨J - 2, by have := h.2; omega⟩) + t .kap + 1 - T))
  | .inr (.inr (.inr e)) => eqq t (G.n0 e.1) ((l e.1)[(l e.1).length - 1]'(by have := e.2; omega)).1 (.ps e.1 ⟨(l e.1).length - 2, by have := e.2; omega⟩) (.z ((l e.1)[(l e.1).length - 1]'(by have := e.2; omega)).2)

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

/-- the two vectors of the four columns are parallel -/
def Cr4 (t : Nm G J Kn l → ℤ) (ζ : Zt G → ℝ) {A : Type} [CommRing A] (α : ℝ → A × A) (q : Qd G J Kn l) : Prop := Crs (α (rc t ζ q.1)) (α (rc t ζ q.2.1)) (α (rc t ζ q.2.2.1)) (α (rc t ζ q.2.2.2))

/-- the hypotheses on the points: integer columns are good with their number, values of good columns with different numbers differ by a unit, and the printed chords are parallel -/
structure Reg (t : Nm G J Kn l → ℤ) (ζ : Zt G → ℝ) (T : ℤ) (W : ℤ × ℤ) (α : ℝ → A × A) : Prop where
  int : ∀ n : ℤ, W.1 ≤ n → n ≤ W.2 → α n = ((n : A), (n : A) ^ 2)
  un : ∀ c c' : Cl' G J Kn l, Val W c → Val W c' → rc t ζ c ≠ rc t ζ c' → ∀ y y' : A, α (rc t ζ c) = (y, y ^ 2) → α (rc t ζ c') = (y', y' ^ 2) → IsUnit (y - y')
  crs : ∀ q : Pc G J Kn l, Cr4 t ζ α (pq t T q)

variable {t : Nm G J Kn l → ℤ} {ζ : Zt G → ℝ} {T M : ℤ} {W : ℤ × ℤ} {α : ℝ → A × A}

/-- the column c is good with the value of its expression -/
def Gd (t : Nm G J Kn l → ℤ) (ζ : Zt G → ℝ) (α : ℝ → A × A) (k : A) (z : Zt G → A) (c : Cl' G J Kn l) : Prop := α (rc t ζ c) = (cv t k z c, cv t k z c ^ 2)

theorem gd_int (H : Reg t ζ T W α) (k : A) (z : Zt G → A) {n : ℤ} (h : Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr n)) : Gd t ζ α k z (.inr n) := H.int n h.1 h.2

/-- two chords make a column good -/
theorem gd_two (H : Reg t ζ T W α) {k : A} {z : Zt G → A} {c₁ c₂ c₃ c₄ d₂ d₃ d₄ : Cl' G J Kn l} (g₂ : Val W c₂ ∧ Gd t ζ α k z c₂) (g₃ : Val W c₃ ∧ Gd t ζ α k z c₃) (g₄ : Val W c₄ ∧ Gd t ζ α k z c₄)
    (h₂ : Val W d₂ ∧ Gd t ζ α k z d₂) (h₃ : Val W d₃ ∧ Gd t ζ α k z d₃) (h₄ : Val W d₄ ∧ Gd t ζ α k z d₄)
    (q : Cr4 t ζ α (c₁, c₂, c₃, c₄)) (q' : Cr4 t ζ α (c₁, d₂, d₃, d₄)) (e : cv t k z c₁ + cv t k z c₂ = cv t k z c₃ + cv t k z c₄) (e' : cv t k z c₁ + cv t k z d₂ = cv t k z d₃ + cv t k z d₄)
    (n34 : rc t ζ c₃ ≠ rc t ζ c₄) (m34 : rc t ζ d₃ ≠ rc t ζ d₄) (n22 : rc t ζ c₂ ≠ rc t ζ d₂) : Gd t ζ α k z c₁ := by
  unfold Cr4 at q q'
  rw [g₂.2, g₃.2, g₄.2] at q
  rw [h₂.2, h₃.2, h₄.2] at q'
  exact crs_two (H.un _ _ g₂.1 h₂.1 n22 _ _ g₂.2 h₂.2) (H.un _ _ g₃.1 g₄.1 n34 _ _ g₃.2 g₄.2) (H.un _ _ h₃.1 h₄.1 m34 _ _ h₃.2 h₄.2) q q' e e'

/-- both columns of a name are good -/
def Gn (t : Nm G J Kn l → ℤ) (ζ : Zt G → ℝ) (α : ℝ → A × A) (k : A) (z : Zt G → A) (i : Nm G J Kn l) : Prop := ∀ e : ℕ, e ≤ 1 → Gd t ζ α k z (.inl (i, e))

theorem nm_ne_int (P : Pos (nv (1 / J : ℝ) ζ) t T M W) (i : Nm G J Kn l) (e : ℕ) (n : ℤ) : rc t ζ (.inl (i, e)) ≠ rc t ζ (.inr n) := fun h => P.ni i (n - t i - e) (by
  have h : nv (1 / J : ℝ) ζ i + (t i : ℝ) + (e : ℝ) = n := h
  push_cast; linarith)

theorem nm_ne (P : Pos (nv (1 / J : ℝ) ζ) t T M W) {i j : Nm G J Kn l} (h : i ≠ j) {e e' : ℕ} (he : e ≤ 1) (he' : e' ≤ 1) : rc t ζ (.inl (i, e)) ≠ rc t ζ (.inl (j, e')) := P.inj i j h e e' he he'

theorem two_ne (v : Nm G J Kn l) : rc t ζ (.inl (v, 0)) ≠ rc t ζ (.inl (v, 1)) := fun h => by
  have h : nv (1 / J : ℝ) ζ v + (t v : ℝ) + ((0 : ℕ) : ℝ) = nv (1 / J : ℝ) ζ v + (t v : ℝ) + ((1 : ℕ) : ℝ) := h
  push_cast at h; linarith

theorem int_ne {m n : ℤ} (h : m ≠ n) : rc t ζ (.inr m) ≠ rc t ζ (.inr n) := fun e => h (by have e : (m : ℝ) = n := e; exact_mod_cast e)

/-- the names in f are good -/
def Fgn (t : Nm G J Kn l → ℤ) (ζ : Zt G → ℝ) (α : ℝ → A × A) (k : A) (z : Zt G → A) : Fm G J Kn l → Prop
  | .add u v => Gn t ζ α k z u ∧ Gn t ζ α k z v
  | .sub u v => Gn t ζ α k z u ∧ Gn t ζ α k z v
  | .copy u => Gn t ζ α k z u
  | .neg v => Gn t ζ α k z v

/-- THE FOUR CHORDS OF A SUM OR A DIFFERENCE make both columns of the name good. For the column i° + ε the two chords with δ = 0, 1 are used; for a sum the two partners are the integers n + δ - ε, for a difference they are v° and v° + 1. -/
theorem gn_fm (P : Pos (nv (1 / J : ℝ) ζ) t T M W) (H : Reg t ζ T W α) {k : A} {z : Zt G → A} {i : Nm G J Kn l} {f : Fm G J Kn l} (h : Fok i f) (cr : ∀ ε δ : ℕ, ε ≤ 1 → δ ≤ 1 → Cr4 t ζ α (fq t T i ε δ f)) (g : Fgn t ζ α k z f) : Gn t ζ α k z i := by
  intro ε hε
  have c := P.room; have d := P.W1; have d0 := P.W0; have m0 := P.M0
  have a1 := P.lt i; have b1 := P.ht i
  have q0 := cr ε 0 hε (Nat.zero_le _); have q1 := cr ε 1 hε le_rfl
  cases f with
  | add u v =>
    obtain ⟨gu, gv⟩ := g; obtain ⟨-, -, uv, e⟩ := h
    have a2 := P.lt u; have a3 := P.lt v; have b2 := P.ht u; have b3 := P.ht v
    have V : ∀ δ : ℕ, δ ≤ 1 → Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr (t u + t v - t i + δ - ε)) := fun δ hδ => by constructor <;> omega
    exact gd_two H ⟨V 0 (by norm_num), gd_int H _ _ (V 0 (by norm_num))⟩ ⟨Nat.zero_le _, gu 0 (Nat.zero_le _)⟩ ⟨Nat.zero_le _, gv 0 (Nat.zero_le _)⟩ ⟨V 1 le_rfl, gd_int H _ _ (V 1 le_rfl)⟩ ⟨Nat.zero_le _, gu 0 (Nat.zero_le _)⟩ ⟨le_rfl, gv 1 le_rfl⟩ q0 q1
      (by simp only [cv, e A k z]; push_cast; ring) (by simp only [cv, e A k z]; push_cast; ring) (nm_ne P uv (Nat.zero_le _) (Nat.zero_le _)) (nm_ne P uv (Nat.zero_le _) le_rfl) (int_ne (by push_cast; omega))
  | sub u v =>
    obtain ⟨gu, gv⟩ := g; obtain ⟨-, -, uv, e⟩ := h
    have a2 := P.lt u; have a3 := P.lt v; have b2 := P.ht u; have b3 := P.ht v
    have V : ∀ δ : ℕ, δ ≤ 1 → Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr (t i + t v - t u + δ + ε)) := fun δ hδ => by constructor <;> omega
    exact gd_two H ⟨Nat.zero_le _, gv 0 (Nat.zero_le _)⟩ ⟨Nat.zero_le _, gu 0 (Nat.zero_le _)⟩ ⟨V 0 (by norm_num), gd_int H _ _ (V 0 (by norm_num))⟩ ⟨le_rfl, gv 1 le_rfl⟩ ⟨Nat.zero_le _, gu 0 (Nat.zero_le _)⟩ ⟨V 1 le_rfl, gd_int H _ _ (V 1 le_rfl)⟩ q0 q1
      (by simp only [cv, e A k z]; push_cast; ring) (by simp only [cv, e A k z]; push_cast; ring) (nm_ne_int P _ _ _) (nm_ne_int P _ _ _) (two_ne v)
  | copy u =>
    obtain ⟨-, e⟩ := h
    have a2 := P.lt u; have b2 := P.ht u
    have V : ∀ δ : ℕ, δ ≤ 1 → Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr (t u + T - t i + δ - ε)) := fun δ hδ => by constructor <;> omega
    have V' : ∀ δ : ℕ, δ ≤ 1 → Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr (T + δ)) := fun δ hδ => by constructor <;> omega
    exact gd_two H ⟨V 0 (by norm_num), gd_int H _ _ (V 0 (by norm_num))⟩ ⟨Nat.zero_le _, g 0 (Nat.zero_le _)⟩ ⟨V' 0 (by norm_num), gd_int H _ _ (V' 0 (by norm_num))⟩ ⟨V 1 le_rfl, gd_int H _ _ (V 1 le_rfl)⟩ ⟨Nat.zero_le _, g 0 (Nat.zero_le _)⟩ ⟨V' 1 le_rfl, gd_int H _ _ (V' 1 le_rfl)⟩ q0 q1
      (by simp only [cv, e A k z]; push_cast; ring) (by simp only [cv, e A k z]; push_cast; ring) (nm_ne_int P _ _ _) (nm_ne_int P _ _ _) (int_ne (by push_cast; omega))
  | neg v =>
    obtain ⟨-, e⟩ := h
    have a3 := P.lt v; have b3 := P.ht v
    have V : ∀ δ : ℕ, δ ≤ 1 → Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr (t i + t v - T + δ + ε)) := fun δ hδ => by constructor <;> omega
    have V' : Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr T) := by constructor <;> omega
    exact gd_two H ⟨Nat.zero_le _, g 0 (Nat.zero_le _)⟩ ⟨V', gd_int H _ _ V'⟩ ⟨V 0 (by norm_num), gd_int H _ _ (V 0 (by norm_num))⟩ ⟨le_rfl, g 1 le_rfl⟩ ⟨V', gd_int H _ _ V'⟩ ⟨V 1 le_rfl, gd_int H _ _ (V 1 le_rfl)⟩ q0 q1
      (by simp only [cv, e A k z]; push_cast; ring) (by simp only [cv, e A k z]; push_cast; ring) (int_ne (by push_cast; omega)) (int_ne (by push_cast; omega)) (two_ne v)

/-- an unknown, and κ, gets a value: the three chords {j-1, s+1}, {j, s} -/
theorem gn_new (P : Pos (nv (1 / J : ℝ) ζ) t T M W) (H : Reg t ζ T W α) (u : Option (Zt G)) : ∃ y : A, ∀ e : ℕ, e ≤ 1 → α (rc t ζ (.inl (nz u, e))) = (y + (t (nz u) : A) + (e : A), (y + (t (nz u) : A) + (e : A)) ^ 2) := by
  set i : Nm G J Kn l := nz u with hi
  have a1 := P.lt i; have b1 := P.ht i; have c := P.room; have d := P.W1; have d0 := P.W0; have m0 := P.M0
  have key := crs_new (x := α (rc t ζ (.inl (i, 0)))) (y := α (rc t ζ (.inl (i, 1)))) (T : A) fun j hj => by
    have V : Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr (T + j)) := by constructor <;> omega
    have V' : Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr (T + j + 1)) := by constructor <;> omega
    have := H.crs (.inl (u, ⟨j, hj⟩))
    simp only [Cr4, pq, ← hi] at this
    have g1 : α (rc t ζ (.inr (T + j))) = (((T + j : ℤ) : A), ((T + j : ℤ) : A) ^ 2) := H.int _ V.1 V.2
    have g2 : α (rc t ζ (.inr (T + j + 1))) = (((T + j + 1 : ℤ) : A), ((T + j + 1 : ℤ) : A) ^ 2) := H.int _ V'.1 V'.2
    rw [g1, g2] at this
    simpa using this
  refine ⟨(α (rc t ζ (.inl (i, 0)))).1 - (t i : A), fun e he => ?_⟩
  interval_cases e
  · rw [key.1]; simp
  · rw [key.2]; simp

/-- ALL COLUMNS ARE GOOD, AND THE VALUES COME FROM A SOLUTION of the linear equations -/
theorem force (P : Pos (nv (1 / J : ℝ) ζ) t T M W) (H : Reg t ζ T W α) (hJ : 2 ≤ J) (hζ : G.Sol (fun a => ζ (.inl a)) fun a => ζ (.inr a))
    (hl : ∀ e, ∀ {A : Type} [CommRing A] (z : Zt G → A), ls (l e) z = ∑ a, (G.cp e a : A) * z (.inl a) + ∑ a, (G.cr e a : A) * z (.inr a)) :
    ∃ z : Zt G → A, (∀ c, Val W c → Gd t ζ α (algebraMap ℝ A (1 / J)) z c) ∧ ∀ e, ∑ a, (G.cp e a : A) * z (.inl a) + ∑ a, (G.cr e a : A) * z (.inr a) = (G.n0 e : A) := by
  have m0 := P.M0; have rm := P.room; have W1 := P.W1; have W0 := P.W0
  choose y hy using gn_new P H
  let k : A := y none
  let z : Zt G → A := fun i => y (some i)
  have gk : Gn t ζ α k z .kap := hy none
  have gz : ∀ i, Gn t ζ α k z (.z i) := fun i => hy (some i)
  have cr : ∀ i : Cn G J Kn l, ∀ ε δ : ℕ, ε ≤ 1 → δ ≤ 1 → Cr4 t ζ α (fq t T (nmc i) ε δ (fm i)) := fun i ε δ hε hδ => H.crs (.inr (.inl (i, ⟨ε, by omega⟩, ⟨δ, by omega⟩)))
  have go : ∀ i : Cn G J Kn l, Fgn t ζ α k z (fm i) → Gn t ζ α k z (nmc i) := fun i g => gn_fm P H (fm_ok i) (cr i) g
  have gneg : ∀ a, Gn t ζ α k z (.neg a) := fun a => go (.inl a) (gz _)
  have gkj : ∀ n : ℕ, ∀ h : n < J - 1, Gn t ζ α k z (.kj ⟨n, h⟩) := fun n => by
    induction n with
    | zero => exact fun h => go (.inr (.inl ⟨0, h⟩)) gk
    | succ n ih => exact fun h => go (.inr (.inl ⟨n + 1, h⟩)) ⟨ih _, gk⟩
  have gkp : ∀ a, ∀ n : ℕ, ∀ h : n < Kn, Gn t ζ α k z (.kp a ⟨n, h⟩) := fun a n => by
    induction n with
    | zero => exact fun h => go (.inr (.inr (.inl (a, ⟨0, h⟩)))) ⟨gk, gz _⟩
    | succ n ih => exact fun h => go (.inr (.inr (.inl (a, ⟨n + 1, h⟩)))) ⟨ih _, gz _⟩
  have st : ∀ e, ∀ n : ℕ, ∀ h : n < (l e).length - 1, Gn t ζ α k z (sj e n (by omega)) → Gn t ζ α k z (.ps e ⟨n, h⟩) := fun e n h g => go (.inr (.inr (.inr ⟨e, ⟨n, h⟩⟩))) (by
    show Fgn t ζ α k z (sgf _ _ _)
    unfold sgf
    split_ifs
    · exact ⟨g, gz _⟩
    · exact ⟨g, gz _⟩)
  have gps : ∀ e, ∀ n : ℕ, ∀ h : n < (l e).length - 1, Gn t ζ α k z (.ps e ⟨n, h⟩) := fun e n => by
    induction n with
    | zero => exact fun h => st e 0 h gk
    | succ n ih => exact fun h => st e (n + 1) h (ih (by omega))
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
    have q : Cr4 t ζ α (.inl (i, 0), .inl (.kap, 0), .inr T, .inr (t i + t .kap + 1 - T)) := H.crs (.inr (.inr (.inl ⟨(), hJ⟩)))
    unfold Cr4 at q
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
    have eζ : ls (l e) ζ = G.n0 e := by rw [hl]; exact hζ.2 e
    rcases lt_or_ge (l e).length 2 with h2 | h2
    · rcases hc : l e with _ | ⟨x, _ | ⟨x', l'⟩⟩
      · rw [hc] at eζ
        have : (G.n0 e : ℝ) = 0 := by rw [← eζ]; simp [ls]
        have : G.n0 e = 0 := by exact_mod_cast this
        rw [this]; simp [ls]
      · exfalso
        rw [hc] at eζ
        have e1 : sg x.1 * ζ x.2 = G.n0 e := by rw [← eζ]; simp [ls]
        cases b : x.1 with
        | true => exact P.ni (.z x.2) (G.n0 e) (by rw [b] at e1; simp only [sg] at e1; simp only [nv]; simpa using e1)
        | false => exact P.ni (.z x.2) (-G.n0 e) (by rw [b] at e1; simp only [sg] at e1; simp only [nv]; push_cast; rw [← e1]; simp)
      · rw [hc] at h2; simp at h2
    have j1 : (l e).length - 2 < (l e).length - 1 := by omega
    have j2 : (l e).length - 1 < (l e).length := by omega
    set u : Nm G J Kn l := .ps e ⟨_, j1⟩ with hu
    set v : Nm G J Kn l := .z ((l e)[(l e).length - 1]).2 with hv
    have lsu : ∀ {A : Type} [CommRing A] (k : A) (z : Zt G → A), nv k z u + sg ((l e)[(l e).length - 1]).1 * nv k z v = k + ls (l e) z := fun {A} _ k z => by
      have a1 : (l e).length - 2 + 1 = (l e).length - 1 := by omega
      have a2 : ls (l e) z = ls ((l e).take ((l e).length - 1 + 1)) z := by rw [Nat.sub_add_cancel (by omega), List.take_length]
      rw [a2, ls_take _ _ j2, hu, hv]
      show k + ls ((l e).take ((l e).length - 2 + 1)) z + _ = _
      rw [a1]; simp only [nv]; ring
    have uv : u ≠ v := by simp [hu, hv]
    have q : Cr4 t ζ α (eqq t (G.n0 e) ((l e)[(l e).length - 1]).1 u v) := H.crs (.inr (.inr (.inr ⟨e, h2⟩)))
    have r1 := P.lo u; have r2 := P.hi u; have r3 := P.lo .kap; have r4 := P.hi .kap; have r5 := P.lo v; have r6 := P.hi v
    have g1 := gk 0 (Nat.zero_le _); have g2 := gps e _ j1 0 (Nat.zero_le _); have g3 : Gd t ζ α k z (.inl (v, 0)) := gz _ 0 (Nat.zero_le _)
    have lR := lsu (1 / J : ℝ) ζ; have lA := lsu k z
    rw [eζ] at lR
    have r3 : (T : ℝ) + 1 < 1 / J + t .kap := r3
    have r4 : (1 / J : ℝ) + t .kap + 1 < T + M := r4
    cases b : ((l e)[(l e).length - 1]).1 with
    | true =>
      rw [b] at q lA lR
      simp only [sg, if_true, one_mul] at lA lR
      have w1 : T - M < t u + t v - t .kap + G.n0 e := by
        have : ((T - M : ℤ) : ℝ) < ((t u + t v - t .kap + G.n0 e : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have w2 : t u + t v - t .kap + G.n0 e < T + 2 * M := by
        have : ((t u + t v - t .kap + G.n0 e : ℤ) : ℝ) < ((T + 2 * M : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have V : Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr (t u + t v - t .kap + G.n0 e)) := by constructor <;> omega
      have g4 := gd_int H k z V
      have q : Crs (α (rc t ζ (.inl (.kap, 0)))) (α (rc t ζ (.inr (t u + t v - t .kap + G.n0 e)))) (α (rc t ζ (.inl (u, 0)))) (α (rc t ζ (.inl (v, 0)))) := q
      have u1 := H.un (.inl (u, 0)) (.inl (v, 0)) (Nat.zero_le _) (Nat.zero_le _) (nm_ne P uv (Nat.zero_le _) (Nat.zero_le _)) _ _ g2 g3
      have u2 := H.un (.inl (.kap, 0)) _ (Nat.zero_le _) V (nm_ne_int P _ _ _) _ _ g1 g4
      unfold Gd at g1 g2 g3 g4
      rw [g1, g2, g3, g4] at q
      have s := crs_sum u1 u2 q
      simp only [cv] at s; push_cast at s
      have s' : k = nv k z (.kap : Nm G J Kn l) := rfl
      linear_combination -s - lA - s'
    | false =>
      rw [b] at q lA lR
      simp only [sg, Bool.false_eq_true, if_false, neg_mul, one_mul] at lA lR
      have w1 : T - M < t .kap + t v - t u - G.n0 e := by
        have : ((T - M : ℤ) : ℝ) < ((t .kap + t v - t u - G.n0 e : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have w2 : t .kap + t v - t u - G.n0 e < T + 2 * M := by
        have : ((t .kap + t v - t u - G.n0 e : ℤ) : ℝ) < ((T + 2 * M : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have V : Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr (t .kap + t v - t u - G.n0 e)) := by constructor <;> omega
      have g4 := gd_int H k z V
      have q : Crs (α (rc t ζ (.inl (.kap, 0)))) (α (rc t ζ (.inl (v, 0)))) (α (rc t ζ (.inl (u, 0)))) (α (rc t ζ (.inr (t .kap + t v - t u - G.n0 e)))) := q
      have u1 := H.un (.inl (u, 0)) _ (Nat.zero_le _) V (nm_ne_int P _ _ _) _ _ g2 g4
      have u2 := H.un (.inl (.kap, 0)) (.inl (v, 0)) (Nat.zero_le _) (Nat.zero_le _) (nm_ne P (by simp [hv]) (Nat.zero_le _) (Nat.zero_le _)) _ _ g1 g3
      unfold Gd at g1 g2 g3 g4
      rw [g1, g2, g3, g4] at q
      have s := crs_sum u1 u2 q
      simp only [cv] at s; push_cast at s
      have s' : k = nv k z (.kap : Nm G J Kn l) := rfl
      linear_combination -s - lA - s'

/-! ## 5. The printed chords are chords -/

/-- four columns in the window, with c₁ + c₂ = c₃ + c₄ at each solution, and different numbers -/
structure Vq (W : ℤ × ℤ) (t : Nm G J Kn l → ℤ) (ζ : Zt G → ℝ) (q : Qd G J Kn l) : Prop where
  v₁ : Val W q.1
  v₂ : Val W q.2.1
  v₃ : Val W q.2.2.1
  v₄ : Val W q.2.2.2
  hs : rc t ζ q.1 + rc t ζ q.2.1 = rc t ζ q.2.2.1 + rc t ζ q.2.2.2
  n12 : rc t ζ q.1 ≠ rc t ζ q.2.1
  n13 : rc t ζ q.1 ≠ rc t ζ q.2.2.1
  n14 : rc t ζ q.1 ≠ rc t ζ q.2.2.2
  n34 : rc t ζ q.2.2.1 ≠ rc t ζ q.2.2.2
  sn : Snd t q.1 q.2.1 q.2.2.1 q.2.2.2

theorem pq_ok (P : Pos (nv (1 / J : ℝ) ζ) t T M W) (hζ : G.Sol (fun a => ζ (.inl a)) fun a => ζ (.inr a))
    (hl : ∀ e, ∀ {A : Type} [CommRing A] (z : Zt G → A), ls (l e) z = ∑ a, (G.cp e a : A) * z (.inl a) + ∑ a, (G.cr e a : A) * z (.inr a)) :
    ∀ q : Pc G J Kn l, Vq W t ζ (pq t T q) := by
  have m0 := P.M0; have rm := P.room; have W1 := P.W1; have W0 := P.W0
  rintro (⟨i, j⟩ | ⟨i, ε, δ⟩ | ⟨-, hJ⟩ | ⟨e, h2⟩)
  · have hj := j.isLt
    have V : Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr (T + (j : ℕ))) := by constructor <;> omega
    have V' : Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr (T + (j : ℕ) + 1)) := by constructor <;> omega
    exact ⟨V, le_rfl, V', Nat.zero_le _, by simp only [pq, cv]; push_cast; ring, (nm_ne_int P _ _ _).symm, int_ne (by omega), (nm_ne_int P _ _ _).symm, (nm_ne_int P _ _ _).symm, fun A _ _ k z _ => by simp only [pq, cv]; push_cast; ring⟩
  · have hε : (ε : ℕ) ≤ 1 := by have := ε.isLt; omega
    have hδ : (δ : ℕ) ≤ 1 := by have := δ.isLt; omega
    have h := fm_ok i
    show Vq W t ζ (fq t T (nmc i) ε δ (fm i))
    generalize (nmc i : Nm G J Kn l) = i₀ at h ⊢
    generalize (fm i : Fm G J Kn l) = f at h ⊢
    generalize (ε : ℕ) = ε at hε ⊢
    generalize (δ : ℕ) = δ at hδ ⊢
    have a1 := P.lt i₀; have b1 := P.ht i₀
    cases f with
    | add u v =>
      obtain ⟨iu, iv, uv, e⟩ := h
      have a2 := P.lt u; have a3 := P.lt v; have b2 := P.ht u; have b3 := P.ht v
      have q : ∀ (A : Type) [CommRing A] (k : A) (z : Zt G → A), cv t k z (.inl (i₀, ε)) + cv t k z (.inr (t u + t v - t i₀ + δ - ε)) = cv t k z (.inl (u, 0)) + cv t k z (.inl (v, δ)) := fun A _ k z => by simp only [cv, e A k z]; push_cast; ring
      exact ⟨hε, by constructor <;> omega, Nat.zero_le _, hδ, q ℝ _ _, nm_ne_int P _ _ _, nm_ne P iu hε (Nat.zero_le _), nm_ne P iv hε hδ, nm_ne P uv (Nat.zero_le _) hδ, fun A _ _ k z _ => q A k z⟩
    | sub u v =>
      obtain ⟨iu, iv, uv, e⟩ := h
      have a2 := P.lt u; have a3 := P.lt v; have b2 := P.ht u; have b3 := P.ht v
      have q : ∀ (A : Type) [CommRing A] (k : A) (z : Zt G → A), cv t k z (.inl (i₀, ε)) + cv t k z (.inl (v, δ)) = cv t k z (.inl (u, 0)) + cv t k z (.inr (t i₀ + t v - t u + δ + ε)) := fun A _ k z => by simp only [cv, e A k z]; push_cast; ring
      exact ⟨hε, hδ, Nat.zero_le _, by constructor <;> omega, q ℝ _ _, nm_ne P iv hε hδ, nm_ne P iu hε (Nat.zero_le _), nm_ne_int P _ _ _, nm_ne_int P _ _ _, fun A _ _ k z _ => q A k z⟩
    | copy u =>
      obtain ⟨iu, e⟩ := h
      have a2 := P.lt u; have b2 := P.ht u
      have q : ∀ (A : Type) [CommRing A] (k : A) (z : Zt G → A), cv t k z (.inl (i₀, ε)) + cv t k z (.inr (t u + T - t i₀ + δ - ε)) = cv t k z (.inl (u, 0)) + cv t k z (.inr (T + δ)) := fun A _ k z => by simp only [cv, e A k z]; push_cast; ring
      exact ⟨hε, by constructor <;> omega, Nat.zero_le _, by constructor <;> omega, q ℝ _ _, nm_ne_int P _ _ _, nm_ne P iu hε (Nat.zero_le _), nm_ne_int P _ _ _, nm_ne_int P _ _ _, fun A _ _ k z _ => q A k z⟩
    | neg v =>
      obtain ⟨iv, e⟩ := h
      have a3 := P.lt v; have b3 := P.ht v
      have q : ∀ (A : Type) [CommRing A] (k : A) (z : Zt G → A), cv t k z (.inl (i₀, ε)) + cv t k z (.inl (v, δ)) = cv t k z (.inr T) + cv t k z (.inr (t i₀ + t v - T + δ + ε)) := fun A _ k z => by simp only [cv, e A k z]; push_cast; ring
      exact ⟨hε, hδ, by constructor <;> omega, by constructor <;> omega, q ℝ _ _, nm_ne P iv hε hδ, nm_ne_int P _ _ _, nm_ne_int P _ _ _, int_ne (by omega), fun A _ _ k z _ => q A k z⟩
  · have jj : J - 2 < J - 1 := by omega
    have J0 : (J : ℝ) ≠ 0 := by have : 0 < J := by omega
                                positivity
    show Vq W t ζ (.inl (.kj ⟨J - 2, jj⟩, 0), .inl (.kap, 0), .inr T, .inr (t (.kj ⟨J - 2, jj⟩) + t .kap + 1 - T))
    have cJ : ∀ {A : Type} [CommRing A], ((J - 2 : ℕ) : A) + 1 + 1 = J := fun {A} _ => by
      have : J - 2 + 1 + 1 = J := by omega
      exact_mod_cast congrArg (Nat.cast (R := A)) this
    have a1 := P.lt (.kj ⟨J - 2, jj⟩); have a2 := P.lt .kap; have b1 := P.ht (.kj ⟨J - 2, jj⟩); have b2 := P.ht .kap
    have sn : ∀ {A : Type} [CommRing A] (k : A) (z : Zt G → A), (J : A) * k = 1 → cv t k z (.inl (.kj ⟨J - 2, jj⟩, 0)) + cv t k z (.inl (.kap, 0)) = cv t k z (.inr T) + cv t k z (.inr (t (.kj ⟨J - 2, jj⟩) + t .kap + 1 - T)) := fun k z h => by
      simp only [cv, nv]; push_cast; rw [← cJ] at h; linear_combination h
    exact ⟨Nat.zero_le _, Nat.zero_le _, by constructor <;> omega, by constructor <;> omega, sn _ _ (by field_simp), nm_ne P (by simp) (Nat.zero_le _) (Nat.zero_le _), nm_ne_int P _ _ _, nm_ne_int P _ _ _, int_ne (by omega),
      fun A _ _ k z h => sn k z (by rw [h.1, ← map_natCast (algebraMap ℝ A) J, ← map_mul, mul_one_div_cancel J0, map_one])⟩
  · have j1 : (l e).length - 2 < (l e).length - 1 := by omega
    have j2 : (l e).length - 1 < (l e).length := by omega
    show Vq W t ζ (eqq t (G.n0 e) ((l e)[(l e).length - 1]).1 (.ps e ⟨_, j1⟩) (.z ((l e)[(l e).length - 1]).2))
    have eζ : ls (l e) ζ = G.n0 e := by rw [hl]; exact hζ.2 e
    have lsu : ∀ {A : Type} [CommRing A] (k : A) (z : Zt G → A), nv k z (.ps e ⟨_, j1⟩ : Nm G J Kn l) + sg ((l e)[(l e).length - 1]).1 * nv k z (.z ((l e)[(l e).length - 1]).2 : Nm G J Kn l) = k + ls (l e) z := fun {A} _ k z => by
      have a1 : (l e).length - 2 + 1 = (l e).length - 1 := by omega
      have a2 : ls (l e) z = ls ((l e).take ((l e).length - 1 + 1)) z := by rw [Nat.sub_add_cancel (by omega), List.take_length]
      rw [a2, ls_take _ _ j2]
      show k + ls ((l e).take ((l e).length - 2 + 1)) z + _ = _
      rw [a1]; simp only [nv]; ring
    have uv : (.ps e ⟨_, j1⟩ : Nm G J Kn l) ≠ .z ((l e)[(l e).length - 1]).2 := by simp
    have uk : (.kap : Nm G J Kn l) ≠ .ps e ⟨_, j1⟩ := by simp
    have vk : (.kap : Nm G J Kn l) ≠ .z ((l e)[(l e).length - 1]).2 := by simp
    generalize (.ps e ⟨_, j1⟩ : Nm G J Kn l) = u at lsu uv uk ⊢
    generalize (.z ((l e)[(l e).length - 1]).2 : Nm G J Kn l) = v at lsu uv vk ⊢
    generalize ((l e)[(l e).length - 1]).1 = b at lsu ⊢
    have r1 := P.lo u; have r2 := P.hi u; have r5 := P.lo v; have r6 := P.hi v
    have r3 : (T : ℝ) + 1 < 1 / J + t .kap := P.lo .kap
    have r4 : (1 / J : ℝ) + t .kap + 1 < T + M := P.hi .kap
    have lR := lsu (1 / J : ℝ) ζ
    rw [eζ] at lR
    cases b with
    | true =>
      simp only [sg, if_true, one_mul] at lsu lR
      have w1 : T - M < t u + t v - t .kap + G.n0 e := by
        have : ((T - M : ℤ) : ℝ) < ((t u + t v - t .kap + G.n0 e : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have w2 : t u + t v - t .kap + G.n0 e < T + 2 * M := by
        have : ((t u + t v - t .kap + G.n0 e : ℤ) : ℝ) < ((T + 2 * M : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have q : ∀ {A : Type} [CommRing A] (k : A) (z : Zt G → A), ls (l e) z = (G.n0 e : A) → cv t k z (.inl (.kap, 0)) + cv t k z (.inr (t u + t v - t .kap + G.n0 e)) = cv t k z (.inl (u, 0)) + cv t k z (.inl (v, 0)) := fun k z h => by
        have a := lsu k z
        rw [h] at a
        simp only [cv]; push_cast
        have s' : k = nv k z (.kap : Nm G J Kn l) := rfl
        linear_combination -a - s'
      exact ⟨Nat.zero_le _, by constructor <;> omega, Nat.zero_le _, Nat.zero_le _, q _ _ eζ, nm_ne_int P _ _ _, nm_ne P uk (Nat.zero_le _) (Nat.zero_le _), nm_ne P vk (Nat.zero_le _) (Nat.zero_le _), nm_ne P uv (Nat.zero_le _) (Nat.zero_le _),
        fun A _ _ k z h => q k z (by rw [hl]; exact h.2.2 e)⟩
    | false =>
      simp only [sg, Bool.false_eq_true, if_false, neg_mul, one_mul] at lsu lR
      have w1 : T - M < t .kap + t v - t u - G.n0 e := by
        have : ((T - M : ℤ) : ℝ) < ((t .kap + t v - t u - G.n0 e : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have w2 : t .kap + t v - t u - G.n0 e < T + 2 * M := by
        have : ((t .kap + t v - t u - G.n0 e : ℤ) : ℝ) < ((T + 2 * M : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have q : ∀ {A : Type} [CommRing A] (k : A) (z : Zt G → A), ls (l e) z = (G.n0 e : A) → cv t k z (.inl (.kap, 0)) + cv t k z (.inl (v, 0)) = cv t k z (.inl (u, 0)) + cv t k z (.inr (t .kap + t v - t u - G.n0 e)) := fun k z h => by
        have a := lsu k z
        rw [h] at a
        simp only [cv]; push_cast
        have s' : k = nv k z (.kap : Nm G J Kn l) := rfl
        linear_combination -a - s'
      exact ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, by constructor <;> omega, q _ _ eζ, nm_ne P vk (Nat.zero_le _) (Nat.zero_le _), nm_ne P uk (Nat.zero_le _) (Nat.zero_le _), nm_ne_int P _ _ _, nm_ne_int P _ _ _,
        fun A _ _ k z h => q k z (by rw [hl]; exact h.2.2 e)⟩

/-- THE NUMBER OF THE PRINTED CHORDS: 3 for each unknown p_a, r_a and for κ; 4 for each name -p_a, κ_j, κ + m p_a and s_j; one for κ_(J-1) and κ; one for each equation with at least two terms -/
theorem card_pc [Fintype K] (hJ : 2 ≤ J) : Nat.card (Pc G J Kn l) =
    3 * (Fintype.card I + G.S.card + 1) + 4 * (G.S.card + (J - 1) + Fintype.card I * Kn + ∑ e, ((l e).length - 1)) + 1 + (Finset.univ.filter fun e : K => 2 ≤ (l e).length).card := by
  classical
  have h1 : Fintype.card {_u : Unit // 2 ≤ J} = 1 := by simp [hJ]
  have h2 : (Finset.univ.filter fun x : I => x ∈ G.S) = G.S := by ext x; simp
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_sigma, h1, Fintype.card_subtype, h2]
  ring

end

end PT4.LocSys
