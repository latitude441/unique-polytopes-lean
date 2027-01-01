/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Universal.Plan
public import Library.Universal.Eng

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

THE LAYOUT. A finite system of names with values in (0,1), of sums v a + v b = v c + g (g = 0, 1) and of square steps (u, m, w) becomes a family of weak systems with one sign pattern, and each planar solution of the caps is a solution of the system.
Names i = 0, .., n-1 (n names): places P_i = 12 i + 15 and P_i + 4. Steps t (sums first or not, in any order): blocks beta_t = 12 n + 24 + 24 t; a sum has the places beta+3 (name c), beta+15 (a), beta+19 (b); a square step has e = beta + 5 and the places e-2 (m), e+2 (u), e+14 (w). All places are 3 or 7 mod 12 and different. Caps, each in its own band of 20 rows. Home of i, R = P + x: [P-5, R+4 | P-1, R], [P-4, R+4 | P, R], [P-3, R+4 | R, P+1]. Copy of i at the place L = P + D, M = P + [D/3] + 2 or + 3: [R, M+D | M, R+D]; D >= 24, D + 3 <= 3 (M - P). Sum: [C, t | A, B] with the integer t = beta + 31 + g. Planar solution: `home` puts the column of the name i on the parabola at P_i + x_i, `PC.rng` gives 0 < x_i < 1, `copy` gives the columns L + x_i, the sum cap gives (t - C)(B - A)(A + B - t - C) = 0 with t > C, B > A, so x_a + x_b = x_c + g; the square rule with u + m = 2/3 gives 14 + w = (3/2)((2+u)^2 + (-2+m)^2).

Input: a system A with names v_j in (0,1), sums v_a + v_b = v_c + g (g = 0, 1), square steps 2(v_q + 3) = (v_p + 2)^2 with |v_p - 2/3| < 1/1000 at the solutions.
(B1) New names. Constants 1/12, 1/6, 1/3, 1/2, 7/12, 2/3, forced by six sums. For each square step u = p - 1/6, m = 5/6 - p, 2q - 1, 2q - p, 4q - 2p, 6q - 3p - 1, w = 6q - 3p - 11/12, forced by seven sums. All are in (0,1). The square step is then the same as 14 + w = (3/2)((2+u)^2 + (-2+m)^2), and u + m = 2/3.
(B2) Places. Name number i (n names): P = 12i + 15 and P + 4. Step number t: block b = 12n + 24 + 24t; a sum has b+3 (c), b+15 (a), b+19 (b); a square step has e = b + 5 and e-2 (m), e+2 (u), e+14 (w). All are 3 or 7 mod 12 and different. The column at the place p is p + (value of its name).
(B3) Caps, one band of 20 rows each. Home (three chord caps for each name): with R = P + x, [P-5,R+4|P-1,R], [P-4,R+4|P,R], [P-3,R+4|R,P+1]. Copy to the place L = P + D (two chord caps): [R,M+D|M,R+D], M = P + [D/3] + 2 or + 3. Sum (one chord cap): [c, t | a, b], t = b_block + 31 + g. Square cap: F = s(s - q) + k(z^2 - 25), s = x - e, q = 14 + w, k = P'(q - P')/24 with P' = 2 + u; rims (0,+-5), (q,+-5), (2+u,+-7), (-2+m,+-1). For |u - 1/2| < 1/1000, |w - 5/12| < 14/1000 the signs at all columns and rows are those of one fixed table. So the signs of all caps are read from codes that do not depend on the solution, holes of different caps are more than one row apart, and the grid and sign hypotheses of the engine follow.
(B4) Rigidity. Let a be a planar solution. Home: the column of i is (P + x_i, (P + x_i)^2). Two sides of the polygon at the columns P, P + x, P + 1 give 0 < x < 1. Copy: the columns L + x_i. Sum cap: (t - c)(b - a)(a + b - t - c) = 0, the first two factors are > 0, so x_a + x_b = x_c + g. Square cap: the two forms of the cap give (2+u)^2 + (-2+m)^2 = (14+w)(u+m) and u + m = 2/3. So x is a solution of the system, for EVERY realization, not only near one.

Notes on the statements. `ES` is the list of steps, `Sl` its solutions, `Nr` the bounds that hold at the given points only (they are not used for the planar solutions). `lay_input` is PT4.Eng.Input for each family Y of points that lists all solutions.

=== STATEMENTS
* ES, Sl, Ok, lay, lay_solve, lay_field : Words. The capped free sum of two polygons: the columns are the sides of a convex polygon whose vertices are the points (x, x^2) for the numbers x of a finite list; the rows are the sides of a second polygon, over integers; a cap is one more point, given by an elliptic function F(x,z) = la x^2 + mu z^2 + (linear terms); a cell (x, z) is a hole of the cap if F(x,z) < 0 and a rim cell if F(x,z) = 0; a valid cell is no hole of any cap. A weak system is such data with the conditions that make the sum a polytope; nothing is asked on rigidity. A finite system of steps: names i with values v_i strictly between 0 and 1; sums v_a + v_b = v_c + g with g = 0 or 1; square steps (u, m, w): 14 + v_w = (3/2) ((2 + v_u)^2 + (-2 + v_m)^2), where v_m = 2/3 - v_u follows from the sums and the bounds.
-/

/-! # Universal: lay

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module PT4.Red PT4.Arith PT4.Cls

set_option linter.unusedSimpArgs false

set_option linter.unusedSectionVars false

namespace PT4.Gf

/-- a system of steps on the names I: sums K, square steps R -/
structure ES (I K R : Type) where
  a : K → I
  b : K → I
  c : K → I
  g : K → ℤ
  u : R → I
  m : R → I
  w : R → I

/-- the solutions -/
structure ES.Sl {I K R : Type} (E : ES I K R) (v : I → ℝ) : Prop where
  bd : ∀ i, 0 < v i ∧ v i < 1
  ln : ∀ k, v (E.a k) + v (E.b k) = v (E.c k) + E.g k
  sq : ∀ r, 14 + v (E.w r) = 3 / 2 * ((2 + v (E.u r)) ^ 2 + (-2 + v (E.m r)) ^ 2)

/-- the bounds at the given points -/
def ES.Nr {I K R : Type} (E : ES I K R) (v : I → ℝ) : Prop := ∀ r, |v (E.u r) - 1 / 2| < 1 / 1000 ∧ |v (E.w r) - 5 / 12| < 14 / 1000

/-- the facts on the steps -/
structure ES.Ok {I K R : Type} (E : ES I K R) : Prop where
  g01 : ∀ k, E.g k = 0 ∨ E.g k = 1
  um : ∀ v : I → ℝ, (∀ i, 0 < v i ∧ v i < 1) → (∀ k, v (E.a k) + v (E.b k) = v (E.c k) + E.g k) → ∀ r, v (E.m r) = 2 / 3 - v (E.u r)

inductive Th | x | y | z
  deriving DecidableEq

instance : Fintype Th := ⟨{.x, .y, .z}, fun t => by cases t <;> decide⟩

section

variable {I K R : Type} [Fintype I] [Fintype K] [Fintype R] (E : ES I K R) (N : ℕ)

noncomputable def ix (i : I) : ℕ := (Fintype.equivFin I i).val

omit [Fintype K] [Fintype R] in
theorem ix_lt (i : I) : ix i < Fintype.card I := (Fintype.equivFin I i).2

theorem ix_inj {i j : I} (h : ix i = ix j) : i = j := (Fintype.equivFin I).injective (Fin.ext h)

/-- the home place of a name -/
noncomputable def hp (i : I) : ℕ := 12 * ix i + 15

/-- the block of a step -/
noncomputable def bk (I : Type) [Fintype I] (t : K ⊕ R) : ℕ := 12 * Fintype.card I + 24 + 24 * ix t

/-- the places in a block -/
def off : K ⊕ R → Th → ℕ
  | .inl _, .x => 3
  | .inl _, .y => 15
  | .inl _, .z => 19
  | .inr _, .x => 3
  | .inr _, .y => 7
  | .inr _, .z => 19

/-- the names in a block -/
def ES.nt : K ⊕ R → Th → I
  | .inl k, .x => E.c k
  | .inl k, .y => E.a k
  | .inl k, .z => E.b k
  | .inr r, .x => E.m r
  | .inr r, .y => E.u r
  | .inr r, .z => E.w r

omit [Fintype K] [Fintype R] in
theorem off_bd (t : K ⊕ R) (s : Th) : 3 ≤ off t s ∧ off t s ≤ 19 ∧ (off t s = 3 ∨ off t s = 7 ∨ off t s = 15 ∨ off t s = 19) := by
  rcases t with k | k <;> cases s <;> simp [off]

/-- a slot -/
noncomputable def sl (I : Type) [Fintype I] (t : K ⊕ R) (s : Th) : ℕ := bk I t + off t s

/-- all columns: two for a name, three for a step -/
abbrev Jc (I K R : Type) := I × Bool ⊕ (K ⊕ R) × Th

noncomputable def pl : Jc I K R → ℕ
  | .inl (i, false) => hp i
  | .inl (i, true) => hp i + 4
  | .inr (t, s) => sl I t s

def ES.nm : Jc I K R → I
  | .inl (i, _) => i
  | .inr (t, s) => E.nt t s

theorem hp_lt (i : I) (t : K ⊕ R) (s : Th) : hp i + 24 ≤ sl I t s := by
  have := ix_lt i; have := off_bd t s; unfold hp sl bk; omega

theorem pl_inj : Function.Injective (pl : Jc I K R → ℕ) := by
  rintro (⟨i, b⟩ | ⟨t, s⟩) (⟨j, b'⟩ | ⟨t', s'⟩) h
  · have q : ix i = ix j := by cases b <;> cases b' <;> simp only [pl, hp] at h <;> omega
    have := ix_inj q; subst this
    cases b <;> cases b' <;> simp only [pl, hp] at h <;> first | rfl | omega
  · exfalso
    have := hp_lt i t' s'
    cases b <;> simp only [pl] at h <;> omega
  · exfalso
    have := hp_lt j t s
    cases b' <;> simp only [pl] at h <;> omega
  · simp only [pl, sl, bk] at h
    have a := off_bd t s; have a' := off_bd t' s'
    have := ix_inj (show ix t = ix t' by omega); subst this
    have e : off t s = off t s' := by omega
    rcases t with k | k <;> cases s <;> cases s' <;> simp [off] at e ⊢

/-! ## 1. The pattern -/
/-- chord caps: home caps, copy caps, sum caps -/
abbrev Qc' (I K R : Type) := I × Th ⊕ ((K ⊕ R) × Th × Bool) ⊕ K

/-- the inner integer of a copy cap -/
noncomputable def cm (t : K ⊕ R) (s : Th) (b : Bool) : ℤ := (hp (E.nt t s) : ℤ) + ((sl I t s : ℤ) - hp (E.nt t s)) / 3 + 2 + (if b then 1 else 0)

noncomputable def o1 : Qc' I K R → ℤ
  | .inl (i, .x) => 2 * ((hp i : ℤ) - 5)
  | .inl (i, .y) => 2 * ((hp i : ℤ) - 4)
  | .inl (i, .z) => 2 * ((hp i : ℤ) - 3)
  | .inr (.inl (t, s, _)) => 2 * (hp (E.nt t s) : ℤ) + 1
  | .inr (.inr k) => 2 * (sl I (Sum.inl k : K ⊕ R) .x : ℤ) + 1

noncomputable def o2 : Qc' I K R → ℤ
  | .inl (i, _) => 2 * ((hp i : ℤ) + 4) + 1
  | .inr (.inl (t, s, b)) => 2 * (cm E t s b + (sl I t s - hp (E.nt t s)))
  | .inr (.inr k) => 2 * ((bk I (Sum.inl k : K ⊕ R) : ℤ) + 31 + E.g k)

noncomputable def o3 : Qc' I K R → ℤ
  | .inl (i, .x) => 2 * ((hp i : ℤ) - 1)
  | .inl (i, .y) => 2 * (hp i : ℤ)
  | .inl (i, .z) => 2 * (hp i : ℤ) + 1
  | .inr (.inl (t, s, b)) => 2 * cm E t s b
  | .inr (.inr k) => 2 * (sl I (Sum.inl k : K ⊕ R) .y : ℤ) + 1

noncomputable def o4 : Qc' I K R → ℤ
  | .inl (i, .x) => 2 * (hp i : ℤ) + 1
  | .inl (i, .y) => 2 * (hp i : ℤ) + 1
  | .inl (i, .z) => 2 * ((hp i : ℤ) + 1)
  | .inr (.inl (t, s, _)) => 2 * (sl I t s : ℤ) + 1
  | .inr (.inr k) => 2 * (sl I (Sum.inl k : K ⊕ R) .z : ℤ) + 1

/-- THE PATTERN -/
noncomputable def lay : Dat (Qc' I K R) R where
  N1 := N + 4 * (12 * Fintype.card I + 24 + 24 * Fintype.card (K ⊕ R)) + 100
  B := Fintype.card (Qc' I K R ⊕ R)
  S := Finset.univ.image (pl : Jc I K R → ℕ)
  o1 := o1 E
  o2 := o2 E
  o3 := o3 E
  o4 := o4
  e := fun r => (bk I (Sum.inr r : K ⊕ R) : ℤ) + 5
  row := fun κ => ix κ

theorem pl_mem (j : Jc I K R) : pl j ∈ (lay E N).S := Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩

theorem mem_pl {p : ℕ} (h : p ∈ (lay E N).S) : ∃ j : Jc I K R, pl j = p := by
  obtain ⟨j, -, h⟩ := Finset.mem_image.1 h; exact ⟨j, h⟩

theorem sl_lt (t : K ⊕ R) (s : Th) : sl I t s + 5 ≤ 12 * Fintype.card I + 24 + 24 * Fintype.card (K ⊕ R) := by
  have := ix_lt t; have := off_bd t s; unfold sl bk; omega

theorem hp_lt' (i : I) : hp i + 4 < 12 * Fintype.card I + 24 := by have := ix_lt i; unfold hp; omega

theorem pl_od (j : Jc I K R) : 4 ≤ pl j ∧ (pl j % 12 = 3 ∨ pl j % 12 = 7) ∧ pl j < (lay E N).N1 := by
  rcases j with ⟨i, b⟩ | ⟨t, s⟩
  · have := hp_lt' i
    have e : (lay E N).N1 = N + 4 * (12 * Fintype.card I + 24 + 24 * Fintype.card (K ⊕ R)) + 100 := rfl
    cases b <;> simp only [pl] <;> unfold hp at * <;> omega
  · have := sl_lt (I := I) t s
    have e : (lay E N).N1 = N + 4 * (12 * Fintype.card I + 24 + 24 * Fintype.card (K ⊕ R)) + 100 := rfl
    have a := off_bd t s
    simp only [pl]; unfold sl bk at *; omega

theorem cm_bd (t : K ⊕ R) (s : Th) (b : Bool) : (hp (E.nt t s) : ℤ) + 2 ≤ cm E t s b ∧ cm E t s b < sl I t s ∧ (sl I t s : ℤ) - hp (E.nt t s) + 3 ≤ 3 * (cm E t s b - hp (E.nt t s)) := by
  have := hp_lt (E.nt t s) t s
  unfold cm; cases b <;> simp <;> omega

theorem cbE {m : ℤ} (h : 0 ≤ m) (h' : m ≤ (lay E N).N1) : Cb (lay E N).N1 (lay E N).S (2 * m) := Or.inl ⟨m.toNat, by omega, by omega⟩

theorem cbO (j : Jc I K R) : Cb (lay E N).N1 (lay E N).S (2 * (pl j : ℤ) + 1) := Or.inr ⟨pl j, pl_mem E N j, rfl⟩

theorem lay_ok (h : E.Ok) : (lay E N).Ok := by
  have en : (lay E N).N1 = N + 4 * (12 * Fintype.card I + 24 + 24 * Fintype.card (K ⊕ R)) + 100 := rfl
  have cH : ∀ i : I, Cb (lay E N).N1 (lay E N).S (2 * (hp i : ℤ) + 1) := fun i => cbO E N (.inl (i, false))
  have cH4 : ∀ i : I, Cb (lay E N).N1 (lay E N).S (2 * ((hp i : ℤ) + 4) + 1) := fun i => by have := cbO E N (.inl (i, true)); simp only [pl] at this; push_cast at this; exact this
  have cS : ∀ (t : K ⊕ R) (s : Th), Cb (lay E N).N1 (lay E N).S (2 * (sl I t s : ℤ) + 1) := fun t s => cbO E N (.inr (t, s))
  have h15 : ∀ i : I, 15 ≤ hp i := fun i => by unfold hp; omega
  refine ⟨fun κ κ' q => ix_inj q, fun κ => ix_lt κ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp; obtain ⟨j, rfl⟩ := mem_pl E N hp; exact (pl_od E N j).2.2
  · intro p hp; obtain ⟨j, rfl⟩ := mem_pl E N hp; exact (pl_od E N j).2.1
  · rintro (⟨i, s⟩ | ⟨t, s, b⟩ | k)
    · have a := hp_lt' i; have a' := h15 i
      cases s <;> refine ⟨?_, cH4 i, ?_, ?_⟩ <;> first | exact cH i | exact cbE E N (by omega) (by omega)
    · have a := cm_bd E t s b; have a' := sl_lt (I := I) t s; have a'' := h15 (E.nt t s)
      exact ⟨cH _, cbE E N (by omega) (by omega), cbE E N (by omega) (by omega), cS t s⟩
    · have a := sl_lt (I := I) (Sum.inl k : K ⊕ R) .x; have g := h.g01 k
      exact ⟨cS _ _, cbE E N (by omega) (by simp only [sl, off] at a; omega), cS _ _, cS _ _⟩
  · rintro (⟨i, s⟩ | ⟨t, s, b⟩ | k)
    · have a := hp_lt' i
      show 2 * ((hp i : ℤ) + 4) + 1 < _; omega
    · have a := cm_bd E t s b; have a' := sl_lt (I := I) t s; have a'' := h15 (E.nt t s)
      show 2 * (cm E t s b + (sl I t s - hp (E.nt t s))) < _; omega
    · have a := sl_lt (I := I) (Sum.inl k : K ⊕ R) .x; have g := h.g01 k
      show 2 * ((bk I (Sum.inl k : K ⊕ R) : ℤ) + 31 + E.g k) < _
      simp only [sl, off] at a; omega
  · rintro (⟨i, s⟩ | ⟨t, s, b⟩ | k)
    · cases s <;> simp only [lay, o1, o2, o3, o4] <;> omega
    · have a := cm_bd E t s b
      simp only [lay, o1, o2, o3, o4]; omega
    · have g := h.g01 k
      simp only [lay, o1, o2, o3, o4, sl, off]; omega
  · intro r
    have a := sl_lt (I := I) (Sum.inr r : K ⊕ R) .x
    show 3 ≤ (bk I (Sum.inr r : K ⊕ R) : ℤ) + 5 ∧ (bk I (Sum.inr r : K ⊕ R) : ℤ) + 5 + 20 ≤ _
    simp only [sl, off] at a; omega
  · intro r d hd
    show ∃ p ∈ (lay E N).S, (p : ℤ) = (bk I (Sum.inr r : K ⊕ R) : ℤ) + 5 + d
    rcases hd with rfl | rfl | rfl
    · exact ⟨_, pl_mem E N (.inr (.inr r, .x)), by simp only [pl, sl, off]; push_cast; ring⟩
    · exact ⟨_, pl_mem E N (.inr (.inr r, .y)), by simp only [pl, sl, off]; push_cast; ring⟩
    · exact ⟨_, pl_mem E N (.inr (.inr r, .z)), by simp only [pl, sl, off]; push_cast; ring⟩
  · intro r p hp
    obtain ⟨j, rfl⟩ := mem_pl E N hp
    show (bk I (Sum.inr r : K ⊕ R) : ℤ) + 5 - 3 ≤ _ → _ ≤ (bk I (Sum.inr r : K ⊕ R) : ℤ) + 5 + 17 → _ = (bk I (Sum.inr r : K ⊕ R) : ℤ) + 5 - 2 ∨ _ = (bk I (Sum.inr r : K ⊕ R) : ℤ) + 5 + 2 ∨ _ = (bk I (Sum.inr r : K ⊕ R) : ℤ) + 5 + 14
    intro q1 q2
    rcases j with ⟨i, b⟩ | ⟨t, s⟩
    · exfalso
      have := hp_lt i (Sum.inr r : K ⊕ R) .x
      cases b <;> simp only [pl, sl, off] at * <;> omega
    · have a := off_bd t s
      have : t = .inr r := by
        apply ix_inj
        simp only [pl, sl, bk] at q1 q2; omega
      subst this
      cases s <;> simp only [pl, sl, off] <;> omega

/-! ## 2. The numbers -/
open Classical in
/-- the number of the column at the place p -/
noncomputable def fv (v : I → ℝ) (p : ℤ) : ℝ := if h : ∃ j : Jc I K R, (pl j : ℤ) = p then v (E.nm h.choose) else 1 / 2

theorem fv_pl (v : I → ℝ) (j : Jc I K R) : fv E v (pl j : ℤ) = v (E.nm j) := by
  have h : ∃ j' : Jc I K R, (pl j' : ℤ) = pl j := ⟨j, rfl⟩
  unfold fv
  rw [dite_eq_left h]
  congr 2
  exact pl_inj (by exact_mod_cast h.choose_spec)

theorem fv_fr {v : I → ℝ} (h : ∀ i, 0 < v i ∧ v i < 1) : Fr (fv E v) := by
  intro p
  unfold fv
  split_ifs with q
  · exact h _
  · norm_num

theorem fv_h (v : I → ℝ) (i : I) : fv E v (hp i : ℤ) = v i := fv_pl E v (.inl (i, false))

theorem fv_h4 (v : I → ℝ) (i : I) : fv E v ((hp i : ℤ) + 4) = v i := by have := fv_pl E v (.inl (i, true)); simp only [pl] at this; push_cast at this; exact this

theorem fv_s (v : I → ℝ) (t : K ⊕ R) (s : Th) : fv E v (sl I t s : ℤ) = v (E.nt t s) := fv_pl E v (.inr (t, s))

theorem lay_val (h : E.Ok) {v : I → ℝ} (hv : E.Sl v) (hn : E.Nr v) : (lay E N).Val (fv E v) := by
  have e1 : ∀ r, fv E v ((lay E N).e r + 2) = v (E.u r) := fun r => by
    refine (congrArg (fv E v) ?_).trans (fv_s E v (.inr r) .y); simp only [lay, sl, off]; push_cast; ring
  have e2 : ∀ r, fv E v ((lay E N).e r + 14) = v (E.w r) := fun r => by
    refine (congrArg (fv E v) ?_).trans (fv_s E v (.inr r) .z); simp only [lay, sl, off]; push_cast; ring
  have e3 : ∀ r, fv E v ((lay E N).e r - 2) = v (E.m r) := fun r => by
    refine (congrArg (fv E v) ?_).trans (fv_s E v (.inr r) .x); simp only [lay, sl, off]; push_cast; ring
  refine ⟨fv_fr E hv.bd, ?_, ?_, fun r => by rw [e1]; exact (hn r).1, fun r => by rw [e2]; exact (hn r).2, fun r => by rw [e1, e3]; exact h.um v hv.bd hv.ln r, fun r => by rw [e1, e2, e3]; exact hv.sq r⟩
  · rintro (⟨i, s⟩ | ⟨t, s, b⟩ | k)
    · cases s <;> simp only [lay, o1, o2, o3, o4] <;> simp only [vl_even, vl_odd, fv_h, fv_h4] <;> push_cast <;> ring
    · simp only [lay, o1, o2, o3, o4]; simp only [vl_even, vl_odd, fv_h, fv_s]; push_cast; ring
    · have := hv.ln k
      simp only [lay, o1, o2, o3, o4]; simp only [vl_even, vl_odd, fv_s, ES.nt]; simp only [sl, off]; push_cast; linarith
  · rintro (⟨i, s⟩ | ⟨t, s, b⟩ | k)
    · have := hv.bd i
      cases s <;> simp only [lay, o1, o2, o3, o4] <;> simp only [vl_even, vl_odd, fv_h, fv_h4] <;> push_cast <;> linarith
    · have := hv.bd (E.nt t s)
      have a : (sl I t s : ℝ) - hp (E.nt t s) + 3 ≤ 3 * (cm E t s b - hp (E.nt t s)) := by exact_mod_cast (cm_bd E t s b).2.2
      simp only [lay, o1, o2, o3, o4]; simp only [vl_even, vl_odd, fv_h, fv_s]; push_cast; linarith
    · have a1 := hv.bd (E.a k); have a2 := hv.bd (E.b k); have a3 := hv.bd (E.c k)
      have g : (0 : ℝ) ≤ E.g k := by rcases h.g01 k with q | q <;> rw [q] <;> norm_num
      simp only [lay, o1, o2, o3, o4]; simp only [vl_even, vl_odd, fv_s, ES.nt]; simp only [sl, off]; push_cast; linarith

/-! ## 3. Each planar solution is a solution of the system -/
theorem lay_solve (h : E.Ok) {A : ℤ → ℝ × ℝ} (P : PC (lay E N) A) : ∃ v : I → ℝ, E.Sl v ∧ ∀ p ∈ (lay E N).S, A (2 * (p : ℤ) + 1) = pt (p + fv E v p) := by
  have O := lay_ok E N h
  have en : (lay E N).N1 = N + 4 * (12 * Fintype.card I + 24 + 24 * Fintype.card (K ⊕ R)) + 100 := rfl
  have h15 : ∀ i : I, 15 ≤ hp i := fun i => by unfold hp; omega
  have H : ∀ i : I, ∃ x : ℝ, A (2 * (hp i : ℤ) + 1) = pt (hp i + x) ∧ A (2 * ((hp i : ℤ) + 4) + 1) = pt (hp i + 4 + x) := by
    intro i
    have b1 := hp_lt' i; have b2 := h15 i
    have a1 := P.crs (.inl (i, .x)); have a2 := P.crs (.inl (i, .y)); have a3 := P.crs (.inl (i, .z))
    simp only [lay, o1, o2, o3, o4] at a1 a2 a3
    rw [P.evz _ (by omega) (by omega), P.evz _ (by omega) (by omega)] at a1 a2 a3
    simp only [pt] at a1 a2 a3
    push_cast at a1 a2 a3
    obtain ⟨r1, r2, r3⟩ := home (P := (hp i : ℝ)) (u := (A (2 * (hp i : ℤ) + 1)).1) (v := (A (2 * (hp i : ℤ) + 1)).2) (u' := (A (2 * ((hp i : ℤ) + 4) + 1)).1) (v' := (A (2 * ((hp i : ℤ) + 4) + 1)).2)
      (by linear_combination a1) (by linear_combination a2) (by linear_combination a3)
    refine ⟨(A (2 * (hp i : ℤ) + 1)).1 - hp i, Prod.ext ?_ ?_, Prod.ext ?_ ?_⟩
    · simp only [pt]; ring
    · simp only [pt]; rw [r3]; ring
    · simp only [pt]; rw [r1]; ring
    · simp only [pt]; rw [r2]; ring
  choose v h1 h4 using H
  have bd : ∀ i, 0 < v i ∧ v i < 1 := fun i => P.rng O (pl_mem E N (.inl (i, false))) (by have := h15 i; simp only [pl]; omega) (h1 i)
  have cp : ∀ t s, A (2 * (sl I t s : ℤ) + 1) = pt (sl I t s + v (E.nt t s)) := by
    intro t s
    have b1 := hp_lt (E.nt t s) t s; have b2 := h15 (E.nt t s); have b3 := sl_lt (I := I) t s
    have k := bd (E.nt t s)
    have c1 := cm_bd E t s false; have c2 := cm_bd E t s true
    have a1 := P.crs (.inr (.inl (t, s, false))); have a2 := P.crs (.inr (.inl (t, s, true)))
    have cc : cm E t s true = cm E t s false + 1 := by unfold cm; simp
    simp only [lay, o1, o2, o3, o4] at a1 a2
    rw [P.evz _ (by omega) (by omega), P.evz _ (by omega) (by omega), h1] at a1 a2
    rw [cc] at a2
    simp only [pt] at a1 a2
    push_cast at a1 a2
    have m2 : (hp (E.nt t s) : ℝ) + 2 ≤ cm E t s false := by exact_mod_cast c1.1
    have D0 : (hp (E.nt t s) : ℝ) + 24 ≤ sl I t s := by exact_mod_cast b1
    obtain ⟨r1, r2⟩ := copy (u := (hp (E.nt t s) : ℝ) + v (E.nt t s)) (U := (A (2 * (sl I t s : ℤ) + 1)).1) (V := (A (2 * (sl I t s : ℤ) + 1)).2) (i := (cm E t s false : ℝ)) (D := (sl I t s : ℝ) - hp (E.nt t s))
      (by linear_combination a1) (by linear_combination a2) (by intro q; linarith) (by intro q; linarith)
    exact Prod.ext (by rw [r1]; simp only [pt]; ring) (by rw [r2]; simp only [pt]; ring)
  have ln : ∀ k, v (E.a k) + v (E.b k) = v (E.c k) + E.g k := by
    intro k
    have a := P.crs (.inr (.inr k))
    have g := h.g01 k
    have b3 := sl_lt (I := I) (Sum.inl k : K ⊕ R) .x
    simp only [lay, o1, o2, o3, o4] at a
    rw [cp, cp, cp, P.evz _ (by omega) (by simp only [sl, off] at b3; omega)] at a
    simp only [pt, sl, off, ES.nt] at a
    push_cast at a
    have a1 := bd (E.a k); have a2 := bd (E.b k); have a3 := bd (E.c k)
    have g0 : (0 : ℝ) ≤ E.g k := by rcases g with q | q <;> rw [q] <;> norm_num
    have key : (28 + (E.g k : ℝ) - v (E.c k)) * (4 + v (E.b k) - v (E.a k)) * (v (E.a k) + v (E.b k) - v (E.c k) - E.g k) = 0 := by linear_combination a
    have := (mul_eq_zero.1 key).resolve_left (mul_pos (by linarith) (by linarith)).ne'
    linarith
  refine ⟨v, ⟨bd, ln, fun r => ?_⟩, ?_⟩
  · have x1 := cp (.inr r) .x; have x2 := cp (.inr r) .y; have x3 := cp (.inr r) .z
    have k := bd (E.w r)
    have q := P.sq r (v (E.u r)) (v (E.m r)) (v (E.w r))
      (by have e : 2 * (lay E N).e r + 5 = 2 * (sl I (Sum.inr r : K ⊕ R) .y : ℤ) + 1 := by simp only [lay, sl, off]; push_cast; ring
          rw [e, x2]; simp only [lay, sl, off, ES.nt]; congr 1; push_cast; ring)
      (by have e : 2 * (lay E N).e r + -3 = 2 * (sl I (Sum.inr r : K ⊕ R) .x : ℤ) + 1 := by simp only [lay, sl, off]; push_cast; ring
          rw [e, x1]; simp only [lay, sl, off, ES.nt]; congr 1; push_cast; ring)
      (by have e : 2 * (lay E N).e r + 29 = 2 * (sl I (Sum.inr r : K ⊕ R) .z : ℤ) + 1 := by simp only [lay, sl, off]; push_cast; ring
          rw [e, x3]; simp only [lay, sl, off, ES.nt]; congr 1; push_cast; ring) (by linarith)
    have um := h.um v bd ln r
    have s : v (E.u r) + v (E.m r) = 2 / 3 := by linarith
    rw [s] at q
    linarith
  · intro p hp
    obtain ⟨j, rfl⟩ := mem_pl E N hp
    rw [fv_pl]
    rcases j with ⟨i, b⟩ | ⟨t, s⟩
    · cases b
      · exact h1 i
      · have := h4 i
        simp only [pl, ES.nm]; push_cast; exact this
    · exact cp t s

/-- the fields: the columns are in L exactly if all values are in L -/
theorem lay_field (v : I → ℝ) (L : Subfield ℝ) : (∀ x ∈ XS (lay E N).S (fv E v), x ∈ L) ↔ ∀ i, v i ∈ L := by
  constructor
  · intro q i
    have := q _ (mem_XS.2 ⟨_, pl_mem E N (.inl (i, false)), rfl⟩)
    rw [vl_odd, fv_pl] at this
    have k := L.sub_mem this (natCast_mem L (pl (.inl (i, false) : Jc I K R)))
    simpa [ES.nm] using k
  · intro q x hx
    obtain ⟨p, hp, rfl⟩ := mem_XS.1 hx
    obtain ⟨j, rfl⟩ := mem_pl E N hp
    rw [vl_odd, fv_pl]
    exact L.add_mem (by simp) (q _)

end

end PT4.Gf
