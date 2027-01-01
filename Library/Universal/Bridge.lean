/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Universal.Lay
public import Library.BasicSys.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds a part of the argument that follows: only the facts that are used in this repository.

THE BRIDGE FROM THE SYSTEMS OF ELEMENTARY STEPS TO THE ENGINE. For each system A with the facts `A.Ok` and each N there is an input of the engine (PT4.Eng.Input) whose points are the solutions of A, with more than N integer columns; the columns of a solution v are in a subfield L of R exactly if all v_j are in L; and each name j has a fixed place P_j with the column P_j + v_j.
Six more names with the values 1/12, 1/6, 1/3, 1/2, 7/12, 2/3, forced by the sums z1+z1=z2, z2+z2=z4, z4+z2=h, h+z1=k, k+h=z1+1, z4+z4=z8. For each square step (p, m, q) seven more names, forced by the sums u + z2 = p, u + m' = z8, q + q = d + 1, s + p = d + 1, s + s = s2, s2 + s = s3 + 1, s3 + z1 = w; so u = p - 1/6, m' = 5/6 - p, w = 6 q - 3 p - 11/12. With these values 14 + w = (3/2)((2+u)^2 + (-2+m')^2) is the same as 2 (q + 3) = (p + 2)^2. Near p = 2/3 (error < 1/1000) all these values are in (0,1), |u - 1/2| < 1/1000 and |w - 5/12| < 14/1000.

Notes on the statements. Of `Ok` the parts g01 and near are used; the part neg (m is the name of 1 - p) is not used. `sys_classes` is the engine for these inputs.

=== STATEMENTS
* ext_sl, sl_ext : Words. An elementary system A on n names is a finite list of steps v_a + v_b = v_c + g with g an integer and square steps (p, j, q): 2 (v_q + 3) = (v_p + 2)^2; a solution gives each name a value strictly between 0 and 1 so that each step holds. A is good (`A.Ok`) if each g is 0 or 1, v_j = 1 - v_p follows from the sums and the bounds, and v_p is within 1/1000 of 2/3 at each solution.
* ext_of : The sums force the values of the new names
-/

/-! # Universal: bridge

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module PT4.Red PT4.Arith PT4.Cls

namespace PT4.Gf

/-- the names of the constants -/
inductive Cn | z1 | z2 | z4 | h | k | z8

/-- the names of a square step -/
inductive Sn | u | m | d | s | s2 | s3 | w

/-- the sums of the constants -/
inductive Kc | a | b | c | d | e | f

/-- the sums of a square step -/
inductive Kr | a | b | c | d | e | f | g

deriving instance DecidableEq for Cn, Sn, Kc, Kr

instance : Fintype Cn := ⟨{.z1, .z2, .z4, .h, .k, .z8}, fun t => by cases t <;> decide⟩

instance : Fintype Sn := ⟨{.u, .m, .d, .s, .s2, .s3, .w}, fun t => by cases t <;> decide⟩

instance : Fintype Kc := ⟨{.a, .b, .c, .d, .e, .f}, fun t => by cases t <;> decide⟩

instance : Fintype Kr := ⟨{.a, .b, .c, .d, .e, .f, .g}, fun t => by cases t <;> decide⟩

variable (A : PT4.Ari.Sys)

abbrev In := Fin A.n ⊕ Cn ⊕ Fin A.sq.length × Sn

abbrev Kn := Fin A.lin.length ⊕ Kc ⊕ Fin A.sq.length × Kr

/-- the four parts of a sum -/
def rel : Kn A → In A × In A × In A × ℤ
  | .inl i => (.inl (A.lin.get i).1, .inl (A.lin.get i).2.1, .inl (A.lin.get i).2.2.1, (A.lin.get i).2.2.2)
  | .inr (.inl .a) => (.inr (.inl .z1), .inr (.inl .z1), .inr (.inl .z2), 0)
  | .inr (.inl .b) => (.inr (.inl .z2), .inr (.inl .z2), .inr (.inl .z4), 0)
  | .inr (.inl .c) => (.inr (.inl .z4), .inr (.inl .z2), .inr (.inl .h), 0)
  | .inr (.inl .d) => (.inr (.inl .h), .inr (.inl .z1), .inr (.inl .k), 0)
  | .inr (.inl .e) => (.inr (.inl .k), .inr (.inl .h), .inr (.inl .z1), 1)
  | .inr (.inl .f) => (.inr (.inl .z4), .inr (.inl .z4), .inr (.inl .z8), 0)
  | .inr (.inr (r, .a)) => (.inr (.inr (r, .u)), .inr (.inl .z2), .inl (A.sq.get r).1, 0)
  | .inr (.inr (r, .b)) => (.inr (.inr (r, .u)), .inr (.inr (r, .m)), .inr (.inl .z8), 0)
  | .inr (.inr (r, .c)) => (.inl (A.sq.get r).2.2, .inl (A.sq.get r).2.2, .inr (.inr (r, .d)), 1)
  | .inr (.inr (r, .d)) => (.inr (.inr (r, .s)), .inl (A.sq.get r).1, .inr (.inr (r, .d)), 1)
  | .inr (.inr (r, .e)) => (.inr (.inr (r, .s)), .inr (.inr (r, .s)), .inr (.inr (r, .s2)), 0)
  | .inr (.inr (r, .f)) => (.inr (.inr (r, .s2)), .inr (.inr (r, .s)), .inr (.inr (r, .s3)), 1)
  | .inr (.inr (r, .g)) => (.inr (.inr (r, .s3)), .inr (.inl .z1), .inr (.inr (r, .w)), 0)

/-- the larger system -/
def big : ES (In A) (Kn A) (Fin A.sq.length) where
  a := fun k => (rel A k).1
  b := fun k => (rel A k).2.1
  c := fun k => (rel A k).2.2.1
  g := fun k => (rel A k).2.2.2
  u := fun r => .inr (.inr (r, .u))
  m := fun r => .inr (.inr (r, .m))
  w := fun r => .inr (.inr (r, .w))

/-- the values of the constants -/
noncomputable def cv : Cn → ℝ
  | .z1 => 1 / 12 | .z2 => 1 / 6 | .z4 => 1 / 3 | .h => 1 / 2 | .k => 7 / 12 | .z8 => 2 / 3

/-- the values of the names of a square step -/
noncomputable def sv (p q : ℝ) : Sn → ℝ
  | .u => p - 1 / 6 | .m => 5 / 6 - p | .d => 2 * q - 1 | .s => 2 * q - p | .s2 => 4 * q - 2 * p | .s3 => 6 * q - 3 * p - 1 | .w => 6 * q - 3 * p - 11 / 12

/-- the extension of a solution -/
noncomputable def ext (v : Fin A.n → ℝ) : In A → ℝ
  | .inl i => v i
  | .inr (.inl c) => cv c
  | .inr (.inr (r, t)) => sv (v (A.sq.get r).1) (v (A.sq.get r).2.2) t

variable {A}

/-- the sums force the values of the new names -/
theorem ext_of {x : In A → ℝ} (l : ∀ k, x ((big A).a k) + x ((big A).b k) = x ((big A).c k) + (big A).g k) : x = ext A (fun i => x (.inl i)) := by
  have a1 := l (.inr (.inl .a)); have a2 := l (.inr (.inl .b)); have a3 := l (.inr (.inl .c)); have a4 := l (.inr (.inl .d)); have a5 := l (.inr (.inl .e)); have a6 := l (.inr (.inl .f))
  simp only [big, rel] at a1 a2 a3 a4 a5 a6
  push_cast at a1 a2 a3 a4 a5 a6
  funext i
  rcases i with i | c | ⟨r, t⟩
  · rfl
  · cases c <;> simp only [ext, cv] <;> linarith
  · have b1 := l (.inr (.inr (r, .a))); have b2 := l (.inr (.inr (r, .b))); have b3 := l (.inr (.inr (r, .c))); have b4 := l (.inr (.inr (r, .d))); have b5 := l (.inr (.inr (r, .e)))
    have b6 := l (.inr (.inr (r, .f))); have b7 := l (.inr (.inr (r, .g)))
    simp only [big, rel] at b1 b2 b3 b4 b5 b6 b7
    push_cast at b1 b2 b3 b4 b5 b6 b7
    cases t <;> simp only [ext, sv] <;> linarith

theorem big_ok (h : A.Ok) : (big A).Ok where
  g01 := by
    rintro (i | c | ⟨r, t⟩)
    · exact h.g01 _ (List.get_mem _ i)
    · cases c <;> simp [big, rel]
    · cases t <;> simp [big, rel]
  um := by
    intro v _ l r
    have e := ext_of l
    rw [e]; simp only [big, ext, sv]; ring

theorem sq_near {p q : ℝ} (n : |p - 2 / 3| < 1 / 1000) (s : 2 * (q + 3) = (p + 2) ^ 2) : 5 / 9 - 27 / 10000 < q ∧ q < 5 / 9 + 27 / 10000 ∧ |6 * q - 3 * p - 11 / 12 - 5 / 12| < 14 / 1000 := by
  rw [abs_lt] at n ⊢
  obtain ⟨n1, n2⟩ := n
  have e : q = (p + 2) ^ 2 / 2 - 3 := by linarith
  subst e
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [mul_pos (by linarith : 0 < p - 2 / 3 + 1 / 1000) (by linarith : 0 < 1 / 1000 - (p - 2 / 3))]

/-- the extension of a solution is a solution near the given numbers -/
theorem ext_sl (h : A.Ok) {v : Fin A.n → ℝ} (hv : v ∈ A.Sol) : (big A).Sl (ext A v) ∧ (big A).Nr (ext A v) := by
  have nr := fun r : Fin A.sq.length => h.near v hv _ (List.get_mem A.sq r)
  have sq := fun r : Fin A.sq.length => hv.2 _ (List.get_mem A.sq r)
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · rintro (i | c | ⟨r, t⟩)
    · exact hv.1.1 i
    · cases c <;> simp only [ext, cv] <;> norm_num
    · obtain ⟨q1, q2, -⟩ := sq_near (nr r) (sq r)
      have n := nr r; rw [abs_lt] at n
      cases t <;> simp only [ext, sv] <;> constructor <;> linarith
  · rintro (i | c | ⟨r, t⟩)
    · exact hv.1.2 _ (List.get_mem A.lin i)
    · cases c <;> simp only [big, rel, ext, cv] <;> push_cast <;> norm_num
    · cases t <;> simp only [big, rel, ext, sv, cv] <;> push_cast <;> ring
  · intro r
    have s := sq r
    simp only [big, ext, sv]
    linear_combination 3 * s
  · intro r
    have n := nr r
    refine ⟨?_, (sq_near n (sq r)).2.2⟩
    simp only [big, ext, sv]
    rw [show v (A.sq.get r).1 - 1 / 6 - 1 / 2 = v (A.sq.get r).1 - 2 / 3 by ring]; exact n

/-- each solution of the larger system is the extension of a solution -/
theorem sl_ext {x : In A → ℝ} (hx : (big A).Sl x) : ∃ v ∈ A.Sol, ext A v = x := by
  have e := ext_of hx.ln
  refine ⟨fun i => x (.inl i), ⟨⟨fun i => hx.bd _, fun r hr => ?_⟩, fun r hr => ?_⟩, e.symm⟩
  · obtain ⟨i, rfl⟩ := List.get_of_mem hr
    exact hx.ln (.inl i)
  · obtain ⟨i, rfl⟩ := List.get_of_mem hr
    have s := hx.sq i
    rw [e] at s
    simp only [big, ext, sv] at s
    linear_combination s / 3

theorem ext_in {v : Fin A.n → ℝ} {L : Subfield ℝ} : (∀ i, ext A v i ∈ L) ↔ ∀ j, v j ∈ L := by
  constructor
  · exact fun q j => q (.inl j)
  · intro q i
    have n : ∀ t : ℚ, (t : ℝ) ∈ L := fun t => SubfieldClass.ratCast_mem L t
    have c : ∀ t : Cn, cv t ∈ L := by
      intro t
      cases t <;> simp only [cv]
      · simpa using n (1 / 12)
      · simpa using n (1 / 6)
      · simpa using n (1 / 3)
      · simpa using n (1 / 2)
      · simpa using n (7 / 12)
      · simpa using n (2 / 3)
    have two : (2 : ℝ) ∈ L := by simpa using n 2
    have three : (3 : ℝ) ∈ L := by simpa using n 3
    rcases i with i | t | ⟨r, t⟩
    · exact q i
    · exact c t
    · have hp := q (A.sq.get r).1; have hq := q (A.sq.get r).2.2
      have hs : 2 * v (A.sq.get r).2.2 - v (A.sq.get r).1 ∈ L := L.sub_mem (L.mul_mem two hq) hp
      have h1 := L.one_mem
      have h6 : (1 / 6 : ℝ) ∈ L := c .z2
      cases t <;> simp only [ext, sv]
      · exact L.sub_mem hp h6
      · have : (5 / 6 : ℝ) - v (A.sq.get r).1 = 1 - 1 / 6 - v (A.sq.get r).1 := by ring
        rw [this]; exact L.sub_mem (L.sub_mem h1 h6) hp
      · exact L.sub_mem (L.mul_mem two hq) h1
      · exact hs
      · have : 4 * v (A.sq.get r).2.2 - 2 * v (A.sq.get r).1 = 2 * (2 * v (A.sq.get r).2.2 - v (A.sq.get r).1) := by ring
        rw [this]; exact L.mul_mem two hs
      · have : 6 * v (A.sq.get r).2.2 - 3 * v (A.sq.get r).1 - 1 = 3 * (2 * v (A.sq.get r).2.2 - v (A.sq.get r).1) - 1 := by ring
        rw [this]; exact L.sub_mem (L.mul_mem three hs) h1
      · have : 6 * v (A.sq.get r).2.2 - 3 * v (A.sq.get r).1 - 11 / 12 = 3 * (2 * v (A.sq.get r).2.2 - v (A.sq.get r).1) - 1 + 1 / 12 := by ring
        rw [this]; exact L.add_mem (L.sub_mem (L.mul_mem three hs) h1) (c .z1)

end PT4.Gf
