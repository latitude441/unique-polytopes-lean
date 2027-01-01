/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.Naturality

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
A STEP SYSTEM FOR EACH FINITE SYSTEM OF SUMS AND PRODUCTS AT THE POINT 0, OVER EVERY ℝ-ALGEBRA. For a finite list S of equations x_a + x_b = x_c and x_p x_q = x_r (variables I) there is a step system `sy S` (`ES` of `Library/LocalStructure/Helpers.lean`) such that for every commutative ℝ-algebra A the solutions z of its
sums and square steps over A are exactly the points zz x, x a solution of S over A. The point x = 0 has rational values in (0,1) and the bounds Nr.
HAND PROOF. Names of constants 1/12, 1/6, 1/3, 1/2, 7/12, 2/3 as in `Library/Universal/Bridge.lean`. For each d in a list of quantities (each variable, and x_p + x_q for each product) the names m = 1/6 + d, u = 1/2 - d, 1/3 + 2d, 2/3 + 4d, 1/3 + 8d, 5/6 + 5d, 1/6 + 13d, and p = 1/6 + e, 1/3 + 2e, 1/2 + 3e, 7/12 + 3e, w = 5/12 + 3e - 13d,
each forced by one sum. The square step 14 + w = (3/2)((2+u)^2 + (m-2)^2) is 3e = 3d^2. For a product: 1/3 + x_p + x_q is the sum of two names, so d = x_p + x_q for the third quantity, and 2/3 + 2 x_r + x_p^2 + x_q^2 = 1/2 + (1/6 + (x_p + x_q)^2), so 2 x_r = 2 x_p x_q.
All identities use rational numbers only, and the only divisions are by 2, 6, 12, which are units in an ℝ-algebra; so they hold over A.
FIDELITY. `Qs.Pt S x` is the list of the equations over A. `zz_of`: each solution of the sums and square steps over A is zz x with S.Pt x. `zz_ln`, `zz_sq`: the converse. No hypothesis on S or A. `sy_only`: if 0 is the only real solution of S with |x_i| < 1, then `sy S` has exactly one real solution (ES.Sl).

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
For each finite system S of equations x_a + x_b = x_c and x_p x_q = x_r there is a good step system whose solutions over each commutative R-algebra A are given exactly by the solutions of S over A (`zz_of`, `toPt_bij`). If 0 is the only real solution of S in the open cube (-1,1)^I, the step system has exactly one real solution (`sy_only`), and this one is rational.
-/

/-! # Local structure: square systems

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo PT4.Nil PT4.LocSch
set_option linter.unusedSectionVars false
namespace PT4.LocSb

/-- a system of sums x_a + x_b = x_c and products x_p x_q = x_r -/
structure Qs (I K P : Type) where
  a : K → I
  b : K → I
  c : K → I
  p : P → I
  q : P → I
  r : P → I

/-- the solutions over a ring -/
structure Qs.Pt {I K P : Type} (S : Qs I K P) {A : Type} [CommRing A] (x : I → A) : Prop where
  s : ∀ k, x (S.a k) + x (S.b k) = x (S.c k)
  t : ∀ k, x (S.p k) * x (S.q k) = x (S.r k)

/-- the names of a square -/
inductive Sq | m | u | a2 | a4 | a8 | a5 | a13 | p | p2 | p3 | r | w

/-- the sums of a square -/
inductive Sk | a | b | c | d | e | f | g | h | i | j

/-- the names of a product -/
inductive Pr | q | t2 | t3 | t4

/-- the sums of a product -/
inductive Pk | a | b | c | d | e | f

deriving instance DecidableEq for Sq, Sk, Pr, Pk

instance : Fintype Sq := ⟨{.m, .u, .a2, .a4, .a8, .a5, .a13, .p, .p2, .p3, .r, .w}, fun t => by cases t <;> decide⟩

instance : Fintype Sk := ⟨{.a, .b, .c, .d, .e, .f, .g, .h, .i, .j}, fun t => by cases t <;> decide⟩

instance : Fintype Pr := ⟨{.q, .t2, .t3, .t4}, fun t => by cases t <;> decide⟩

instance : Fintype Pk := ⟨{.a, .b, .c, .d, .e, .f}, fun t => by cases t <;> decide⟩

abbrev Nm (I K P : Type) := Cn ⊕ (I ⊕ P) × Sq ⊕ P × Pr ⊕ K

abbrev Km (I K P : Type) := Kc ⊕ (I ⊕ P) × Sk ⊕ P × Pk ⊕ K × Bool

section

variable {I K P : Type} (S : Qs I K P)
/-- a constant -/
abbrev nc (c : Cn) : Nm I K P := .inl c

/-- a name of a square -/
abbrev ns (d : I ⊕ P) (t : Sq) : Nm I K P := .inr (.inl (d, t))

/-- a name of a product -/
abbrev np (s : P) (t : Pr) : Nm I K P := .inr (.inr (.inl (s, t)))

/-- the name of a sum -/
abbrev nk (k : K) : Nm I K P := .inr (.inr (.inr k))

/-- the four parts of a sum -/
def srel : Km I K P → Nm I K P × Nm I K P × Nm I K P × ℤ
  | .inl .a => (nc .z1, nc .z1, nc .z2, 0)
  | .inl .b => (nc .z2, nc .z2, nc .z4, 0)
  | .inl .c => (nc .z4, nc .z2, nc .h, 0)
  | .inl .d => (nc .h, nc .z1, nc .k, 0)
  | .inl .e => (nc .k, nc .h, nc .z1, 1)
  | .inl .f => (nc .z4, nc .z4, nc .z8, 0)
  | .inr (.inl (d, .a)) => (ns d .u, ns d .m, nc .z8, 0)
  | .inr (.inl (d, .b)) => (ns d .m, ns d .m, ns d .a2, 0)
  | .inr (.inl (d, .c)) => (ns d .a2, ns d .a2, ns d .a4, 0)
  | .inr (.inl (d, .d)) => (ns d .a4, ns d .a4, ns d .a8, 1)
  | .inr (.inl (d, .e)) => (ns d .a4, ns d .m, ns d .a5, 0)
  | .inr (.inl (d, .f)) => (ns d .a8, ns d .a5, ns d .a13, 1)
  | .inr (.inl (d, .g)) => (ns d .p, ns d .p, ns d .p2, 0)
  | .inr (.inl (d, .h)) => (ns d .p2, ns d .p, ns d .p3, 0)
  | .inr (.inl (d, .i)) => (ns d .p3, nc .z1, ns d .r, 0)
  | .inr (.inl (d, .j)) => (ns d .w, ns d .a13, ns d .r, 0)
  | .inr (.inr (.inl (s, .a))) => (ns (.inl (S.p s)) .m, ns (.inl (S.q s)) .m, np s .q, 0)
  | .inr (.inr (.inl (s, .b))) => (ns (.inr s) .m, nc .z2, np s .q, 0)
  | .inr (.inr (.inl (s, .c))) => (ns (.inl (S.r s)) .m, ns (.inl (S.r s)) .m, np s .t2, 0)
  | .inr (.inr (.inl (s, .d))) => (np s .t2, ns (.inl (S.p s)) .p, np s .t3, 0)
  | .inr (.inr (.inl (s, .e))) => (np s .t3, ns (.inl (S.q s)) .p, np s .t4, 0)
  | .inr (.inr (.inl (s, .f))) => (ns (.inr s) .p, nc .h, np s .t4, 0)
  | .inr (.inr (.inr (k, false))) => (ns (.inl (S.a k)) .m, ns (.inl (S.b k)) .m, nk k, 0)
  | .inr (.inr (.inr (k, true))) => (ns (.inl (S.c k)) .m, nc .z2, nk k, 0)

/-- THE STEP SYSTEM -/
def sy : ES (Nm I K P) (Km I K P) (I ⊕ P) where
  a := fun k => (srel S k).1
  b := fun k => (srel S k).2.1
  c := fun k => (srel S k).2.2.1
  g := fun k => (srel S k).2.2.2
  u := fun d => ns d .u
  m := fun d => ns d .m
  w := fun d => ns d .w

/-- the values at the point 0 -/
noncomputable def bv : Nm I K P → ℝ
  | .inl c => cv c
  | .inr (.inl (_, t)) => match t with
    | .m => 1 / 6 | .u => 1 / 2 | .a2 => 1 / 3 | .a4 => 2 / 3 | .a8 => 1 / 3 | .a5 => 5 / 6 | .a13 => 1 / 6 | .p => 1 / 6 | .p2 => 1 / 3 | .p3 => 1 / 2 | .r => 7 / 12 | .w => 5 / 12
  | .inr (.inr (.inl (_, t))) => match t with
    | .q => 1 / 3 | .t2 => 1 / 3 | .t3 => 1 / 2 | .t4 => 2 / 3
  | .inr (.inr (.inr _)) => 1 / 3

section

variable {A : Type} [CommRing A]
/-- the quantities that are squared -/
def dl (x : I → A) : I ⊕ P → A
  | .inl i => x i
  | .inr s => x (S.p s) + x (S.q s)

/-- the deviations from the point 0 -/
def dv (x : I → A) : Nm I K P → A
  | .inl _ => 0
  | .inr (.inl (d, t)) => match t with
    | .m => dl S x d | .u => -dl S x d | .a2 => 2 * dl S x d | .a4 => 4 * dl S x d | .a8 => 8 * dl S x d | .a5 => 5 * dl S x d | .a13 => 13 * dl S x d
    | .p => dl S x d ^ 2 | .p2 => 2 * dl S x d ^ 2 | .p3 => 3 * dl S x d ^ 2 | .r => 3 * dl S x d ^ 2 | .w => 3 * dl S x d ^ 2 - 13 * dl S x d
  | .inr (.inr (.inl (s, t))) => match t with
    | .q => x (S.p s) + x (S.q s) | .t2 => 2 * x (S.r s) | .t3 => 2 * x (S.r s) + x (S.p s) ^ 2 | .t4 => 2 * x (S.r s) + x (S.p s) ^ 2 + x (S.q s) ^ 2
  | .inr (.inr (.inr k)) => x (S.a k) + x (S.b k)

variable [Algebra ℝ A]
/-- THE POINT OF A SOLUTION -/
noncomputable def zz (x : I → A) (n : Nm I K P) : A := algebraMap ℝ A (bv n) + dv S x n

theorem bv_ln (k : Km I K P) : bv ((sy S).a k) + bv ((sy S).b k) = bv ((sy S).c k) + ((sy S).g k : ℝ) := by
  rcases k with c | ⟨d, t⟩ | ⟨s, t⟩ | ⟨k, b⟩
  · cases c <;> simp only [sy, srel, bv, cv] <;> push_cast <;> norm_num
  · cases t <;> simp only [sy, srel, bv, cv] <;> push_cast <;> norm_num
  · cases t <;> simp only [sy, srel, bv, cv] <;> push_cast <;> norm_num
  · cases b <;> simp only [sy, srel, bv, cv] <;> push_cast <;> norm_num

theorem dv_ln {x : I → A} (hx : S.Pt x) (k : Km I K P) : dv S x ((sy S).a k) + dv S x ((sy S).b k) = dv S x ((sy S).c k) := by
  rcases k with c | ⟨d, t⟩ | ⟨s, t⟩ | ⟨k, b⟩
  · cases c <;> simp only [sy, srel, dv] <;> ring
  · cases t <;> simp only [sy, srel, dv] <;> ring
  · have e := hx.t s
    cases t <;> simp only [sy, srel, dv, dl] <;> first | ring1 | linear_combination -2 * e | linear_combination 2 * e
  · have e := hx.s k
    cases b <;> simp only [sy, srel, dv, dl]
    linear_combination -e

theorem zz_ln {x : I → A} (hx : S.Pt x) (k : Km I K P) : zz S x ((sy S).a k) + zz S x ((sy S).b k) = zz S x ((sy S).c k) + ((sy S).g k : A) := by
  have e := congrArg (algebraMap ℝ A) (bv_ln S k)
  simp only [map_add, map_intCast] at e
  unfold zz
  linear_combination e + dv_ln S hx k

/-- the constants as multiples of 1/12 -/
theorem c12 (A : Type) [CommRing A] [Algebra ℝ A] : 12 * algebraMap ℝ A (1 / 12) = 1 ∧ algebraMap ℝ A (1 / 6) = 2 * algebraMap ℝ A (1 / 12) ∧ algebraMap ℝ A (1 / 2) = 6 * algebraMap ℝ A (1 / 12) ∧
    algebraMap ℝ A (5 / 12) = 5 * algebraMap ℝ A (1 / 12) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← map_ofNat (algebraMap ℝ A) 12, ← map_mul]; norm_num
  · rw [← map_ofNat (algebraMap ℝ A) 2, ← map_mul]; norm_num
  · rw [← map_ofNat (algebraMap ℝ A) 6, ← map_mul]; norm_num
  · rw [← map_ofNat (algebraMap ℝ A) 5, ← map_mul]; norm_num

theorem zz_sq (x : I → A) (d : I ⊕ P) : 2 * (14 + zz S x ((sy S).w d)) = 3 * ((2 + zz S x ((sy S).u d)) ^ 2 + (-2 + zz S x ((sy S).m d)) ^ 2) := by
  obtain ⟨h, h2, h6, h5⟩ := c12 A
  simp only [sy, zz, bv, dv]
  rw [h2, h6, h5]
  linear_combination (-10 * algebraMap ℝ A (1 / 12) - 4 + 2 * dl S x d) * h

theorem can {n : ℕ} (hn : n ≠ 0) {a : A} (h : (n : A) * a = 0) : a = 0 := by
  have e : algebraMap ℝ A ((n : ℝ)⁻¹) * (n : A) = 1 := by
    rw [← map_natCast (algebraMap ℝ A) n, ← map_mul, inv_mul_cancel₀ (by exact_mod_cast hn), map_one]
  calc a = (algebraMap ℝ A ((n : ℝ)⁻¹) * (n : A)) * a := by rw [e, one_mul]
    _ = 0 := by rw [mul_assoc, h, mul_zero]

/-- EACH SOLUTION OF THE STEP SYSTEM OVER A IS THE POINT OF A SOLUTION OF S -/
theorem zz_of {z : Nm I K P → A} (ln : ∀ k, z ((sy S).a k) + z ((sy S).b k) = z ((sy S).c k) + ((sy S).g k : A))
    (sq : ∀ d, 2 * (14 + z ((sy S).w d)) = 3 * ((2 + z ((sy S).u d)) ^ 2 + (-2 + z ((sy S).m d)) ^ 2)) :
    ∃ x : I → A, S.Pt x ∧ z = zz S x := by
  obtain ⟨D, hD⟩ : ∃ D : Nm I K P → A, ∀ n, z n = algebraMap ℝ A (bv n) + D n := ⟨fun n => z n - algebraMap ℝ A (bv n), fun n => by ring⟩
  have l : ∀ k, D ((sy S).a k) + D ((sy S).b k) = D ((sy S).c k) := fun k => by
    have e := congrArg (algebraMap ℝ A) (bv_ln S k)
    simp only [map_add, map_intCast] at e
    have k' := ln k
    rw [hD, hD, hD] at k'
    linear_combination k' - e
  have a1 := l (.inl .a); have a2 := l (.inl .b); have a3 := l (.inl .c); have a4 := l (.inl .d); have a5 := l (.inl .e); have a6 := l (.inl .f)
  simp only [sy, srel] at a1 a2 a3 a4 a5 a6
  have z1 : D (nc .z1) = 0 := can (n := 12) (by norm_num) (by push_cast; linear_combination 6 * a1 + 2 * a2 + 2 * a3 + a4 + a5)
  have z2 : D (nc .z2) = 0 := by linear_combination 2 * z1 - a1
  have z4 : D (nc .z4) = 0 := by linear_combination 2 * z2 - a2
  have zh : D (nc .h) = 0 := by linear_combination z4 + z2 - a3
  have zk : D (nc .k) = 0 := by linear_combination zh + z1 - a4
  have z8 : D (nc .z8) = 0 := by linear_combination 2 * z4 - a6
  -- the names of a square
  have s0 : ∀ d, D (ns d .u) = -D (ns d .m) ∧ D (ns d .a2) = 2 * D (ns d .m) ∧ D (ns d .a4) = 4 * D (ns d .m) ∧ D (ns d .a8) = 8 * D (ns d .m) ∧ D (ns d .a5) = 5 * D (ns d .m) ∧ D (ns d .a13) = 13 * D (ns d .m) ∧
      D (ns d .p2) = 2 * D (ns d .p) ∧ D (ns d .p3) = 3 * D (ns d .p) ∧ D (ns d .r) = 3 * D (ns d .p) ∧ D (ns d .w) = 3 * D (ns d .p) - 13 * D (ns d .m) ∧ D (ns d .p) = D (ns d .m) ^ 2 := by
    intro d
    have b1 := l (.inr (.inl (d, .a))); have b2 := l (.inr (.inl (d, .b))); have b3 := l (.inr (.inl (d, .c))); have b4 := l (.inr (.inl (d, .d))); have b5 := l (.inr (.inl (d, .e)))
    have b6 := l (.inr (.inl (d, .f))); have b7 := l (.inr (.inl (d, .g))); have b8 := l (.inr (.inl (d, .h))); have b9 := l (.inr (.inl (d, .i))); have b10 := l (.inr (.inl (d, .j)))
    simp only [sy, srel] at b1 b2 b3 b4 b5 b6 b7 b8 b9 b10
    have e1 : D (ns d .u) = -D (ns d .m) := by linear_combination b1 + z8
    have e2 : D (ns d .a2) = 2 * D (ns d .m) := by linear_combination -b2
    have e3 : D (ns d .a4) = 4 * D (ns d .m) := by linear_combination -b3 + 2 * e2
    have e4 : D (ns d .a8) = 8 * D (ns d .m) := by linear_combination -b4 + 2 * e3
    have e5 : D (ns d .a5) = 5 * D (ns d .m) := by linear_combination -b5 + e3
    have e6 : D (ns d .a13) = 13 * D (ns d .m) := by linear_combination -b6 + e4 + e5
    have e7 : D (ns d .p2) = 2 * D (ns d .p) := by linear_combination -b7
    have e8 : D (ns d .p3) = 3 * D (ns d .p) := by linear_combination -b8 + e7
    have e9 : D (ns d .r) = 3 * D (ns d .p) := by linear_combination -b9 + e8 + z1
    have e10 : D (ns d .w) = 3 * D (ns d .p) - 13 * D (ns d .m) := by linear_combination b10 + e9 - e6
    refine ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, ?_⟩
    have q := sq d
    obtain ⟨h, h2, h6, h5⟩ := c12 A
    simp only [sy] at q
    rw [hD, hD, hD, e1, e10] at q
    simp only [bv] at q
    rw [h2, h6, h5] at q
    refine sub_eq_zero.1 (can (n := 6) (by norm_num) ?_)
    push_cast
    linear_combination q - (-10 * algebraMap ℝ A (1 / 12) - 4 + 2 * D (ns d .m)) * h
  -- the products
  have p0 : ∀ s, D (np s .q) = D (ns (.inl (S.p s)) .m) + D (ns (.inl (S.q s)) .m) ∧ D (ns (.inr s) .m) = D (ns (.inl (S.p s)) .m) + D (ns (.inl (S.q s)) .m) ∧ D (np s .t2) = 2 * D (ns (.inl (S.r s)) .m) ∧
      D (np s .t3) = 2 * D (ns (.inl (S.r s)) .m) + D (ns (.inl (S.p s)) .m) ^ 2 ∧ D (np s .t4) = 2 * D (ns (.inl (S.r s)) .m) + D (ns (.inl (S.p s)) .m) ^ 2 + D (ns (.inl (S.q s)) .m) ^ 2 ∧
      D (ns (.inl (S.p s)) .m) * D (ns (.inl (S.q s)) .m) = D (ns (.inl (S.r s)) .m) := by
    intro s
    have b1 := l (.inr (.inr (.inl (s, .a)))); have b2 := l (.inr (.inr (.inl (s, .b)))); have b3 := l (.inr (.inr (.inl (s, .c)))); have b4 := l (.inr (.inr (.inl (s, .d))))
    have b5 := l (.inr (.inr (.inl (s, .e)))); have b6 := l (.inr (.inr (.inl (s, .f))))
    simp only [sy, srel] at b1 b2 b3 b4 b5 b6
    have q1 := (s0 (.inl (S.p s))).2.2.2.2.2.2.2.2.2.2
    have q2 := (s0 (.inl (S.q s))).2.2.2.2.2.2.2.2.2.2
    have q3 := (s0 (.inr s)).2.2.2.2.2.2.2.2.2.2
    have e1 : D (np s .q) = D (ns (.inl (S.p s)) .m) + D (ns (.inl (S.q s)) .m) := by linear_combination -b1
    have e2 : D (ns (.inr s) .m) = D (ns (.inl (S.p s)) .m) + D (ns (.inl (S.q s)) .m) := by linear_combination b2 - z2 + e1
    have e3 : D (np s .t2) = 2 * D (ns (.inl (S.r s)) .m) := by linear_combination -b3
    have e4 : D (np s .t3) = 2 * D (ns (.inl (S.r s)) .m) + D (ns (.inl (S.p s)) .m) ^ 2 := by linear_combination -b4 + e3 + q1
    have e5 : D (np s .t4) = 2 * D (ns (.inl (S.r s)) .m) + D (ns (.inl (S.p s)) .m) ^ 2 + D (ns (.inl (S.q s)) .m) ^ 2 := by linear_combination -b5 + e4 + q2
    refine ⟨e1, e2, e3, e4, e5, sub_eq_zero.1 (can (n := 2) (by norm_num) ?_)⟩
    rw [e2] at q3
    push_cast
    linear_combination -q3 + b6 - zh + e5
  have k0 : ∀ k, D (nk k) = D (ns (.inl (S.a k)) .m) + D (ns (.inl (S.b k)) .m) ∧ D (ns (.inl (S.a k)) .m) + D (ns (.inl (S.b k)) .m) = D (ns (.inl (S.c k)) .m) := by
    intro k
    have b1 := l (.inr (.inr (.inr (k, false)))); have b2 := l (.inr (.inr (.inr (k, true))))
    simp only [sy, srel] at b1 b2
    exact ⟨b1.symm, by linear_combination b1 - b2 + z2⟩
  refine ⟨fun i => D (ns (.inl i) .m), ⟨fun k => (k0 k).2, fun s => (p0 s).2.2.2.2.2⟩, funext fun n => ?_⟩
  rw [hD]
  show _ = algebraMap ℝ A (bv n) + _
  congr 1
  have dd : ∀ d, D (ns d .m) = dl S (fun i => D (ns (.inl i) .m)) d := by
    rintro (i | s)
    · rfl
    · exact (p0 s).2.1
  rcases n with c | ⟨d, t⟩ | ⟨s, t⟩ | k
  · cases c <;> simp only [dv] <;> assumption
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11⟩ := s0 d
    rw [e11] at e7 e8 e9 e10
    rw [dd d] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
    cases t <;> simp only [dv]
    exacts [dd d, e1, e2, e3, e4, e5, e6, e11, e7, e8, e9, e10]
  · obtain ⟨e1, e2, e3, e4, e5, e6⟩ := p0 s
    cases t <;> simp only [dv] <;> assumption
  · exact (k0 k).1

end

/-! ## The real point 0 -/
theorem sy_ok : (sy S).Ok where
  g01 := by
    rintro (c | ⟨d, t⟩ | ⟨s, t⟩ | ⟨k, b⟩)
    · cases c <;> simp [sy, srel]
    · cases t <;> simp [sy, srel]
    · cases t <;> simp [sy, srel]
    · cases b <;> simp [sy, srel]
  um := by
    intro v _ l d
    have a1 := l (.inl .a); have a2 := l (.inl .b); have a3 := l (.inl .c); have a4 := l (.inl .d); have a5 := l (.inl .e); have a6 := l (.inl .f)
    have b1 := l (.inr (.inl (d, .a)))
    simp only [sy, srel] at a1 a2 a3 a4 a5 a6 b1 ⊢
    push_cast at a1 a2 a3 a4 a5 a6 b1
    linarith

theorem sy_sl : (sy S).Sl (bv (I := I) (K := K) (P := P)) := by
  refine ⟨?_, bv_ln S, fun d => ?_⟩
  · rintro (c | ⟨d, t⟩ | ⟨s, t⟩ | k)
    · cases c <;> simp only [bv, cv] <;> norm_num
    · cases t <;> simp only [bv] <;> norm_num
    · cases t <;> simp only [bv] <;> norm_num
    · simp only [bv]; norm_num
  · simp only [sy, bv]; norm_num

theorem sy_nr : (sy S).Nr (bv (I := I) (K := K) (P := P)) := by
  intro d; simp only [sy, bv]; norm_num

/-- THE STEP SYSTEM HAS ONE REAL SOLUTION if 0 is the only real solution of S in the box -/
theorem sy_only (hu : ∀ x : I → ℝ, S.Pt x → (∀ i, |x i| < 1) → x = 0) {v : Nm I K P → ℝ} (hv : (sy S).Sl v) : bv = v := by
  obtain ⟨x, hx, e⟩ := zz_of S (A := ℝ) (z := v) (fun k => by simpa using hv.ln k) (fun d => by linear_combination 2 * hv.sq d)
  have h0 := hu x hx fun i => by
    have b := hv.bd (ns (.inl i) .m)
    rw [e] at b
    simp only [zz, bv, dv, dl, Algebra.algebraMap_self, RingHom.id_apply] at b
    rw [abs_lt]; constructor <;> linarith
  rw [e, h0]
  funext n
  have : dv S (0 : I → ℝ) n = 0 := by
    rcases n with c | ⟨d, t⟩ | ⟨s, t⟩ | k
    · rfl
    · have : dl S (0 : I → ℝ) d = 0 := by rcases d with i | s <;> simp [dl]
      cases t <;> simp [dv, this]
    · cases t <;> simp [dv]
    · simp [dv]
  simp [zz, this]

section

variable {A : Type} [CommRing A] [Algebra ℝ A] {L : Loc A} [Fintype I] [Fintype K] [Fintype P] [DecidableEq I] [DecidableEq K] [DecidableEq P]
theorem zz_res {x : I → A} (h : ∀ i, L.π (x i) = 0) (n : Nm I K P) : L.π (zz S x n) = bv n := by
  have hd : ∀ d, L.π (dl S x d) = 0 := by rintro (i | s) <;> simp [dl, h]
  have : L.π (dv S x n) = 0 := by
    rcases n with c | ⟨d, t⟩ | ⟨s, t⟩ | k
    · simp [dv]
    · cases t <;> simp [dv, hd]
    · cases t <;> simp [dv, h]
    · simp [dv, h]
  rw [zz, map_add, this, add_zero]; simp

/-- the solutions of S over A with residue 0 -/
abbrev Sp (L : Loc A) := {x : I → A // S.Pt x ∧ ∀ i, L.π (x i) = 0}

/-- the A-point of a solution -/
noncomputable def toPt (x : Sp S L) : {z : Nm I K P → A // APt L (sy S) bv z} := ⟨zz S x.1, zz_res S x.2.2, zz_ln S x.2.1, zz_sq S x.1⟩

/-- THE A-POINTS OF THE STEP SYSTEM ARE THE SOLUTIONS OF S OVER A WITH RESIDUE 0 -/
theorem toPt_bij : Function.Bijective (toPt S (L := L)) := by
  constructor
  · intro x y e
    refine Subtype.ext (funext fun i => ?_)
    have k := congrFun (congrArg Subtype.val e) (ns (.inl i) .m)
    exact add_left_cancel (a := algebraMap ℝ A (1 / 6)) k
  · rintro ⟨z, hz⟩
    obtain ⟨x, hx, e⟩ := zz_of S hz.ln hz.sq
    refine ⟨⟨x, hx, fun i => ?_⟩, Subtype.ext e.symm⟩
    have r := hz.res (ns (.inl i) .m)
    rw [e] at r
    simpa [zz, bv, dv, dl] using r

end

end

end PT4.LocSb
