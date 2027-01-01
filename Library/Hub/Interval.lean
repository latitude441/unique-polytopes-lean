/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Hub.Closure

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. The file is a small interval arithmetic with integers. Put Q = 10^36. An interval is a pair I = (I_1, I_2) of integers, and Mem I x means I_1 <= x Q <= I_2 for a real number x. The operations are
sum: (I_1 + J_1, I_2 + J_2); difference: (I_1 - J_2, I_2 - J_1); negative: (-I_2, -I_1); integer z: (zQ, zQ);
product: with the four products I_1 J_1, I_1 J_2, I_2 J_1, I_2 J_2, the lower end is floor(min/Q) and the upper end is ceil(max/Q), written as -floor(-max/Q);
power: I^0 is the interval of 1, and I^(k+1) = I^k times I.
A box is a list of five intervals, and Mem5 says that the five coordinates of a vector of R^5 are in them; the dot product of two boxes is the sum of the five interval products.

Qz_pos. 10^36 > 0.

Mem.add, Mem.sub, Mem.neg, Mem.int, Mem.zero, Mem.one, Mem.ofNat. Add, subtract or negate the inequalities for xQ and yQ; for an integer z both ends are zQ.

lin_mul. Let a <= X <= b. If c >= 0, then ac <= Xc <= bc; if c <= 0, then bc <= Xc <= ac. In both cases Xc is between the smaller and the larger of ac and bc.

box_mul. Let a <= X <= b and c <= Y <= d. By lin_mul, XY is between the smaller and the larger of aY and bY, and aY and bY are between the extreme values of ac, ad and of bc, bd. So XY is between the minimum and the maximum of the four products.

Mem.mul. Apply box_mul to X = xQ and Y = yQ: min <= xy Q^2 <= max. Since floor(min/Q) Q <= min and Q > 0, floor(min/Q) <= xyQ. In the same way floor(-max/Q) Q <= -max gives xyQ <= -floor(-max/Q).

Mem.pow. Induction on the exponent with Mem.one and Mem.mul.

Mem.mono. If J_1 <= I_1 and I_2 <= J_2, then an x in I is in J.

Mem.pos, Mem.nonneg, Mem.negv. If I_1 > 0, then xQ > 0, and Q > 0 gives x > 0. The case I_1 >= 0 is the same with >=. If I_2 < 0 then xQ < 0, so x < 0.

Mem5.dot. Apply Mem.mul to the five products and Mem.add to the sum. Mem5.mono is Mem.mono in each coordinate, and mem5v is the definition of Mem5.

=== STATEMENTS
* Qz_pos : The real number 10^36 is positive.
  Reader verdict: FAITHFUL
* Mem.add : If x is in the interval I and y is in the interval J (I_1 <= x 10^36 <= I_2, and the same for y and J), then x + y is in (I_1 + J_1, I_2 + J_2).
  Reader verdict: FAITHFUL
* Mem.sub : If x is in I and y is in J, then x - y is in (I_1 - J_2, I_2 - J_1).
  Reader verdict: FAITHFUL
* Mem.neg : If x is in I, then -x is in (-I_2, -I_1).
  Reader verdict: FAITHFUL
* Mem.int : For each integer z, the real number z is in the interval (z 10^36, z 10^36).
  Reader verdict: FAITHFUL
* Mem.zero : The real number 0 is in the interval of the integer 0.
  Reader verdict: FAITHFUL
* Mem.one : The real number 1 is in the interval of the integer 1.
  Reader verdict: FAITHFUL
* Mem.ofNat : For each natural number n >= 2, the real number written with the numeral n is in the interval (n 10^36, n 10^36).
  Reader verdict: FAITHFUL
* lin_mul : For real a, b, X, c with a <= X <= b: min(ac, bc) <= Xc <= max(ac, bc).
  Reader verdict: FAITHFUL
* Mem.mul : If x is in I and y is in J, then xy is in the product interval, whose lower end is the floor of the minimum of I_1 J_1, I_1 J_2, I_2 J_1, I_2 J_2 divided by 10^36, and whose upper end is minus the floor of minus their maximum divided by 10^36.
  Reader verdict: FAITHFUL
* Mem.pow : If x is in I and k is a natural number, then x^k is in the interval power I^k, defined by I^0 = interval of 1 and I^(k+1) = I^k times I.
  Reader verdict: FAITHFUL
* Mem.mono : If x is in I and the test that J_1 <= I_1 and I_2 <= J_2 returns true, then x is in J.
  Reader verdict: FAITHFUL
* Mem.pos : If x is in I and the test 0 < I_1 returns true, then x > 0.
  Reader verdict: FAITHFUL
* Mem.nonneg : If x is in I and the test 0 <= I_1 returns true, then x >= 0.
  Reader verdict: FAITHFUL
* Mem.negv : If x is in I and the test I_2 < 0 returns true, then x < 0.
  Reader verdict: FAITHFUL
* Mem5.dot : If the coordinates of u in R^5 are in the five intervals of the box I, and those of v in the five intervals of the box J, then the dot product u . v is in the sum of the five interval products.
  Reader verdict: FAITHFUL
* Mem5.mono : If u is in the box I and the test that each interval of I is inside the interval of J with the same place returns true, then u is in the box J.
  Reader verdict: FAITHFUL
* mem5v : If the real numbers a, b, c, d, e are in the intervals I0, I1, I2, I3, I4, then the vector (a, b, c, d, e) is in the box with these five intervals.
  Reader verdict: FAITHFUL
-/

namespace PT4
namespace HubN

/-- the scale 10^36 -/
def Qz : ℤ := 1000000000000000000000000000000000000
theorem Qz_pos : (0 : ℝ) < (Qz : ℝ) := by norm_num [Qz]

def Mem (I : ℤ × ℤ) (x : ℝ) : Prop := (I.1 : ℝ) ≤ x * (Qz : ℝ) ∧ x * (Qz : ℝ) ≤ (I.2 : ℝ)

def iadd (I J : ℤ × ℤ) : ℤ × ℤ := (I.1 + J.1, I.2 + J.2)
def isub (I J : ℤ × ℤ) : ℤ × ℤ := (I.1 - J.2, I.2 - J.1)
def ineg (I : ℤ × ℤ) : ℤ × ℤ := (-I.2, -I.1)
def imul (I J : ℤ × ℤ) : ℤ × ℤ :=
  (min (min (I.1 * J.1) (I.1 * J.2)) (min (I.2 * J.1) (I.2 * J.2)) / Qz, -(-(max (max (I.1 * J.1) (I.1 * J.2)) (max (I.2 * J.1) (I.2 * J.2))) / Qz))
def iint (z : ℤ) : ℤ × ℤ := (z * Qz, z * Qz)
def ipow (I : ℤ × ℤ) : ℕ → ℤ × ℤ
  | 0 => iint 1
  | k + 1 => imul (ipow I k) I

theorem Mem.add {I J : ℤ × ℤ} {x y : ℝ} (h : Mem I x) (k : Mem J y) : Mem (iadd I J) (x + y) := by
  constructor <;> simp only [iadd] <;> push_cast <;> nlinarith [h.1, h.2, k.1, k.2]
theorem Mem.sub {I J : ℤ × ℤ} {x y : ℝ} (h : Mem I x) (k : Mem J y) : Mem (isub I J) (x - y) := by
  constructor <;> simp only [isub] <;> push_cast <;> nlinarith [h.1, h.2, k.1, k.2]
theorem Mem.neg {I : ℤ × ℤ} {x : ℝ} (h : Mem I x) : Mem (ineg I) (-x) := by
  constructor <;> simp only [ineg] <;> push_cast <;> nlinarith [h.1, h.2]
theorem Mem.int (z : ℤ) : Mem (iint z) (z : ℝ) := by
  constructor <;> simp only [iint] <;> push_cast <;> exact le_refl _
theorem Mem.zero : Mem (iint 0) (0 : ℝ) := by simpa using Mem.int 0
theorem Mem.one : Mem (iint 1) (1 : ℝ) := by simpa using Mem.int 1
theorem Mem.ofNat (n : ℕ) [n.AtLeastTwo] : Mem (iint (n : ℤ)) (OfNat.ofNat n : ℝ) := by
  have h : ((OfNat.ofNat n : ℝ)) = (((n : ℕ) : ℤ) : ℝ) := by push_cast; rfl
  rw [h]; exact Mem.int _

theorem lin_mul {a b X : ℝ} (c : ℝ) (h1 : a ≤ X) (h2 : X ≤ b) : min (a * c) (b * c) ≤ X * c ∧ X * c ≤ max (a * c) (b * c) := by
  rcases le_total 0 c with h | h
  · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_right h1 h), (mul_le_mul_of_nonneg_right h2 h).trans (le_max_right _ _)⟩
  · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_right h2 h), (mul_le_mul_of_nonpos_right h1 h).trans (le_max_left _ _)⟩

theorem box_mul {a b c d X Y : ℝ} (h1 : a ≤ X) (h2 : X ≤ b) (k1 : c ≤ Y) (k2 : Y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ X * Y ∧ X * Y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  obtain ⟨p1, p2⟩ := lin_mul Y h1 h2
  obtain ⟨q1, q2⟩ := lin_mul a k1 k2
  obtain ⟨r1, r2⟩ := lin_mul b k1 k2
  rw [mul_comm c a, mul_comm d a, mul_comm Y a] at q1 q2
  rw [mul_comm c b, mul_comm d b, mul_comm Y b] at r1 r2
  exact ⟨(min_le_min q1 r1).trans p1, p2.trans (max_le_max q2 r2)⟩

theorem Mem.mul {I J : ℤ × ℤ} {x y : ℝ} (h : Mem I x) (k : Mem J y) : Mem (imul I J) (x * y) := by
  obtain ⟨p, q⟩ := box_mul h.1 h.2 k.1 k.2
  have hQ := Qz_pos
  have ne : Qz ≠ 0 := by decide
  have key : ∀ z : ℤ, ((z / Qz : ℤ) : ℝ) * (Qz : ℝ) ≤ (z : ℝ) := fun z => by exact_mod_cast Int.ediv_mul_le z ne
  have e : x * (Qz : ℝ) * (y * (Qz : ℝ)) = x * y * (Qz : ℝ) * (Qz : ℝ) := by ring
  rw [e] at p q
  constructor
  · refine le_of_mul_le_mul_right ((key _).trans ?_) hQ
    push_cast; exact p
  · refine le_of_mul_le_mul_right ?_ hQ
    have h1 := key (-(max (max (I.1 * J.1) (I.1 * J.2)) (max (I.2 * J.1) (I.2 * J.2))))
    simp only [imul]
    push_cast at h1 ⊢
    linarith
theorem Mem.pow {I : ℤ × ℤ} {x : ℝ} (h : Mem I x) (k : ℕ) : Mem (ipow I k) (x ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact Mem.one
  | succ k ih => rw [pow_succ]; exact ih.mul h

/-- the interval I is inside J -/
def isin (I J : ℤ × ℤ) : Bool := decide (J.1 ≤ I.1) && decide (I.2 ≤ J.2)
theorem Mem.mono {I J : ℤ × ℤ} {x : ℝ} (h : Mem I x) (k : isin I J = true) : Mem J x := by
  simp only [isin, Bool.and_eq_true, decide_eq_true_eq] at k
  exact ⟨le_trans (by exact_mod_cast k.1) h.1, h.2.trans (by exact_mod_cast k.2)⟩
theorem Mem.pos {I : ℤ × ℤ} {x : ℝ} (h : Mem I x) (k : decide (0 < I.1) = true) : 0 < x := by
  have h1 : (0 : ℝ) < (I.1 : ℝ) := by exact_mod_cast of_decide_eq_true k
  exact pos_of_mul_pos_left (h1.trans_le h.1) Qz_pos.le
theorem Mem.nonneg {I : ℤ × ℤ} {x : ℝ} (h : Mem I x) (k : decide (0 ≤ I.1) = true) : 0 ≤ x := by
  have h1 : (0 : ℝ) ≤ (I.1 : ℝ) := by exact_mod_cast of_decide_eq_true k
  exact nonneg_of_mul_nonneg_left (h1.trans h.1) Qz_pos
theorem Mem.negv {I : ℤ × ℤ} {x : ℝ} (h : Mem I x) (k : decide (I.2 < 0) = true) : x < 0 := by
  have h1 : (I.2 : ℝ) < (0 : ℝ) := by exact_mod_cast of_decide_eq_true k
  by_contra h0
  have := mul_nonneg (not_lt.mp h0) Qz_pos.le
  linarith [h.2]

/-- five intervals -/
structure B5 where
  (p0 p1 p2 p3 p4 : ℤ × ℤ)
def Mem5 (I : B5) (u : E5) : Prop := Mem I.p0 (u 0) ∧ Mem I.p1 (u 1) ∧ Mem I.p2 (u 2) ∧ Mem I.p3 (u 3) ∧ Mem I.p4 (u 4)
def dotI (I J : B5) : ℤ × ℤ :=
  iadd (iadd (iadd (iadd (imul I.p0 J.p0) (imul I.p1 J.p1)) (imul I.p2 J.p2)) (imul I.p3 J.p3)) (imul I.p4 J.p4)
theorem Mem5.dot {I J : B5} {u v : E5} (h : Mem5 I u) (k : Mem5 J v) : Mem (dotI I J) (u ⬝ᵥ v) := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := h
  obtain ⟨b0, b1, b2, b3, b4⟩ := k
  rw [Z.dot5]
  exact (((a0.mul b0).add (a1.mul b1)).add (a2.mul b2) |>.add (a3.mul b3)).add (a4.mul b4)
def isin5 (I J : B5) : Bool := isin I.p0 J.p0 && isin I.p1 J.p1 && isin I.p2 J.p2 && isin I.p3 J.p3 && isin I.p4 J.p4
theorem Mem5.mono {I J : B5} {u : E5} (h : Mem5 I u) (k : isin5 I J = true) : Mem5 J u := by
  simp only [isin5, Bool.and_eq_true] at k
  obtain ⟨⟨⟨⟨k0, k1⟩, k2⟩, k3⟩, k4⟩ := k
  exact ⟨h.1.mono k0, h.2.1.mono k1, h.2.2.1.mono k2, h.2.2.2.1.mono k3, h.2.2.2.2.mono k4⟩
theorem mem5v {a b c d e : ℝ} {I0 I1 I2 I3 I4 : ℤ × ℤ} (h0 : Mem I0 a) (h1 : Mem I1 b) (h2 : Mem I2 c) (h3 : Mem I3 d) (h4 : Mem I4 e) :
    Mem5 ⟨I0, I1, I2, I3, I4⟩ ![a, b, c, d, e] := ⟨h0, h1, h2, h3, h4⟩

/-- builds an interval for a written real expression from the intervals in the context -/
macro "ivl" : tactic => `(tactic| repeat' (first
  | assumption
  | with_reducible exact Mem.zero
  | with_reducible exact Mem.one
  | with_reducible exact Mem.ofNat _
  | with_reducible exact Mem.int _
  | with_reducible apply Mem.add
  | with_reducible apply Mem.sub
  | with_reducible apply Mem.mul
  | with_reducible apply Mem.neg
  | with_reducible apply Mem.pow
  | with_reducible exact Mem5.dot (by assumption) (by assumption)))

end HubN
end PT4
