/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwentyOne.Ring
public import Library.Hub.Frame

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The file is a step for a statement that is stronger than the ones proved in the paper Projectively unique polytopes in every dimension at least four: their number and their fields of realization (Remark 1.3 there). It shows that a list of polynomial data, checked step by step, controls every realization of a table with 21 points and 24 forms in R^5.

The table. There are the points 0, ..., 20 and the facets 50, ..., 74 without 71. The facet 50 + i has the i-th list of points in this table (i = 0, ..., 24): [0,1,3,6,7,8], [0,2,3,9,10,11,12], [0,2,6,8,9,13,14], [1,3,5,7,8,10,15], [0,3,8,13,14,15,16], [0,3,9,10,11,13,17], [1,11,13,14,17], [3,10,13,14,15,16,17], [4,5,10,11,18], [1,4,5,9,11,12,13,18], [1,4,7,9,12,13,14,18], [1,5,7,10,11,15,19], [1,7,11,14,16,17,19], [10,11,15,16,17,19], [4,6,7,8,15,18,19], [7,12,14,16,18,19], [0,1,2,3,4,5,20], [0,1,2,6,20], [1,4,6,7,20], [2,3,4,5,10,20], [2,6,8,9,12,14,16,20], [4,6,18,20], [4,10,18,20], [2,10,11,12,18,20], [6,8,12,15,16,18,19,20]. The list number 21, [4,6,18,20], belongs to the excluded number 71 and is not used. A point and a facet are "on" each other if the point is in the list, and "off" if not (in both orders).
A realization (Geo X) gives a vector X_a in R^5 for each number a such that X_a.X_b = 0 for each pair that is on, and X_a.X_b > 0 for each pair that is off.

The data. A polynomial with integer coefficients in variables r_0, r_1, ... is stored in nested form; ev_r is its value at real numbers r. A vector v of five polynomials has the value ev_r(v) in R^5, and dotH(v,w) is the polynomial sum of the products of the coordinates. Two lists are given: known objects K_0, K_1, ..., each a pair (number ob_i, polynomial vector vc_i), and polynomials N_0, N_1, ... (the factors). The state Inv(p,n) says: for each i < p, X_(ob_i) = s_i*ev_r(vc_i) with a real number s_i not 0; and ev_r(N_i) is not 0 for each i < n.

ev_dotH. The value of a sum of products is the sum of the products of the values.
ne0. Let dotH(vc_i, v) = k*(product of some N_j with j < n) as polynomials, with an integer k not 0. Then its value is not 0, so ev_r(v) is not 0.

run_sound. A run is a list of steps, and each step is checked.
A step for a new object. Let t = ob_p and w = ev_r(vc_p). The check gives four objects g1, g2, g3, g4 on t, and objects d1, d2, d3, d4 with g_i off d_i and g_j on d_i for i < j. So X_(g_i).X_(d_i) > 0 and X_(g_j).X_(d_i) = 0 for i < j; this triangular pattern shows that X_(g1), ..., X_(g4) are linearly independent. For each i the check gives X_(g_i).w = 0: either g_i is a known object and the polynomial dotH is 0, or k*(product of factors)*vc_p is a polynomial combination of known vectors of objects on g_i, and k and the factors are not 0. Also X_(g_i).X_t = 0, as g_i is on t. The vectors orthogonal to four independent vectors of R^5 form a line. The vector w is not 0 by ne0, and X_t is not 0, because some object d0 is off t. So X_t = s*w with s not 0, and the state is Inv(p+1,n).
A step for a new factor. For known a, b < p with ob_a off ob_b let dotH(vc_a, vc_b) = N_n*q as polynomials. As 0 < X_(ob_a).X_(ob_b) = s_a*s_b*ev_r(N_n)*ev_r(q), the value of N_n is not 0, and the state is Inv(p,n+1).
Induction on the list gives the claim.

zer_sound. Let ob_a be on ob_b, a, b < p, and dotH(vc_a,vc_b) = k*(product of factors)*Z. The left side is 0 at r, because s_a, s_b are not 0. As k and the factors are not 0, ev_r(Z) = 0.

sgn1. A sign certificate is a list of entries (a, b, k, l): a, b < p with ob_a off ob_b, and dotH(vc_a,vc_b) = k*(product of the N_j, j in l), k not 0. Each entry gives s_a*s_b*k*(product of the ev_r(N_j)) > 0. Multiply all entries. Each number s_a or ev_r(N_j) which occurs an even number of times gives a positive square and can be removed. If only one factor N_i is left with an odd number of occurrences, its sign is the sign of the product of the numbers k. The code numbers the scalings by 0, 1, ... and the factors by 100, 101, ..., so it asks for p <= 100.

=== STATEMENTS
* ev_dotH : For all real values r of the variables and all vectors v, w of five polynomials: the value of the polynomial dotH(v,w) = sum of v_k*w_k at r is the scalar product in R^5 of the value vectors of v and w at r.
  Reader verdict: FAITHFUL
* ne0 : Let the state Inv(p,n) hold for X, r and the lists K, N (see above), let i < p, and let v be a vector of five polynomials such that dotH(vc_i, v) = k*(product of the N_j for j in a list l) as polynomials, where k is an integer, not 0, and all j in l are < n. Then the value of v at r is not the zero vector.
  Reader verdict: FAITHFUL
* run_sound : Let X be a realization of the table (Geo X), let K, N be the lists of objects and factors, r real numbers, and let the state Inv(p,n) hold. Let L be a list of steps such that the check run(L,p,n) has the value true. Then the state Inv(p + number of the object steps in L, n + number of the factor steps in L) holds.
  Reader verdict: FAITHFUL
* zer_sound : Let X be a realization of the table and let Inv(p,n) hold. Let a, b < p with ob_a on ob_b, let k be an integer, not 0, l a list of numbers < n, and Z a polynomial with dotH(vc_a, vc_b) = k*(product of the N_j, j in l)*Z as polynomials. Then the value of Z at r is 0.
  Reader verdict: FAITHFUL
* sgn1 : Let X be a realization of the table and let Inv(p,n) hold. Let L be a list of entries (a, b, k, l), i < n, and s a truth value such that the function sgn on L returns the list with the only member 100 + i and the value s (so L is not empty, p <= 100, all entries pass their check, and N_i is the only scaling or factor that occurs an odd number of times). Then the value of N_i at r is negative if s is true, and positive if s is false.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4
namespace T21
open H

/-- the facets of T21 -/
def Tab : List (List Nat) := [[0, 1, 3, 6, 7, 8], [0, 2, 3, 9, 10, 11, 12], [0, 2, 6, 8, 9, 13, 14], [1, 3, 5, 7, 8, 10, 15], [0, 3, 8, 13, 14, 15, 16],
  [0, 3, 9, 10, 11, 13, 17], [1, 11, 13, 14, 17], [3, 10, 13, 14, 15, 16, 17], [4, 5, 10, 11, 18], [1, 4, 5, 9, 11, 12, 13, 18], [1, 4, 7, 9, 12, 13, 14, 18],
  [1, 5, 7, 10, 11, 15, 19], [1, 7, 11, 14, 16, 17, 19], [10, 11, 15, 16, 17, 19], [4, 6, 7, 8, 15, 18, 19], [7, 12, 14, 16, 18, 19], [0, 1, 2, 3, 4, 5, 20],
  [0, 1, 2, 6, 20], [1, 4, 6, 7, 20], [2, 3, 4, 5, 10, 20], [2, 6, 8, 9, 12, 14, 16, 20], [4, 6, 18, 20], [4, 10, 18, 20], [2, 10, 11, 12, 18, 20],
  [6, 8, 12, 15, 16, 18, 19, 20]]
def okV (a : Nat) : Bool := decide (a < 21)
def okF (b : Nat) : Bool := decide (50 ≤ b) && decide (b < 75) && !(decide (b = 71))
def on (a b : Nat) : Bool := (okV a && okF b && (Tab.getD (b - 50) []).contains a) || (okV b && okF a && (Tab.getD (a - 50) []).contains b)
def off (a b : Nat) : Bool := (okV a && okF b && !(Tab.getD (b - 50) []).contains a) || (okV b && okF a && !(Tab.getD (a - 50) []).contains b)

/-- the signs of the table without facet 21 -/
structure Geo (X : ℕ → E5) : Prop where
  z : ∀ a b, on a b = true → X a ⬝ᵥ X b = 0
  p : ∀ a b, off a b = true → 0 < X a ⬝ᵥ X b

/-- vectors of five polynomials -/
abbrev HV := H × H × H × H × H
noncomputable def evV (r : ℕ → ℝ) (w : HV) : E5 := ![ev r w.1, ev r w.2.1, ev r w.2.2.1, ev r w.2.2.2.1, ev r w.2.2.2.2]
def dotH (v w : HV) : H := add (mul v.1 w.1) (add (mul v.2.1 w.2.1) (add (mul v.2.2.1 w.2.2.1) (add (mul v.2.2.2.1 w.2.2.2.1) (mul v.2.2.2.2 w.2.2.2.2))))
theorem ev_dotH (r : ℕ → ℝ) (v w : HV) : ev r (dotH v w) = evV r v ⬝ᵥ evV r w := by
  rw [evV, evV, HubN.dot5c]
  simp only [dotH, ev_add, ev_mul]
  show _ = ev r v.1 * ev r w.1 + ev r v.2.1 * ev r w.2.1 + ev r v.2.2.1 * ev r w.2.2.1 + ev r v.2.2.2.1 * ev r w.2.2.2.1 + ev r v.2.2.2.2 * ev r w.2.2.2.2
  ring

/-- q = k * product of the listed factors -/
def facOk (N : List H) (n : Nat) (q : H) (k : Int) (l : List Nat) : Bool :=
  !(decide (k = 0)) && (l.all fun i => decide (i < n)) && eqb q (smul k (prod (l.map fun i => N.getD i (c 0))))
theorem facOk_ne {N : List H} {n : Nat} {q : H} {k : Int} {l : List Nat} {r : ℕ → ℝ} (e : facOk N n q k l = true)
    (hN : ∀ i < n, ev r (N.getD i (c 0)) ≠ 0) : ev r q ≠ 0 := by
  simp only [facOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨e1, e2⟩, e3⟩ := e
  rw [ev_eqb e3 r, ev_smul, ev_prod]
  refine mul_ne_zero (by exact_mod_cast e1) (List.prod_ne_zero fun hy => ?_)
  simp only [List.mem_map, exists_exists_and_eq_and] at hy
  obtain ⟨i, hi, h0⟩ := hy
  exact hN i (e2 i hi) h0

/-- a witness: an object g on t, an object d on the side of t that is off g, and the reason for X g . w = 0: g is the known object number i, or k * (factors) * w is a combination of known vectors on g -/
inductive Wit
  | K (g d i : Nat)
  | S (g d : Nat) (k : Int) (l : List Nat) (co : List (Nat × H))
def Wit.g : Wit → Nat | K g _ _ => g | S g _ _ _ _ => g
def Wit.d : Wit → Nat | K _ d _ => d | S _ d _ _ _ => d

def zeroV : HV := (c 0, c 0, c 0, c 0, c 0)
def sclV (p : H) (w : HV) : HV := (mul p w.1, mul p w.2.1, mul p w.2.2.1, mul p w.2.2.2.1, mul p w.2.2.2.2)
def addV (v w : HV) : HV := (add v.1 w.1, add v.2.1 w.2.1, add v.2.2.1 w.2.2.1, add v.2.2.2.1 w.2.2.2.1, add v.2.2.2.2 w.2.2.2.2)
def eqV (v w : HV) : Bool := eqb v.1 w.1 && eqb v.2.1 w.2.1 && eqb v.2.2.1 w.2.2.1 && eqb v.2.2.2.1 w.2.2.2.1 && eqb v.2.2.2.2 w.2.2.2.2
def combV (K : List (Nat × HV)) : List (Nat × H) → HV
  | [] => zeroV
  | t :: l => addV (sclV t.2 (K.getD t.1 (0, zeroV)).2) (combV K l)
theorem ev_sclV (r : ℕ → ℝ) (p : H) (w : HV) : evV r (sclV p w) = ev r p • evV r w := by
  refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp [evV, sclV, ev_mul]
theorem ev_addV (r : ℕ → ℝ) (v w : HV) : evV r (addV v w) = evV r v + evV r w := by
  refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp [evV, addV, ev_add]
theorem ev_zeroV (r : ℕ → ℝ) : evV r zeroV = 0 := by
  refine HubN.ext5 ?_ ?_ ?_ ?_ ?_ <;> simp [evV, zeroV, ev]
theorem ev_eqV {v w : HV} (e : eqV v w = true) (r : ℕ → ℝ) : evV r v = evV r w := by
  simp only [eqV, Bool.and_eq_true] at e
  obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ := e
  simp only [evV, ev_eqb e1 r, ev_eqb e2 r, ev_eqb e3 r, ev_eqb e4 r, ev_eqb e5 r]

/-- events: a new known object (t, d0 off t, four witnesses, evidence that w is not 0), or a new never-zero factor -/
inductive Ev
  | obj (d0 : Nat) (w1 w2 w3 w4 : Wit) (m : Nat) (k : Int) (l : List Nat)
  | nz (a b : Nat) (q : H)

section run
variable (K : List (Nat × HV)) (N : List H)
def ob (i : Nat) : Nat := (K.getD i (0, zeroV)).1
def vc (i : Nat) : HV := (K.getD i (0, zeroV)).2

def witOk (p n t : Nat) (w : HV) : Wit → Bool
  | .K g _ i => on g t && decide (i < p) && decide (ob K i = g) && isZ (dotH (vc K i) w)
  | .S g _ k l co => on g t && (co.all fun s => decide (s.1 < p) && on g (ob K s.1)) && !(decide (k = 0)) && (l.all fun i => decide (i < n)) &&
      eqV (sclV (smul k (prod (l.map fun i => N.getD i (c 0)))) w) (combV K co)
def evOk (p n : Nat) : Ev → Bool
  | .obj d0 w1 w2 w3 w4 m k l => off (ob K p) d0 && witOk K N p n (ob K p) (vc K p) w1 && witOk K N p n (ob K p) (vc K p) w2 &&
      witOk K N p n (ob K p) (vc K p) w3 && witOk K N p n (ob K p) (vc K p) w4 &&
      off w1.g w1.d && off w2.g w2.d && off w3.g w3.d && off w4.g w4.d && on w2.g w1.d && on w3.g w1.d && on w4.g w1.d && on w3.g w2.d && on w4.g w2.d &&
      on w4.g w3.d && decide (m < p) && facOk N n (dotH (vc K m) (vc K p)) k l
  | .nz a b q => decide (a < p) && decide (b < p) && off (ob K a) (ob K b) && eqb (dotH (vc K a) (vc K b)) (mul (N.getD n (c 0)) q)
def run : List Ev → Nat → Nat → Bool
  | [], _, _ => true
  | .obj d0 w1 w2 w3 w4 m k l :: L, p, n => evOk K N p n (.obj d0 w1 w2 w3 w4 m k l) && run L (p + 1) n
  | .nz a b q :: L, p, n => evOk K N p n (.nz a b q) && run L p (n + 1)
def cntO : List Ev → Nat
  | [] => 0 | .obj .. :: L => cntO L + 1 | .nz .. :: L => cntO L
def cntN : List Ev → Nat
  | [] => 0 | .obj .. :: L => cntN L | .nz .. :: L => cntN L + 1

/-- the first p objects are known, the first n factors are not 0 -/
def Inv (X : ℕ → E5) (r : ℕ → ℝ) (p n : Nat) : Prop :=
  (∀ i < p, ∃ s : ℝ, s ≠ 0 ∧ X (ob K i) = s • evV r (vc K i)) ∧ ∀ i < n, ev r (N.getD i (c 0)) ≠ 0
end run

section sound
variable {K : List (Nat × HV)} {N : List H} {X : ℕ → E5} {r : ℕ → ℝ} {p n : Nat}

theorem dot_combV (y : E5) (co : List (Nat × H)) (h : ∀ s ∈ co, y ⬝ᵥ evV r (vc K s.1) = 0) : y ⬝ᵥ evV r (combV K co) = 0 := by
  induction co with
  | nil => rw [combV, ev_zeroV, dotProduct_zero]
  | cons s l ih =>
    rw [combV, ev_addV, ev_sclV, dotProduct_add, dotProduct_smul, ih fun s' hs => h s' (List.mem_cons_of_mem _ hs)]
    have := h s List.mem_cons_self
    rw [vc] at this
    rw [this]; simp

theorem wit_sound (G : Geo X) (I : Inv K N X r p n) {t : Nat} {w : HV} {W : Wit} (e : witOk K N p n t w W = true) :
    X W.g ⬝ᵥ evV r w = 0 ∧ X W.g ⬝ᵥ X t = 0 := by
  cases W with
  | K g d i =>
    simp only [witOk, Bool.and_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := e
    refine ⟨?_, G.z _ _ e1⟩
    obtain ⟨s, _, hs⟩ := I.1 i e2
    rw [e3] at hs
    show X g ⬝ᵥ _ = 0
    rw [hs, smul_dotProduct, ← ev_dotH, ev_isZ r _ e4, smul_zero]
  | S g d k l co =>
    simp only [witOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true, decide_eq_true_eq] at e
    obtain ⟨⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, e5⟩ := e
    refine ⟨?_, G.z _ _ e1⟩
    show X g ⬝ᵥ _ = 0
    have h1 := ev_eqV e5 r
    have h2 : X g ⬝ᵥ evV r (combV K co) = 0 := by
      refine dot_combV _ _ fun s hs => ?_
      obtain ⟨a, b⟩ := e2 s hs
      obtain ⟨u, hu, hx⟩ := I.1 _ a
      have h3 := G.z _ _ b
      rw [hx, dotProduct_smul, smul_eq_mul] at h3
      exact (mul_eq_zero.mp h3).resolve_left hu
    rw [← h1, ev_sclV, dotProduct_smul, smul_eq_mul] at h2
    refine (mul_eq_zero.mp h2).resolve_left ?_
    rw [ev_smul, ev_prod]
    refine mul_ne_zero (by exact_mod_cast e3) (List.prod_ne_zero fun hy => ?_)
    simp only [List.mem_map, exists_exists_and_eq_and] at hy
    obtain ⟨i, hi, h0⟩ := hy
    exact I.2 i (e4 i hi) h0

theorem ne0 (I : Inv K N X r p n) {i : Nat} (hi : i < p) {v : HV} {k : Int} {l : List Nat} (e : facOk N n (dotH (vc K i) v) k l = true) : evV r v ≠ 0 := by
  intro h0
  apply facOk_ne e I.2
  rw [ev_dotH, h0, dotProduct_zero]

theorem obj_sound (G : Geo X) (I : Inv K N X r p n) {d0 : Nat} {w1 w2 w3 w4 : Wit} {m : Nat} {k : Int} {l : List Nat}
    (e : evOk K N p n (.obj d0 w1 w2 w3 w4 m k l) = true) : ∃ s : ℝ, s ≠ 0 ∧ X (ob K p) = s • evV r (vc K p) := by
  simp only [evOk, Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨e0, a1⟩, a2⟩, a3⟩, a4⟩, b1⟩, b2⟩, b3⟩, b4⟩, c12⟩, c13⟩, c14⟩, c23⟩, c24⟩, c34⟩, hm⟩, f⟩ := e
  have hi : LinearIndependent ℝ ![X w1.g, X w2.g, X w3.g, X w4.g] := by
    have q : ∀ {a b}, X a ⬝ᵥ X b = X b ⬝ᵥ X a := fun {a b} => dotProduct_comm _ _
    refine Z.li4 (p := X w1.d) (q := X w2.d) (r := X w3.d) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (Z.ne_of_dot' (G.p _ _ b4))
    · rw [q]; exact (G.p _ _ b1).ne'
    · rw [q]; exact G.z _ _ c12
    · rw [q]; exact G.z _ _ c13
    · rw [q]; exact G.z _ _ c14
    · rw [q]; exact (G.p _ _ b2).ne'
    · rw [q]; exact G.z _ _ c23
    · rw [q]; exact G.z _ _ c24
    · rw [q]; exact (G.p _ _ b3).ne'
    · rw [q]; exact G.z _ _ c34
  obtain ⟨y1, x1⟩ := wit_sound G I a1
  obtain ⟨y2, x2⟩ := wit_sound G I a2
  obtain ⟨y3, x3⟩ := wit_sound G I a3
  obtain ⟨y4, x4⟩ := wit_sound G I a4
  exact Z.meet_planes hi y1 y2 y3 y4 x1 x2 x3 x4 (ne0 I hm f) (Z.ne_of_dot' (G.p _ _ e0))

theorem dot_ne (G : Geo X) (I : Inv K N X r p n) {a b : Nat} (ha : a < p) (hb : b < p) (h : off (ob K a) (ob K b) = true) :
    ∃ s t : ℝ, s ≠ 0 ∧ t ≠ 0 ∧ 0 < s * t * ev r (dotH (vc K a) (vc K b)) := by
  obtain ⟨s, hs, x1⟩ := I.1 a ha
  obtain ⟨t, ht, x2⟩ := I.1 b hb
  refine ⟨s, t, hs, ht, ?_⟩
  have := G.p _ _ h
  rw [x1, x2, smul_dotProduct, dotProduct_smul, ← ev_dotH] at this
  simpa [smul_eq_mul, mul_assoc] using this

theorem nz_sound (G : Geo X) (I : Inv K N X r p n) {a b : Nat} {q : H} (e : evOk K N p n (.nz a b q) = true) : ev r (N.getD n (c 0)) ≠ 0 := by
  simp only [evOk, Bool.and_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := e
  obtain ⟨s, t, _, _, h⟩ := dot_ne G I h1 h2 h3
  rw [ev_eqb h4 r, ev_mul] at h
  intro h0; rw [h0] at h; simp at h

theorem lt_succ_cases {P : ℕ → Prop} {n : ℕ} (h : ∀ i < n, P i) (h' : P n) : ∀ i < n + 1, P i := fun i hi => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h2 | rfl
  exacts [h i h2, h']

/-- a run that is accepted gives the next objects and factors -/
theorem run_sound (G : Geo X) (L : List Ev) : ∀ {p n : Nat}, Inv K N X r p n → run K N L p n = true → Inv K N X r (p + cntO L) (n + cntN L) := by
  induction L with
  | nil => intro p n I _; exact I
  | cons E L ih =>
    intro p n I e
    cases E with
    | obj d0 w1 w2 w3 w4 m k l =>
      simp only [run, Bool.and_eq_true] at e
      have := ih ⟨lt_succ_cases I.1 (obj_sound G I e.1), I.2⟩ e.2
      rwa [Nat.add_right_comm] at this
    | nz a b q =>
      simp only [run, Bool.and_eq_true] at e
      have := ih ⟨I.1, lt_succ_cases I.2 (nz_sound G I e.1)⟩ e.2
      rwa [Nat.add_right_comm] at this

/-- a pair that is on: the open factor of its product is 0 -/
def zerOk (K : List (Nat × HV)) (N : List H) (p n a b : Nat) (k : Int) (l : List Nat) (Z : H) : Bool :=
  decide (a < p) && decide (b < p) && on (ob K a) (ob K b) && !(decide (k = 0)) && (l.all fun i => decide (i < n)) &&
    eqb (dotH (vc K a) (vc K b)) (mul (smul k (prod (l.map fun i => N.getD i (c 0)))) Z)
theorem zer_sound (G : Geo X) (I : Inv K N X r p n) {a b : Nat} {k : Int} {l : List Nat} {Z : H} (e : zerOk K N p n a b k l Z = true) : ev r Z = 0 := by
  simp only [zerOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true, decide_eq_true_eq] at e
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := e
  obtain ⟨s, hs, x1⟩ := I.1 a h1
  obtain ⟨t, ht, x2⟩ := I.1 b h2
  have h := G.z _ _ h3
  rw [x1, x2, smul_dotProduct, dotProduct_smul, ← ev_dotH, smul_eq_mul, smul_eq_mul] at h
  have h7 := (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hs)).resolve_left ht
  rw [ev_eqb h6 r, ev_mul] at h7
  refine (mul_eq_zero.mp h7).resolve_left ?_
  rw [ev_smul, ev_prod]
  refine mul_ne_zero (by exact_mod_cast h4) (List.prod_ne_zero fun hy => ?_)
  simp only [List.mem_map, exists_exists_and_eq_and] at hy
  obtain ⟨i, hi, h0⟩ := hy
  exact I.2 i (h5 i hi) h0

/-! ## Signs -/

/-- toggle: remove a if it is there, else add it -/
def tog (a : Nat) (l : List Nat) : List Nat := if a ∈ l then l.erase a else a :: l
def togs (a l : List Nat) : List Nat := a.foldr tog l
def neg (k : Int) : Bool := decide (k < 0)
/-- certificates: pairs (a, b) of known objects off each other with dot = k * factors; the scalings have the numbers 0, 1, ..; the factor i has the number 100 + i.
The state is the list of the numbers with odd multiplicity and the sign. -/
def sgn (K : List (Nat × HV)) (N : List H) (p n : Nat) : List (Nat × Nat × Int × List Nat) → Option (List Nat × Bool)
  | [] => some ([], false)
  | (a, b, k, l) :: L => match sgn K N p n L with
    | none => none
    | some (m, s) => if decide (a < p) && decide (b < p) && off (ob K a) (ob K b) && facOk N n (dotH (vc K a) (vc K b)) k l && decide (p ≤ 100) then
        some (tog a (tog b (togs (l.map fun i => 100 + i) m)), xor (neg k) s) else none

theorem tog_pos {f : ℕ → ℝ} (a : Nat) (l : List Nat) (ha : f a ≠ 0) {s : ℝ} (h : 0 < s * (f a * (l.map f).prod)) : 0 < s * ((tog a l).map f).prod := by
  unfold tog
  split
  · rename_i hm
    have e : (l.map f).prod = f a * ((l.erase a).map f).prod := by
      rw [((List.perm_cons_erase hm).map f).prod_eq, List.map_cons, List.prod_cons]
    rw [e] at h
    have h2 : 0 < f a ^ 2 := by positivity
    refine Z.pr (a := f a ^ 2) ?_ h2
    calc 0 < _ := h
      _ = _ := by ring
  · simpa using h
theorem togs_pos {f : ℕ → ℝ} (a l : List Nat) (ha : ∀ i ∈ a, f i ≠ 0) {s : ℝ} (h : 0 < s * ((a.map f).prod * (l.map f).prod)) :
    0 < s * ((togs a l).map f).prod := by
  induction a generalizing s with
  | nil => simpa [togs] using h
  | cons b a ih =>
    have h1 : 0 < (s * f b) * ((a.map f).prod * (l.map f).prod) := by
      rw [List.map_cons, List.prod_cons] at h
      calc 0 < _ := h
        _ = _ := by ring
    have h2 := ih (fun i hi => ha i (List.mem_cons_of_mem _ hi)) h1
    rw [mul_assoc] at h2
    exact tog_pos b _ (ha b List.mem_cons_self) h2

theorem neg_sign {k : Int} (h : k ≠ 0) {y : ℝ} (e : 0 < k * y) : 0 < (if neg k then (-1 : ℝ) else 1) * y := by
  unfold neg
  by_cases hk : k < 0
  · have h1 : (k : ℝ) < 0 := by exact_mod_cast hk
    simp only [hk, decide_true, if_true]
    nlinarith [neg_of_mul_pos_right e h1.le]
  · have h1 : (0 : ℝ) < k := by exact_mod_cast lt_of_le_of_ne (not_lt.mp hk) (Ne.symm h)
    simp only [hk, decide_false]
    simpa using Z.pr e h1

theorem sgn_sound (G : Geo X) (I : Inv K N X r p n) : ∃ f : ℕ → ℝ, (∀ i < n, f (100 + i) = ev r (N.getD i (c 0))) ∧
    ∀ (L : List (Nat × Nat × Int × List Nat)) (m : List Nat) (s : Bool), sgn K N p n L = some (m, s) → 0 < (if s then (-1 : ℝ) else 1) * (m.map f).prod := by
  classical
  choose! sc hs hx using I.1
  refine ⟨fun i => if i < 100 then sc i else ev r (N.getD (i - 100) (c 0)), fun i hi => ?_, ?_⟩
  · have : ¬ (100 + i < 100) := by omega
    simp only [this, if_false, Nat.add_sub_cancel_left]
  set f : ℕ → ℝ := fun i => if i < 100 then sc i else ev r (N.getD (i - 100) (c 0)) with hf
  intro L
  induction L with
  | nil => intro m s h; simp only [sgn, Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1, ← h.2]; simp
  | cons t L ih =>
    obtain ⟨a, b, k, l⟩ := t
    intro m s h
    simp only [sgn] at h
    split at h
    · exact absurd h (by simp)
    rename_i m' s' e
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have g := ih m' s' e
      have d := G.p _ _ h3
      rw [hx a h1, hx b h2, smul_dotProduct, dotProduct_smul, ← ev_dotH, smul_eq_mul, smul_eq_mul] at d
      simp only [facOk, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.all_eq_true, decide_eq_true_eq] at h4
      obtain ⟨⟨k0, k1⟩, k2⟩ := h4
      rw [ev_eqb k2 r, ev_smul, ev_prod] at d
      have fa : f a = sc a := by simp only [hf]; rw [if_pos (by omega)]
      have fb : f b = sc b := by simp only [hf]; rw [if_pos (by omega)]
      have fl : ((l.map fun i => N.getD i (c 0)).map (ev r)) = ((l.map fun i => 100 + i).map f) := by
        rw [List.map_map, List.map_map]
        refine List.map_congr_left fun i _ => ?_
        have : ¬ (100 + i < 100) := by omega
        simp only [Function.comp, hf, this, if_false, Nat.add_sub_cancel_left]
      rw [fl, ← fa, ← fb] at d
      have d1 : 0 < (k : ℝ) * (f a * (f b * ((l.map fun i => 100 + i).map f).prod)) := by
        calc 0 < _ := d
          _ = _ := by ring
      have d2 := neg_sign k0 d1
      have d3 := mul_pos d2 g
      have sx : ∀ u v : Bool, (if u then (-1 : ℝ) else 1) * (if v then (-1 : ℝ) else 1) = if xor u v then (-1 : ℝ) else 1 := by
        intro u v; cases u <;> cases v <;> simp
      refine tog_pos a _ (by rw [fa]; exact hs a h1) ?_
      rw [← mul_assoc]
      refine tog_pos b _ (by rw [fb]; exact hs b h2) ?_
      rw [← mul_assoc]
      refine togs_pos _ _ ?_ ?_
      · intro i hi
        rw [List.mem_map] at hi
        obtain ⟨j, hj, rfl⟩ := hi
        have : ¬ (100 + j < 100) := by omega
        simp only [hf, this, if_false, Nat.add_sub_cancel_left]
        exact I.2 j (k1 j hj)
      · rw [← sx]
        calc 0 < _ := d3
          _ = _ := by ring
    · exact absurd h (by simp)

/-- the sign of one factor -/
theorem sgn1 (G : Geo X) (I : Inv K N X r p n) (L : List (Nat × Nat × Int × List Nat)) (i : Nat) (s : Bool) (hi : i < n)
    (e : sgn K N p n L = some ([100 + i], s)) : 0 < (if s then (-1 : ℝ) else 1) * ev r (N.getD i (c 0)) := by
  obtain ⟨f, h1, h2⟩ := sgn_sound (K := K) (N := N) G I
  have := h2 L _ s e
  simpa [h1 i hi] using this
end sound

end T21
end PT4

#print axioms PT4.T21.run_sound
#print axioms PT4.T21.zer_sound
#print axioms PT4.T21.sgn1
