/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The file is a step for a statement that is stronger than the ones proved in the paper Projectively unique polytopes in every dimension at least four: their number and their fields of realization (Remark 1.3 there): a polynomial system in three real numbers H, D, s has at most one solution in the given range.

Objects. For a list [a_0, a_1, ..., a_m] and a number t let ev(t) = a_0 + a_1*t + ... + a_m*t^m. A real list falls in sign (written Des) if for all neighbours a, b in it: a <= 0 implies b <= 0. So after the first entry <= 0 all entries are <= 0.

mono. Let the list fall in sign, 0 < t1 <= t2 and ev(t1) <= 0. Then ev(t2) <= ev(t1). Induction on the length. Write ev(t) = a + t*g(t), where g belongs to the rest of the list. If a <= 0, all entries are <= 0, so ev falls on the positive numbers. If a > 0, then g(t1) < 0, so by induction g(t2) <= g(t1) < 0, and t2*g(t2) <= t1*g(t2) <= t1*g(t1).
mono_lt. If also the first entry is positive and t1 < t2, then ev(t2) < ev(t1): again g(t1) < 0 and g(t2) <= g(t1), so t2*g(t2) <= t2*g(t1) < t1*g(t1).
posZ. For an integer list with entries >= 0 and one entry > 0, ev(t) > 0 for t > 0: all terms are >= 0 and one is > 0.
row. Let r be an integer list which falls in sign after its zeros at the start are removed. Then ev_r(t) = t^k*ev_q(t), where q is the shorter list. If ev_r(t1) <= 0, then ev_q(t1) <= 0, by mono ev_q(t2) <= ev_q(t1) <= 0, and ev_r(t2) <= 0.

The polynomials F5 and F6. F5(w,D) is the sum over m of (value at w of the row m of N5)*D^m, and F6(w,D) is the same with N6. The rows (coefficients of 1, w, w^2, ...) are
N5 = [[1,8,28,56,70,56,28,8,1],[1,12,51,110,135,96,37,6],[0,12,65,148,178,118,42,8,1],[0,12,69,156,181,112,37,6],[0,6,34,88,102,56,13],[0,2,7,24,30,12],[0,0,-5,0,3],[0,0,-3,-2],[0,0,-1]],
N6 = [[2,23,121,385,825,1254,1386,1122,660,275,77,13,1],[7,90,509,1687,3663,5496,5838,4410,2337,838,189,23,1],[21,270,1523,4985,10541,15142,15092,10444,4925,1516,281,27,1],[35,519,3096,10230,21156,28948,26793,16762,6940,1821,283,24,1],[31,666,4470,15211,30854,39968,33950,18910,6764,1493,191,12],[-17,475,4530,16609,33238,40399,30942,14956,4448,764,62],[-100,-61,2943,13103,26236,29540,19824,7918,1777,181],[-167,-589,811,7201,14877,15207,8510,2539,328],[-159,-714,-437,2579,5881,5261,2225,379],[-97,-485,-594,484,1527,1109,272],[-38,-213,-320,-22,226,107],[-9,-61,-103,-35,11],[-1,-11,-20,-7],[0,-1,-2]].
desN5. For w > 0 the list of the nine row values of N5 falls in sign: the rows 0 to 5 have entries >= 0 and one > 0, so their values are positive (posZ), and the first six conditions (row m <= 0 implies row m+1 <= 0) are true because the hypothesis is false. The rows 7 and 8 have only entries <= 0, so their values are <= 0 and the last two conditions are true. Nothing is claimed on the sign of row 6.
desN6. The same for N6 and w > 0. A row with entries >= 0 is positive at w. For two rows of mixed sign the condition is shown with a number q that separates them: one row is not <= 0 for w > q, and the other is <= 0 for w <= q. These sign statements come from row, in the forward direction or with the sign and the order of the entries turned, and from the value at the one rational point q.

no_two. There are no two common zeros (w1,D1), (w2,D2) of F5 and F6 with 0 < w1 < w2 and D1, D2 > 0. Put D = c*(2w+1). Then F5(w, c(2w+1)) and -F6(w, c(2w+1)) are polynomials in w whose coefficients are polynomials in c, given by integer tables (M5, M6; the two identities F5_sub, F6_sub are checked by expansion). For c > 0 both lists of coefficients fall in sign (desM5, desM6, with separating rational numbers as above). Put c = D1/(2w1+1) and d = c*(2w2+1). By mono_lt, F5(w2,d) < F5(w1,D1) = 0. By mono for -F6, F6(w2,d) >= F6(w1,D1) = 0. For fixed w2 the lists in D also fall in sign, and the first entries are positive. If D2 < d, then F6(w2,D2) = 0 gives F6(w2,d) < 0 by mono_lt, a contradiction. If d <= D2, then F5(w2,d) < 0 gives F5(w2,D2) <= F5(w2,d) < 0 by mono, a contradiction.
one_wD. So two common zeros with positive w and D have the same w. For the same w, F5(w,.) is strictly falling after its first zero (mono_lt), so D is the same.

one_state. The equations E1 = E2 = E3 = 0 (written in the statement) are used in this way. D^2*F5(H-1,D) is a polynomial combination of E1 and E2, so F5(H-1,D) = 0 (F5_of). D^3*J*F6(H-1,D), with J = H(H+D)^2 - 2HD - D^2, is a polynomial combination of E1 and E3, so F6(H-1,D) = 0 if J > 0 (F6_of). Both identities are checked by expansion. For two solutions (H,D,s), (H',D',s') put w = H-1, w' = H'-1. By one_wD, H = H' and D = D'. The equation E1 = 0 is linear in s with the coefficient H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4 > 0, so s = s'.

=== STATEMENTS
* mono : For every finite list of real numbers a_0, ..., a_m such that a_i <= 0 implies a_(i+1) <= 0 for all i < m, and all real t1, t2 with 0 < t1 <= t2: if ev(t1) <= 0 then ev(t2) <= ev(t1), where ev(t) = a_0 + a_1*t + ... + a_m*t^m (0 for the empty list).
  Reader verdict: FAITHFUL
* mono_lt : For every such list a_0, ..., a_m (non-empty, a_i <= 0 implies a_(i+1) <= 0) with a_0 > 0, and all real t1, t2 with 0 < t1 < t2: if ev(t1) <= 0 then ev(t2) < ev(t1).
  Reader verdict: FAITHFUL
* posZ : For every list of integers with all entries >= 0 and at least one entry > 0, and every real t > 0: ev(t) > 0.
  Reader verdict: FAITHFUL
* row : Let r be a list of integers and let q be r without the zeros at its start. Suppose that q_i <= 0 implies q_(i+1) <= 0 for all neighbours in q. For all real t1, t2 with 0 < t1 <= t2: if ev_r(t1) <= 0 then ev_r(t2) <= 0.
  Reader verdict: FAITHFUL
* desN5 : For every real w > 0, the list of the nine values at w of the rows of N5 falls in sign: if one value is <= 0 then the next value is <= 0. A row [a_0, a_1, ...] has the value a_0 + a_1*w + a_2*w^2 + ..., and N5 = [[1,8,28,56,70,56,28,8,1],[1,12,51,110,135,96,37,6],[0,12,65,148,178,118,42,8,1],[0,12,69,156,181,112,37,6],[0,6,34,88,102,56,13],[0,2,7,24,30,12],[0,0,-5,0,3],[0,0,-3,-2],[0,0,-1]].
  Reader verdict: FAITHFUL
* one_state : Let H, D, s, H', D', s' be real numbers with H > 1, D > 0, H(H+D)^2 - 2HD - D^2 > 0 and the same three conditions for H', D'. Suppose that E1 = E2 = E3 = 0 at (H,D,s) and at (H',D',s'). Then H = H', D = D' and s = s'. Here E1 = -H^5 - 4*H^4*D - 5*H^3*D^2 + 3*H^3*D + H^2*D^4*s - 2*H^2*D^3 + 7*H^2*D^2 + 2*H*D^5*s + H*D^4*s + 3*H*D^3 - 2*H*D^2 + D^6*s + D^4*s - D^3; E2 = -H^4*D^2 + H^3*D^4*s - 2*H^3*D^3 + H^3*D^2*s + H^3*D^2 + H^3 + 2*H^2*D^5*s - H^2*D^4 + 2*H^2*D^3*s + 4*H^2*D^3 + 2*H^2*D - H^2 + H*D^6*s - 2*H*D^5*s + H*D^4*s + 2*H*D^4 - 2*H*D^3*s - 2*H*D^3 + H*D^2 - 3*H*D - D^6*s - 2*D^4*s - D^4 - D^2 + D; E3 = c2*s^2 - c1*s - c0 with c2 = D^3 * ((D^3 + D^2 + 2*D + 1)*H^5 + (6*D^4 + 6*D^3 + 13*D^2 + 7*D + 1)*H^4 + (14*D^5 + 14*D^4 + 32*D^3 + 16*D^2 + 2*D)*H^3 + (16*D^6 + 15*D^5 + 39*D^4 + 12*D^3 - 2*D^2 - 2*D)*H^2 + (9*D^7 + 7*D^6 + 24*D^5 - D^4 - 6*D^3 - 3*D^2)*H + (2*D^8 + D^7 + 6*D^6 - 3*D^5 - 2*D^4 - D^3 + D^2)); c1 = (1)*H^8 + (6*D + 1)*H^7 + (D^4 + 18*D^2 + 2*D)*H^6 + (5*D^5 + 2*D^4 + 36*D^3 - D^2 - 3*D)*H^5 + (10*D^6 + 6*D^5 + 50*D^4 - 12*D^3 - 7*D^2)*H^4 + (10*D^7 + 5*D^6 + 41*D^5 - 29*D^4 - 8*D^3 + 3*D^2)*H^3 + (5*D^8 - D^7 + 14*D^6 - 34*D^5 - 2*D^4 + 4*D^3)*H^2 + (D^9 - 3*D^8 - D^7 - 17*D^6 + 5*D^5 + 3*D^4 - D^3)*H + (-D^9 - D^8 - 3*D^7 + 3*D^6); c0 = H * (H * (H + D) - D) * ((H + D)^2 - D) * (H * (H + D)^2 - 2 * H * D - D^2). The statement gives at most one solution; it does not claim that one exists.
  Reader verdict: FAITHFUL
-/

namespace PT4
namespace HubN

/-- the value of a list of coefficients -/
def evL : List ℝ → ℝ → ℝ
  | [], _ => 0
  | a :: l, t => a + t * evL l t
def evZ : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: l, t => (a : ℝ) + t * evZ l t
/-- once <= 0, then <= 0 for ever -/
def Des : List ℝ → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => (a ≤ 0 → b ≤ 0) ∧ Des (b :: l)
def DesZ : List ℤ → Bool
  | [] => true
  | [_] => true
  | a :: b :: l => (decide (0 < a) || decide (b ≤ 0)) && DesZ (b :: l)

theorem evL_map (l : List ℤ) (t : ℝ) : evL (l.map (fun a : ℤ => (a : ℝ))) t = evZ l t := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, evL, evZ, ih]
theorem Des_of (l : List ℤ) (h : DesZ l = true) : Des (l.map (fun a : ℤ => (a : ℝ))) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    cases l with
    | nil => trivial
    | cons b l =>
      simp only [DesZ, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      refine ⟨fun ha => ?_, ih h.2⟩
      rcases h.1 with h1 | h1
      · have h2 : (0 : ℝ) < (a : ℝ) := by exact_mod_cast h1
        exact absurd ha (not_le.mpr h2)
      · have h2 : (b : ℝ) ≤ 0 := by exact_mod_cast h1
        exact h2

theorem allneg (l : List ℝ) : ∀ a, Des (a :: l) → a ≤ 0 → ∀ t1 t2 : ℝ, 0 < t1 → t1 ≤ t2 → evL l t2 ≤ evL l t1 ∧ evL l t1 ≤ 0 := by
  induction l with
  | nil => intro a _ _ t1 t2 _ _; exact ⟨le_refl _, le_refl _⟩
  | cons b l ih =>
    intro a h ha t1 t2 h1 h2
    have hb := h.1 ha
    obtain ⟨i1, i2⟩ := ih b h.2 hb t1 t2 h1 h2
    simp only [evL]
    constructor
    · nlinarith
    · nlinarith

/-- one change of sign: a value <= 0 falls further -/
theorem mono (l : List ℝ) : Des l → ∀ t1 t2 : ℝ, 0 < t1 → t1 ≤ t2 → evL l t1 ≤ 0 → evL l t2 ≤ evL l t1 := by
  induction l with
  | nil => intro _ t1 t2 _ _ _; exact le_refl _
  | cons a l ih =>
    intro h t1 t2 h1 h2 h3
    have hl : Des l := by
      cases l with
      | nil => trivial
      | cons b l => exact h.2
    simp only [evL] at h3 ⊢
    rcases le_or_gt a 0 with ha | ha
    · obtain ⟨i1, i2⟩ := allneg l a h ha t1 t2 h1 h2
      nlinarith
    · have h4 : evL l t1 < 0 := by
        by_contra h5
        have := mul_nonneg h1.le (not_lt.mp h5)
        linarith
      have i1 := ih hl t1 t2 h1 h2 h4.le
      nlinarith
theorem mono_lt (a : ℝ) (l : List ℝ) (h : Des (a :: l)) (ha : 0 < a) (t1 t2 : ℝ) (h1 : 0 < t1) (h2 : t1 < t2) (h3 : evL (a :: l) t1 ≤ 0) :
    evL (a :: l) t2 < evL (a :: l) t1 := by
  have hl : Des l := by
    cases l with
    | nil => trivial
    | cons b l => exact h.2
  simp only [evL] at h3 ⊢
  have h4 : evL l t1 < 0 := by
    by_contra h5
    have := mul_nonneg h1.le (not_lt.mp h5)
    linarith
  have i1 := mono l hl t1 t2 h1 h2.le h4.le
  nlinarith

theorem posZ {l : List ℤ} (h : l.all (fun a => decide (0 ≤ a)) = true) (h1 : l.any (fun a => decide (0 < a)) = true) {t : ℝ} (ht : 0 < t) :
    0 < evZ l t := by
  have key : ∀ l : List ℤ, l.all (fun a => decide (0 ≤ a)) = true → 0 ≤ evZ l t := by
    intro l
    induction l with
    | nil => intro _; exact le_refl _
    | cons a l ih =>
      intro h
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      have h2 : (0 : ℝ) ≤ a := by exact_mod_cast h.1
      have := mul_nonneg ht.le (ih h.2)
      simp only [evZ]; linarith
  induction l with
  | nil => exact absurd h1 (by simp)
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.any_cons, Bool.or_eq_true, decide_eq_true_eq] at h1
    have h2 : (0 : ℝ) ≤ a := by exact_mod_cast h.1
    have h3 := key l h.2
    simp only [evZ]
    rcases h1 with h1 | h1
    · have h4 : (0 : ℝ) < a := by exact_mod_cast h1
      have := mul_nonneg ht.le h3
      linarith
    · have := mul_pos ht (ih h.2 h1)
      linarith
theorem negZ {l : List ℤ} (h : l.all (fun a => decide (a ≤ 0)) = true) {t : ℝ} (ht : 0 ≤ t) : evZ l t ≤ 0 := by
  induction l with
  | nil => exact le_refl _
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    have h2 : (a : ℝ) ≤ 0 := by exact_mod_cast h.1
    have := mul_nonneg ht (neg_nonneg.mpr (ih h.2))
    simp only [evZ]; linarith

/-- leading zeros off -/
def strip : List ℤ → List ℤ
  | [] => []
  | a :: l => if a = 0 then strip l else a :: l
theorem ev_strip (l : List ℤ) {t : ℝ} (ht : 0 < t) : ∃ c : ℝ, 0 < c ∧ evZ l t = c * evZ (strip l) t := by
  induction l with
  | nil => exact ⟨1, one_pos, by simp [strip]⟩
  | cons a l ih =>
    by_cases ha : a = 0
    · obtain ⟨c, h1, h2⟩ := ih
      refine ⟨t * c, mul_pos ht h1, ?_⟩
      simp only [strip, ha, ite_true, evZ, h2]; push_cast; ring
    · exact ⟨1, one_pos, by simp [strip, ha]⟩
/-- a table row with one change of sign, + then -: once <= 0, then <= 0 -/
theorem row {r : List ℤ} (h1 : DesZ (strip r) = true) {t1 t2 : ℝ} (h2 : 0 < t1) (h3 : t1 ≤ t2) (h4 : evZ r t1 ≤ 0) : evZ r t2 ≤ 0 := by
  obtain ⟨c1, p1, e1⟩ := ev_strip r h2
  obtain ⟨c2, p2, e2⟩ := ev_strip r (h2.trans_le h3)
  have m := mono _ (Des_of _ h1) t1 t2 h2 h3
  simp only [evL_map] at m
  have h5 : evZ (strip r) t1 ≤ 0 := by
    by_contra h6
    have := mul_pos p1 (not_le.mp h6)
    linarith
  have h7 := (m h5).trans h5
  rw [e2]; exact mul_nonpos_of_nonneg_of_nonpos p2.le h7
theorem row_lt {r : List ℤ} (h1 : DesZ (strip r) = true) (h0 : 0 < (strip r).headD 0) {t1 t2 : ℝ} (h2 : 0 < t1) (h3 : t1 < t2) (h4 : evZ r t1 ≤ 0) :
    evZ r t2 < 0 := by
  obtain ⟨c1, p1, e1⟩ := ev_strip r h2
  obtain ⟨c2, p2, e2⟩ := ev_strip r (h2.trans h3)
  have h5 : evZ (strip r) t1 ≤ 0 := by
    by_contra h6
    have := mul_pos p1 (not_le.mp h6)
    linarith
  have h7 : evZ (strip r) t2 < 0 := by
    cases hs : strip r with
    | nil => rw [hs] at h0; exact absurd h0 (by simp)
    | cons a l =>
      rw [hs] at h0 h1 h5
      have h8 : (0 : ℝ) < a := by exact_mod_cast h0
      have m := mono_lt (a : ℝ) (l.map (fun a : ℤ => (a : ℝ))) (Des_of (a :: l) h1) h8 t1 t2 h2 h3
      have e : ∀ t, evL ((a : ℝ) :: l.map (fun a : ℤ => (a : ℝ))) t = evZ (a :: l) t := fun t => evL_map (a :: l) t
      rw [e, e] at m
      exact (m h5).trans_le h5
  rw [e2]; exact mul_neg_of_pos_of_neg p2 h7
/-- rows + then -, falling change points -/
theorem imp_d {r r' : List ℤ} {ρ t : ℝ} (h1 : DesZ (strip r) = true) (h2 : DesZ (strip r') = true) (ht : 0 < t) (hρ : 0 < ρ) (h3 : 0 < evZ r ρ)
    (h4 : evZ r' ρ ≤ 0) : evZ r t ≤ 0 → evZ r' t ≤ 0 := by
  intro h
  rcases le_or_gt t ρ with h5 | h5
  · exact absurd (row h1 ht h5 h) (not_le.mpr h3)
  · exact row h2 hρ h5.le h4
theorem evZ_neg (l : List ℤ) (t : ℝ) : evZ (l.map (fun a => -a)) t = -evZ l t := by
  induction l with
  | nil => simp [evZ]
  | cons a l ih => simp only [List.map_cons, evZ, ih]; push_cast; ring
/-- rows - then +, rising change points -/
theorem imp_u {r r' : List ℤ} {ρ t : ℝ} (h1 : DesZ (strip (r.map (fun a => -a))) = true) (h1' : 0 < (strip (r.map (fun a => -a))).headD 0)
    (h2 : DesZ (strip (r'.map (fun a => -a))) = true) (h2' : 0 < (strip (r'.map (fun a => -a))).headD 0) (ht : 0 < t) (hρ : 0 < ρ)
    (h3 : 0 < evZ r ρ) (h4 : evZ r' ρ ≤ 0) : evZ r t ≤ 0 → evZ r' t ≤ 0 := by
  intro h
  rcases lt_trichotomy t ρ with h5 | h5 | h5
  · by_contra h6
    have := row_lt h2 h2' ht h5 (by rw [evZ_neg]; linarith)
    rw [evZ_neg] at this; linarith
  · rw [h5]; exact h4
  · have := row_lt h1 h1' hρ h5 (by rw [evZ_neg]; linarith)
    rw [evZ_neg] at this; linarith

/-! ## The tables -/
/-- F5 at D = c (2w+1): rows w^k, entries c^m -/
def M5 : List (List ℤ) :=
 [[1,1],
  [8,14,12,12,6,2],
  [28,75,113,141,82,27,-5,-3,-1],
  [56,212,456,714,504,174,-60,-44,-16],
  [70,355,1030,2041,1814,710,-297,-280,-112],
  [56,366,1422,3622,4168,1992,-764,-1008,-448],
  [28,229,1226,4129,6269,3864,-1020,-2240,-1120],
  [8,80,648,3020,6120,5024,-480,-3136,-1792],
  [1,12,201,1376,3736,4128,400,-2688,-1792],
  [0,0,36,368,1312,1920,576,-1280,-1024],
  [0,0,4,48,208,384,192,-256,-256]]
/-- minus F6 at D = c (2w+1): rows w^k, entries c^m -/
def M6 : List (List ℤ) :=
 [[-2,-7,-21,-35,-31,17,100,167,159,97,38,9,1],
  [-23,-104,-354,-729,-914,-305,1261,2927,3258,2231,973,259,35,1],
  [-121,-689,-2687,-6630,-10542,-8600,3789,21463,29669,23292,11420,3425,548,28],
  [-385,-2705,-12157,-35314,-67947,-79549,-28759,77681,155613,145232,81242,27601,5151,364],
  [-825,-7037,-36573,-123840,-281630,-417168,-326292,74625,499751,596769,389974,151459,32728,2912],
  [-1254,-12822,-77246,-303412,-805560,-1436995,-1567592,-613385,892179,1669741,1328645,598554,149512,16016],
  [-1386,-16830,-117824,-536193,-1652462,-3470772,-4733152,-3470892,153391,3109126,3281852,1755556,508640,64064],
  [-1122,-16086,-131380,-694144,-2480446,-6073056,-9921838,-9856931,-3922971,3282864,5864580,3876840,1314192,192192],
  [-660,-11157,-107069,-660612,-2745484,-7814136,-15013401,-18466802,-12265536,-162624,7325568,6461664,2601984,439296],
  [-275,-5512,-62992,-458949,-2235333,-7414380,-16633929,-24443788,-21461616,-7273120,5677216,8053056,3948032,768768],
  [-77,-1865,-26045,-228585,-1322791,-5150230,-13484216,-23309800,-25157280,-13842368,1253504,7323008,4550656,1025024],
  [-13,-401,-7215,-79094,-556380,-2573644,-7892268,-15949392,-20521760,-14906112,-2799488,4619776,3907840,1025024],
  [-1,-47,-1233,-18109,-160680,-898032,-3244432,-7648864,-11559168,-10338560,-3806720,1806080,2414592,745472],
  [0,-2,-112,-2558,-30288,-208416,-891376,-2447168,-4304384,-4590336,-2367232,295424,1009664,372736],
  [0,0,-4,-204,-3440,-29408,-148480,-471936,-957696,-1194496,-779264,-52224,253952,114688],
  [0,0,0,-8,-192,-1984,-11584,-41984,-97024,-139264,-109568,-22528,28672,16384]]
/-- F5: rows D^m, entries w^k -/
def N5 : List (List ℤ) :=
 [[1,8,28,56,70,56,28,8,1],
  [1,12,51,110,135,96,37,6],
  [0,12,65,148,178,118,42,8,1],
  [0,12,69,156,181,112,37,6],
  [0,6,34,88,102,56,13],
  [0,2,7,24,30,12],
  [0,0,-5,0,3],
  [0,0,-3,-2],
  [0,0,-1]]
/-- F6: rows D^m, entries w^k -/
def N6 : List (List ℤ) :=
 [[2,23,121,385,825,1254,1386,1122,660,275,77,13,1],
  [7,90,509,1687,3663,5496,5838,4410,2337,838,189,23,1],
  [21,270,1523,4985,10541,15142,15092,10444,4925,1516,281,27,1],
  [35,519,3096,10230,21156,28948,26793,16762,6940,1821,283,24,1],
  [31,666,4470,15211,30854,39968,33950,18910,6764,1493,191,12],
  [-17,475,4530,16609,33238,40399,30942,14956,4448,764,62],
  [-100,-61,2943,13103,26236,29540,19824,7918,1777,181],
  [-167,-589,811,7201,14877,15207,8510,2539,328],
  [-159,-714,-437,2579,5881,5261,2225,379],
  [-97,-485,-594,484,1527,1109,272],
  [-38,-213,-320,-22,226,107],
  [-9,-61,-103,-35,11],
  [-1,-11,-20,-7],
  [0,-1,-2]]
def F5 (w D : ℝ) : ℝ := evL (N5.map (fun r => evZ r w)) D
def F6 (w D : ℝ) : ℝ := evL (N6.map (fun r => evZ r w)) D

set_option maxHeartbeats 1600000 in
theorem F5_sub (w c : ℝ) : F5 w (c * (2 * w + 1)) = evL (M5.map (fun r => evZ r c)) w := by
  simp only [F5, N5, M5, List.map_cons, List.map_nil, evL, evZ]; push_cast; ring
set_option maxHeartbeats 1600000 in
theorem F6_sub (w c : ℝ) : -F6 w (c * (2 * w + 1)) = evL (M6.map (fun r => evZ r c)) w := by
  simp only [F6, N6, M6, List.map_cons, List.map_nil, evL, evZ]; push_cast; ring

theorem desM5 {c : ℝ} (h0 : 0 < c) : Des (M5.map (fun r => evZ r c)) := by
  simp only [M5, List.map_cons, List.map_nil]
  exact ⟨fun h => absurd h (not_le.mpr (posZ (by decide) (by decide) h0)),
    ⟨fun h => absurd h (not_le.mpr (posZ (by decide) (by decide) h0)),
    ⟨imp_d (ρ := (3 : ℝ)) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_d (ρ := (2 : ℝ)) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_d (ρ := (7/4 : ℝ)) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_d (ρ := (3/2 : ℝ)) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_d (ρ := (7/5 : ℝ)) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_d (ρ := (4/3 : ℝ)) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_d (ρ := (5/4 : ℝ)) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_d (ρ := (11/9 : ℝ)) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem desM6 {c : ℝ} (h0 : 0 < c) : Des (M6.map (fun r => evZ r c)) := by
  simp only [M6, List.map_cons, List.map_nil]
  exact ⟨imp_u (ρ := (5/7 : ℝ)) (by decide) (by decide) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_u (ρ := (3/4 : ℝ)) (by decide) (by decide) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_u (ρ := (4/5 : ℝ)) (by decide) (by decide) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_u (ρ := (6/7 : ℝ)) (by decide) (by decide) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_u (ρ := (1 : ℝ)) (by decide) (by decide) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_u (ρ := (10/9 : ℝ)) (by decide) (by decide) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_u (ρ := (6/5 : ℝ)) (by decide) (by decide) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_u (ρ := (4/3 : ℝ)) (by decide) (by decide) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_u (ρ := (7/5 : ℝ)) (by decide) (by decide) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_u (ρ := (3/2 : ℝ)) (by decide) (by decide) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_u (ρ := (5/3 : ℝ)) (by decide) (by decide) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_u (ρ := (7/4 : ℝ)) (by decide) (by decide) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_u (ρ := (9/5 : ℝ)) (by decide) (by decide) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_u (ρ := (15/8 : ℝ)) (by decide) (by decide) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_u (ρ := (2 : ℝ)) (by decide) (by decide) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
theorem desN5 {w : ℝ} (h0 : 0 < w) : Des (N5.map (fun r => evZ r w)) := by
  simp only [N5, List.map_cons, List.map_nil]
  exact ⟨fun h => absurd h (not_le.mpr (posZ (by decide) (by decide) h0)),
    ⟨fun h => absurd h (not_le.mpr (posZ (by decide) (by decide) h0)),
    ⟨fun h => absurd h (not_le.mpr (posZ (by decide) (by decide) h0)),
    ⟨fun h => absurd h (not_le.mpr (posZ (by decide) (by decide) h0)),
    ⟨fun h => absurd h (not_le.mpr (posZ (by decide) (by decide) h0)),
    ⟨fun h => absurd h (not_le.mpr (posZ (by decide) (by decide) h0)),
    ⟨fun _ => negZ (by decide) h0.le,
    ⟨fun _ => negZ (by decide) h0.le,
    trivial⟩⟩⟩⟩⟩⟩⟩⟩
theorem desN6 {w : ℝ} (h0 : 0 < w) : Des (N6.map (fun r => evZ r w)) := by
  simp only [N6, List.map_cons, List.map_nil]
  exact ⟨fun h => absurd h (not_le.mpr (posZ (by decide) (by decide) h0)),
    ⟨fun h => absurd h (not_le.mpr (posZ (by decide) (by decide) h0)),
    ⟨fun h => absurd h (not_le.mpr (posZ (by decide) (by decide) h0)),
    ⟨fun h => absurd h (not_le.mpr (posZ (by decide) (by decide) h0)),
    ⟨fun h => absurd h (not_le.mpr (posZ (by decide) (by decide) h0)),
    ⟨imp_u (ρ := (1/8 : ℝ)) (by decide) (by decide) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_u (ρ := (1/4 : ℝ)) (by decide) (by decide) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_u (ρ := (1/3 : ℝ)) (by decide) (by decide) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_u (ρ := (1/2 : ℝ)) (by decide) (by decide) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_u (ρ := (1 : ℝ)) (by decide) (by decide) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨imp_u (ρ := (2 : ℝ)) (by decide) (by decide) (by decide) (by decide) h0 (by norm_num) (by norm_num [evZ]) (by norm_num [evZ]),
    ⟨fun _ => negZ (by decide) h0.le,
    ⟨fun _ => negZ (by decide) h0.le,
    trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- F5 and F6 meet at most once in w > 0, D > 0: no two common zeros with w1 < w2 -/
theorem no_two {w1 D1 w2 D2 : ℝ} (hw1 : 0 < w1) (hw : w1 < w2) (hD1 : 0 < D1) (hD2 : 0 < D2) (a1 : F5 w1 D1 = 0) (b1 : F6 w1 D1 = 0)
    (a2 : F5 w2 D2 = 0) (b2 : F6 w2 D2 = 0) : False := by
  have hw2 : 0 < w2 := hw1.trans hw
  have q1 : 0 < 2 * w1 + 1 := by linarith
  have q2 : 0 < 2 * w2 + 1 := by linarith
  set c := D1 / (2 * w1 + 1) with hc
  have c0 : 0 < c := div_pos hD1 q1
  have e1 : D1 = c * (2 * w1 + 1) := by rw [hc]; field_simp
  have e5 : F5 w2 (c * (2 * w2 + 1)) < 0 := by
    have h1 : evL (M5.map (fun r => evZ r c)) w1 = 0 := by rw [← F5_sub, ← e1]; exact a1
    have h2 := mono_lt _ _ (desM5 c0) (posZ (by decide) (by decide) c0) w1 w2 hw1 hw (le_of_eq h1)
    rw [F5_sub]; exact lt_of_lt_of_eq h2 h1
  have e6 : 0 ≤ F6 w2 (c * (2 * w2 + 1)) := by
    have h1 : evL (M6.map (fun r => evZ r c)) w1 = 0 := by rw [← F6_sub, ← e1, b1, neg_zero]
    have h2 := mono _ (desM6 c0) w1 w2 hw1 hw.le (le_of_eq h1)
    rw [h1, ← F6_sub] at h2; linarith
  have d0 : 0 < c * (2 * w2 + 1) := mul_pos c0 q2
  rcases lt_or_ge D2 (c * (2 * w2 + 1)) with h | h
  · have h2 := mono_lt _ _ (desN6 hw2) (posZ (by decide) (by decide) hw2) D2 _ hD2 h (le_of_eq b2)
    have h3 : F6 w2 (c * (2 * w2 + 1)) < F6 w2 D2 := h2
    linarith
  · have h2 := mono _ (desN5 hw2) _ D2 d0 h (le_of_lt e5)
    have h3 : F5 w2 D2 ≤ F5 w2 (c * (2 * w2 + 1)) := h2
    linarith

theorem one_wD {w1 D1 w2 D2 : ℝ} (hw1 : 0 < w1) (hw2 : 0 < w2) (hD1 : 0 < D1) (hD2 : 0 < D2) (a1 : F5 w1 D1 = 0) (b1 : F6 w1 D1 = 0)
    (a2 : F5 w2 D2 = 0) (b2 : F6 w2 D2 = 0) : w1 = w2 ∧ D1 = D2 := by
  have hw : w1 = w2 := by
    rcases lt_trichotomy w1 w2 with h | h | h
    · exact (no_two hw1 h hD1 hD2 a1 b1 a2 b2).elim
    · exact h
    · exact (no_two hw2 h hD2 hD1 a2 b2 a1 b1).elim
  subst hw
  refine ⟨rfl, ?_⟩
  have key : ∀ {u v : ℝ}, 0 < u → u < v → F5 w1 u = 0 → F5 w1 v = 0 → False := by
    intro u v hu huv h1 h2
    have h3 : F5 w1 v < F5 w1 u := mono_lt _ _ (desN5 hw1) (posZ (by decide) (by decide) hw1) u v hu huv (le_of_eq h1)
    linarith
  rcases lt_trichotomy D1 D2 with h | h | h
  · exact (key hD1 h a1 a2).elim
  · exact h
  · exact (key hD2 h a2 a1).elim

/-! ## The three equations -/
/-- first equation (y9 on the form of A0, A1, y7, y8) -/
def E1 (H D s : ℝ) : ℝ := -H^5 - 4*H^4*D - 5*H^3*D^2 + 3*H^3*D + H^2*D^4*s - 2*H^2*D^3 + 7*H^2*D^2 + 2*H*D^5*s + H*D^4*s + 3*H*D^3 - 2*H*D^2 + D^6*s + D^4*s - D^3
/-- second equation (y9 on G1 - G1(A0) alpha) -/
def E2 (H D s : ℝ) : ℝ := -H^4*D^2 + H^3*D^4*s - 2*H^3*D^3 + H^3*D^2*s + H^3*D^2 + H^3 + 2*H^2*D^5*s - H^2*D^4 + 2*H^2*D^3*s + 4*H^2*D^3 + 2*H^2*D - H^2 + H*D^6*s - 2*H*D^5*s + H*D^4*s + 2*H*D^4 - 2*H*D^3*s - 2*H*D^3 + H*D^2 - 3*H*D - D^6*s - 2*D^4*s - D^4 - D^2 + D
set_option maxHeartbeats 2000000
/-- the coefficients of the third equation (y12 on G1): E3 = c2 s^2 - c1 s - c0 -/
def c2 (H D : ℝ) : ℝ := D ^ 3 * ((D^3 + D^2 + 2*D + 1)*H^5 + (6*D^4 + 6*D^3 + 13*D^2 + 7*D + 1)*H^4 + (14*D^5 + 14*D^4 + 32*D^3 + 16*D^2 + 2*D)*H^3 + (16*D^6 + 15*D^5 + 39*D^4 + 12*D^3 - 2*D^2 - 2*D)*H^2 + (9*D^7 + 7*D^6 + 24*D^5 - D^4 - 6*D^3 - 3*D^2)*H + (2*D^8 + D^7 + 6*D^6 - 3*D^5 - 2*D^4 - D^3 + D^2))
def c1 (H D : ℝ) : ℝ := (1)*H^8 + (6*D + 1)*H^7 + (D^4 + 18*D^2 + 2*D)*H^6 + (5*D^5 + 2*D^4 + 36*D^3 - D^2 - 3*D)*H^5 + (10*D^6 + 6*D^5 + 50*D^4 - 12*D^3 - 7*D^2)*H^4 + (10*D^7 + 5*D^6 + 41*D^5 - 29*D^4 - 8*D^3 + 3*D^2)*H^3 + (5*D^8 - D^7 + 14*D^6 - 34*D^5 - 2*D^4 + 4*D^3)*H^2 + (D^9 - 3*D^8 - D^7 - 17*D^6 + 5*D^5 + 3*D^4 - D^3)*H + (-D^9 - D^8 - 3*D^7 + 3*D^6)
def c0 (H D : ℝ) : ℝ := H * (H * (H + D) - D) * ((H + D) ^ 2 - D) * (H * (H + D) ^ 2 - 2 * H * D - D ^ 2)
/-- third equation (y12 on G1) -/
def E3 (H D s : ℝ) : ℝ := c2 H D * s ^ 2 - c1 H D * s - c0 H D

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem F5_of {H D s : ℝ} (hD : 0 < D) (e1 : E1 H D s = 0) (e2 : E2 H D s = 0) : F5 (H - 1) D = 0 := by
  have h : (D^2) * F5 (H - 1) D = (H^3*D^4 + H^3*D^2 + 2*H^2*D^5 + 2*H^2*D^3 + H*D^6 - 2*H*D^5 + H*D^4 - 2*H*D^3 - D^6 - 2*D^4) * E1 H D s * (-1) - (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4) * E2 H D s * (-1) := by
    simp only [F5, N5, List.map_cons, List.map_nil, evL, evZ, E1, E2]; push_cast; ring
  rw [e1, e2] at h
  have h1 : (D^2) * F5 (H - 1) D = 0 := by rw [h]; ring
  exact (mul_eq_zero.mp h1).resolve_left (by positivity)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem F6_of {H D s : ℝ} (hD : 0 < D) (hJ : 0 < H * (H + D) ^ 2 - 2 * H * D - D ^ 2) (e1 : E1 H D s = 0) (e3 : E3 H D s = 0) : F6 (H - 1) D = 0 := by
  have h : (D ^ 3 * (H * (H + D) ^ 2 - 2 * H * D - D ^ 2)) * F6 (H - 1) D = (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4) ^ 2 * E3 H D s
      - E1 H D s * (c2 H D * ((H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4) * s + (H^5 + 4*H^4*D + 5*H^3*D^2 - 3*H^3*D + 2*H^2*D^3 - 7*H^2*D^2 - 3*H*D^3 + 2*H*D^2 + D^3)) - c1 H D * (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4)) := by
    simp only [F6, N6, List.map_cons, List.map_nil, evL, evZ, E1, E3, c0, c1, c2]; push_cast; ring
  rw [e1, e3] at h
  have h1 : (D ^ 3 * (H * (H + D) ^ 2 - 2 * H * D - D ^ 2)) * F6 (H - 1) D = 0 := by rw [h]; ring
  exact (mul_eq_zero.mp h1).resolve_left (by positivity)

/-- ONE STATE -/
theorem one_state {H D s H' D' s' : ℝ} (h1 : 1 < H) (h2 : 0 < D) (h3 : 0 < H * (H + D) ^ 2 - 2 * H * D - D ^ 2)
    (h1' : 1 < H') (h2' : 0 < D') (h3' : 0 < H' * (H' + D') ^ 2 - 2 * H' * D' - D' ^ 2)
    (e1 : E1 H D s = 0) (e2 : E2 H D s = 0) (e3 : E3 H D s = 0) (e1' : E1 H' D' s' = 0) (e2' : E2 H' D' s' = 0) (e3' : E3 H' D' s' = 0) :
    H = H' ∧ D = D' ∧ s = s' := by
  obtain ⟨a, b⟩ := one_wD (by linarith : 0 < H - 1) (by linarith : 0 < H' - 1) h2 h2' (F5_of h2 e1 e2) (F6_of h2 h3 e1 e3)
    (F5_of h2' e1' e2') (F6_of h2' h3' e1' e3')
  have hH : H = H' := by linarith
  subst hH; subst b
  refine ⟨rfl, rfl, ?_⟩
  have hA : (0 : ℝ) < H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4 := by positivity
  have h5 : (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4) * (s - s') = E1 H D s - E1 H D s' := by unfold E1; ring
  rw [e1, e1', sub_zero] at h5
  have := (mul_eq_zero.mp h5).resolve_left hA.ne'
  linarith

end HubN
end PT4

#print axioms PT4.HubN.one_state
