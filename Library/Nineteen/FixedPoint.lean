/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
public import Mathlib.Topology.MetricSpace.Contracting
public import Mathlib.Analysis.Normed.Group.Constructions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Nineteen.FixedPoint: a zero of a square system of quadratic polynomials with integer coefficients near a rational point, by a contraction; and a sign test near that zero.
SOURCE: a longer proof in words that is not in this repository, "Existence" (a real zero of the square system near the printed decimals); here with an approximate inverse and the Banach fixed point theorem.
HAND PROOF. Write x = X/P + (M/T) y with a rational matrix M/T near the inverse of the derivative. The map y -> y - F(x(y)) on the ball |y| <= R/P has the derivative part
I - J M/T of row sums at most 1/4 (`ck1`) and a quadratic part of Lipschitz constant at most 1/4 (`ck2`), and |F(X/P)| <= R/(2P) (`ck3`). So it maps the ball to itself and
contracts by 1/2. A fixed point is a zero of F.
FIDELITY. `zero_exists` and `ev_pos` are statements on lists of integers and real numbers. No geometry.
-/

namespace PT4
namespace R19
namespace Fx

def gz (L : List ℤ) (i : ℕ) : ℤ := L.getD i 0
def gr (M : List (List ℤ)) (i : ℕ) : List ℤ := M.getD i []
def ladd : List ℤ → List ℤ → List ℤ
  | [], b => b
  | a, [] => a
  | x :: a, y :: b => (x + y) :: ladd a b
def lsm (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | x :: L => c * x :: lsm c L
def nrm : List ℤ → ℤ
  | [] => 0
  | x :: L => |x| + nrm L
def un (v : ℤ) : ℕ → List ℤ
  | 0 => [v]
  | e + 1 => 0 :: un v e

theorem gz_ladd : ∀ (a b : List ℤ) (k : ℕ), gz (ladd a b) k = gz a k + gz b k
  | [], b, k => by simp [ladd, gz]
  | x :: a, [], k => by simp [ladd, gz]
  | x :: a, y :: b, 0 => by simp [ladd, gz]
  | x :: a, y :: b, k + 1 => by have := gz_ladd a b k; simpa [ladd, gz] using this
theorem gz_lsm (c : ℤ) : ∀ (a : List ℤ) (k : ℕ), gz (lsm c a) k = c * gz a k
  | [], k => by simp [lsm, gz]
  | x :: a, 0 => by simp [lsm, gz]
  | x :: a, k + 1 => by have := gz_lsm c a k; simpa [lsm, gz] using this
theorem gz_un (v : ℤ) : ∀ (e k : ℕ), gz (un v e) k = if k = e then v else 0
  | 0, 0 => by simp [un, gz]
  | 0, k + 1 => by simp [un, gz]
  | e + 1, 0 => by simp [un, gz]
  | e + 1, k + 1 => by have := gz_un v e k; simpa [un, gz] using this
theorem nrm_nn : ∀ L, 0 ≤ nrm L
  | [] => le_refl _
  | x :: L => add_nonneg (abs_nonneg _) (nrm_nn L)
theorem sum_le_nrm : ∀ (L : List ℤ) (n : ℕ), (∑ k ∈ Finset.range n, |(gz L k : ℝ)|) ≤ (nrm L : ℝ)
  | [], n => by simp [gz, nrm]
  | x :: L, 0 => by simpa using (by exact_mod_cast nrm_nn (x :: L) : (0 : ℝ) ≤ nrm (x :: L))
  | x :: L, n + 1 => by
    rw [Finset.sum_range_succ']
    have h := sum_le_nrm L n
    have e : ∀ k, gz (x :: L) (k + 1) = gz L k := fun k => by simp [gz]
    simp only [e]
    have e0 : gz (x :: L) 0 = x := by simp [gz]
    rw [e0]
    show _ ≤ ((|x| + nrm L : ℤ) : ℝ)
    push_cast
    linarith

variable {n : ℕ}
/-- the linear form of a list -/
noncomputable def lf (L : List ℤ) (y : Fin n → ℝ) : ℝ := ∑ k : Fin n, (gz L k : ℝ) * y k
theorem lf_add (a b : List ℤ) (y : Fin n → ℝ) : lf (ladd a b) y = lf a y + lf b y := by
  unfold lf; rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by rw [gz_ladd]; push_cast; ring
theorem lf_smul (c : ℤ) (a : List ℤ) (y : Fin n → ℝ) : lf (lsm c a) y = c * lf a y := by
  unfold lf; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by rw [gz_lsm]; push_cast; ring
theorem lf_un (v : ℤ) (e : Fin n) (y : Fin n → ℝ) : lf (un v e) y = v * y e := by
  unfold lf
  rw [Finset.sum_eq_single e]
  · rw [gz_un, if_pos rfl]
  · intro k _ hk; rw [gz_un, if_neg fun h => hk (Fin.ext h)]; simp
  · intro h; exact absurd (Finset.mem_univ _) h
theorem lf_sub (a : List ℤ) (y y' : Fin n → ℝ) : lf a (y - y') = lf a y - lf a y' := by
  unfold lf; rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ => by simp only [Pi.sub_apply]; ring
theorem lf_le (a : List ℤ) (y : Fin n → ℝ) : |lf a y| ≤ nrm a * ‖y‖ := by
  unfold lf
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ k ∈ (Finset.univ : Finset (Fin n)), |(gz a k : ℝ) * y k| ≤ |(gz a k : ℝ)| * ‖y‖ := fun k _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm y k) (abs_nonneg _)
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  rw [Fin.sum_univ_eq_sum_range (fun k => |(gz a k : ℝ)|) n]
  exact sum_le_nrm a n

abbrev Tm := ℕ × ℕ × ℤ
def ev (x : ℕ → ℝ) : List Tm → ℝ
  | [] => 0
  | (i, j, c) :: L => c * x i * x j + ev x L
def evZ (X : List ℤ) : List Tm → ℤ
  | [] => 0
  | (i, j, c) :: L => c * gz X i * gz X j + evZ X L
/-- the row of the derivative times M -/
def rowc (X : List ℤ) (M : List (List ℤ)) : List Tm → List ℤ
  | [] => []
  | (i, j, c) :: L => ladd (lsm (c * gz X i) (gr M j)) (ladd (lsm (c * gz X j) (gr M i)) (rowc X M L))
/-- N holds the row norms of M -/
def qd (N : List ℤ) : List Tm → ℤ
  | [] => 0
  | (i, j, c) :: L => |c| * (gz N i * gz N j) + qd N L
/-- error of the value at the zero, times P^2 T^2 -/
def er (X N : List ℤ) (T R : ℤ) : List Tm → ℤ
  | [] => 0
  | (i, j, c) :: L => |c| * (|gz X i| * (gz N j * R * T) + |gz X j| * (gz N i * R * T) + gz N i * gz N j * (R * R)) + er X N T R L

def ck (P T R : ℤ) (X N : List ℤ) (M : List (List ℤ)) (e : ℕ) (L : List Tm) : Bool :=
  decide (4 * nrm (ladd (un (P * T) e) (lsm (-1) (rowc X M L))) ≤ P * T) && (decide (8 * R * qd N L ≤ T * T * P) && decide (2 * |evZ X L| ≤ R * P))
def cks (P T R : ℤ) (X N : List ℤ) (M : List (List ℤ)) : ℕ → List (List Tm) → Bool
  | _, [] => true
  | e, L :: S => ck P T R X N M e L && cks P T R X N M (e + 1) S
theorem cks_ok {P T R : ℤ} {X N : List ℤ} {M : List (List ℤ)} : ∀ (S : List (List Tm)) (e : ℕ), cks P T R X N M e S = true → ∀ i (h : i < S.length), ck P T R X N M (e + i) S[i] = true
  | [], _, _, i, h => absurd h (by simp)
  | L :: S, e, k, 0, _ => by simp only [cks, Bool.and_eq_true] at k; exact k.1
  | L :: S, e, k, i + 1, h => by
    simp only [cks, Bool.and_eq_true] at k
    have := cks_ok S (e + 1) k.2 i (by simpa using h)
    rw [show e + (i + 1) = e + 1 + i by ring]
    exact this

section
variable {P T R : ℤ} {X N : List ℤ} {M : List (List ℤ)}

theorem gzN (hN : N = M.map nrm) (i : ℕ) : gz N i = nrm (gr M i) := by
  rw [hN]
  unfold gz gr
  by_cases h : i < M.length
  · simp [List.getD, h]
  · simp [List.getD, h, nrm]

noncomputable def xx (P T : ℤ) (X : List ℤ) (M : List (List ℤ)) (y : Fin n → ℝ) (i : ℕ) : ℝ := gz X i / P + lf (gr M i) y / T

theorem diff (hP : 0 < P) (hT : 0 < T) (hN : N = M.map nrm) {y y' : Fin n → ℝ} {ρ : ℝ} (hy : ‖y‖ ≤ ρ) (hy' : ‖y'‖ ≤ ρ) : ∀ L : List Tm,
    |ev (xx P T X M y) L - ev (xx P T X M y') L - lf (rowc X M L) (y - y') / (P * T)| ≤ qd N L * (2 * ρ * ‖y - y'‖ / (T * T))
  | [] => by simp [ev, rowc, qd, lf, gz]
  | (i, j, c) :: L => by
    have ih := diff hP hT hN hy hy' L
    have hP' : (0 : ℝ) < P := by exact_mod_cast hP
    have hT' : (0 : ℝ) < T := by exact_mod_cast hT
    set η := y - y' with hη
    have a1 := lf_le (gr M i) y
    have a2 := lf_le (gr M j) y'
    have a3 := lf_le (gr M i) η
    have a4 := lf_le (gr M j) η
    rw [← gzN hN] at a1 a2 a3 a4
    have ni : (0 : ℝ) ≤ gz N i := by rw [gzN hN]; exact_mod_cast nrm_nn _
    have nj : (0 : ℝ) ≤ gz N j := by rw [gzN hN]; exact_mod_cast nrm_nn _
    have ρ0 : 0 ≤ ρ := (norm_nonneg y).trans hy
    have b1 : |lf (gr M i) y| ≤ gz N i * ρ := a1.trans (mul_le_mul_of_nonneg_left hy ni)
    have b2 : |lf (gr M j) y'| ≤ gz N j * ρ := a2.trans (mul_le_mul_of_nonneg_left hy' nj)
    have e : ev (xx P T X M y) ((i, j, c) :: L) - ev (xx P T X M y') ((i, j, c) :: L) - lf (rowc X M ((i, j, c) :: L)) η / (P * T)
        = (ev (xx P T X M y) L - ev (xx P T X M y') L - lf (rowc X M L) η / (P * T)) + c * (lf (gr M i) y * lf (gr M j) η + lf (gr M j) y' * lf (gr M i) η) / (T * T) := by
      simp only [ev, rowc, lf_add, lf_smul, xx]
      rw [hη, lf_sub, lf_sub]
      push_cast
      field_simp
      ring
    rw [e]
    have h1 : |lf (gr M i) y * lf (gr M j) η + lf (gr M j) y' * lf (gr M i) η| ≤ 2 * (gz N i * gz N j) * (ρ * ‖η‖) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul]
      have c1 := mul_le_mul b1 a4 (abs_nonneg _) (mul_nonneg ni ρ0)
      have c2 := mul_le_mul b2 a3 (abs_nonneg _) (mul_nonneg nj ρ0)
      linarith
    have h2 : |(c : ℝ) * (lf (gr M i) y * lf (gr M j) η + lf (gr M j) y' * lf (gr M i) η) / (T * T)| ≤ |(c : ℝ)| * (gz N i * gz N j) * (2 * ρ * ‖η‖ / (T * T)) := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hT' hT'), div_le_iff₀ (mul_pos hT' hT')]
      have := mul_le_mul_of_nonneg_left h1 (abs_nonneg (c : ℝ))
      have e2 : |(c : ℝ)| * (gz N i * gz N j) * (2 * ρ * ‖η‖ / (T * T)) * (T * T) = |(c : ℝ)| * (2 * (gz N i * gz N j) * (ρ * ‖η‖)) := by field_simp
      rw [e2]; exact this
    refine (abs_add_le _ _).trans ?_
    have e3 : ((qd N ((i, j, c) :: L) : ℤ) : ℝ) = |(c : ℝ)| * (gz N i * gz N j) + qd N L := by simp only [qd]; push_cast; ring
    rw [e3, add_mul]
    linarith

/-- **a zero near X / P** -/
theorem zero_exists {S : List (List Tm)} (hP : 0 < P) (hT : 0 < T) (hR : 0 ≤ R) (hN : N = M.map nrm) (h : cks P T R X N M 0 S = true) :
    ∃ x : ℕ → ℝ, (∀ i, |x i - gz X i / P| ≤ gz N i * R / (T * P)) ∧ ∀ L ∈ S, ev x L = 0 := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hR' : (0 : ℝ) ≤ R := by exact_mod_cast hR
  let n := S.length
  let ρ : ℝ := R / P
  have ρ0 : 0 ≤ ρ := div_nonneg hR' hP'.le
  let G : (Fin n → ℝ) → (Fin n → ℝ) := fun y e => y e - ev (xx P T X M y) (S[(e : ℕ)]'e.2)
  have key : ∀ y y' : Fin n → ℝ, ‖y‖ ≤ ρ → ‖y'‖ ≤ ρ → ‖G y - G y'‖ ≤ 1 / 2 * ‖y - y'‖ := by
    intro y y' hy hy'
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun e => ?_
    have k := cks_ok S 0 h e e.2
    simp only [ck, Bool.and_eq_true, decide_eq_true_eq, zero_add] at k
    obtain ⟨k1, k2, -⟩ := k
    set L := S[(e : ℕ)]'e.2 with hL
    have d := diff (n := n) hP hT hN hy hy' L (X := X)
    have l1 := lf_le (n := n) (ladd (un (P * T) e) (lsm (-1) (rowc X M L))) (y - y')
    rw [lf_add, lf_un, lf_smul] at l1
    have k1' : (4 : ℝ) * nrm (ladd (un (P * T) e) (lsm (-1) (rowc X M L))) ≤ P * T := by exact_mod_cast k1
    have k2' : (8 : ℝ) * R * qd N L ≤ T * T * P := by exact_mod_cast k2
    set η := y - y' with hη
    have η0 := norm_nonneg η
    have q1 : |η e - lf (rowc X M L) η / (P * T)| ≤ 1 / 4 * ‖η‖ := by
      have hPT := mul_pos hP' hT'
      have e1 : η e - lf (rowc X M L) η / (P * T) = (((P * T : ℤ) : ℝ) * η e + ((-1 : ℤ) : ℝ) * lf (rowc X M L) η) / (P * T) := by push_cast; field_simp; ring
      rw [e1, abs_div, abs_of_pos hPT, div_le_iff₀ hPT]
      have := mul_le_mul_of_nonneg_right k1' η0
      refine l1.trans ?_
      linarith
    have q2 : (qd N L : ℝ) * (2 * ρ * ‖η‖ / (T * T)) ≤ 1 / 4 * ‖η‖ := by
      have e2 : (qd N L : ℝ) * (2 * ρ * ‖η‖ / (T * T)) = (8 * R * qd N L) * ‖η‖ / (4 * (T * T * P)) := by
        show (qd N L : ℝ) * (2 * (R / P) * ‖η‖ / (T * T)) = _
        field_simp; ring
      rw [e2, div_le_iff₀ (by positivity)]
      have := mul_le_mul_of_nonneg_right k2' η0
      linarith
    have e3 : (G y - G y') e = (η e - lf (rowc X M L) η / (P * T)) - (ev (xx P T X M y) L - ev (xx P T X M y') L - lf (rowc X M L) η / (P * T)) := by
      show (y e - ev (xx P T X M y) L) - (y' e - ev (xx P T X M y') L) = _
      rw [hη]; simp only [Pi.sub_apply]; ring
    rw [Real.norm_eq_abs, e3]
    refine (abs_sub _ _).trans ?_
    linarith
  have ev0 : ∀ L : List Tm, ev (xx P T X M (0 : Fin n → ℝ)) L = evZ X L / (P * P) := by
    intro L
    have z : ∀ i, xx P T X M (0 : Fin n → ℝ) i = gz X i / P := fun i => by simp [xx, lf]
    induction L with
    | nil => simp [ev, evZ]
    | cons t L ih => obtain ⟨i, j, c⟩ := t; simp only [ev, evZ, z] at ih ⊢; rw [ih]; push_cast; field_simp
  have G0 : ‖G 0‖ ≤ ρ / 2 := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun e => ?_
    have k := cks_ok S 0 h e e.2
    simp only [ck, Bool.and_eq_true, decide_eq_true_eq, zero_add] at k
    obtain ⟨-, -, k3⟩ := k
    have k3' : (2 : ℝ) * |(evZ X (S[(e : ℕ)]'e.2) : ℝ)| ≤ R * P := by exact_mod_cast k3
    show |(0 : ℝ) - ev (xx P T X M (0 : Fin n → ℝ)) _| ≤ _
    rw [zero_sub, abs_neg, ev0, abs_div, abs_of_pos (mul_pos hP' hP'), div_le_iff₀ (mul_pos hP' hP')]
    show _ ≤ (R : ℝ) / P / 2 * (P * P)
    have : (R : ℝ) / P / 2 * (P * P) = R * P / 2 := by field_simp
    rw [this]; linarith
  let B : Set (Fin n → ℝ) := Metric.closedBall 0 ρ
  have mB : ∀ y, y ∈ B ↔ ‖y‖ ≤ ρ := fun y => mem_closedBall_zero_iff
  have hBc : IsComplete B := Metric.isClosed_closedBall.isComplete
  have hmaps : Set.MapsTo G B B := by
    intro y hy
    rw [mB] at hy ⊢
    have h1 := key y 0 hy (by simpa using ρ0)
    rw [sub_zero] at h1
    have h2 : ‖G y‖ ≤ ‖G y - G 0‖ + ‖G 0‖ := by simpa using norm_add_le (G y - G 0) (G 0)
    linarith
  have hct : ContractingWith (1 / 2 : NNReal) (hmaps.restrict G B B) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    have := key a b ((mB _).mp a.2) ((mB _).mp b.2)
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa using this
  obtain ⟨y, hyB, hfix, -⟩ := hct.exists_fixedPoint' hBc hmaps (x := 0) ((mB 0).mpr (by simpa using ρ0)) (edist_ne_top _ _)
  refine ⟨xx P T X M y, fun i => ?_, fun L hL => ?_⟩
  · have a1 := lf_le (gr M i) y
    rw [← gzN hN] at a1
    have ni : (0 : ℝ) ≤ gz N i := by rw [gzN hN]; exact_mod_cast nrm_nn _
    have a2 : |lf (gr M i) y| ≤ gz N i * (R / P) := a1.trans (mul_le_mul_of_nonneg_left ((mB y).mp hyB) ni)
    have e : xx P T X M y i - gz X i / P = lf (gr M i) y / T := by unfold xx; ring
    rw [e, abs_div, abs_of_pos hT', div_le_iff₀ hT']
    refine a2.trans (le_of_eq ?_)
    field_simp
  · obtain ⟨e, he, rfl⟩ := List.mem_iff_getElem.mp hL
    have := congrFun hfix ⟨e, he⟩
    have h2 : y ⟨e, he⟩ - ev (xx P T X M y) (S[e]'he) = y ⟨e, he⟩ := this
    linarith

/-- the sign test -/
theorem ev_pos (hP : 0 < P) (hT : 0 < T) {x : ℕ → ℝ} (hx : ∀ i, |x i - gz X i / P| ≤ gz N i * R / (T * P)) {L : List Tm} (h : er X N T R L < evZ X L * (T * T)) : 0 < ev x L := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have k : ∀ L : List Tm, |ev x L * (P * P * (T * T)) - evZ X L * (T * T)| ≤ er X N T R L := by
    intro L
    induction L with
    | nil => simp [ev, evZ, er]
    | cons t L ih =>
      obtain ⟨i, j, c⟩ := t
      have sc : ∀ i, |x i * (P * T) - gz X i * T| ≤ gz N i * R := by
        intro i
        have e : x i * (P * T) - gz X i * T = (x i - gz X i / P) * (P * T) := by field_simp
        rw [e, abs_mul, abs_of_pos (mul_pos hP' hT')]
        have := mul_le_mul_of_nonneg_right (hx i) (mul_pos hP' hT').le
        refine this.trans (le_of_eq ?_)
        field_simp
      have a1 := sc i
      have a2 := sc j
      set di := x i * (P * T) - gz X i * T with hdi
      set dj := x j * (P * T) - gz X j * T with hdj
      have e : ev x ((i, j, c) :: L) * (P * P * (T * T)) - evZ X ((i, j, c) :: L) * (T * T) = (ev x L * (P * P * (T * T)) - evZ X L * (T * T))
          + c * (gz X i * T * dj + gz X j * T * di + di * dj) := by
        simp only [ev, evZ, hdi, hdj]; push_cast; ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      have b1 : |(gz X i : ℝ) * T * dj| ≤ |(gz X i : ℝ)| * (gz N j * R * T) := by
        rw [abs_mul, abs_mul, abs_of_pos hT']
        have := mul_le_mul_of_nonneg_left a2 (mul_nonneg (abs_nonneg (gz X i : ℝ)) hT'.le)
        linarith
      have b2 : |(gz X j : ℝ) * T * di| ≤ |(gz X j : ℝ)| * (gz N i * R * T) := by
        rw [abs_mul, abs_mul, abs_of_pos hT']
        have := mul_le_mul_of_nonneg_left a1 (mul_nonneg (abs_nonneg (gz X j : ℝ)) hT'.le)
        linarith
      have b3 : |di * dj| ≤ gz N i * gz N j * (R * R) := by
        rw [abs_mul]
        have := mul_le_mul a1 a2 (abs_nonneg _) ((abs_nonneg _).trans a1)
        linarith
      have b4 : |(gz X i : ℝ) * T * dj + gz X j * T * di + di * dj| ≤ |(gz X i : ℝ)| * (gz N j * R * T) + |(gz X j : ℝ)| * (gz N i * R * T) + gz N i * gz N j * (R * R) :=
        (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2)) b3)
      have b5 := mul_le_mul_of_nonneg_left b4 (abs_nonneg (c : ℝ))
      rw [← abs_mul] at b5
      simp only [er]; push_cast; linarith
  have h1 := (abs_le.mp (k L)).1
  have h2 : (er X N T R L : ℝ) < evZ X L * (T * T) := by exact_mod_cast h
  have h3 : 0 < ev x L * (P * P * (T * T)) := by linarith
  exact (mul_pos_iff_of_pos_right (by positivity)).mp h3
end

/-! ## Sums of terms with collected coefficients -/
/-- add one term -/
def ins (i j : ℕ) (c : ℤ) : List Tm → List Tm
  | [] => [(i, j, c)]
  | (i', j', c') :: L => if i = i' ∧ j = j' then (i, j, c + c') :: L else if i < i' ∨ i = i' ∧ j < j' then (i, j, c) :: (i', j', c') :: L else (i', j', c') :: ins i j c L
def nf0 : List Tm → List Tm
  | [] => []
  | (i, j, c) :: L => ins (min i j) (max i j) c (nf0 L)
def dz : List Tm → List Tm
  | [] => []
  | (i, j, c) :: L => if c = 0 then dz L else (i, j, c) :: dz L
def nf (L : List Tm) : List Tm := dz (nf0 L)
theorem ev_ins (x : ℕ → ℝ) (i j : ℕ) (c : ℤ) : ∀ L, ev x (ins i j c L) = c * x i * x j + ev x L
  | [] => rfl
  | (i', j', c') :: L => by
    unfold ins
    split_ifs with h1 h2
    · obtain ⟨rfl, rfl⟩ := h1; simp only [ev]; push_cast; ring
    · rfl
    · simp only [ev, ev_ins x i j c L]; ring
theorem ev_nf0 (x : ℕ → ℝ) : ∀ L, ev x (nf0 L) = ev x L
  | [] => rfl
  | (i, j, c) :: L => by
    simp only [nf0, ev_ins, ev_nf0 x L, ev]
    rcases le_total i j with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h]; ring
theorem ev_dz (x : ℕ → ℝ) : ∀ L, ev x (dz L) = ev x L
  | [] => rfl
  | (i, j, c) :: L => by
    unfold dz
    split_ifs with h
    · rw [ev_dz x L, h]; simp [ev]
    · simp only [ev, ev_dz x L]
theorem ev_nf (x : ℕ → ℝ) (L : List Tm) : ev x (nf L) = ev x L := (ev_dz x _).trans (ev_nf0 x L)

end Fx
end R19
end PT4
