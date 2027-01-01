/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.Constants

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
EACH ISOLATED REAL ZERO OCCURS. For polynomials g_1, .., g_r over Q and a real point c that is an isolated point of their real common zero set (c is then real algebraic; it need not be rational), and each N, there is a projectively unique 4-polytope with more than N vertices
and Def(A) = {x ∈ A^n : π(x) = c, g_j(x) = 0 for all j}, for every A, naturally in A.
HAND PROOF. g_j(x) = cc_j + e_j(x) (`toEx`). Fix s = 1/(Mm+1), σ = s(L+1) and rationals q_i near c_i. Variables of the system: w_i (meant: σ(x_i - q_i)) and u (forced to κ = 1/6144 by syc). The expression X_i = (s q_i/κ)·u + w_i/(L+1) has the value s·x_i. `st` replaces each variable of e_j by X_i
and each product a·b by (Mm+1)·(a·b); so every name of st e_j has s times the value of a name of e_j at x (or a partial sum of it) (`ev_st`). G_j = (s cc_j/κ)·u + st e_j has the value s·g_j(x). (1) Over A: x ↦ (w = σ(x - q), u = κ, inner names) is a bijection from Zr g c onto the solutions of fs G with u = κ
and residue at the real point; natural in A. (2) At the real point all names are at most s·Ce + κ-terms ≤ 1/5000 (`sm_st`), so syc is inside its bounds. (3) A real solution with all variables in (-1/6, 5/6) has x = q + w/σ with |x - c| < 5/(6σ) + |q - c| < ε and g(x) = 0; so x = c and the solution is the real point.
FIDELITY. `missingAlg : MissingAlg` (`Library/LocalStructure/PolynomialSystems.lean`: for every g over ℚ and real c with g(c) = 0 and an ε-box around c in which c is the only real zero, TransAt g c). `algS` is the step from the equations to a polytope; Def, dmap as in `Library/LocalStructure/TestRings.lean`. Every realization is meant in "projectively unique".

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
(`missingAlg`) The statement TransAt g c of `Library/LocalStructure/PolynomialSystems.lean` holds for all polynomials g_1, .., g_r over Q at each real point c that is an isolated point of their real common zero set. (`algS`) So for each such g and c and each N there is a projectively unique 4-polytope v with more than N vertices, and for each test ring A a bijection from the set of the x in A^n with residue c and g(x) = 0 onto the set Def(A) of the classes of A-realizations of v, compatible with all maps of test rings.
-/

/-! # Local structure: algebraic points

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module MvPolynomial PT4.Red PT4.Arith PT4.Cls PT4.Gf PT4.Topo PT4.Nil PT4.LocSch PT4.LocSb
set_option linter.unusedSectionVars false
namespace PT4.LocShp

section

variable {m : ℕ} (δ : ℝ) (y : Fin m → ℝ)
/-- all inner names of e at y are at most δ -/
def Sm (e : Ex m) : Prop := ∀ t, |xt e y t| ≤ δ

theorem ev_R_dvd (k : ℕ) (e : Ex m) : ev (Ex.dvd k e) y = ev e y / ((k : ℝ) + 1) := by
  show algebraMap ℝ ℝ (1 / ((k : ℝ) + 1)) * ev e y = _
  simp only [Algebra.algebraMap_self, RingHom.id_apply]; ring

theorem sm_var (i : Fin m) : Sm δ y (.var i) := fun t => Empty.elim t

theorem sm_zero (hδ : 0 ≤ δ) : Sm δ y .zero := fun t => by show |(0 : ℝ)| ≤ δ; simpa using hδ

theorem sm_add {e f : Ex m} (he : Sm δ y e) (hf : Sm δ y f) (h : |ev e y + ev f y| ≤ δ) : Sm δ y (.add e f) := by
  rintro (t | t | ⟨⟩)
  · exact he t
  · exact hf t
  · exact h

theorem sm_mul {e f : Ex m} (he : Sm δ y e) (hf : Sm δ y f) (h : |ev e y * ev f y| ≤ δ) : Sm δ y (.mul e f) := by
  rintro (t | t | ⟨⟩)
  · exact he t
  · exact hf t
  · exact h

theorem sm_neg {e : Ex m} (he : Sm δ y e) (h : |ev e y| ≤ δ) : Sm δ y (.neg e) := by
  rintro (t | b)
  · exact he t
  · cases b
    · show |(0 : ℝ)| ≤ δ; simpa using (abs_nonneg _).trans h
    · show |-ev e y| ≤ δ; rwa [abs_neg]

theorem sm_dvd {e : Ex m} (k : ℕ) (he : Sm δ y e) (h : |ev e y| ≤ δ) : Sm δ y (.dvd k e) := by
  rintro (t | j | ⟨⟩)
  · exact he t
  · show |(((j : ℕ) : ℝ) + 1) * ev (Ex.dvd k e) y| ≤ δ
    rw [ev_R_dvd, abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((j : ℕ) : ℝ) + 1), abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    have hj : ((j : ℕ) : ℝ) + 1 ≤ (k : ℝ) + 1 := by have := j.isLt; exact_mod_cast (by omega : (j : ℕ) + 1 ≤ k + 1)
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc (((j : ℕ) : ℝ) + 1) * (|ev e y| / ((k : ℝ) + 1)) ≤ ((k : ℝ) + 1) * (|ev e y| / ((k : ℝ) + 1)) := by
          apply mul_le_mul_of_nonneg_right hj; positivity
      _ = |ev e y| := by field_simp
      _ ≤ δ := h
  · show |(0 : ℝ)| ≤ δ; simpa using (abs_nonneg _).trans h

theorem sm_nsm {e : Ex m} (he : Sm δ y e) (k : ℕ) (h : (k : ℝ) * |ev e y| ≤ δ) (hδ : 0 ≤ δ) : Sm δ y (nsm k e) := by
  induction k with
  | zero => exact sm_zero δ y hδ
  | succ k ih =>
    have hk : (k : ℝ) * |ev e y| ≤ δ := le_trans (by push_cast at h ⊢; nlinarith [abs_nonneg (ev e y)]) h
    refine sm_add δ y (ih hk) he ?_
    rw [ev_nsm]
    have : ((k : ℝ) * ev e y + ev e y) = ((k + 1 : ℕ) : ℝ) * ev e y := by push_cast; ring
    rw [show (k : ℝ) = ((k : ℕ) : ℝ) from rfl, this, abs_mul, abs_of_nonneg (by positivity)]
    exact h

theorem sm_qsm {e : Ex m} (q : ℚ) (he : Sm δ y e) (h1 : |ev e y| ≤ δ) (h2 : |(q : ℝ)| * |ev e y| ≤ δ) : Sm δ y (qsm q e) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans h1
  have hd : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
  have hd1 : ((q.den - 1 : ℕ) : ℝ) + 1 = q.den := by rw [Nat.cast_sub (q.den_pos : 1 ≤ q.den)]; push_cast; ring
  have sd := sm_dvd δ y (q.den - 1) he h1
  have evd : ev (Ex.dvd (q.den - 1) e) y = ev e y / q.den := by rw [ev_R_dvd, hd1]
  have hq : |(q : ℝ)| = |(q.num : ℝ)| / q.den := by rw [Rat.cast_def, abs_div, abs_of_pos hd]
  have key : |(q.num : ℝ)| * |ev (Ex.dvd (q.den - 1) e) y| ≤ δ := by
    rw [evd, abs_div, abs_of_pos hd]
    calc |(q.num : ℝ)| * (|ev e y| / q.den) = |(q : ℝ)| * |ev e y| := by rw [hq]; ring
      _ ≤ δ := h2
  unfold qsm
  rcases hn : q.num with k | k
  · show Sm δ y (nsm k _)
    refine sm_nsm δ y sd k ?_ hδ
    rw [hn] at key; simpa using key
  · show Sm δ y (.neg (nsm (k + 1) _))
    rw [hn] at key
    have k' : ((k + 1 : ℕ) : ℝ) * |ev (Ex.dvd (q.den - 1) e) y| ≤ δ := by
      have : |((Int.negSucc k : ℤ) : ℝ)| = ((k + 1 : ℕ) : ℝ) := by rw [Int.cast_negSucc, abs_neg]; push_cast; exact abs_of_pos (by positivity)
      rwa [this] at key
    refine sm_neg δ y (sm_nsm δ y sd (k + 1) k' hδ) ?_
    rw [ev_nsm, abs_mul, abs_of_nonneg (by positivity)]
    exact k'

end

variable {n : ℕ}
/-- a bound for the names of e at c -/
noncomputable def Ce (c : Fin n → ℝ) : Ex n → ℝ
  | .var i => |c i| + 1
  | .zero => 0
  | .add e f => Ce c e + Ce c f
  | .mul e f => Ce c e + Ce c f + Ce c e * Ce c f
  | .neg e => Ce c e
  | .dvd _ e => Ce c e

theorem Ce_nn (c : Fin n → ℝ) (e : Ex n) : 0 ≤ Ce c e := by
  induction e with
  | var i => simp only [Ce]; positivity
  | zero => simp [Ce]
  | add e f ihe ihf => simp only [Ce]; positivity
  | mul e f ihe ihf => simp only [Ce]; positivity
  | neg e ihe => simpa [Ce] using ihe
  | dvd k e ihe => simpa [Ce] using ihe

theorem ev_le (c : Fin n → ℝ) (e : Ex n) : |ev e c| ≤ Ce c e := by
  induction e with
  | var i => simp only [Ce]; show |c i| ≤ |c i| + 1; linarith
  | zero => simp [Ce, ev]
  | add e f ihe ihf => simp only [Ce]; exact (abs_add_le _ _).trans (add_le_add ihe ihf)
  | mul e f ihe ihf =>
    simp only [Ce]
    show |ev e c * ev f c| ≤ _
    rw [abs_mul]
    have := mul_le_mul ihe ihf (abs_nonneg _) (Ce_nn c e)
    nlinarith [Ce_nn c e, Ce_nn c f]
  | neg e ihe => simp only [Ce]; show |-ev e c| ≤ _; rwa [abs_neg]
  | dvd k e ihe =>
    simp only [Ce]
    rw [ev_R_dvd, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1)]
    exact (div_le_self (abs_nonneg _) (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])).trans ihe

/-- variables replaced by X i, products a b by (Mm+1) a b -/
def st (Mm : ℕ) (X : Fin n → Ex (n + 1)) : Ex n → Ex (n + 1)
  | .var i => X i
  | .zero => .zero
  | .add e f => .add (st Mm X e) (st Mm X f)
  | .mul e f => nsm (Mm + 1) (.mul (st Mm X e) (st Mm X f))
  | .neg e => .neg (st Mm X e)
  | .dvd k e => .dvd k (st Mm X e)

theorem ev_st {A : Type} [CommRing A] [Algebra ℝ A] (Mm : ℕ) (X : Fin n → Ex (n + 1)) (y : Fin (n + 1) → A) (ξ : Fin n → A)
    (hX : ∀ i, ev (X i) y = algebraMap ℝ A (1 / ((Mm : ℝ) + 1)) * ξ i) (e : Ex n) : ev (st Mm X e) y = algebraMap ℝ A (1 / ((Mm : ℝ) + 1)) * ev e ξ := by
  induction e with
  | var i => exact hX i
  | zero => simp [st, ev]
  | add e f ihe ihf => simp only [st, ev, ihe, ihf]; ring
  | mul e f ihe ihf =>
    simp only [st, ev_nsm, ev, ihe, ihf]
    have k := inv_k (A := A) Mm
    push_cast
    linear_combination (algebraMap ℝ A (1 / ((Mm : ℝ) + 1)) * ev e ξ * ev f ξ) * k
  | neg e ihe => simp only [st, ev, ihe]; ring
  | dvd k e ihe => simp only [st, ev, ihe]; ring

/-- (2) THE NAMES OF st e AT THE REAL POINT ARE SMALL -/
theorem sm_st (δ : ℝ) (Mm : ℕ) (X : Fin n → Ex (n + 1)) (y : Fin (n + 1) → ℝ) (c : Fin n → ℝ)
    (hX : ∀ i, Sm δ y (X i) ∧ ev (X i) y = 1 / ((Mm : ℝ) + 1) * c i) (e : Ex n) (hb : 1 / ((Mm : ℝ) + 1) * Ce c e ≤ δ) :
    Sm δ y (st Mm X e) ∧ ev (st Mm X e) y = 1 / ((Mm : ℝ) + 1) * ev e c := by
  have hs : (0 : ℝ) < 1 / ((Mm : ℝ) + 1) := by positivity
  have hs1 : 1 / ((Mm : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg Mm : (0 : ℝ) ≤ Mm)]
  have hδ : 0 ≤ δ := le_trans (mul_nonneg hs.le (Ce_nn c e)) hb
  have evst := ev_st Mm X y c (fun i => by rw [(hX i).2]; simp) e
  simp only [Algebra.algebraMap_self, RingHom.id_apply] at evst
  refine ⟨?_, evst⟩
  induction e with
  | var i => exact (hX i).1
  | zero => exact sm_zero δ y hδ
  | add e f ihe ihf =>
    simp only [Ce] at hb
    have be : 1 / ((Mm : ℝ) + 1) * Ce c e ≤ δ := le_trans (by nlinarith [Ce_nn c f]) hb
    have bf : 1 / ((Mm : ℝ) + 1) * Ce c f ≤ δ := le_trans (by nlinarith [Ce_nn c e]) hb
    have ee := ev_st Mm X y c (fun i => by rw [(hX i).2]; simp) e
    have ef := ev_st Mm X y c (fun i => by rw [(hX i).2]; simp) f
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at ee ef
    refine sm_add δ y (ihe be ee) (ihf bf ef) ?_
    rw [ee, ef, ← mul_add, abs_mul, abs_of_pos hs]
    exact le_trans (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (ev_le c e) (ev_le c f))) hs.le) hb
  | mul e f ihe ihf =>
    simp only [Ce] at hb
    have ce := Ce_nn c e; have cf := Ce_nn c f
    have be : 1 / ((Mm : ℝ) + 1) * Ce c e ≤ δ := le_trans (by nlinarith [mul_nonneg ce cf]) hb
    have bf : 1 / ((Mm : ℝ) + 1) * Ce c f ≤ δ := le_trans (by nlinarith [mul_nonneg ce cf]) hb
    have bef : 1 / ((Mm : ℝ) + 1) * (Ce c e * Ce c f) ≤ δ := le_trans (by nlinarith [mul_nonneg ce cf]) hb
    have ee := ev_st Mm X y c (fun i => by rw [(hX i).2]; simp) e
    have ef := ev_st Mm X y c (fun i => by rw [(hX i).2]; simp) f
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at ee ef
    have pab : |ev e c * ev f c| ≤ Ce c e * Ce c f := by rw [abs_mul]; exact mul_le_mul (ev_le c e) (ev_le c f) (abs_nonneg _) ce
    have hprod : |ev (st Mm X e) y * ev (st Mm X f) y| = (1 / ((Mm : ℝ) + 1)) ^ 2 * |ev e c * ev f c| := by
      rw [ee, ef, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos hs]; ring
    have hm1 : ((Mm + 1 : ℕ) : ℝ) * (1 / ((Mm : ℝ) + 1)) = 1 := by push_cast; field_simp
    refine sm_nsm δ y (sm_mul δ y (ihe be ee) (ihf bf ef) ?_) (Mm + 1) ?_ hδ
    · rw [hprod]
      calc (1 / ((Mm : ℝ) + 1)) ^ 2 * |ev e c * ev f c| ≤ 1 * (1 / ((Mm : ℝ) + 1)) * (Ce c e * Ce c f) := by
            rw [pow_two]; apply mul_le_mul _ pab (abs_nonneg _) (by positivity); nlinarith
        _ ≤ δ := by linarith
    · show ((Mm + 1 : ℕ) : ℝ) * |ev (st Mm X e) y * ev (st Mm X f) y| ≤ δ
      rw [hprod, pow_two, ← mul_assoc, ← mul_assoc, hm1, one_mul]
      exact le_trans (mul_le_mul_of_nonneg_left pab hs.le) bef
  | neg e ihe =>
    simp only [Ce] at hb
    have ee := ev_st Mm X y c (fun i => by rw [(hX i).2]; simp) e
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at ee
    refine sm_neg δ y (ihe hb ee) ?_
    rw [ee, abs_mul, abs_of_pos hs]
    exact le_trans (mul_le_mul_of_nonneg_left (ev_le c e) hs.le) hb
  | dvd k e ihe =>
    simp only [Ce] at hb
    have ee := ev_st Mm X y c (fun i => by rw [(hX i).2]; simp) e
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at ee
    refine sm_dvd δ y k (ihe hb ee) ?_
    rw [ee, abs_mul, abs_of_pos hs]
    exact le_trans (mul_le_mul_of_nonneg_left (ev_le c e) hs.le) hb

section

variable {r : ℕ}
/-- σ = s (Lw + 1) with s = 1/(Mm + 1) -/
noncomputable def sg (Mm Lw : ℕ) : ℝ := 1 / ((Mm : ℝ) + 1) * ((Lw : ℝ) + 1)

theorem sg_pos (Mm Lw : ℕ) : 0 < sg Mm Lw := by unfold sg; positivity

/-- the inputs: w_i = σ (x_i - q_i), and u = κ -/
noncomputable def yA {A : Type} [CommRing A] [Algebra ℝ A] (Mm Lw : ℕ) (q : Fin n → ℚ) (x : Fin n → A) : Fin (n + 1) → A :=
  fun k => Fin.lastCases (motive := fun _ => A) (algebraMap ℝ A κ) (fun i => algebraMap ℝ A (sg Mm Lw) * (x i - algebraMap ℝ A (algebraMap ℚ ℝ (q i)))) k

/-- X_i, with value s x_i -/
def XX (Mm Lw : ℕ) (q : Fin n → ℚ) (i : Fin n) : Ex (n + 1) :=
  .add (qsm (6144 * q i / ((Mm : ℚ) + 1)) (.var (Fin.last n))) (.dvd Lw (.var i.castSucc))

/-- G_j, with value s g_j(x) -/
def GG (Mm Lw : ℕ) (q : Fin n → ℚ) (e : Fin r → Ex n) (cc : Fin r → ℚ) (j : Fin r) : Ex (n + 1) :=
  .add (qsm (6144 * cc j / ((Mm : ℚ) + 1)) (.var (Fin.last n))) (st Mm (XX Mm Lw q) (e j))

theorem rq (Mm : ℕ) (a : ℚ) : algebraMap ℚ ℝ (6144 * a / ((Mm : ℚ) + 1)) * κ = 1 / ((Mm : ℝ) + 1) * algebraMap ℚ ℝ a := by
  rw [κ_val]
  simp only [map_div₀, map_mul, map_add, map_natCast, map_one, map_ofNat]
  field_simp

theorem rq' (Mm : ℕ) (a : ℚ) : ((6144 * a / ((Mm : ℚ) + 1) : ℚ) : ℝ) * κ = 1 / ((Mm : ℝ) + 1) * (a : ℝ) := by
  have k := rq Mm a
  simp only [eq_ratCast] at k
  exact k

section

variable {A : Type} [CommRing A] [Algebra ℝ A] (Mm Lw : ℕ) (q : Fin n → ℚ)
theorem yA_last (x : Fin n → A) : yA Mm Lw q x (Fin.last n) = algebraMap ℝ A κ := by
  simp only [yA, Fin.lastCases_last]

theorem yA_cs (x : Fin n → A) (i : Fin n) : yA Mm Lw q x i.castSucc = algebraMap ℝ A (sg Mm Lw) * (x i - algebraMap ℝ A (algebraMap ℚ ℝ (q i))) := by
  simp only [yA, Fin.lastCases_castSucc]

theorem yA_map {B : Type} [CommRing B] [Algebra ℝ B] (φ : A →ₐ[ℝ] B) (x : Fin n → A) : (fun k => φ (yA Mm Lw q x k)) = yA Mm Lw q (fun i => φ (x i)) := by
  funext k
  induction k using Fin.lastCases with
  | last => rw [yA_last, yA_last, AlgHom.commutes]
  | cast i => rw [yA_cs, yA_cs, map_mul, map_sub, AlgHom.commutes, AlgHom.commutes]

theorem yA_inv (z : Fin (n + 1) → A) (hu : z (Fin.last n) = algebraMap ℝ A κ) :
    yA Mm Lw q (fun i => algebraMap ℝ A (algebraMap ℚ ℝ (q i)) + algebraMap ℝ A (1 / sg Mm Lw) * z i.castSucc) = z := by
  have hs : algebraMap ℝ A (sg Mm Lw) * algebraMap ℝ A (1 / sg Mm Lw) = 1 := by
    rw [← map_mul, mul_one_div_cancel (sg_pos Mm Lw).ne', map_one]
  funext k
  induction k using Fin.lastCases with
  | last => rw [yA_last, hu]
  | cast i => rw [yA_cs]; linear_combination z i.castSucc * hs

theorem ev_XX (x : Fin n → A) (i : Fin n) : ev (XX Mm Lw q i) (yA Mm Lw q x) = algebraMap ℝ A (1 / ((Mm : ℝ) + 1)) * x i := by
  have h1 : algebraMap ℝ A (algebraMap ℚ ℝ (6144 * q i / ((Mm : ℚ) + 1))) * algebraMap ℝ A κ = algebraMap ℝ A (1 / ((Mm : ℝ) + 1)) * algebraMap ℝ A (algebraMap ℚ ℝ (q i)) := by
    rw [← map_mul, ← map_mul, rq]
  have h2 : algebraMap ℝ A (1 / ((Lw : ℝ) + 1)) * algebraMap ℝ A (sg Mm Lw) = algebraMap ℝ A (1 / ((Mm : ℝ) + 1)) := by
    rw [← map_mul]
    congr 1
    unfold sg
    field_simp
  have ha : ev (XX Mm Lw q i) (yA Mm Lw q x) = ev (qsm (6144 * q i / ((Mm : ℚ) + 1)) (.var (Fin.last n))) (yA Mm Lw q x) + algebraMap ℝ A (1 / ((Lw : ℝ) + 1)) * yA Mm Lw q x i.castSucc := rfl
  have hv : ev (Ex.var (Fin.last n)) (yA Mm Lw q x) = algebraMap ℝ A κ := yA_last Mm Lw q x
  rw [ha, ev_qsm, hv, yA_cs]
  linear_combination h1 + (x i - algebraMap ℝ A (algebraMap ℚ ℝ (q i))) * h2

theorem ev_GG (g : Fin r → MvPolynomial (Fin n) ℚ) (e : Fin r → Ex n) (cc : Fin r → ℚ)
    (he : ∀ j (A : Type) [CommRing A] [Algebra ℝ A] (x : Fin n → A), pev (g j) x = algebraMap ℝ A (algebraMap ℚ ℝ (cc j)) + ev (e j) x)
    (x : Fin n → A) (j : Fin r) : ev (GG Mm Lw q e cc j) (yA Mm Lw q x) = algebraMap ℝ A (1 / ((Mm : ℝ) + 1)) * pev (g j) x := by
  have h1 : algebraMap ℝ A (algebraMap ℚ ℝ (6144 * cc j / ((Mm : ℚ) + 1))) * algebraMap ℝ A κ = algebraMap ℝ A (1 / ((Mm : ℝ) + 1)) * algebraMap ℝ A (algebraMap ℚ ℝ (cc j)) := by
    rw [← map_mul, ← map_mul, rq]
  have ha : ev (GG Mm Lw q e cc j) (yA Mm Lw q x) = ev (qsm (6144 * cc j / ((Mm : ℚ) + 1)) (.var (Fin.last n))) (yA Mm Lw q x) + ev (st Mm (XX Mm Lw q) (e j)) (yA Mm Lw q x) := rfl
  have hv : ev (Ex.var (Fin.last n)) (yA Mm Lw q x) = algebraMap ℝ A κ := yA_last Mm Lw q x
  rw [ha, ev_qsm, hv, ev_st Mm (XX Mm Lw q) (yA Mm Lw q x) x (fun i => ev_XX Mm Lw q x i) (e j), he j A x]
  linear_combination h1

/-- the solution of the system of a point x -/
noncomputable def zA (e : Fin r → Ex n) (cc : Fin r → ℚ) (x : Fin n → A) : FI (GG Mm Lw q e cc) → A :=
  Sum.elim (yA Mm Lw q x) (fun p => xt (GG Mm Lw q e cc p.1) (yA Mm Lw q x) p.2)

theorem zA_pt (g : Fin r → MvPolynomial (Fin n) ℚ) (e : Fin r → Ex n) (cc : Fin r → ℚ)
    (he : ∀ j (A : Type) [CommRing A] [Algebra ℝ A] (x : Fin n → A), pev (g j) x = algebraMap ℝ A (algebraMap ℚ ℝ (cc j)) + ev (e j) x)
    (x : Fin n → A) (h : ∀ j, pev (g j) x = 0) : (fs (GG Mm Lw q e cc)).Pt (zA Mm Lw q e cc x) := by
  rw [fs_iff]
  refine ⟨fun j t => rfl, fun j => ?_⟩
  show ev (GG Mm Lw q e cc j) (yA Mm Lw q x) = 0
  rw [ev_GG Mm Lw q g e cc he, h j, mul_zero]

theorem zA_u (e : Fin r → Ex n) (cc : Fin r → ℚ) (x : Fin n → A) : zA Mm Lw q e cc x (Sum.inl (Fin.last n)) = algebraMap ℝ A κ := yA_last Mm Lw q x

theorem zA_map {B : Type} [CommRing B] [Algebra ℝ B] (e : Fin r → Ex n) (cc : Fin r → ℚ) (φ : A →ₐ[ℝ] B) (x : Fin n → A) :
    (fun p => φ (zA Mm Lw q e cc x p)) = zA Mm Lw q e cc (fun i => φ (x i)) := by
  funext p
  rcases p with k | ⟨j, t⟩
  · exact congrFun (yA_map Mm Lw q φ x) k
  · show φ (xt (GG Mm Lw q e cc j) (yA Mm Lw q x) t) = xt (GG Mm Lw q e cc j) (yA Mm Lw q (fun i => φ (x i))) t
    rw [← yA_map]
    exact (xt_map φ _ _ t).symm

end

section

variable (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) (e : Fin r → Ex n) (cc : Fin r → ℚ)
  (he : ∀ j (A : Type) [CommRing A] [Algebra ℝ A] (x : Fin n → A), pev (g j) x = algebraMap ℝ A (algebraMap ℚ ℝ (cc j)) + ev (e j) x)
  (hc : ∀ j, pev (g j) c = 0) (Mm Lw : ℕ) (q : Fin n → ℚ)
/-- (1) the map from Zr g c to the solutions with u = κ and residue at the real point -/
noncomputable def toQ {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A) (x : Zr g c L) :
    Qd (fs (GG Mm Lw q e cc)) (Sum.inl (Fin.last n)) (zA (A := ℝ) Mm Lw q e cc c) L :=
  ⟨zA Mm Lw q e cc x.1, zA_pt Mm Lw q g e cc he x.1 x.2.2, zA_u Mm Lw q e cc x.1, fun p => by
    have hx : (fun i => L.π (x.1 i)) = c := funext x.2.1
    rw [show L.π (zA Mm Lw q e cc x.1 p) = zA Mm Lw q e cc (fun i => L.π (x.1 i)) p from congrFun (zA_map Mm Lw q e cc L.π x.1) p, hx]⟩

theorem toQ_bij {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A) : Function.Bijective (toQ g c e cc he Mm Lw q L) := by
  have hs' : algebraMap ℝ A (1 / sg Mm Lw) * algebraMap ℝ A (sg Mm Lw) = 1 := by
    rw [← map_mul, one_div_mul_cancel (sg_pos Mm Lw).ne', map_one]
  have hM : algebraMap ℝ A ((Mm : ℝ) + 1) * algebraMap ℝ A (1 / ((Mm : ℝ) + 1)) = 1 := by
    rw [← map_mul, mul_one_div_cancel (by positivity), map_one]
  constructor
  · intro x x' h
    apply Subtype.ext
    funext i
    have k : yA Mm Lw q x.1 i.castSucc = yA Mm Lw q x'.1 i.castSucc := congrFun (congrArg Subtype.val h) (Sum.inl i.castSucc)
    rw [yA_cs, yA_cs] at k
    linear_combination algebraMap ℝ A (1 / sg Mm Lw) * k - (x.1 i - x'.1 i) * hs'
  · rintro ⟨z, hz, hu, hr⟩
    obtain ⟨k1, k2⟩ := (fs_iff _ z).1 hz
    have hy : yA Mm Lw q (fun i => algebraMap ℝ A (algebraMap ℚ ℝ (q i)) + algebraMap ℝ A (1 / sg Mm Lw) * z (Sum.inl i.castSucc)) = fun k => z (Sum.inl k) :=
      yA_inv Mm Lw q (fun k => z (Sum.inl k)) hu
    refine ⟨⟨fun i => algebraMap ℝ A (algebraMap ℚ ℝ (q i)) + algebraMap ℝ A (1 / sg Mm Lw) * z (Sum.inl i.castSucc), fun i => ?_, fun j => ?_⟩, ?_⟩
    · rw [map_add, map_mul, AlgHom.commutes, AlgHom.commutes, hr (Sum.inl i.castSucc)]
      show algebraMap ℝ ℝ (algebraMap ℚ ℝ (q i)) + algebraMap ℝ ℝ (1 / sg Mm Lw) * yA (A := ℝ) Mm Lw q c i.castSucc = c i
      rw [yA_cs]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      rw [← mul_assoc, one_div_mul_cancel (sg_pos Mm Lw).ne', one_mul]
      ring
    · have k := k2 j
      rw [← hy, ev_GG Mm Lw q g e cc he] at k
      linear_combination algebraMap ℝ A ((Mm : ℝ) + 1) * k - pev (g j) (fun i => algebraMap ℝ A (algebraMap ℚ ℝ (q i)) + algebraMap ℝ A (1 / sg Mm Lw) * z (Sum.inl i.castSucc)) * hM
    · apply Subtype.ext
      funext p
      rcases p with k | ⟨j, t⟩
      · exact congrFun hy k
      · show xt (GG Mm Lw q e cc j) (yA Mm Lw q _) t = z (Sum.inr ⟨j, t⟩)
        rw [hy, k1 j t]

theorem toQ_nat {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Zr g c LA) :
    toQ g c e cc he Mm Lw q LB (zrMap g c φ hφ x) = qdMap (fs (GG Mm Lw q e cc)) (Sum.inl (Fin.last n)) (zA (A := ℝ) Mm Lw q e cc c) φ hφ (toQ g c e cc he Mm Lw q LA x) := by
  apply Subtype.ext
  show zA Mm Lw q e cc (fun i => φ (x.1 i)) = fun p => φ (zA Mm Lw q e cc x.1 p)
  exact (zA_map Mm Lw q e cc φ x.1).symm

/-- (2) the names at the real point are small -/
theorem sm_XX (hB1 : ∀ i, 1 / ((Mm : ℝ) + 1) * (|c i| + 1) ≤ 1 / 5000) (hq2 : ∀ i, |algebraMap ℚ ℝ (q i) - c i| ≤ 1)
    (hq3 : ∀ i, sg Mm Lw * |c i - algebraMap ℚ ℝ (q i)| ≤ 1 / 5000) (i : Fin n) :
    Sm (1 / 5000) (yA (A := ℝ) Mm Lw q c) (XX Mm Lw q i) ∧ ev (XX Mm Lw q i) (yA (A := ℝ) Mm Lw q c) = 1 / ((Mm : ℝ) + 1) * c i := by
  have hs0 : (0 : ℝ) < 1 / ((Mm : ℝ) + 1) := by positivity
  have ev1 : ev (Ex.var (Fin.last n)) (yA (A := ℝ) Mm Lw q c) = κ := yA_last (A := ℝ) Mm Lw q c
  have evx : ev (XX Mm Lw q i) (yA (A := ℝ) Mm Lw q c) = 1 / ((Mm : ℝ) + 1) * c i := by
    have k := ev_XX (A := ℝ) Mm Lw q c i
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at k
    exact k
  have hqc : |algebraMap ℚ ℝ (q i)| ≤ |c i| + 1 := by
    have := abs_sub_abs_le_abs_sub (algebraMap ℚ ℝ (q i)) (c i)
    linarith [hq2 i]
  refine ⟨sm_add _ _ (sm_qsm _ _ _ (sm_var _ _ _) ?_ ?_) (sm_dvd _ _ Lw (sm_var _ _ _) ?_) ?_, evx⟩
  · rw [ev1, κ_val, abs_of_pos (by norm_num)]; norm_num
  · rw [ev1, ← abs_mul, rq', abs_mul, abs_of_pos hs0]
    have hqc' : |((q i : ℚ) : ℝ)| ≤ |c i| + 1 := by simpa only [eq_ratCast] using hqc
    exact le_trans (mul_le_mul_of_nonneg_left hqc' hs0.le) (hB1 i)
  · show |yA (A := ℝ) Mm Lw q c i.castSucc| ≤ 1 / 5000
    rw [yA_cs]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [abs_mul, abs_of_pos (sg_pos Mm Lw)]
    exact hq3 i
  · show |ev (XX Mm Lw q i) (yA (A := ℝ) Mm Lw q c)| ≤ 1 / 5000
    rw [evx, abs_mul, abs_of_pos hs0]
    exact le_trans (mul_le_mul_of_nonneg_left (by linarith : |c i| ≤ |c i| + 1) hs0.le) (hB1 i)

include he hc in
theorem sm_GG (hB1 : ∀ i, 1 / ((Mm : ℝ) + 1) * (|c i| + 1) ≤ 1 / 5000) (hB2 : ∀ j, 1 / ((Mm : ℝ) + 1) * |algebraMap ℚ ℝ (cc j)| ≤ 1 / 5000)
    (hB3 : ∀ j, 1 / ((Mm : ℝ) + 1) * Ce c (e j) ≤ 1 / 5000) (hq2 : ∀ i, |algebraMap ℚ ℝ (q i) - c i| ≤ 1)
    (hq3 : ∀ i, sg Mm Lw * |c i - algebraMap ℚ ℝ (q i)| ≤ 1 / 5000) (j : Fin r) :
    Sm (1 / 5000) (yA (A := ℝ) Mm Lw q c) (GG Mm Lw q e cc j) := by
  have hs0 : (0 : ℝ) < 1 / ((Mm : ℝ) + 1) := by positivity
  have ev1 : ev (Ex.var (Fin.last n)) (yA (A := ℝ) Mm Lw q c) = κ := yA_last (A := ℝ) Mm Lw q c
  have k0 : ev (GG Mm Lw q e cc j) (yA (A := ℝ) Mm Lw q c) = 0 := by
    rw [ev_GG (A := ℝ) Mm Lw q g e cc he, hc j, mul_zero]
  refine sm_add _ _ (sm_qsm _ _ _ (sm_var _ _ _) ?_ ?_) (sm_st (1 / 5000) Mm (XX Mm Lw q) (yA (A := ℝ) Mm Lw q c) c (fun i => sm_XX c Mm Lw q hB1 hq2 hq3 i) (e j) (hB3 j)).1 ?_
  · rw [ev1, κ_val, abs_of_pos (by norm_num)]; norm_num
  · rw [ev1, ← abs_mul, rq', abs_mul, abs_of_pos hs0]
    simpa only [eq_ratCast] using hB2 j
  · show |ev (GG Mm Lw q e cc j) (yA (A := ℝ) Mm Lw q c)| ≤ 1 / 5000
    rw [k0, abs_zero]; norm_num

include he hc in
/-- TransAt FROM THE CHOSEN DATA -/
theorem transAt_data (ε : ℝ) (hi : ∀ x : Fin n → ℝ, (∀ j, pev (g j) x = 0) → (∀ i, |x i - c i| < ε) → x = c)
    (hB1 : ∀ i, 1 / ((Mm : ℝ) + 1) * (|c i| + 1) ≤ 1 / 5000) (hB2 : ∀ j, 1 / ((Mm : ℝ) + 1) * |algebraMap ℚ ℝ (cc j)| ≤ 1 / 5000)
    (hB3 : ∀ j, 1 / ((Mm : ℝ) + 1) * Ce c (e j) ≤ 1 / 5000) (hσ : 1 / sg Mm Lw < ε / 2)
    (hq1 : ∀ i, |algebraMap ℚ ℝ (q i) - c i| < ε / 2) (hq2 : ∀ i, |algebraMap ℚ ℝ (q i) - c i| ≤ 1)
    (hq3 : ∀ i, sg Mm Lw * |c i - algebraMap ℚ ℝ (q i)| ≤ 1 / 5000) : TransAt g c := by
  refine transAt_of_qs g c (fs (GG Mm Lw q e cc)) (Sum.inl (Fin.last n)) (zA (A := ℝ) Mm Lw q e cc c) (zA_pt (A := ℝ) Mm Lw q g e cc he c hc)
    (by rw [zA_u]; rfl) ?_ ?_ (fun A _ _ L => toQ g c e cc he Mm Lw q L) (fun A _ _ L => toQ_bij g c e cc he Mm Lw q L)
    (fun A B _ _ _ _ LA LB φ hφ x => toQ_nat g c e cc he Mm Lw q LA LB φ hφ x)
  · intro p
    rcases p with k | ⟨j, t⟩
    · induction k using Fin.lastCases with
      | last =>
        show |yA (A := ℝ) Mm Lw q c (Fin.last n)| < 1 / 4000
        rw [yA_last]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        rw [κ_val, abs_of_pos (by norm_num)]; norm_num
      | cast i =>
        show |yA (A := ℝ) Mm Lw q c i.castSucc| < 1 / 4000
        rw [yA_cs]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        rw [abs_mul, abs_of_pos (sg_pos Mm Lw)]
        linarith [hq3 i]
    · show |xt (GG Mm Lw q e cc j) (yA (A := ℝ) Mm Lw q c) t| < 1 / 4000
      linarith [sm_GG g c e cc he hc Mm Lw q hB1 hB2 hB3 hq2 hq3 j t]
  · intro x hx hxu hb
    obtain ⟨k1, k2⟩ := (fs_iff _ x).1 hx
    obtain ⟨ξ, hξd⟩ : ∃ ξ : Fin n → ℝ, ξ = fun i => algebraMap ℝ ℝ (algebraMap ℚ ℝ (q i)) + algebraMap ℝ ℝ (1 / sg Mm Lw) * x (Sum.inl i.castSucc) := ⟨_, rfl⟩
    have hy : yA (A := ℝ) Mm Lw q ξ = fun k => x (Sum.inl k) := by
      rw [hξd]; exact yA_inv (A := ℝ) Mm Lw q (fun k => x (Sum.inl k)) hxu
    have hg : ∀ j, pev (g j) ξ = 0 := fun j => by
      have k := k2 j
      rw [← hy, ev_GG (A := ℝ) Mm Lw q g e cc he] at k
      simp only [Algebra.algebraMap_self, RingHom.id_apply] at k
      exact (mul_eq_zero.1 k).resolve_left (by positivity)
    have hξ : ξ = c := hi ξ hg (fun i => by
      rw [hξd]
      simp only [Algebra.algebraMap_self, RingHom.id_apply]
      have hw : |x (Sum.inl i.castSucc)| < 1 := abs_lt.2 ⟨by linarith [(hb (Sum.inl i.castSucc)).1], by linarith [(hb (Sum.inl i.castSucc)).2]⟩
      have hp : (0 : ℝ) < 1 / sg Mm Lw := by have := sg_pos Mm Lw; positivity
      have ht : |1 / sg Mm Lw * x (Sum.inl i.castSucc)| < ε / 2 := by
        rw [abs_mul, abs_of_pos hp]
        calc 1 / sg Mm Lw * |x (Sum.inl i.castSucc)| ≤ 1 / sg Mm Lw * 1 := mul_le_mul_of_nonneg_left hw.le hp.le
          _ = 1 / sg Mm Lw := mul_one _
          _ < ε / 2 := hσ
      rw [show algebraMap ℚ ℝ (q i) + 1 / sg Mm Lw * x (Sum.inl i.castSucc) - c i = (algebraMap ℚ ℝ (q i) - c i) + 1 / sg Mm Lw * x (Sum.inl i.castSucc) by ring]
      exact lt_of_le_of_lt (abs_add_le _ _) (by linarith [hq1 i]))
    funext p
    rcases p with k | ⟨j, t⟩
    · show x (Sum.inl k) = yA (A := ℝ) Mm Lw q c k
      rw [← hξ]
      exact (congrFun hy k).symm
    · show x (Sum.inr ⟨j, t⟩) = xt (GG Mm Lw q e cc j) (yA (A := ℝ) Mm Lw q c) t
      rw [k1 j t, ← hξ, hy]

end

/-- The statement `MissingAlg` of `PolynomialSystems.lean` is true: TransAt at every isolated real common zero -/
theorem missingAlg : MissingAlg := by
  intro n r g c hc ⟨ε, hε, hi⟩
  choose e he using fun j => toEx (g j)
  set cc : Fin r → ℚ := fun j => constantCoeff (g j) with hcc
  set B : ℝ := ∑ i, (|c i| + 1) + ∑ j, (|algebraMap ℚ ℝ (cc j)| + Ce c (e j)) + 1 with hBd
  have s1 : 0 ≤ ∑ i, (|c i| + 1) := Finset.sum_nonneg (fun i _ => by positivity)
  have s2 : 0 ≤ ∑ j, (|algebraMap ℚ ℝ (cc j)| + Ce c (e j)) := Finset.sum_nonneg (fun j _ => add_nonneg (abs_nonneg _) (Ce_nn c (e j)))
  have hB : 0 < B := by linarith
  have bi : ∀ i, |c i| + 1 ≤ B := fun i => by
    have := Finset.single_le_sum (f := fun i => |c i| + 1) (fun i _ => by positivity) (Finset.mem_univ i)
    linarith
  have bj : ∀ j, |algebraMap ℚ ℝ (cc j)| + Ce c (e j) ≤ B := fun j => by
    have := Finset.single_le_sum (f := fun j => |algebraMap ℚ ℝ (cc j)| + Ce c (e j)) (fun j _ => add_nonneg (abs_nonneg _) (Ce_nn c (e j))) (Finset.mem_univ j)
    linarith
  obtain ⟨Mm, hMm⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < 1 / 5000 / B)
  have hs0 : (0 : ℝ) < 1 / ((Mm : ℝ) + 1) := by positivity
  have hsB : 1 / ((Mm : ℝ) + 1) * B ≤ 1 / 5000 := ((lt_div_iff₀ hB).1 hMm).le
  have hB1 : ∀ i, 1 / ((Mm : ℝ) + 1) * (|c i| + 1) ≤ 1 / 5000 := fun i => le_trans (mul_le_mul_of_nonneg_left (bi i) hs0.le) hsB
  have hB2 : ∀ j, 1 / ((Mm : ℝ) + 1) * |algebraMap ℚ ℝ (cc j)| ≤ 1 / 5000 := fun j =>
    le_trans (mul_le_mul_of_nonneg_left (by linarith [bj j, Ce_nn c (e j)]) hs0.le) hsB
  have hB3 : ∀ j, 1 / ((Mm : ℝ) + 1) * Ce c (e j) ≤ 1 / 5000 := fun j =>
    le_trans (mul_le_mul_of_nonneg_left (by linarith [bj j, abs_nonneg (algebraMap ℚ ℝ (cc j))]) hs0.le) hsB
  obtain ⟨Lw, hLw⟩ := exists_nat_one_div_lt (by positivity : (0 : ℝ) < ε * (1 / ((Mm : ℝ) + 1)) / 2)
  have hσ : 1 / sg Mm Lw < ε / 2 := by
    rw [div_lt_iff₀ (sg_pos Mm Lw)]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (Lw : ℝ) + 1)] at hLw
    unfold sg
    calc (1 : ℝ) < ε * (1 / ((Mm : ℝ) + 1)) / 2 * ((Lw : ℝ) + 1) := hLw
      _ = ε / 2 * (1 / ((Mm : ℝ) + 1) * ((Lw : ℝ) + 1)) := by ring
  have hη : 0 < min (min (ε / 2) 1) (1 / 5000 / sg Mm Lw) := lt_min (lt_min (by linarith) one_pos) (div_pos (by norm_num) (sg_pos Mm Lw))
  have hq : ∀ i, ∃ q : ℚ, |algebraMap ℚ ℝ q - c i| < min (min (ε / 2) 1) (1 / 5000 / sg Mm Lw) := fun i => by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (by linarith : c i - min (min (ε / 2) 1) (1 / 5000 / sg Mm Lw) < c i + min (min (ε / 2) 1) (1 / 5000 / sg Mm Lw))
    refine ⟨q, ?_⟩
    rw [eq_ratCast, abs_lt]
    constructor <;> linarith
  choose q hq using hq
  have hq1 : ∀ i, |algebraMap ℚ ℝ (q i) - c i| < ε / 2 := fun i => lt_of_lt_of_le (hq i) (le_trans (min_le_left _ _) (min_le_left _ _))
  have hq2 : ∀ i, |algebraMap ℚ ℝ (q i) - c i| ≤ 1 := fun i => (hq i).le.trans (le_trans (min_le_left _ _) (min_le_right _ _))
  have hq3 : ∀ i, sg Mm Lw * |c i - algebraMap ℚ ℝ (q i)| ≤ 1 / 5000 := fun i => by
    rw [abs_sub_comm]
    have := (hq i).le.trans (min_le_right _ _)
    calc sg Mm Lw * |algebraMap ℚ ℝ (q i) - c i| ≤ sg Mm Lw * (1 / 5000 / sg Mm Lw) := mul_le_mul_of_nonneg_left this (sg_pos Mm Lw).le
      _ = 1 / 5000 := by field_simp [(sg_pos Mm Lw).ne']
  exact transAt_data g c e cc he hc Mm Lw q ε hi hB1 hB2 hB3 hσ hq1 hq2 hq3

end

/-- EACH ISOLATED REAL ZERO OCCURS: for polynomials over ℚ and an isolated real common zero c (any real point; it is then real algebraic), for each N a projectively unique 4-polytope with more than N vertices and Def(A) = {x ∈ A^n : π(x) = c, g(x) = 0}, naturally in A -/
theorem algS {r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) (hc : ∀ j, pev (g j) c = 0)
    (hiso : ∃ ε : ℝ, 0 < ε ∧ ∀ x : Fin n → ℝ, (∀ j, pev (g j) x = 0) → (∀ i, |x i - c i| < ε) → x = c) (N : ℕ) :
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), N < Fintype.card V ∧ PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v ∧
      ∃ f : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Zr g c L → Def L v,
        (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (f A L)) ∧
        ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Zr g c LA),
          dmap φ hφ v (f A LA x) = f B LB (zrMap g c φ hφ x) :=
  polyAlg g c (missingAlg n r g c hc hiso) N

end PT4.LocShp
