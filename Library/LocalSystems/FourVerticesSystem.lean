/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalSystems.FourVertices
public import Library.Classes.Grid

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # The facets of P(C) for an arithmetic system

HAND PROOF. By the lemma on the service caps, (A1) and (A5) only (X) must be proved for `CC N1 M1 Y C₁` = C₀ ∪ C₁. Let s, s' be neighbours in the holes of w ≠ w'.
Both caps in C₁: the cells are in one column and in the rows r, r+1, since the regions w ≤ 0, w' ≤ 0 have no common row coordinate. At the point (1-τ)s + τs' the value of w is w(x, r+τ) + μτ(1-τ) with μ > 0. If w is 0 and w' ≤ 0 there, then r+τ is in both projections.
One cap in C₁, one in C₀: a hole cell of the first is in a column < N₁ and a row < M₁, a hole cell of the second is in a column > N₁ or in a row > M₁.
Both caps in C₀: the position of a column x is coded by the integer y = 2⌊x⌋ or 2⌊x⌋+1, and a column and the next one have codes y ≤ y' ≤ 2⌊y/2⌋+2. Linear integer arithmetic shows that hole cells of different caps are neighbours only for two caps of the kinds D, X of the column services, in one column x, in the last row j+1 of one hole and
the first row j'-1 of the other. There both values are at least -1/3, and the value in the next row is larger by 3. So the zero of w is in the first ninth of the edge from s, and there w' ≥ 3 - 1/3 - 1/3 > 0.

FIDELITY. `System` is the definition of an arithmetic system, `A5` the printed condition. The polytope is each p with `IsP` for the caps C₀ ∪ C₁. Here C₀ is `PT4.PapLay.C0`, in which the rows of the three caps D'_x depend on the number of the column x. In the print they depend on the value x; the lemma for the printed set is `four_vertices_system` in `PrintedCaps.lean`. -/

open Module PT4.Red PT4.Arith PT4.Cls PT4.PapLay

namespace PT4.LocSys

/-- the PRINTED condition (A5): the regions w ≤ 0 of the caps w in C₁ have disjoint projections to the axis of the rows, and w > 0 at all cells in the first column and in the first row -/
structure A5 (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset Ell) : Prop where
  proj : ∀ w ∈ C₁, ∀ w' ∈ C₁, w ≠ w' → Disjoint {z : ℝ | ∃ x : ℝ, w.F x z ≤ 0} {z : ℝ | ∃ x : ℝ, w'.F x z ≤ 0}
  col0 : ∀ w ∈ C₁, ∀ r < mm M1, 0 < w.F (col N1 Y 0) (row r)
  row0 : ∀ w ∈ C₁, ∀ t < nn N1 Y, 0 < w.F (col N1 Y t) (row 0)

/-- the middle row of a cap D or X of the column services -/
def rw_ (N1 M1 : ℕ) : Ix0 → ℤ
  | .cD i => ((PC N1 M1 i + 15 + 3 * (i % 3) : ℕ) : ℤ)
  | .cX i => ((PC N1 M1 i + 24 + 3 * (i % 4) : ℕ) : ℤ)
  | _ => 0

variable {N1 M1 k : ℕ} {t y z t' y' z' : ℤ}

theorem w_cdom_cdom (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (nb : Nb t y z t' y' z') (j : ℕ) (s : Fin 3) (j' : ℕ) (s' : Fin 3) (h : Hol N1 M1 k t y z (.cdom j s)) (h' : Hol N1 M1 k t' y' z' (.cdom j' s')) : j = j' ∧ s = s' := by
  unfold Cl at hc hc'; unfold Nb at nb
  simp only [Hol, hC] at h h'
  have k1 := s.isLt; have k2 := s'.isLt; have q := PC_spec (N1 + k) M1 j; have q' := PC_spec (N1 + k) M1 j'
  push_cast at h h'
  have e1 : j = j' := by rcases nb with nb | nb | nb <;> omega
  subst e1
  exact ⟨rfl, Fin.ext (by rcases nb with nb | nb | nb <;> omega)⟩

theorem w_cdom_cD (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (nb : Nb t y z t' y' z') (j : ℕ) (s : Fin 3) (j' : ℕ) (h : Hol N1 M1 k t y z (.cdom j s)) (h' : Hol N1 M1 k t' y' z' (.cD j')) : False := by
  unfold Cl at hc hc'; unfold Nb at nb
  simp only [Hol, hC, hD] at h h'
  have k1 := s.isLt; have q := PC_spec (N1 + k) M1 j; have q' := PC_spec N1 M1 j'
  push_cast at h h'
  rcases nb with nb | nb | nb <;> omega

theorem w_cdom_cX (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (nb : Nb t y z t' y' z') (j : ℕ) (s : Fin 3) (j' : ℕ) (h : Hol N1 M1 k t y z (.cdom j s)) (h' : Hol N1 M1 k t' y' z' (.cX j')) : False := by
  unfold Cl at hc hc'; unfold Nb at nb
  simp only [Hol, hC, hX] at h h'
  have k1 := s.isLt; have q := PC_spec (N1 + k) M1 j; have q' := PC_spec N1 M1 j'
  push_cast at h h'
  rcases nb with nb | nb | nb <;> omega

theorem w_cD_cdom (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (nb : Nb t y z t' y' z') (j : ℕ) (j' : ℕ) (s' : Fin 3) (h : Hol N1 M1 k t y z (.cD j)) (h' : Hol N1 M1 k t' y' z' (.cdom j' s')) : False := by
  unfold Cl at hc hc'; unfold Nb at nb
  simp only [Hol, hC, hD] at h h'
  have k2 := s'.isLt; have q := PC_spec N1 M1 j; have q' := PC_spec (N1 + k) M1 j'
  push_cast at h h'
  rcases nb with nb | nb | nb <;> omega

theorem w_cX_cdom (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (nb : Nb t y z t' y' z') (j : ℕ) (j' : ℕ) (s' : Fin 3) (h : Hol N1 M1 k t y z (.cX j)) (h' : Hol N1 M1 k t' y' z' (.cdom j' s')) : False := by
  unfold Cl at hc hc'; unfold Nb at nb
  simp only [Hol, hC, hX] at h h'
  have k2 := s'.isLt; have q := PC_spec N1 M1 j; have q' := PC_spec (N1 + k) M1 j'
  push_cast at h h'
  rcases nb with nb | nb | nb <;> omega

set_option maxHeartbeats 2000000 in
theorem w_cD_cD (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (nb : Nb t y z t' y' z') (j : ℕ) (j' : ℕ) (h : Hol N1 M1 k t y z (.cD j)) (h' : Hol N1 M1 k t' y' z' (.cD j')) :
    j = j' ∨ (t = t' ∧ y = y' ∧ ((z' = z + 1 ∧ z = rw_ N1 M1 (.cD j) + 1 ∧ z' = rw_ N1 M1 (.cD j') - 1) ∨ (z = z' + 1 ∧ z = rw_ N1 M1 (.cD j) - 1 ∧ z' = rw_ N1 M1 (.cD j') + 1))) := by
  unfold Cl at hc hc'; unfold Nb at nb
  simp only [Hol, hD, hX, rw_] at h h' ⊢
  have q := PC_spec N1 M1 j; have q' := PC_spec N1 M1 j'
  push_cast at h h' ⊢
  rcases nb with nb | nb | nb <;> rcases h with h | h <;> rcases h' with h' | h' <;> omega

set_option maxHeartbeats 2000000 in
theorem w_cD_cX (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (nb : Nb t y z t' y' z') (j : ℕ) (j' : ℕ) (h : Hol N1 M1 k t y z (.cD j)) (h' : Hol N1 M1 k t' y' z' (.cX j')) :
    False ∨ (t = t' ∧ y = y' ∧ ((z' = z + 1 ∧ z = rw_ N1 M1 (.cD j) + 1 ∧ z' = rw_ N1 M1 (.cX j') - 1) ∨ (z = z' + 1 ∧ z = rw_ N1 M1 (.cD j) - 1 ∧ z' = rw_ N1 M1 (.cX j') + 1))) := by
  unfold Cl at hc hc'; unfold Nb at nb
  simp only [Hol, hD, hX, rw_] at h h' ⊢
  have q := PC_spec N1 M1 j; have q' := PC_spec N1 M1 j'
  push_cast at h h' ⊢
  rcases nb with nb | nb | nb <;> rcases h with h | h <;> rcases h' with h' | h' <;> omega

set_option maxHeartbeats 2000000 in
theorem w_cX_cD (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (nb : Nb t y z t' y' z') (j : ℕ) (j' : ℕ) (h : Hol N1 M1 k t y z (.cX j)) (h' : Hol N1 M1 k t' y' z' (.cD j')) :
    False ∨ (t = t' ∧ y = y' ∧ ((z' = z + 1 ∧ z = rw_ N1 M1 (.cX j) + 1 ∧ z' = rw_ N1 M1 (.cD j') - 1) ∨ (z = z' + 1 ∧ z = rw_ N1 M1 (.cX j) - 1 ∧ z' = rw_ N1 M1 (.cD j') + 1))) := by
  unfold Cl at hc hc'; unfold Nb at nb
  simp only [Hol, hD, hX, rw_] at h h' ⊢
  have q := PC_spec N1 M1 j; have q' := PC_spec N1 M1 j'
  push_cast at h h' ⊢
  rcases nb with nb | nb | nb <;> rcases h with h | h <;> rcases h' with h' | h' <;> omega

set_option maxHeartbeats 2000000 in
theorem w_cX_cX (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (nb : Nb t y z t' y' z') (j : ℕ) (j' : ℕ) (h : Hol N1 M1 k t y z (.cX j)) (h' : Hol N1 M1 k t' y' z' (.cX j')) :
    j = j' ∨ (t = t' ∧ y = y' ∧ ((z' = z + 1 ∧ z = rw_ N1 M1 (.cX j) + 1 ∧ z' = rw_ N1 M1 (.cX j') - 1) ∨ (z = z' + 1 ∧ z = rw_ N1 M1 (.cX j) - 1 ∧ z' = rw_ N1 M1 (.cX j') + 1))) := by
  unfold Cl at hc hc'; unfold Nb at nb
  simp only [Hol, hD, hX, rw_] at h h' ⊢
  have q := PC_spec N1 M1 j; have q' := PC_spec N1 M1 j'
  push_cast at h h' ⊢
  rcases nb with nb | nb | nb <;> rcases h with h | h <;> rcases h' with h' | h' <;> omega


/-- a hole cell of a cap of the row services or of a level cap is in an integer column -/
theorem od_of (hc : Cl N1 k t y) {c : Ix0} (h : Hol N1 M1 k t y z c) (hk : match c with | .rdom _ _ => True | .rD _ => True | .rX _ => True | _ => False) : Od y := by
  unfold Cl at hc; unfold Od
  cases c with
  | rdom j s => simp only [Hol, hD] at h; have := PR_spec N1 M1 j; push_cast at h; omega
  | rD j => simp only [Hol, hD'] at h; have := PR_spec N1 M1 j; push_cast at h; omega
  | rX j => simp only [Hol, hX'] at h; have := PR_spec N1 M1 j; push_cast at h; omega
  | _ => exact hk.elim

/-- the caps D and X of the column services -/
def IsDX : Ix0 → Prop
  | .cD _ => True
  | .cX _ => True
  | _ => False

/-- hole cells of two different caps of C₀ are neighbours only for two caps D, X of the column services, above each other -/
theorem sepX (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (nb : Nb t y z t' y' z') {c c' : Ix0} (h : Hol N1 M1 k t y z c) (hr : Rf M1 z c)
    (h' : Hol N1 M1 k t' y' z' c') (hr' : Rf M1 z' c') : c = c' ∨ (IsDX c ∧ IsDX c' ∧ t = t' ∧ y = y' ∧
      ((z' = z + 1 ∧ z = rw_ N1 M1 c + 1 ∧ z' = rw_ N1 M1 c' - 1) ∨ (z = z' + 1 ∧ z = rw_ N1 M1 c - 1 ∧ z' = rw_ N1 M1 c' + 1))) := by
  have e := grp_eq hc hc' nb h hr h' hr'
  by_cases g : grp c = 2
  · exact Or.inl (s_L g (e ▸ g) nb h hr h' hr')
  cases c <;> cases c' <;> simp only [grp] at e g <;> first | exact absurd e (by decide) | exact absurd trivial g | skip
  case rdom.rdom j s j' s' => obtain ⟨e1, e2⟩ := s_rdom_rdom hc hc' nb _ _ _ _ h h'; rw [e1, e2]; exact Or.inl rfl
  case rdom.rD j s j' => exact (s_rdom_rD hc hc' (od_of hc h trivial) (od_of hc' h' trivial) nb _ _ _ h h').elim
  case rdom.rX j s j' => exact (s_rdom_rX hc hc' (od_of hc h trivial) (od_of hc' h' trivial) nb _ _ _ h h').elim
  case rD.rdom j j' s' => exact (s_rD_rdom hc hc' (od_of hc h trivial) (od_of hc' h' trivial) nb _ _ _ h h').elim
  case rD.rD j j' => rw [s_rD_rD hc hc' (od_of hc h trivial) (od_of hc' h' trivial) nb _ _ h h']; exact Or.inl rfl
  case rD.rX j j' => exact (s_rD_rX hc hc' (od_of hc h trivial) (od_of hc' h' trivial) nb _ _ h h').elim
  case rX.rdom j j' s' => exact (s_rX_rdom hc hc' (od_of hc h trivial) (od_of hc' h' trivial) nb _ _ _ h h').elim
  case rX.rD j j' => exact (s_rX_rD hc hc' (od_of hc h trivial) (od_of hc' h' trivial) nb _ _ h h').elim
  case rX.rX j j' => rw [s_rX_rX hc hc' (od_of hc h trivial) (od_of hc' h' trivial) nb _ _ h h']; exact Or.inl rfl
  case cdom.cdom j s j' s' => obtain ⟨e1, e2⟩ := w_cdom_cdom hc hc' nb _ _ _ _ h h'; rw [e1, e2]; exact Or.inl rfl
  case cdom.cD j s j' => exact (w_cdom_cD hc hc' nb _ _ _ h h').elim
  case cdom.cX j s j' => exact (w_cdom_cX hc hc' nb _ _ _ h h').elim
  case cD.cdom j j' s' => exact (w_cD_cdom hc hc' nb _ _ _ h h').elim
  case cX.cdom j j' s' => exact (w_cX_cdom hc hc' nb _ _ _ h h').elim
  case cD.cD j j' => exact (w_cD_cD hc hc' nb _ _ h h').imp (fun q => by rw [q]) fun q => ⟨trivial, trivial, q⟩
  case cD.cX j j' => exact (w_cD_cX hc hc' nb _ _ h h').imp False.elim fun q => ⟨trivial, trivial, q⟩
  case cX.cD j j' => exact (w_cX_cD hc hc' nb _ _ h h').imp False.elim fun q => ⟨trivial, trivial, q⟩
  case cX.cX j j' => exact (w_cX_cX hc hc' nb _ _ h h').imp (fun q => by rw [q]) fun q => ⟨trivial, trivial, q⟩

section
variable {Y : Finset ℝ} {C₁ : Finset Ell}

/-- the codes of a column and of the next column -/
theorem next_xi (hg : PT4.Arith.Good N1 Y) {t : ℕ} (ht : t + 1 < nn N1 Y) : xi (col N1 Y t) ≤ xi (col N1 Y (t + 1)) ∧ xi (col N1 Y (t + 1)) ≤ 2 * (xi (col N1 Y t) / 2) + 2 := by
  have lt : col N1 Y t < col N1 Y (t + 1) := col_mono hg (Nat.lt_succ_self t) ht
  have code : ∀ x : ℝ, xi x / 2 = ⌊x⌋ := fun x => by unfold xi; split_ifs <;> omega
  constructor
  · have f := Int.floor_le_floor lt.le
    have a1 : xi (col N1 Y t) = 2 * ⌊col N1 Y t⌋ ∨ xi (col N1 Y t) = 2 * ⌊col N1 Y t⌋ + 1 := by unfold xi; split_ifs <;> simp
    have a2 : xi (col N1 Y (t + 1)) = 2 * ⌊col N1 Y (t + 1)⌋ + 1 ∨ (col N1 Y (t + 1) = ⌊col N1 Y (t + 1)⌋ ∧ xi (col N1 Y (t + 1)) = 2 * ⌊col N1 Y (t + 1)⌋) := by
      unfold xi; split_ifs with q
      · exact Or.inr ⟨q, by ring⟩
      · exact Or.inl rfl
    rcases a2 with a2 | ⟨q, a2⟩
    · omega
    · have ne : ⌊col N1 Y t⌋ < ⌊col N1 Y (t + 1)⌋ := Int.floor_lt.2 (by rw [← q]; exact lt)
      omega
  · rw [code]
    have e : (2 * ⌊col N1 Y t⌋ + 2 : ℤ) = 2 * (⌊col N1 Y t⌋ + 1) := by ring
    rw [e, ← le_iff_xi]
    -- the next integer is a column
    have pos : 0 ≤ col N1 Y t := by
      rcases col_mem hg (by omega : t < nn N1 Y) with h | ⟨k, -, h⟩
      · exact (hg _ h).1.le
      · rw [h]; positivity
    have top : col N1 Y t < N1 + 100 := by
      rcases col_mem hg ht with h | ⟨k, hk, h⟩
      · have := (hg _ h).2.1; linarith
      · have : (k : ℝ) ≤ N1 + 100 := by exact_mod_cast hk
        linarith
    have f0 : 0 ≤ ⌊col N1 Y t⌋ := Int.floor_nonneg.2 pos
    have f1 : ⌊col N1 Y t⌋ + 1 ≤ N1 + 100 := by
      have : ⌊col N1 Y t⌋ < N1 + 100 := Int.floor_lt.2 (by push_cast; exact top)
      omega
    obtain ⟨s, hs, es⟩ := col_surj hg (x := ((⌊col N1 Y t⌋ + 1 : ℤ) : ℝ)) (Or.inr ⟨(⌊col N1 Y t⌋ + 1).toNat, by omega, by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]⟩)
    have : col N1 Y t < col N1 Y s := by rw [es]; push_cast; exact Int.lt_floor_add_one _
    have ts : t < s := by
      by_contra q
      rcases (not_lt.1 q).eq_or_lt with e | e
      · rw [e] at this; exact lt_irrefl _ this
      · exact lt_asymm this (col_mono hg e (by omega))
    rw [← es]
    rcases (Nat.succ_le_of_lt ts).eq_or_lt with e | e
    · rw [← e]
    · exact (col_mono hg e hs).le

/-- the values of a cap D or X of the column services in the rows j ± 1 and j ± 2 -/
theorem dx_val {X : Finset ℝ} {c : Ix0} (h : IsDX c) {x : ℝ} {z : ℤ} (hz : z = rw_ N1 M1 c + 1 ∨ z = rw_ N1 M1 c - 1) :
    -(1 / 3) ≤ (cap0 N1 M1 X c).F x z ∧ (cap0 N1 M1 X c).F x (z + (z - rw_ N1 M1 c)) = (cap0 N1 M1 X c).F x z + 3 := by
  cases c with
  | cD i =>
    simp only [rw_] at hz ⊢
    simp only [cap0, eD, Ell.F]
    set j := PC N1 M1 i + 15 + 3 * (i % 3)
    rcases hz with rfl | rfl <;> push_cast <;> constructor <;> nlinarith [sq_nonneg (x - (i + 1 / 2))]
  | cX i =>
    simp only [rw_] at hz ⊢
    simp only [cap0, eX, Ell.F]
    set j := PC N1 M1 i + 24 + 3 * (i % 4)
    rcases hz with rfl | rfl <;> push_cast <;> constructor <;> nlinarith [sq_nonneg (x - i)]
  | _ => exact h.elim

theorem dx_edge {a b θ : ℝ} (ha : -(1 / 3) ≤ a) (hb : -(1 / 3) ≤ b) (h : (1 - θ) * a + θ * (a + 3) = 0) : 0 < (1 - θ) * (b + 3) + θ * b := by
  have : θ = -a / 3 := by linarith
  subst this; linarith

/-- (X) and the condition on the border for the caps of an arithmetic system with (A5) -/
theorem condX (hs : System N1 M1 Y C₁) (h5 : A5 N1 M1 Y C₁) : CondX (nn N1 Y) (mm M1) (col N1 Y) row (CC N1 M1 Y C₁) := by
  have hg : PT4.Arith.Good N1 Y := hs.hY
  intro w hw w' hw' ne t r t' r' ht hr ht' hr' nbr hh hh' θ t0 t1 h0
  obtain ⟨κ, rfl⟩ := mem_CC.1 hw
  obtain ⟨κ', rfl⟩ := mem_CC.1 hw'
  have nb : Nb t (xi (col N1 Y t)) r t' (xi (col N1 Y t')) r' := by
    unfold Nb
    rcases nbr with ⟨rfl, q⟩ | ⟨rfl, rfl | rfl⟩
    · left; omega
    · right; left; have := next_xi hg ht'; push_cast; omega
    · right; right; have := next_xi hg ht; push_cast; omega
  have ce := cell hg ht
  have ce' := cell hg ht'
  have small : ∀ {w : Ell}, w ∈ C₁ → ∀ {t r : ℕ}, w.F (col N1 Y t) (row r) < 0 → xi (col N1 Y t) < 2 * N1 ∧ r < M1 := fun {w} hw {t r} h => by
    have := box hs hw h.le
    exact ⟨(lt_iff_xi _ _).1 (by exact_mod_cast this.1), this.2⟩
  rcases κ with i | d <;> rcases κ' with j | d'
  · -- both in C₁
    have ne' : i.1 ≠ j.1 := ne
    have dis := Set.disjoint_left.1 (h5.proj i.1 i.2 j.1 j.2 ne')
    by_contra k
    rw [not_lt] at k
    have h0 : (1 - θ) * i.1.F (col N1 Y t) (row r) + θ * i.1.F (col N1 Y t') (row r') = 0 := h0
    have k : (1 - θ) * j.1.F (col N1 Y t) (row r) + θ * j.1.F (col N1 Y t') (row r') ≤ 0 := k
    rcases nbr with ⟨rfl, q⟩ | ⟨rfl, -⟩
    · obtain ⟨σ, hσ, e⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ row r' = row r + σ := by
        rcases q with rfl | rfl
        · exact ⟨1, by norm_num, by simp [row]⟩
        · exact ⟨-1, by norm_num, by simp [row]⟩
      have mv : ∀ w : Ell, (1 - θ) * w.F (col N1 Y t) (row r) + θ * w.F (col N1 Y t) (row r') = w.F (col N1 Y t) (row r + θ * σ) + w.mu * (θ * (1 - θ)) := fun w => by
        rw [e]; simp only [Ell.F]; linear_combination w.mu * θ * (1 - θ) * hσ
      rw [mv] at h0 k
      have p1 := mul_pos (hs.caps i.1 i.2).2.1 (mul_pos t0 (sub_pos.2 t1))
      have p2 := mul_pos (hs.caps j.1 j.2).2.1 (mul_pos t0 (sub_pos.2 t1))
      exact dis (a := row r + θ * σ) ⟨_, by linarith⟩ ⟨_, by linarith⟩
    · exact dis (a := row r) ⟨_, hh.le⟩ ⟨_, hh'.le⟩
  · exfalso
    have b := small i.2 hh
    have o := hol_out ce' ((c0_signs hg d'.2 ht' r').1 hh')
    unfold Nb at nb; omega
  · exfalso
    have b := small j.2 hh'
    have o := hol_out ce ((c0_signs hg d.2 ht r).1 hh)
    unfold Nb at nb; omega
  · have q := sepX ce ce' nb ((c0_signs hg d.2 ht r).1 hh) (rf_of hh) ((c0_signs hg d'.2 ht' r').1 hh') (rf_of hh')
    obtain ⟨a, a', e1, -, e3⟩ := q.resolve_left fun q => ne (by rw [Subtype.ext q])
    obtain rfl : t = t' := by exact_mod_cast e1
    have rr : ∀ r : ℕ, row r = ((r : ℤ) : ℝ) := fun r => by simp [row]
    show 0 < (1 - θ) * (cap0 N1 M1 Y d'.1).F (col N1 Y t) (row r) + θ * (cap0 N1 M1 Y d'.1).F (col N1 Y t) (row r')
    have h0 : (1 - θ) * (cap0 N1 M1 Y d.1).F (col N1 Y t) (row r) + θ * (cap0 N1 M1 Y d.1).F (col N1 Y t) (row r') = 0 := h0
    rw [rr, rr] at h0 ⊢
    have v := dx_val (N1 := N1) (M1 := M1) (X := Y) a (x := col N1 Y t) (z := (r : ℤ)) (by omega)
    have v' := dx_val (N1 := N1) (M1 := M1) (X := Y) a' (x := col N1 Y t) (z := (r' : ℤ)) (by omega)
    have s1 : (((r : ℤ) : ℝ) + (((r : ℤ) : ℝ) - (rw_ N1 M1 d.1 : ℝ))) = ((r' : ℤ) : ℝ) := by
      have : (r : ℤ) + (r - rw_ N1 M1 d.1) = r' := by omega
      exact_mod_cast this
    have s2 : (((r' : ℤ) : ℝ) + (((r' : ℤ) : ℝ) - (rw_ N1 M1 d'.1 : ℝ))) = ((r : ℤ) : ℝ) := by
      have : (r' : ℤ) + (r' - rw_ N1 M1 d'.1) = r := by omega
      exact_mod_cast this
    rw [s1] at v; rw [s2] at v'
    rw [v.2] at h0; rw [v'.2]
    exact dx_edge v.1 v'.1 h0

theorem noBorder (hs : System N1 M1 Y C₁) (h5 : A5 N1 M1 Y C₁) : NoBorder (nn N1 Y) (mm M1) (col N1 Y) row (CC N1 M1 Y C₁) := by
  have hg : PT4.Arith.Good N1 Y := hs.hY
  intro w hw t ht r hr h
  obtain ⟨κ, rfl⟩ := mem_CC.1 hw
  rcases κ with i | d
  · have h : i.1.F (col N1 Y t) (row r) < 0 := h
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
    · subst e; exact absurd (h5.col0 i.1 i.2 r hr) (not_lt.2 h.le)
    · have b := box hs i.2 h.le
      rcases col_cases hg ht with q | q
      · simp only [nn] at e; omega
      · rw [q.2.2, e] at b; simp only [nn] at b; have b1 := b.1; rw [Nat.cast_sub (by omega)] at b1; push_cast at b1; linarith
    · subst e; exact absurd (h5.row0 i.1 i.2 t ht) (not_lt.2 h.le)
    · have b := box hs i.2 h.le; simp only [mm] at e; omega
  · have h : (cap0 N1 M1 Y d.1).F (col N1 Y t) r < 0 := h
    have c0 : (t : ℤ) ≤ 0 → xi (col N1 Y t) ≤ 0 := fun q => by
      obtain rfl : t = 0 := by omega
      obtain ⟨s, hs', es⟩ := col_surj hg (x := ((0 : ℕ) : ℝ)) (Or.inr ⟨0, by omega, rfl⟩)
      have := (le_iff_xi (col N1 Y 0) 0).1 (by
        rcases Nat.eq_zero_or_pos s with e | e
        · rw [e] at es; rw [es]; simp
        · have := (col_mono hg e hs').le; rw [es] at this; simpa using this)
      simpa using this
    have b := bord (cell hg ht) c0 ((c0_signs hg d.2 ht r).1 h) d.2
    simp only [nn, mm]; omega

/-- Four vertices for the set with the blocks by numbers (`PT4.PapLay.C0`): for an arithmetic system with (A5) each facet of the polytope of this set and of C₁ that is not the facet of an open cell has exactly four vertices. The theorem on isolated zeros uses the printed set.
HAND PROOF. See the heading and the lemma `four_vertices`. FIDELITY. This is not the printed lemma: the caps D'_x are at the rows given by the number of the column x. The printed one is `four_vertices_system` in `PrintedCaps.lean`. -/
theorem four_vertices_numbers (hs : System N1 M1 Y C₁) (h5 : A5 N1 M1 Y C₁) {p : Name (nn N1 Y) (mm M1) (CC N1 M1 Y C₁) → Fin 4 → ℝ}
    (hp : IsP (nn N1 Y) (mm M1) (col N1 Y) row (CC N1 M1 Y C₁) p) {Z : Set (Name (nn N1 Y) (mm M1) (CC N1 M1 Y C₁))} (hZ : IsFacet p Z) :
    (∃ t < nn N1 Y, ∃ r < mm M1, Opn (col N1 Y) row (CC N1 M1 Y C₁) t r ∧ Z = {i | fun_ (nn N1 Y) (mm M1) (col N1 Y) row (CC N1 M1 Y C₁) i (col N1 Y t) (row r) = 0}) ∨ Z.ncard = 4 := by
  classical
  refine four_vertices (fun a b h h' => col_mono hs.hY h h') (fun a b h _ => by simp only [row]; exact_mod_cast h) (fun w hw => ?_) (g1 hs) (g2 hs) (noBorder hs h5) (condX hs h5) (by simp only [nn]; omega) (by simp only [mm]; omega) hp hZ
  rcases Finset.mem_union.1 hw with h | h
  · exact (rigid0 hs w h).1
  · exact hs.caps w h

end

end PT4.LocSys
