/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.Kernel

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The file belongs to the odd-dimensional case of Remark 1.3(b) of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization" (many projectively unique polytopes in dimension 2k + 1).

Objects. n is a positive integer, th = 2 pi / n, k = m + 1 planes, S = (R^2)^k x R, and E = S x R of dimension 2k + 2. A cell is t = (t_0, ..., t_m) in (Z/n)^k. Its form on S is TT_t(y, h) = h - sum_l (cos(t_l th), sin(t_l th)) . y_l. A signed cell is s = (t, sign), with TO_(t,+)(x, r) = TT_t(x) and TO_(t,-)(x, r) = TT_t(x) + r. The forced vectors bs are the polygon vertices pv(l, j) (the vertex j of the polygon in the plane l) and, for each l = 1..m, the caps of eight fixed families in the 5-space of the planes 0 and l (pair caps). A cell is good (FVd) if no pair (t_0, t_l) is in a hole of a pair cap; a B-cell (BC) is a cell for which each pair (t_0, t_l) is on the rim of a pair cap. The family of vectors go consists of the two apexes A = (0, 1) and A' = ((0, 1), -1), the vectors (bs(a), 0), and general caps w_c in E. A signed cell is valid (Vlo) if it is good and TO_s(w_c) >= 0 for all c. The hypothesis AdmO on the general caps: 2h + r > 0 at each w_c; each w_c is negative at a signed cell; no two of them are negative at the same signed cell; the cells with a negative value are in the free region Fr (all classes t_0 - 3 t_l are represented by numbers from 52 to n - 5); a vector on which every valid signed cell with value 0 at w_c is 0 is a multiple of w_c; and there are two linking caps.

Krn.go_nonneg. TO_s(A) is 0 for the sign + and 1 for the sign -. TO_s(A') = TT_t(0, 1) = 1 for the sign +, and 1 - 1 = 0 for the sign -. For a forced vector TO_s(bs(a), 0) = TT_t(bs(a)) for both signs. Since bs(a) lives in the planes 0 and l of one pair, this is the value of a vector of the four-dimensional table at the cell (t_0, t_l), which is not in a hole of a pair cap, so it is >= 0.

kernel_odd. A B-cell is not in the free region, so it is valid with both signs. Let y = (x, r) be such that TO_s(y) = 0 for every valid signed cell s that is 0 at the vector go(a).
Case A: every B-cell with the sign + is 0 at A, so TT_t(x) = 0 for all B-cells t. The B-cells separate the points of S (Krn.sep), so x = 0 and y = r A.
Case A': for all B-cells with the sign -, TT_t(x) + r = TT_t(x + r (0,1)) = 0. So x = -r (0, 1) and y = -r A'.
Case of a forced vector bs(b): it is in a pair l. For the B-cells t with bs(b) on (t_0, t_l) both signs are valid and give TT_t(x) = 0 and TT_t(x) + r = 0; such cells exist, so r = 0. Then Krn.cross shows that x is a multiple of bs(b): one first moves one coordinate t_j with j not 0, l by one step along the rim, which shows that x has no component in the plane j; so x is in the 5-space of the pair, and the claim is the known one for the four-dimensional table.
Case of a general cap: this is the condition on kernels in AdmO.

Labels (Krn.label_odd). The vectors go(a) are different up to positive factors: if go(b) = c go(a) with c > 0, then a = b. For the forced vectors this is Krn.bs_label, the apexes are the only ones among the apexes and forced vectors with last coordinate not 0 of their sign and with their zero sets, and a general cap is negative at some signed cell, where all other vectors are non-negative.

hpoly_odd. The forced vectors span S and A gives the last direction, so the family spans E. The linear form 2h + r is 1 on A, 1 on A', 2h > 0 on the forced vectors, and positive on the general caps by AdmO. For each a the sum H of the forms TO_s over the valid signed cells s with TO_s(go(a)) = 0 is 0 at go(a) and >= 0 at all vectors. If H(go(b)) = 0, then every such s is 0 at go(b), so go(b) is a multiple of go(a) by kernel_odd, the factor is positive by the form 2h + r, and b = a by the statement on labels (Krn.expo). So each vector spans an exposed ray.

=== STATEMENTS
* kernel_odd : Let n >= 55, let 3 be a unit modulo n, m >= 1, and let w be a family of vectors of S x R (S = (R^2)^(m+1) x R), indexed by any type, with AdmO n w. Let a be a label (an apex, a forced vector or a general cap) and y in S x R such that TO_s(y) = 0 for every signed cell s that is valid and has TO_s(go(a)) = 0. Then y = r go(a) for a real number r.
  Reader verdict: FAITHFUL
* Krn.go_nonneg : Let n >= 7, m >= 1, w any family of vectors of S x R (no condition on it), s = (t, sign) a signed cell whose cell t is in no hole of a pair cap, and a an apex or a forced vector (not a general cap). Then TO_s(go(a)) >= 0.
  Reader verdict: FAITHFUL
* hpoly_odd : Let n >= 55, let 3 be a unit modulo n, m >= 1, and let w satisfy AdmO n w. Then the family go(n, w) is a homogeneous polytope (HPoly): it spans S x R; there is a linear form that is positive at all vectors of the family; and for each vector of the family there is a linear form that is 0 at it and positive at all vectors with another label.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.Dim
open PT4.Cap PT4.Cap.Comb PT4.Cap.Ker

section
variable {n : ℕ} [NeZero n]
variable {m : ℕ} {κ : Type}

/-- (R5') module PT4DimKernelO. Text (2.2), odd d. -/
theorem kernel_odd (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1) × ℝ} (hw : AdmO n w) (a : Vo m n κ) (y : Sp (m + 1) × ℝ)
    (h : ∀ s : Ce (m + 1) n × Bool, Vlo w s → TO s (go n w a) = 0 → TO s y = 0) : ∃ r : ℝ, y = r • go n w a := by
  rcases a with (b | a) | k
  · cases b
    · -- the apex (0, 1)
      have hz := Krn.sep hn h3 hm y.1 fun t ht => by
        have := h (t, false) (ht.vlo hn hm hw false) (by rw [TO_false]; exact map_zero _)
        rwa [TO_false] at this
      refine ⟨y.2, Prod.ext ?_ ?_⟩
      · show y.1 = y.2 • (0 : Sp (m + 1))
        rw [hz, smul_zero]
      · show y.2 = y.2 * 1
        rw [mul_one]
    · -- the apex (o, -1)
      have hz := Krn.sep hn h3 hm (y.1 + y.2 • ctrS (m + 1)) fun t ht => by
        have := h (t, true) (ht.vlo hn hm hw true) (by
          rw [TO_true]
          show TT t (ctrS (m + 1)) + -1 = 0
          rw [TT_ctr, add_neg_cancel])
        rw [TO_true] at this
        rw [map_add, map_smul, TT_ctr, smul_eq_mul, mul_one]; exact this
      refine ⟨-y.2, Prod.ext ?_ ?_⟩
      · show y.1 = -y.2 • ctrS (m + 1)
        rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hz
      · show y.2 = -y.2 * -1
        ring
  · -- a forced vector
    obtain ⟨l, b, rfl⟩ := pr_surj hm a
    have both : ∀ t : Ce (m + 1) n, BC t → I4 (t 0, t l.succ) b → TT t y.1 = 0 ∧ TT t y.1 + y.2 = 0 := by
      intro t ht hi
      have z : TT t (bs (pr l b)) = 0 := (bs_pr_zero (by omega) t l (Gen.fb_fv hn _ (ht l)) b).2 hi
      have h1 := h (t, false) (ht.vlo hn hm hw false) (by rw [TO_false]; exact z)
      have h2 := h (t, true) (ht.vlo hn hm hw true) (by
        rw [TO_true]
        show TT t (bs (pr l b)) + 0 = 0
        rw [z, add_zero])
      rw [TO_false] at h1; rw [TO_true] at h2
      exact ⟨h1, h2⟩
    obtain ⟨r, hr⟩ := Krn.cross hn h3 l b y.1 fun t ht hi => (both t ht hi).1
    have hy : y.2 = 0 := by
      obtain ⟨s, hs, hi⟩ := Krn.ex_cell hn h3 b
      obtain ⟨t, ht, t0, t1⟩ := Krn.ex_BC (m := m) h3 l s hs
      obtain ⟨h1, h2⟩ := both t ht (by rw [t0, t1]; exact hi)
      linarith
    refine ⟨r, Prod.ext hr ?_⟩
    show y.2 = r * 0
    rw [hy, mul_zero]
  · exact hw.ker k y h

/-- apexes and forced vectors are not negative at the cells outside the holes of the pair caps -/
theorem Krn.go_nonneg (hn : 7 ≤ n) (hm : 1 ≤ m) (w : κ → Sp (m + 1) × ℝ) (s : Ce (m + 1) n × Bool) (hs : FVd s.1) (a : Bool ⊕ Bs m n) : 0 ≤ TO s (go n w (.inl a)) := by
  obtain ⟨t, e⟩ := s
  rcases a with b | a
  · have hc : TT t (0 : Sp (m + 1)) = 0 := map_zero _
    have ho := TT_ctr (n := n) t
    cases e <;> cases b
    · rw [TO_false]; exact hc.ge
    · rw [TO_false]; show 0 ≤ TT t (ctrS (m + 1)); rw [ho]; exact zero_le_one
    · rw [TO_true]; show 0 ≤ TT t (0 : Sp (m + 1)) + 1; rw [hc]; norm_num
    · rw [TO_true]; show 0 ≤ TT t (ctrS (m + 1)) + -1; rw [ho]; norm_num
  · have ha := bs_nonneg hn hm t hs a
    cases e
    · rw [TO_false]; exact ha
    · rw [TO_true]; show 0 ≤ TT t (bs a) + 0; rw [add_zero]; exact ha

/-- two listed vectors on one ray have the same label -/
theorem Krn.label_odd (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1) × ℝ} (hw : AdmO n w) (a b : Vo m n κ) (c : ℝ) (hc : 0 < c)
    (h : go n w b = c • go n w a) : b = a := by
  have caps : ∀ (k : κ) (b : Vo m n κ) (s : Ce (m + 1) n × Bool), TO s (w k) < 0 → TO s (go n w b) < 0 → b = .inr k := by
    intro k b s h1 h2
    rcases b with b | k'
    · exact absurd h2 (not_lt.2 (Krn.go_nonneg (by omega) hm w s (Krn.fr_fv (hw.fr k s h1)) b))
    · rw [hw.dj k' k s h2 h1]
  have hT : ∀ s : Ce (m + 1) n × Bool, TO s (go n w b) = c * TO s (go n w a) := fun s => by rw [h, map_smul, smul_eq_mul]
  rcases a with a | k
  · rcases b with b | k
    · have h1 : (go n w (.inl b)).1 = c • (go n w (.inl a)).1 := by rw [h]; rfl
      have h2 : (go n w (.inl b)).2 = c * (go n w (.inl a)).2 := by rw [h]; rfl
      rcases a with e | a <;> rcases b with e' | b
      · cases e <;> cases e'
        · rfl
        · exfalso; change (-1 : ℝ) = c * 1 at h2; linarith
        · exfalso; change (1 : ℝ) = c * -1 at h2; linarith
        · rfl
      · exfalso
        cases e
        · change (0 : ℝ) = c * 1 at h2; linarith
        · change (0 : ℝ) = c * -1 at h2; linarith
      · exfalso
        cases e'
        · change (1 : ℝ) = c * 0 at h2; linarith
        · change (-1 : ℝ) = c * 0 at h2; linarith
      · rw [Krn.bs_label hn h3 a b c hc h1]
    · obtain ⟨s, hs⟩ := hw.ne k
      refine (caps k (.inl a) s hs ?_).symm
      have h' : TO s (w k) = c * TO s (go n w (.inl a)) := hT s
      rw [h'] at hs
      by_contra hh
      exact absurd hs (not_lt.2 (mul_nonneg hc.le (not_lt.1 hh)))
  · obtain ⟨s, hs⟩ := hw.ne k
    exact caps k b s hs (by rw [hT]; exact mul_neg_of_pos_of_neg hc hs)

/-- (R5') module PT4DimKernelO. Text (2.3), odd d. -/
theorem hpoly_odd (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1) × ℝ} (hw : AdmO n w) : PU6.HPoly (go n w) := by
  -- the height 2 x.2 + r
  obtain ⟨L, hL⟩ : ∃ L : Dual ℝ (Sp (m + 1) × ℝ), ∀ x, L x = 2 * x.1.2 + x.2 :=
    ⟨(2 : ℝ) • (LinearMap.snd ℝ (Fin (m + 1) → Fin 2 → ℝ) ℝ).comp (LinearMap.fst ℝ (Sp (m + 1)) ℝ) + LinearMap.snd ℝ (Sp (m + 1)) ℝ, fun x => by simp⟩
  have hh : ∀ a, 0 < L (go n w a) := by
    intro a
    rw [hL]
    rcases a with (b | a) | k
    · cases b
      · show (0 : ℝ) < 2 * 0 + 1; norm_num
      · show (0 : ℝ) < 2 * 1 + -1; norm_num
    · have := Krn.bs_height (n := n) (by omega) hm a
      show 0 < 2 * (bs a : Sp (m + 1)).2 + 0
      linarith
    · exact hw.ht k
  refine ⟨?_, ⟨L, hh⟩, ?_⟩
  · -- span
    have h1 : ∀ x : Sp (m + 1), ((x, 0) : Sp (m + 1) × ℝ) ∈ Submodule.span ℝ (Set.range (go n w)) := by
      intro x
      have hx : x ∈ Submodule.span ℝ (Set.range (bs : Bs m n → Sp (m + 1))) := by rw [Krn.bs_span hn hm]; trivial
      have := Submodule.mem_map_of_mem (f := LinearMap.inl ℝ (Sp (m + 1)) ℝ) hx
      rw [Submodule.map_span] at this
      refine Submodule.span_mono ?_ this
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨.inl (.inr a), rfl⟩
    rw [eq_top_iff]
    intro x _
    have hx : x = (x.1, 0) + x.2 • go n w (.inl (.inl false)) := by
      refine Prod.ext ?_ ?_
      · show x.1 = x.1 + x.2 • (0 : Sp (m + 1)); rw [smul_zero, add_zero]
      · show x.2 = 0 + x.2 * 1; ring
    rw [hx]
    exact Submodule.add_mem _ (h1 _) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  · refine Krn.expo (fun s : Ce (m + 1) n × Bool => TO s) (go n w) (Vlo w) (fun s hs a => ?_) fun a b hab => ?_
    · rcases a with a | k
      · exact Krn.go_nonneg (by omega) hm w s hs.1 a
      · exact hs.2 k
    · obtain ⟨c, hc⟩ := kernel_odd hn h3 hm hw a (go n w b) hab
      have hb := hh b
      rw [hc, map_smul, smul_eq_mul] at hb
      exact Krn.label_odd hn h3 hm hw a b c ((mul_pos_iff_of_pos_right (hh a)).1 hb) hc

end

end PT4.Dim

#print axioms PT4.Dim.kernel_odd
#print axioms PT4.Dim.hpoly_odd
