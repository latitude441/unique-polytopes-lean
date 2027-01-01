/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.Cross
public import Library.CapsAllDims.Glue
public import Library.CapsAllDims.KernelOdd
public import Library.CapsAllDims.EndLibrary

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The file proves the odd-dimensional case of Remark 1.3(b) of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization" at the level of cones.

Objects. n, th = 2 pi / n, k = m + 1 planes, S = (R^2)^k x R; cells t in (Z/n)^k with the form TT_t(y, h) = h - sum_l (cos(t_l th), sin(t_l th)) . y_l; signed cells s with TO_(t,+)(x, r) = TT_t(x), TO_(t,-)(x, r) = TT_t(x) + r. The family go consists of the apexes A = (0, 1), A' = ((0,1), -1), the forced vectors (bs(a), 0) (polygon vertices and pair caps) and the general caps w_c. Vlo w s says that the cell of s is in no hole of a pair cap and that TO_s(w_c) >= 0 for all c. A B-cell (BC) is a cell in which each pair (t_0, t_l), l >= 1, is on the rim of a pair cap.

go_nonneg. For the apexes and forced vectors this is the statement on good cells (Krn.go_nonneg); for the general caps it is a part of the definition of a valid signed cell.

ex_BC. Take a pair (t_0, t_1) on the rim of a pair cap. Since 3 is a unit modulo n, each column t_0 has a cell of the same class on the rim of a cap of the cyclic family in each of the other pairs, because the classes t_0 - 3 r run over all of Z/n. This gives t_l for the other l. So a B-cell exists.

odd_poly, first part. This is hpoly_odd of the previous file.

odd_poly, second part (HPU): let E' be a real vector space with dim E' = dim(S x R) and x' : labels -> E' vectors such that each linear form H >= 0 on the family has a linear form H' on E' with H'(x'_a) >= 0 for all a and with the same zero labels. We must find a linear bijection g and k_a > 0 with x'_a = k_a g(go(a)).
Step 1. For each valid signed cell s let F_s be the form H' that belongs to TO_s.
Step 2. For each pair l the vectors x' of the labels of the pair satisfy the incidences of the four-dimensional table in E'; by the theorem on one pair (pair_odd) there is an injective linear map on the 5-space of the pair that carries the vectors of the pair to positive multiples of the x'. All pairs have the plane 0 in common; after a scaling these maps agree there and on the vector (0, 1), and they give one linear map G : S -> E' with x'(bs(a)) = (positive factor) G(bs(a)) (glue_pairs).
Step 3. For a valid cell t with the sign +, the form F_(t,+) o G is >= 0 at the polygon vertices and 0 at the correct ones. So it is a positive multiple of TT_t (form_pos). The same holds for the sign -. The B-cells separate S, so G is injective. The apex x'_A is 0 for all F_(t,+) and positive for all F_(t,-) with t a B-cell. If x'_A = G(y), then TT_t(y) = 0 for all B-cells, so y = 0 and x'_A = 0, which is false. So x'_A is not in the image of G, and by dimensions E' is the direct sum of G(S) and the line of x'_A. In particular x'_{A'} = G(z) + lam x'_A, and the signs at a B-cell t (TT_t(z) > 0 from the sign +, and the value 0 from the sign -) give lam < 0.
Step 4. For a linking cap w_c = (y_c, r_c) write x'_c = G(z') + k' x'_A. On the valid cells with the sign + the forms F are multiples of TT_t o G^-1, and the first condition for a linking cap gives z' = p y_c. The sign - and the second condition give a relation between y_c + r_c (0,1) and the vector z of x'_{A'}. It says that z is a combination of y_c and (0, 1). There are two linking caps whose parts in the planes are independent; so z has no part in the planes, and z = q (0, 1) with q > 0.
Step 5. So the linear bijection Theta(y, r) = G(y) + (-lam / q) r x'_A maps go(A), go(A') and all forced vectors to positive multiples of the x', and for each valid signed cell F_s o Theta is a positive multiple of TO_s.
Step 6. For a general cap c the vector Theta^-1(x'_c) is 0 for all valid s with TO_s(w_c) = 0. By kernel_odd it is a multiple of w_c. By AdmO a form TO_s with a positive value at w_c shows that the factor is positive (last_step). This ends the proof.

=== STATEMENTS
* go_nonneg : Let n >= 55, m >= 1, w any family of vectors of S x R (indexed by any type), and s a signed cell that is valid for w (its cell is in no hole of a pair cap, and TO_s(w_c) >= 0 for all c). Then TO_s(go(a)) >= 0 for every label a (apexes, forced vectors and general caps).
  Reader verdict: FAITHFUL
* ex_BC : Let n be a natural number such that 3 is a unit modulo n, and m >= 1. Then there is a cell t in (Z/n)^(m+1) such that for each l = 1..m the pair (t_0, t_l) is on the rim of one of the caps of the eight cyclic families.
  Reader verdict: FAITHFUL
* odd_poly : Let n >= 55, let 3 be a unit modulo n, m >= 1, w a family of vectors of S x R indexed by any type, S = (R^2)^(m+1) x R, with AdmO n w. Then (1) the family go(n, w) is a homogeneous polytope (it spans; some linear form is positive on it; each vector has a linear form that is 0 at it and positive at the vectors with other labels); and (2) it is homogeneously projectively unique: for each finite-dimensional real vector space E' with dim E' = dim(S x R) = 2m + 4 and each family x' in E' with the same labels such that for each linear form H on S x R with H >= 0 on the family there is a linear form H' on E' with H' >= 0 on x' and with H'(x'_a) = 0 exactly when H(go(a)) = 0, there are a linear bijection g : S x R -> E' and numbers k_a > 0 with x'_a = k_a g(go(a)) for all labels a.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.Dim
open PT4.Cap PT4.Cap.Ker

namespace End
section
variable {m n : ℕ} [NeZero n] {κ : Type}

theorem finrank_SpO (k : ℕ) : finrank ℝ (Sp k × ℝ) = 2 * k + 2 := by rw [Module.finrank_prod, finrank_Sp, Module.finrank_self]

omit [NeZero n] in
theorem TO_zero (s : Ce (m + 1) n × Bool) (y : Sp (m + 1)) : TO s (y, 0) = TT s.1 y := by
  obtain ⟨t, b⟩ := s
  cases b
  · rw [TO_false]
  · rw [TO_true]; exact add_zero _
omit [NeZero n] in
theorem TO_ap (t : Ce (m + 1) n) : TO (t, false) (ap (m + 1) false) = 0 ∧ TO (t, true) (ap (m + 1) false) = 1 ∧ TO (t, false) (ap (m + 1) true) = 1 ∧ TO (t, true) (ap (m + 1) true) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [TO_false]; exact map_zero _
  · rw [TO_true]; simp [ap]
  · rw [TO_false]; exact TT_ctr t
  · rw [TO_true]; show TT t (ctrS (m + 1)) + (-1) = 0; rw [TT_ctr]; ring

theorem go_nonneg (hn : 55 ≤ n) (hm : 1 ≤ m) {w : κ → Sp (m + 1) × ℝ} (s : Ce (m + 1) n × Bool) (hs : Vlo w s) (a : Vo m n κ) : 0 ≤ TO s (go n w a) := by
  rcases a with (b | a) | a
  · obtain ⟨t, e⟩ := s
    obtain ⟨h1, h2, h3, h4⟩ := TO_ap (m := m) t
    cases b <;> cases e
    · exact h1.ge
    · exact h2.ge.trans' zero_le_one
    · exact h3.ge.trans' zero_le_one
    · exact h4.ge
  · show 0 ≤ TO s (bs a, 0)
    rw [TO_zero]; exact bs_nonneg (by omega) hm s.1 hs.1 a
  · exact hs.2 a

omit [NeZero n] in
/-- there is a B-cell -/
theorem ex_BC (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) : ∃ t : Ce (m + 1) n, BC t := by
  obtain ⟨c, hc⟩ := col_three (n := n) h3 0
  exact ⟨_, crs_BC (l := (⟨0, hm⟩ : Fin m)) (e := fun _ => 0) hc.1 hc fun _ => .inl rfl⟩

theorem sep_odd (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1) × ℝ} (hw : AdmO n w) (y : Sp (m + 1) × ℝ) (h : ∀ s : Ce (m + 1) n × Bool, Vlo w s → TO s y = 0) : y = 0 := by
  obtain ⟨r, hr⟩ := kernel_odd hn h3 hm hw (.inl (.inl false)) y fun t ht _ => h t ht
  obtain ⟨s, hs⟩ := kernel_odd hn h3 hm hw (.inl (.inl true)) y fun t ht _ => h t ht
  have e1 : y.1.2 = 0 := by rw [hr]; show r * (0 : ℝ) = 0; ring
  have e2 : y.1.2 = s := by rw [hs]; show s * (1 : ℝ) = s; ring
  rw [hs, ← e2, e1, zero_smul]

theorem hpu_odd (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) {w : κ → Sp (m + 1) × ℝ} (hw : AdmO n w) : PU6.HPU (go n w) := by
  intro E' _ _ _ hd x' hF
  have key : ∀ s : Ce (m + 1) n × Bool, ∃ F : Dual ℝ E', Vlo w s → ∀ a, 0 ≤ F (x' a) ∧ (F (x' a) = 0 ↔ TO s (go n w a) = 0) := by
    intro s
    by_cases hs : Vlo w s
    · obtain ⟨F, h⟩ := hF (TO s) (fun a => go_nonneg hn hm s hs a)
      exact ⟨F, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose F H using key
  have hd' : finrank ℝ E' = 2 * (m + 1) + 2 := by rw [hd, finrank_SpO]
  have nz : ∀ a, ∃ s : Ce (m + 1) n × Bool, Vlo w s ∧ TO s (go n w a) ≠ 0 := by
    intro a
    by_contra hcon
    push Not at hcon
    obtain ⟨l, hl⟩ := (hpoly_odd hn h3 hm hw).pos
    have := hl a
    rw [sep_odd hn h3 hm hw _ hcon, map_zero] at this
    exact lt_irrefl _ this
  -- the apexes
  obtain ⟨A, hA⟩ : ∃ A, A = x' (.inl (.inl false)) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = x' (.inl (.inl true)) := ⟨_, rfl⟩
  have A0 : ∀ t : Ce (m + 1) n, Vlo w (t, false) → F (t, false) A = 0 := fun t ht => by rw [hA]; exact (H _ ht (.inl (.inl false))).2.2 (TO_ap t).1
  have A1 : ∀ t : Ce (m + 1) n, Vlo w (t, true) → 0 < F (t, true) A := fun t ht => by
    rw [hA]; refine lt_of_le_of_ne (H _ ht (.inl (.inl false))).1 fun e => ?_
    have := (H _ ht (.inl (.inl false))).2.1 e.symm
    rw [show go n w (.inl (.inl false)) = ap (m + 1) false from rfl, (TO_ap t).2.1] at this; norm_num at this
  have B0 : ∀ t : Ce (m + 1) n, Vlo w (t, false) → 0 < F (t, false) B := fun t ht => by
    rw [hB]; refine lt_of_le_of_ne (H _ ht (.inl (.inl true))).1 fun e => ?_
    have := (H _ ht (.inl (.inl true))).2.1 e.symm
    rw [show go n w (.inl (.inl true)) = ap (m + 1) true from rfl, (TO_ap t).2.2.1] at this; norm_num at this
  have B1 : ∀ t : Ce (m + 1) n, Vlo w (t, true) → F (t, true) B = 0 := fun t ht => by rw [hB]; exact (H _ ht (.inl (.inl true))).2.2 (TO_ap t).2.2.2
  -- the pairs and the gluing
  have H1 : ∀ s : Ce (m + 1) n × Bool, Vlo w s → ∀ a, 0 ≤ F s (x' (.inl (.inr a))) ∧ (F s (x' (.inl (.inr a))) = 0 ↔ TT s.1 (bs a) = 0) := by
    intro s hs a
    have := H s hs (.inl (.inr a))
    rwa [show go n w (.inl (.inr a)) = (bs a, 0) from rfl, TO_zero] at this
  choose g c hg hc using fun l : Fin m => pair_odd hn h3 hd' (fun a => x' (.inl (.inr a))) F A (fun t ht b a => H1 (t, b) (BC.vlo hn hm hw ht b) a)
    (fun t ht => ⟨A0 t (BC.vlo hn hm hw ht false), A1 t (BC.vlo hn hm hw ht true)⟩) l
  obtain ⟨G, C, hC⟩ := glue_pairs (by omega) hm (fun a => x' (.inl (.inr a))) g c hg hc
  have hmul : ∀ s : Ce (m + 1) n × Bool, Vlo w s → 0 < F s (G (ctrS (m + 1))) ∧ ∀ y, F s (G y) = F s (G (ctrS (m + 1))) * TT s.1 y := by
    intro s hs
    refine form_pos (by omega) s.1 ((F s).comp G) (fun l j => ?_) 0
    have h1 := H1 s hs (.inl (l, j))
    have h2 := hC (.inl (l, j))
    have h3 : F s (x' (.inl (.inr (.inl (l, j))))) = C (.inl (l, j)) * F s (G (pv l j)) := by
      have := congrArg (F s) h2.2
      rwa [map_smul, smul_eq_mul] at this
    rw [h3] at h1
    exact ⟨(mul_nonneg_iff_of_pos_left h2.1).1 h1.1, fun e => h1.2.1 (by rw [show F s (G (pv l j)) = 0 from e, mul_zero]),
      fun e => (mul_eq_zero.1 (h1.2.2 e)).resolve_left h2.1.ne'⟩
  obtain ⟨t0, ht0⟩ := ex_BC (n := n) (m := m) h3 hm
  have v0 := BC.vlo hn hm hw ht0 false
  have v1 := BC.vlo hn hm hw ht0 true
  have injG : ∀ y, G y = 0 → y = 0 := by
    intro y hy
    have := sep_odd hn h3 hm hw (y, 0) fun s hs => by
      rw [TO_zero]
      have := (hmul s hs).2 y
      rw [hy, map_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left (hmul s hs).1.ne'
    exact congrArg Prod.fst this
  have notin : ∀ y, G y ≠ A := by
    intro y hy
    have e0 := (hmul _ v0).2 y
    rw [hy, A0 t0 v0] at e0
    have e2 : TT t0 y = 0 := (mul_eq_zero.1 e0.symm).resolve_left (hmul _ v0).1.ne'
    have e1 := (hmul _ v1).2 y
    rw [hy] at e1
    have := A1 t0 v1
    rw [e1, show TT (t0, true).1 y = 0 from e2, mul_zero] at this
    exact lt_irrefl _ this
  -- the coordinates (y, r) of E'
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : (Sp (m + 1) × ℝ) →ₗ[ℝ] E', ∀ y r, Ψ (y, r) = G y + r • A :=
    ⟨G.coprod (LinearMap.toSpanSingleton ℝ E' A), fun y r => by simp⟩
  have injΨ : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨y, r⟩ h
    rw [hΨ] at h
    by_cases hr : r = 0
    · rw [hr, zero_smul, add_zero] at h
      rw [injG y h, hr]; rfl
    · exfalso
      refine notin (-(r⁻¹) • y) ?_
      have h' : G y = -(r • A) := eq_neg_of_add_eq_zero_left h
      rw [map_smul, h', smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hr, one_smul]
  let Φ : (Sp (m + 1) × ℝ) ≃ₗ[ℝ] E' := LinearEquiv.ofInjectiveOfFinrankEq Ψ injΨ (by rw [hd', finrank_SpO])
  have sur : ∀ v : E', ∃ (y : Sp (m + 1)) (r : ℝ), v = G y + r • A := by
    intro v
    obtain ⟨⟨y, r⟩, h⟩ := Φ.surjective v
    exact ⟨y, r, by rw [← hΨ, ← h]; rfl⟩
  -- the second apex
  obtain ⟨z, lm, hz⟩ := sur B
  have b1 : 0 < TT t0 z := by
    have := B0 t0 v0
    rw [hz, map_add, map_smul, A0 t0 v0, smul_zero, add_zero, (hmul _ v0).2] at this
    exact (mul_pos_iff_of_pos_left (hmul _ v0).1).1 this
  have b2 : ∀ t : Ce (m + 1) n, Vlo w (t, true) → F (t, true) (G (ctrS (m + 1))) * TT t z + lm * F (t, true) A = 0 := by
    intro t ht
    have := B1 t ht
    rwa [hz, map_add, map_smul, smul_eq_mul, (hmul _ ht).2] at this
  have lneg : lm < 0 := by
    have h1 := b2 t0 v1
    have h2 := mul_pos (hmul _ v1).1 b1
    have h3 := A1 t0 v1
    by_contra h
    have := mul_nonneg (not_lt.1 h) h3.le
    have h2' : 0 < F (t0, true) (G (ctrS (m + 1))) * TT t0 z := h2
    linarith
  -- the centre from the linking caps
  have link : ∀ a, Lk n w a → (w a).1.1 ≠ 0 → ∃ p q : ℝ, z = p • (w a).1 + q • ctrS (m + 1) := by
    intro a hL hne
    obtain ⟨y, k, hy⟩ := sur (x' (.inr a))
    obtain ⟨r, hr⟩ := hL.2.1 y fun t ht h0 => by
      have := (H _ ht (.inr a)).2.2 h0
      rw [hy, map_add, map_smul, A0 t ht, smul_zero, add_zero, (hmul _ ht).2] at this
      exact (mul_eq_zero.1 this).resolve_left (hmul _ ht).1.ne'
    obtain ⟨s, hs⟩ := hL.2.2 (lm • y + (-k) • z) fun t ht h0 => by
      have h1 := (H _ ht (.inr a)).2.2 h0
      rw [hy, map_add, map_smul, smul_eq_mul, (hmul _ ht).2] at h1
      have h2 := b2 t ht
      have h3 : F (t, true) (G (ctrS (m + 1))) * TT t (lm • y + (-k) • z) = 0 := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        have h1' : F (t, true) (G (ctrS (m + 1))) * TT t y + k * F (t, true) A = 0 := h1
        linear_combination lm * h1' - k * h2
      exact (mul_eq_zero.1 h3).resolve_left (hmul _ ht).1.ne'
    have hk : k ≠ 0 := by
      intro hk
      rw [hk, neg_zero, zero_smul, add_zero, hr, smul_smul] at hs
      have e1 := congrArg Prod.fst hs
      have e2 := congrArg Prod.snd hs
      have e1' : (lm * r) • (w a).1.1 = s • (w a).1.1 := by
        have : (s • ((w a).1 + (w a).2 • ctrS (m + 1))).1 = s • (w a).1.1 := by simp [ctrS]
        rw [this] at e1; exact e1
      have e3 : lm * r = s := by
        by_contra hh
        refine hne ?_
        have h4 : (lm * r - s) • (w a).1.1 = 0 := by rw [sub_smul, e1', sub_self]
        exact (smul_eq_zero.1 h4).resolve_left (sub_ne_zero.2 hh)
      have e4 : lm * r * (w a).1.2 = s * ((w a).1.2 + (w a).2 * 1) := e2
      have e5 : s * (w a).2 = 0 := by rw [e3] at e4; linarith
      have s0 : s = 0 := (mul_eq_zero.1 e5).resolve_right hL.1
      have r0 : r = 0 := by rw [s0] at e3; exact (mul_eq_zero.1 e3).resolve_left lneg.ne
      have x0 : x' (.inr a) = 0 := by rw [hy, hr, r0, hk]; simp
      obtain ⟨s', hs', hi⟩ := nz (.inr a)
      exact hi ((H s' hs' (.inr a)).2.1 (by rw [x0, map_zero]))
    refine ⟨(-k)⁻¹ * (s - lm * r), (-k)⁻¹ * (s * (w a).2), ?_⟩
    have e : (-k) • z = (s - lm * r) • (w a).1 + (s * (w a).2) • ctrS (m + 1) := by
      rw [hr, smul_smul] at hs
      have : (-k) • z = s • ((w a).1 + (w a).2 • ctrS (m + 1)) - (lm * r) • (w a).1 := by rw [← hs]; abel
      rw [this]; module
    calc z = (-k)⁻¹ • ((-k) • z) := by rw [smul_smul, inv_mul_cancel₀ (neg_ne_zero.2 hk), one_smul]
      _ = _ := by rw [e, smul_add, smul_smul, smul_smul]
  obtain ⟨q, hq⟩ : ∃ q : ℝ, z = q • ctrS (m + 1) := by
    obtain ⟨a, b, La, Lb, ind⟩ := hw.lk
    have na : (w a).1.1 ≠ 0 := fun h => one_ne_zero (ind 1 0 (by rw [h, smul_zero, zero_smul])).1
    have nb : (w b).1.1 ≠ 0 := fun h => one_ne_zero (ind 0 1 (by rw [h, smul_zero, zero_smul])).2
    obtain ⟨p, q, e⟩ := link a La na
    obtain ⟨p', q', e'⟩ := link b Lb nb
    have h1 : p • (w a).1.1 = p' • (w b).1.1 := by
      have := congrArg Prod.fst (e.symm.trans e')
      simpa [ctrS] using this
    exact ⟨q, by rw [e, (ind _ _ h1).1, zero_smul, zero_add]⟩
  have q0 : 0 < q := by rw [hq, map_smul, TT_ctr, smul_eq_mul, mul_one] at b1; exact b1
  have b3 : ∀ t : Ce (m + 1) n, Vlo w (t, true) → F (t, true) A * (-lm) = F (t, true) (G (ctrS (m + 1))) * q := by
    intro t ht
    have := b2 t ht
    rw [hq, map_smul, TT_ctr, smul_eq_mul, mul_one] at this
    linarith
  -- the projective map
  have ne : -lm / q ≠ 0 := (div_pos (neg_pos.2 lneg) q0).ne'
  let Θ : (Sp (m + 1) × ℝ) ≃ₗ[ℝ] E' := ((LinearEquiv.refl ℝ (Sp (m + 1))).prodCongr (LinearEquiv.smulOfNeZero ℝ ℝ _ ne)).trans Φ
  have hΘ : ∀ y r, Θ (y, r) = G y + ((-lm / q) * r) • A := fun y r => hΨ y _
  obtain ⟨k, hk⟩ := last_step (fun s => TO s) (Vlo w) (go n w) (fun a y h => kernel_odd hn h3 hm hw a y h) (fun s hs a => go_nonneg hn hm s hs a)
    nz Θ F (fun s => F s (G (ctrS (m + 1)))) (fun s hs => (hmul s hs).1) (fun s hs y => by
      obtain ⟨t, b⟩ := s
      obtain ⟨y, r⟩ := y
      rw [hΘ, map_add, map_smul, smul_eq_mul, (hmul _ hs).2]
      cases b
      · rw [A0 t hs, TO_false, mul_zero, add_zero]
      · rw [TO_true, mul_add]
        have := b3 t hs
        have e : -lm / q * r * F (t, true) A = F (t, true) (G (ctrS (m + 1))) * r := by
          rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff q0.ne']; linear_combination r * this
        rw [e]) x' H
  exact ⟨Θ, k, hk⟩

/-- **Rigidity for d = 2k + 1.** -/
theorem odd_main (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) (w : κ → Sp (m + 1) × ℝ) (hw : AdmO n w) : PU6.HPoly (go n w) ∧ PU6.HPU (go n w) :=
  ⟨hpoly_odd hn h3 hm hw, hpu_odd hn h3 hm hw⟩

end
end End
end PT4.Dim

namespace PT4.Dim
open PT4.Cap

/-- **Theorem 2, d = 2k + 1**: the capped free sum of k = m + 1 regular n-gons and a segment is a projectively unique polytope. -/
theorem odd_poly {n : ℕ} [NeZero n] {m : ℕ} {κ : Type} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hm : 1 ≤ m) (w : κ → Sp (m + 1) × ℝ) (hw : AdmO n w) : PU6.HPoly (go n w) ∧ PU6.HPU (go n w) :=
  End.odd_main hn h3 hm w hw

end PT4.Dim

#print axioms PT4.Dim.odd_poly
