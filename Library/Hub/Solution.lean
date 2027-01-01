/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Hub.Interval

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. H, D, s are real numbers. E1, E2, E3 are three explicit polynomials in H, D, s with integer coefficients (they are defined in the file Hub/State). Put A = H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4 and U = H^5 + 4*H^4*D + 5*H^3*D^2 - 3*H^3*D + 2*H^2*D^3 - 7*H^2*D^2 - 3*H*D^3 + 2*H*D^2 + D^3. Then E1 = s*A - U. F5(w, D) and F6(w, D) are explicit polynomials with integer coefficients, given by the tables N5 and N6 of their coefficients (Hub/State). Put q = 10^36. For integers a, b the relation Mem((a, b), x) says a <= x*q <= b.
The boxes are IH = (1942419299156577680341141159189528980, 1942419299156577680341143159189528980), ID = (4204526622318936837237428782330401619, 4204526622318936839237428782330401619), IS = (49204835667406821726009447094337453, 49204835667406841726009447094337453), and IW = IH - (q, q).
The goal (sol) is a common real zero of E1, E2, E3 with H, D, s in these boxes.

mem_Icc. This is the definition: a/q <= x <= b/q is the same as a <= x*q <= b, because q > 0.

A lemma on two curves (exists_common). Let F and G be continuous on R^2, a <= b and c <= d. Let F(w, c) > 0 and F(w, d) < 0 for all w in [a, b]; let F(w, .) have at most one zero in [c, d] for each such w; let G(a, t) < 0 and G(b, t) > 0 for all t in [c, d]. Then F and G have a common zero in [a, b] x [c, d]. Proof: by the intermediate value theorem F(w, .) has a zero t(w) in [c, d] for each w. Let P and N be the sets of the w in [a, b] for which some zero (w, t) of F in the box has G(w, t) <= 0, and G(w, t) >= 0, respectively. Both are images of compact sets, so they are closed. They cover [a, b], a is in P and b is in N. As [a, b] is connected, some w is in both. The two zeros of F over this w are equal by the uniqueness, and there G = 0.

Interval values. For the integer polynomials F5, F6 and for their difference quotients in the second variable (dq, dq_eq) the file computes integer intervals with the scale q, rounded outward (ivZ, ivL, ivD, memZ, memL, memD). The Lean kernel evaluates these integer computations.

sol_wD: a common zero of F5 and F6 with w in IW and D in ID. Let G = 10^6*F6 - 19387763042*F5 (GG). The lemma applies to F = F5 and this G on the box IW x ID:
- F5 > 0 on the lower side of ID and F5 < 0 on the upper side, for all w in IW, by interval values.
- Fix w > 0. The coefficients of F5(w, .) as a polynomial in D have at most one change of sign, from positive to non-positive, and the constant coefficient is positive. So after a zero D0 > 0 the values are negative: a value <= 0 at t1 > 0 falls strictly for larger t (lemma mono_lt). Hence F5(w, .) has at most one positive zero.
- G < 0 for w at the left end of IW and G > 0 at the right end, for all D in ID. Here the interval value is taken in the form G(w, D) = G(w, D0) + (D - D0)*(difference quotient), with D0 the middle of ID (GG_side).
At the common zero F5 = 0 and 10^6*F6 = 0.

sol. Let w, D be this zero and H = w + 1, so H is in IH, and H, D > 0. Then A > 0. Put s = U/A. An interval computation of U - (IS_1/q)*A >= 0 and (IS_2/q)*A - U >= 0 gives s in IS. Then E1 = s*A - U = 0. Two polynomial identities, checked by expansion, finish the proof:
F5_id: D^2*F5(H-1, D) = -K*E1 + A*E2 with an explicit polynomial K in H and D. Since F5 = 0 and E1 = 0, A*E2 = 0, so E2 = 0.
F6_id: D^3*(H*(H+D)^2 - 2*H*D - D^2)*F6(H-1, D) = A^2*E3 - E1*(an explicit polynomial). Since F6 = 0 and E1 = 0, A^2*E3 = 0, so E3 = 0.

=== STATEMENTS
* mem_Icc : Let q = 10^36, let a, b be integers and x a real number with a/q <= x <= b/q. Then a <= x*q and x*q <= b (this is the relation Mem((a, b), x)).
  Reader verdict: FAITHFUL
* sol : There are real numbers H, D, s with, for q = 10^36, 1942419299156577680341141159189528980 <= H*q <= 1942419299156577680341143159189528980, 4204526622318936837237428782330401619 <= D*q <= 4204526622318936839237428782330401619, 49204835667406821726009447094337453 <= s*q <= 49204835667406841726009447094337453, and E1(H,D,s) = 0, E2(H,D,s) = 0, E3(H,D,s) = 0, where E1, E2, E3 are the explicit polynomials with integer coefficients of the file Hub/State. The statement is existence only; it does not say that the solution is unique.
  Reader verdict: FAITHFUL
-/

namespace PT4
namespace HubN

/-- a curve F = 0 that is a graph over [a,b] and a function G that changes sign from the left to the right side: a common zero -/
theorem exists_common {F G : ℝ → ℝ → ℝ} (hF : Continuous fun p : ℝ × ℝ => F p.1 p.2) (hG : Continuous fun p : ℝ × ℝ => G p.1 p.2) {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d) (h1 : ∀ w ∈ Set.Icc a b, 0 < F w c) (h2 : ∀ w ∈ Set.Icc a b, F w d < 0)
    (hu : ∀ w ∈ Set.Icc a b, ∀ t1 ∈ Set.Icc c d, ∀ t2 ∈ Set.Icc c d, F w t1 = 0 → F w t2 = 0 → t1 = t2)
    (h3 : ∀ t ∈ Set.Icc c d, G a t < 0) (h4 : ∀ t ∈ Set.Icc c d, 0 < G b t) :
    ∃ w ∈ Set.Icc a b, ∃ t ∈ Set.Icc c d, F w t = 0 ∧ G w t = 0 := by
  have ex : ∀ w ∈ Set.Icc a b, ∃ t ∈ Set.Icc c d, F w t = 0 := by
    intro w hw
    have hc : ContinuousOn (fun t => F w t) (Set.Icc c d) :=
      (hF.comp (Continuous.prodMk continuous_const continuous_id : Continuous fun t : ℝ => (w, t))).continuousOn
    obtain ⟨t, ht, e⟩ := intermediate_value_Icc' hcd hc ⟨(h2 w hw).le, (h1 w hw).le⟩
    exact ⟨t, ht, e⟩
  have cK : IsCompact (Set.Icc a b ×ˢ Set.Icc c d) := isCompact_Icc.prod isCompact_Icc
  have c0 : IsClosed {p : ℝ × ℝ | F p.1 p.2 = 0} := isClosed_eq hF continuous_const
  have c1 : IsClosed {p : ℝ × ℝ | G p.1 p.2 ≤ 0} := isClosed_le hG continuous_const
  have c2 : IsClosed {p : ℝ × ℝ | 0 ≤ G p.1 p.2} := isClosed_le continuous_const hG
  have cA := ((cK.inter_right (c0.inter c1)).image continuous_fst).isClosed
  have cB := ((cK.inter_right (c0.inter c2)).image continuous_fst).isClosed
  have la : a ∈ Set.Icc a b := ⟨le_refl _, hab⟩
  have lb : b ∈ Set.Icc a b := ⟨hab, le_refl _⟩
  obtain ⟨w, hw, ⟨p, ⟨pK, pF, pG⟩, ep⟩, ⟨q, ⟨qK, qF, qG⟩, eq⟩⟩ := isPreconnected_closed_iff.mp (isPreconnected_Icc (a := a) (b := b)) _ _ cA cB
    (by
      intro w hw
      obtain ⟨t, ht, e⟩ := ex w hw
      rcases le_total (G w t) 0 with h | h
      · exact Or.inl ⟨(w, t), ⟨⟨hw, ht⟩, e, h⟩, rfl⟩
      · exact Or.inr ⟨(w, t), ⟨⟨hw, ht⟩, e, h⟩, rfl⟩)
    (by
      obtain ⟨t, ht, e⟩ := ex a la
      exact ⟨a, la, (a, t), ⟨⟨la, ht⟩, e, (h3 t ht).le⟩, rfl⟩)
    (by
      obtain ⟨t, ht, e⟩ := ex b lb
      exact ⟨b, lb, (b, t), ⟨⟨lb, ht⟩, e, (h4 t ht).le⟩, rfl⟩)
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only at ep eq
  subst ep; subst eq
  have e : p2 = q2 := hu _ hw _ pK.2 _ qK.2 pF qF
  subst e
  exact ⟨_, hw, p2, pK.2, pF, le_antisymm pG qG⟩

/-! interval values of the tables -/
def ivZ : List ℤ → ℤ × ℤ → ℤ × ℤ
  | [], _ => iint 0
  | a :: l, I => iadd (iint a) (imul I (ivZ l I))
def ivL : List (List ℤ) → ℤ × ℤ → ℤ × ℤ → ℤ × ℤ
  | [], _, _ => iint 0
  | r :: l, I, J => iadd (ivZ r I) (imul J (ivL l I J))
theorem memZ (l : List ℤ) {I : ℤ × ℤ} {t : ℝ} (h : Mem I t) : Mem (ivZ l I) (evZ l t) := by
  induction l with
  | nil => exact Mem.zero
  | cons a l ih => exact (Mem.int a).add (h.mul ih)
theorem memL (l : List (List ℤ)) {I J : ℤ × ℤ} {w t : ℝ} (h : Mem I w) (k : Mem J t) : Mem (ivL l I J) (evL (l.map (fun r => evZ r w)) t) := by
  induction l with
  | nil => exact Mem.zero
  | cons a l ih => exact (memZ a h).add (k.mul ih)
/-- difference quotient in the second variable -/
def dq : List (List ℤ) → ℝ → ℝ → ℝ → ℝ
  | [], _, _, _ => 0
  | _ :: l, w, t1, t2 => evL (l.map (fun r => evZ r w)) t2 + t1 * dq l w t1 t2
theorem dq_eq (l : List (List ℤ)) (w t1 t2 : ℝ) :
    evL (l.map (fun r => evZ r w)) t2 = evL (l.map (fun r => evZ r w)) t1 + (t2 - t1) * dq l w t1 t2 := by
  induction l with
  | nil => simp [evL, dq]
  | cons a l ih => simp only [List.map_cons, evL, dq]; linear_combination t1 * ih
def ivD : List (List ℤ) → ℤ × ℤ → ℤ × ℤ → ℤ × ℤ → ℤ × ℤ
  | [], _, _, _ => iint 0
  | _ :: l, I, J, K => iadd (ivL l I K) (imul J (ivD l I J K))
theorem memD (l : List (List ℤ)) {I J K : ℤ × ℤ} {w t1 t2 : ℝ} (h : Mem I w) (j : Mem J t1) (k : Mem K t2) : Mem (ivD l I J K) (dq l w t1 t2) := by
  induction l with
  | nil => exact Mem.zero
  | cons a l ih => exact (memL l h k).add (j.mul ih)
theorem contZ (l : List ℤ) : Continuous (evZ l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => exact continuous_const.add (continuous_id.mul ih)
theorem contL (l : List (List ℤ)) : Continuous fun p : ℝ × ℝ => evL (l.map (fun r => evZ r p.1)) p.2 := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => exact ((contZ a).comp continuous_fst).add (continuous_snd.mul ih)

/-- the box -/
def IW : ℤ × ℤ := (942419299156577680341141159189528980, 942419299156577680341143159189528980)
def IH : ℤ × ℤ := (1942419299156577680341141159189528980, 1942419299156577680341143159189528980)
def ID : ℤ × ℤ := (4204526622318936837237428782330401619, 4204526622318936839237428782330401619)
def D0 : ℤ := 4204526622318936838237428782330401619
def IS : ℤ × ℤ := (49204835667406821726009447094337453, 49204835667406841726009447094337453)
/-- the combination of F5 and F6 whose curve is steep -/
def GG (w D : ℝ) : ℝ := ((1000000 : ℤ) : ℝ) * F6 w D - ((19387763042 : ℤ) : ℝ) * F5 w D

theorem mem_pt (z : ℤ) : Mem (z, z) ((z : ℝ) / (Qz : ℝ)) := by
  have := Qz_pos.ne'
  constructor <;> rw [div_mul_cancel₀ _ this]
theorem mem_Icc {a b : ℤ} {x : ℝ} (h : x ∈ Set.Icc ((a : ℝ) / (Qz : ℝ)) ((b : ℝ) / (Qz : ℝ))) : Mem (a, b) x :=
  ⟨(div_le_iff₀ Qz_pos).mp h.1, (le_div_iff₀ Qz_pos).mp h.2⟩

theorem GG_side {z : ℤ} {t : ℝ} (k : Mem ID t) :
    Mem (iadd (isub (imul (iint 1000000) (ivL N6 (z, z) (D0, D0))) (imul (iint 19387763042) (ivL N5 (z, z) (D0, D0))))
      (imul (isub ID (D0, D0)) (isub (imul (iint 1000000) (ivD N6 (z, z) (D0, D0) ID)) (imul (iint 19387763042) (ivD N5 (z, z) (D0, D0) ID)))))
      (GG ((z : ℝ) / (Qz : ℝ)) t) := by
  have e : GG ((z : ℝ) / (Qz : ℝ)) t = (((1000000 : ℤ) : ℝ) * F6 ((z : ℝ) / (Qz : ℝ)) ((D0 : ℝ) / (Qz : ℝ)) - ((19387763042 : ℤ) : ℝ) * F5 ((z : ℝ) / (Qz : ℝ)) ((D0 : ℝ) / (Qz : ℝ)))
      + (t - (D0 : ℝ) / (Qz : ℝ)) * (((1000000 : ℤ) : ℝ) * dq N6 ((z : ℝ) / (Qz : ℝ)) ((D0 : ℝ) / (Qz : ℝ)) t
        - ((19387763042 : ℤ) : ℝ) * dq N5 ((z : ℝ) / (Qz : ℝ)) ((D0 : ℝ) / (Qz : ℝ)) t) := by
    unfold GG F5 F6
    rw [dq_eq N6 _ ((D0 : ℝ) / (Qz : ℝ)) t, dq_eq N5 _ ((D0 : ℝ) / (Qz : ℝ)) t]; ring
  rw [e]
  have hz := mem_pt z
  have hd := mem_pt D0
  exact (((Mem.int _).mul (memL N6 hz hd)).sub ((Mem.int _).mul (memL N5 hz hd))).add
    ((k.sub hd).mul (((Mem.int _).mul (memD N6 hz hd k)).sub ((Mem.int _).mul (memD N5 hz hd k))))

theorem sol_wD : ∃ w D : ℝ, Mem IW w ∧ Mem ID D ∧ F5 w D = 0 ∧ F6 w D = 0 := by
  have cF5 : Continuous fun p : ℝ × ℝ => F5 p.1 p.2 := contL N5
  have cF6 : Continuous fun p : ℝ × ℝ => F6 p.1 p.2 := contL N6
  have hQ := Qz_pos
  have wpos : ∀ w, Mem IW w → 0 < w := fun w h => h.pos (by decide +kernel)
  have dpos : ∀ t, Mem ID t → 0 < t := fun w h => h.pos (by decide +kernel)
  obtain ⟨w, hw, t, ht, e1, e2⟩ := exists_common (F := F5) (G := GG) cF5 ((continuous_const.mul cF6).sub (continuous_const.mul cF5))
    (a := (IW.1 : ℝ) / (Qz : ℝ)) (b := (IW.2 : ℝ) / (Qz : ℝ)) (c := (ID.1 : ℝ) / (Qz : ℝ)) (d := (ID.2 : ℝ) / (Qz : ℝ))
    (div_le_div_of_nonneg_right (by exact_mod_cast (by decide +kernel : IW.1 ≤ IW.2)) hQ.le)
    (div_le_div_of_nonneg_right (by exact_mod_cast (by decide +kernel : ID.1 ≤ ID.2)) hQ.le)
    (fun w hw => (memL N5 (mem_Icc hw) (mem_pt ID.1)).pos (by decide +kernel))
    (fun w hw => (memL N5 (mem_Icc hw) (mem_pt ID.2)).negv (by decide +kernel))
    (by
      intro w hw t1 k1 t2 k2 z1 z2
      have hw0 := wpos w (mem_Icc hw)
      have key : ∀ {u v : ℝ}, 0 < u → u < v → F5 w u = 0 → F5 w v = 0 → False := by
        intro u v hu huv h1 h2
        have h3 : F5 w v < F5 w u := mono_lt _ _ (desN5 hw0) (posZ (by decide) (by decide) hw0) u v hu huv (le_of_eq h1)
        linarith
      rcases lt_trichotomy t1 t2 with h | h | h
      · exact (key (dpos _ (mem_Icc k1)) h z1 z2).elim
      · exact h
      · exact (key (dpos _ (mem_Icc k2)) h z2 z1).elim)
    (fun t ht => (GG_side (z := IW.1) (mem_Icc ht)).negv (by decide +kernel))
    (fun t ht => (GG_side (z := IW.2) (mem_Icc ht)).pos (by decide +kernel))
  refine ⟨w, t, mem_Icc hw, mem_Icc ht, e1, ?_⟩
  unfold GG at e2
  rw [e1, mul_zero, sub_zero] at e2
  exact (mul_eq_zero.mp e2).resolve_left (by norm_num)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem F5_id (H D s : ℝ) : (D^2) * F5 (H - 1) D = (H^3*D^4 + H^3*D^2 + 2*H^2*D^5 + 2*H^2*D^3 + H*D^6 - 2*H*D^5 + H*D^4 - 2*H*D^3 - D^6 - 2*D^4) * E1 H D s * (-1) - (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4) * E2 H D s * (-1) := by
  simp only [F5, N5, List.map_cons, List.map_nil, evL, evZ, E1, E2]; push_cast; ring

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
theorem F6_id (H D s : ℝ) : (D ^ 3 * (H * (H + D) ^ 2 - 2 * H * D - D ^ 2)) * F6 (H - 1) D = (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4) ^ 2 * E3 H D s
      - E1 H D s * (c2 H D * ((H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4) * s + (H^5 + 4*H^4*D + 5*H^3*D^2 - 3*H^3*D + 2*H^2*D^3 - 7*H^2*D^2 - 3*H*D^3 + 2*H*D^2 + D^3)) - c1 H D * (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4)) := by
  simp only [F6, N6, List.map_cons, List.map_nil, evL, evZ, E1, E3, c0, c1, c2]; push_cast; ring

/-- EXISTENCE OF THE STATE -/
theorem sol : ∃ H D s : ℝ, Mem IH H ∧ Mem ID D ∧ Mem IS s ∧ E1 H D s = 0 ∧ E2 H D s = 0 ∧ E3 H D s = 0 := by
  obtain ⟨w, D, hw, hD, e5, e6⟩ := sol_wD
  have hH : Mem IH (w + 1) := (hw.add Mem.one).mono (by decide +kernel)
  obtain ⟨H, rfl⟩ : ∃ H, H = w + 1 := ⟨_, rfl⟩
  have eH : w + 1 - 1 = w := by ring
  generalize hHw : w + 1 = H at hH eH
  have pH : 0 < H := hH.pos (by decide +kernel)
  have pD : 0 < D := hD.pos (by decide +kernel)
  have pA : 0 < H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4 := by positivity
  let U := H^5 + 4*H^4*D + 5*H^3*D^2 - 3*H^3*D + 2*H^2*D^3 - 7*H^2*D^2 - 3*H*D^3 + 2*H*D^2 + D^3
  have h1 : 0 ≤ U - ((IS.1 : ℝ) / (Qz : ℝ)) * (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4) := by
    have hs := mem_pt IS.1
    apply Mem.nonneg
    · show Mem _ (H^5 + 4*H^4*D + 5*H^3*D^2 - 3*H^3*D + 2*H^2*D^3 - 7*H^2*D^2 - 3*H*D^3 + 2*H*D^2 + D^3 - ((IS.1 : ℝ) / (Qz : ℝ)) * (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4))
      ivl
    · decide +kernel
  have h2 : 0 ≤ ((IS.2 : ℝ) / (Qz : ℝ)) * (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4) - U := by
    have hs := mem_pt IS.2
    apply Mem.nonneg
    · show Mem _ (((IS.2 : ℝ) / (Qz : ℝ)) * (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4) - (H^5 + 4*H^4*D + 5*H^3*D^2 - 3*H^3*D + 2*H^2*D^3 - 7*H^2*D^2 - 3*H*D^3 + 2*H*D^2 + D^3))
      ivl
    · decide +kernel
  refine ⟨H, D, U / (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4), hH, hD, mem_Icc ⟨?_, ?_⟩, ?_⟩
  · rw [le_div_iff₀ pA]; exact sub_nonneg.mp h1
  · rw [div_le_iff₀ pA]; exact sub_nonneg.mp h2
  have e1 : E1 H D (U / (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4)) = 0 := by
    have : U / (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4) * (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4) = U := div_mul_cancel₀ _ pA.ne'
    have h3 : ∀ s, E1 H D s = s * (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4) - U := by intro s; simp only [E1, U]; ring
    rw [h3, this, sub_self]
  refine ⟨e1, ?_, ?_⟩
  · have h := F5_id H D (U / (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4))
    rw [eH, e5, e1] at h
    have : (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4) * E2 H D (U / (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4)) = 0 := by linear_combination -h
    exact (mul_eq_zero.mp this).resolve_left pA.ne'
  · have h := F6_id H D (U / (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4))
    rw [eH, e6, e1] at h
    have : (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4) ^ 2 * E3 H D (U / (H^2*D^4 + 2*H*D^5 + H*D^4 + D^6 + D^4)) = 0 := by linear_combination -h
    exact (mul_eq_zero.mp this).resolve_left (pow_pos pA 2).ne'

#print axioms sol
end HubN
end PT4
