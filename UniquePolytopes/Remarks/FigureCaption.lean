/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.AcnodeArc
public import UniquePolytopes.Remarks.FigureFrame

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Figure 12.3: the arc, and the whole caption in one theorem.

HAND PROOF. By `figure_12_1` (module `AcnodeArc`) the points of the cubic in the frame are 0 and the points `arc m`, `14/27 < m < m_1`, where `arc m = (ξ, mξ)` with `ξ > 9/34`. So 0 is not one of the
points `arc m`, and the other real points are exactly the points `arc m`. The map `arc` is continuous, and `(ξ,ζ) ↦ ζ/ξ` is a continuous inverse, since `ξ > 0`. So the set of the other real points is
homeomorphic to an open interval: it is one arc. Let `(ξ,ζ)` be on it, and take `η` from (12.3), that is `10(9-4ξ)η = 10ξζ - 3ξ - 9ζ`. In the frame, with `ξ, ζ > 0`, this gives `-1/4 < η < 3/4`. The
first coordinate of `s_2*` is `-7/4 + η`, so it is between -2 and -1, the ends of the edge of `s_2`. That `w_1` is not positive at both cells follows from `ξ > 9/34` and from the third clause.
The open set `ξ < 9/34` in the open frame has only the point 0 of the cubic, so 0 is isolated. The other clauses are `figure_12_1_frame` (module `FigureFrame`).

FIDELITY. Printed (caption of Figure 12.3): "The real points of the cubic (12.5) in the frame $-1/10<\xi<9/10$, $-2/5<\zeta<3/5$. Here $\xi,\eta,\zeta$ are the shifts of $s_1^*,s_2^*,s_3^*$ from
$s_1,s_2,s_3$, and $\eta$ follows from (12.3); in the frame $s_1^*$ and $s_3^*$ are inside their grid edges. In Lemma 12.3, $w_1$ is positive at the cells $(-3,1)$ and
$(4,1)$, and these two conditions together give $\xi<9/34$ (grey). There the cubic has only the point $0$, an isolated point of the curve. So $\xi=\eta=\zeta=0$, that is, $s_\nu^*=s_\nu$, as
the lemma asserts. The other real points in the frame form one arc (thick). On it $s_2^*$ is inside its grid edge too, but $w_1$ is not positive at both cells."
Lean (`figure_12_1_arc`): the set of the points of the cubic in the frame other than 0 is homeomorphic to the open interval from 0 to 1; for each point of this set and each `η` with (12.3), the
first coordinate `-7/4 + η` of `s_2*` is strictly between -2 and -1. The two sentences "The other real points ... form one arc. On it $s_2^*$ is inside its grid edge too". "Arc" is read as "homeomorphic to
an interval"; the interval is open, because the frame is open.
Lean (`figure_12_1_caption`): the whole caption, clause by clause: (1) a point is in the frame if and only if `s_1*` and `s_3*` are inside their edges, with first coordinates `1/10 + ξ` between 0 and 1 and
`7/5 + ζ` between 1 and 2; (2) in the frame (12.3) has exactly one solution `η`; (3) in the frame, on the cubic or not, `w_1` with value 0 at `s_1*, s_4, s_5` and positive at both cells gives `ξ < 9/34`
(the zeros at `s_2*`, `s_3*` are not needed, so Lean asks for less); (4) the only point of the cubic in the frame with `ξ < 9/34` is 0; (5) 0 is an isolated point of the set of all real points of
the cubic; (6) with (12.3) also `η = 0`; (7) the arc; (8) on it `s_2*` is inside its edge, and no `w_1` that is 0 at `s_1*, s_2*, s_3*, s_4, s_5` is positive at both cells.
In `edgeH w k l t` the point has the first coordinate `k + t` in the row `l`; the parameters are `1/10 + ξ`, `1/4 + η`, `2/5 + ζ` for `s_1*, s_2*, s_3*`. As printed.

Fidelity (verdict of a reader who did not write the file): `figure_12_1_caption` SAME, compared with the whole caption. `figure_12_1_arc` SAME for its two clauses, and WEAKER than the whole caption. Neither theorem
proves that the conditions on `w_1` and `w_2` give (12.3) and (12.5): the caption only cites these equations, and this step is Lemma 12.3.
-/

namespace UniquePolytopes.Text
open PL.U3

/-- the real points of the cubic (12.5) in the frame of Figure 12.3, without the point `0` -/
def otherPoints : Set (ℝ × ℝ) := {p | InFrame p ∧ cubic p.1 p.2 = 0 ∧ p ≠ (0, 0)}

theorem otherPoints_eq : otherPoints = arc '' Set.Ioo (14 / 27) mEnd := by
  obtain ⟨h, -, -, -, h5, -⟩ := figure_12_1
  ext p
  have hp := Set.ext_iff.1 h p
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff] at hp
  simp only [otherPoints, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨a, b, c⟩
    exact (hp.1 ⟨a, b⟩).resolve_left c
  · intro a
    refine ⟨(hp.2 (Or.inr a)).1, (hp.2 (Or.inr a)).2, ?_⟩
    rintro rfl
    have := h5 _ a
    norm_num at this

theorem arc_slope {m : ℝ} (h : 14 / 27 < m) : (arc m).2 / (arc m).1 = m := by
  have h0 : 0 < m := by linarith
  have h2 : 0 < 2 + 15 * m := by linarith
  have n : 0 < 28 - 36 * m + 135 * m ^ 2 := by nlinarith [sq_nonneg (m - 2 / 15)]
  have h1 : 0 < (arc m).1 := div_pos n (by positivity)
  rw [div_eq_iff h1.ne']
  simp only [arc]; field_simp

/-- the arc, with its slope parameter -/
noncomputable def arcHomeo : Set.Ioo (14 / 27 : ℝ) mEnd ≃ₜ otherPoints where
  toFun m := ⟨arc m, otherPoints_eq ▸ Set.mem_image_of_mem arc m.2⟩
  invFun p := ⟨p.1.2 / p.1.1, by
    have h := otherPoints_eq.subset p.2
    obtain ⟨m, hm, e⟩ := h
    rw [← e, arc_slope hm.1]; exact hm⟩
  left_inv m := Subtype.ext (arc_slope m.2.1)
  right_inv p := by
    have h := otherPoints_eq.subset p.2
    obtain ⟨m, hm, e⟩ := h
    apply Subtype.ext
    change arc (p.1.2 / p.1.1) = p.1
    rw [← e, arc_slope hm.1]
  continuous_toFun := (continuousOn_iff_continuous_domRestrict.1 figure_12_1.2.2.2.1).subtype_mk _
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_) _
    have h := otherPoints_eq.subset p.2
    have := figure_12_1.2.2.2.2.1 _ h
    intro h0; rw [h0] at this; norm_num at this

/-- an open interval is homeomorphic to the open interval from 0 to 1 -/
theorem ioo_homeo {a b : ℝ} (h : a < b) : Nonempty (Set.Ioo a b ≃ₜ Set.Ioo (0 : ℝ) 1) := by
  have k : 0 < b - a := by linarith
  refine ⟨((affineHomeomorph (b - a) a k.ne').subtype (p := fun x => x ∈ Set.Ioo (0 : ℝ) 1) (q := fun x => x ∈ Set.Ioo a b) fun x => ?_).symm⟩
  simp only [affineHomeomorph_apply, Set.mem_Ioo]
  constructor
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith
  · rintro ⟨h1, h2⟩; constructor <;> nlinarith

/-- Figure 12.3: the other real points in the frame form one arc, and on it `s₂*` is inside its grid edge. -/
theorem figure_12_1_arc :
    Nonempty ({p : ℝ × ℝ | InFrame p ∧ cubic p.1 p.2 = 0 ∧ p ≠ (0, 0)} ≃ₜ Set.Ioo (0 : ℝ) 1) ∧
    ∀ ξ η ζ : ℝ, InFrame (ξ, ζ) → cubic ξ ζ = 0 → (ξ, ζ) ≠ (0, 0) → 3 * (ξ + 30 * η + 3 * ζ) = 10 * ξ * (4 * η + ζ) →
      -2 < -7 / 4 + η ∧ -7 / 4 + η < -1 := by
  constructor
  · obtain ⟨g⟩ := ioo_homeo mEnd_gt
    exact ⟨arcHomeo.symm.trans g⟩
  · intro ξ η ζ h1 h2 h3 h4
    have h : (ξ, ζ) ∈ arc '' Set.Ioo (14 / 27) mEnd := by rw [← otherPoints_eq]; exact ⟨h1, h2, h3⟩
    obtain ⟨-, ⟨a, b⟩, -⟩ := figure_12_1.2.2.2.2.2 ξ η ζ h h4
    constructor <;> linarith

/-- Figure 12.3: the whole caption. -/
theorem figure_12_1_caption :
    (∀ ξ ζ : ℝ, InFrame (ξ, ζ) ↔ (0 < 1 / 10 + ξ ∧ 1 / 10 + ξ < 1) ∧ (1 < 7 / 5 + ζ ∧ 7 / 5 + ζ < 2)) ∧
    (∀ ξ ζ : ℝ, InFrame (ξ, ζ) → ∃! η : ℝ, 3 * (ξ + 30 * η + 3 * ζ) = 10 * ξ * (4 * η + ζ)) ∧
    (∀ ξ ζ : ℝ, InFrame (ξ, ζ) → ∀ w : ℝ → ℝ → ℝ, FF w → edgeH w (sK 0) (sL 0) (1 / 10 + ξ) = 0 →
      edgeH w (sK 3) (sL 3) (sT 3) = 0 → edgeH w (sK 4) (sL 4) (sT 4) = 0 → 0 < w (-3) 1 → 0 < w 4 1 → ξ < 9 / 34) ∧
    {p : ℝ × ℝ | InFrame p ∧ p.1 < 9 / 34 ∧ cubic p.1 p.2 = 0} = {(0, 0)} ∧
    (∃ U : Set (ℝ × ℝ), IsOpen U ∧ U ∩ {p : ℝ × ℝ | cubic p.1 p.2 = 0} = {(0, 0)}) ∧
    (∀ ξ η ζ : ℝ, InFrame (ξ, ζ) → ξ < 9 / 34 → cubic ξ ζ = 0 → 3 * (ξ + 30 * η + 3 * ζ) = 10 * ξ * (4 * η + ζ) → ξ = 0 ∧ η = 0 ∧ ζ = 0) ∧
    Nonempty ({p : ℝ × ℝ | InFrame p ∧ cubic p.1 p.2 = 0 ∧ p ≠ (0, 0)} ≃ₜ Set.Ioo (0 : ℝ) 1) ∧
    ∀ ξ η ζ : ℝ, InFrame (ξ, ζ) → cubic ξ ζ = 0 → (ξ, ζ) ≠ (0, 0) → 3 * (ξ + 30 * η + 3 * ζ) = 10 * ξ * (4 * η + ζ) →
      (-2 < -7 / 4 + η ∧ -7 / 4 + η < -1) ∧
      ∀ w : ℝ → ℝ → ℝ, FF w → edgeH w (sK 0) (sL 0) (1 / 10 + ξ) = 0 → edgeH w (sK 1) (sL 1) (1 / 4 + η) = 0 → edgeH w (sK 2) (sL 2) (2 / 5 + ζ) = 0 →
        edgeH w (sK 3) (sL 3) (sT 3) = 0 → edgeH w (sK 4) (sL 4) (sT 4) = 0 → ¬ (0 < w (-3) 1 ∧ 0 < w 4 1) := by
  obtain ⟨f1, f2, f3, f4⟩ := figure_12_1_frame
  have grey : ∀ ξ η ζ : ℝ, InFrame (ξ, ζ) → ξ < 9 / 34 → cubic ξ ζ = 0 → 3 * (ξ + 30 * η + 3 * ζ) = 10 * ξ * (4 * η + ζ) → ξ = 0 ∧ η = 0 ∧ ζ = 0 :=
    fun ξ η ζ h h' hc he => f4 ξ η ζ h.1 h' h.2.2.1 h.2.2.2 hc he
  have only : {p : ℝ × ℝ | InFrame p ∧ p.1 < 9 / 34 ∧ cubic p.1 p.2 = 0} = {(0, 0)} := by
    ext ⟨ξ, ζ⟩
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h, h', hc⟩
      obtain ⟨η, he, -⟩ := f2 ξ ζ h.1 h.2.1 h.2.2.1 h.2.2.2
      obtain ⟨a, -, b⟩ := grey ξ η ζ h h' hc he
      rw [a, b]
    · intro h
      obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ h
      norm_num [InFrame, cubic]
  refine ⟨fun ξ ζ => ?_, fun ξ ζ h => f2 ξ ζ h.1 h.2.1 h.2.2.1 h.2.2.2, fun ξ ζ h => f3 ξ ζ h.1 h.2.1 h.2.2.1 h.2.2.2, only, ?_, grey, figure_12_1_arc.1, ?_⟩
  · simp only [InFrame]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · refine ⟨{p | InFrame p ∧ p.1 < 9 / 34}, ?_, ?_⟩
    · have e : {p : ℝ × ℝ | InFrame p ∧ p.1 < 9 / 34} = Set.Ioo (-1 / 10) (9 / 10) ×ˢ Set.Ioo (-2 / 5) (3 / 5) ∩ {p | p.1 < 9 / 34} := by
        ext p; simp only [InFrame, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioo]; tauto
      rw [e]
      exact (isOpen_Ioo.prod isOpen_Ioo).inter (isOpen_lt continuous_fst continuous_const)
    · rw [← only]; ext p; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_assoc]
  · intro ξ η ζ h1 h2 h3 h4
    refine ⟨figure_12_1_arc.2 ξ η ζ h1 h2 h3 h4, ?_⟩
    have h : (ξ, ζ) ∈ arc '' Set.Ioo (14 / 27) mEnd := by rw [← otherPoints_eq]; exact ⟨h1, h2, h3⟩
    exact (figure_12_1.2.2.2.2.2 ξ η ζ h h4).2.2.2

end UniquePolytopes.Text
#print axioms UniquePolytopes.Text.figure_12_1_arc
#print axioms UniquePolytopes.Text.figure_12_1_caption
