/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Twenty.Table

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Twenty.Shift: the cyclic shift of the type R20, scaling, and the relation of four consecutive vertices of a polygon.
SOURCE: a longer proof in words that is not in this repository, "Labels and construction" (the shift sigma) and the first paragraph of "Incidences forcing a frame".
NAMES. Index i modulo 4: A = 2, 18, 3, 19; B = 7, 16, 13, 10; C = 8, 17, 12, 9; D = 14, 0, 6, 5; U = 1, 15, 1, 15; V = 11, 4, 11, 4.
HAND PROOF. `quad`: the forms f, g contain a, b, c, d, so these four lie in a space of dimension 3 and d = p a - q b + r c. The forms of facets on ab, bc, cd
give p, q, r > 0.
FIDELITY. The shift is a symmetry of the table only. No symmetry of a configuration is assumed.
-/

namespace PT4
namespace R20
open T21

/-- the cyclic shift of the vertices, and of the facets -/
def sg (v : ℕ) : ℕ := [6, 15, 18, 19, 11, 14, 5, 16, 17, 8, 7, 4, 9, 10, 0, 1, 13, 12, 3, 2].getD v v
def tau (f : ℕ) : ℕ := [26, 19, 25, 21, 24, 23, 17, 15, 14, 16, 27, 20, 18, 22, 10, 0, 2, 13, 3, 4, 5, 12, 6, 11, 1, 9, 7, 8].getD f f
/-- the shift of an index 0, .., 3 -/
def s4 (i : ℕ) : ℕ := [1, 2, 3, 0].getD i i
/-- the shifted configuration -/
def ys (y : ℕ → E5) : ℕ → E5 := fun v => y (sg v)
/-- y is a configuration with the table R20 -/
def RR (y : ℕ → E5) : Prop := ∃ h, Re Tab20 20 F20 y h

theorem shiftOk : ((List.range 28).all fun f => (List.range 20).all fun v =>
    decide (tau f < 28) && decide (sg v < 20) && ((Tab20.getD (tau f) []).contains (sg v) == (Tab20.getD f []).contains v)) = true := by decide +kernel

theorem shR {x h : ℕ → E5} (R : Re Tab20 20 F20 x h) : Re Tab20 20 F20 (ys x) (fun f => h (tau f)) := by
  intro f hf v hv
  have hc := shiftOk
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  obtain ⟨⟨h1, h2⟩, h3⟩ := hc f (List.mem_range.mp hf) v hv
  have k := R (tau f) (List.mem_range.mpr h1) (sg v) h2
  rw [h3] at k
  exact k

theorem RR.sh {y : ℕ → E5} (R : RR y) : RR (ys y) := by
  obtain ⟨h, R⟩ := R
  exact ⟨_, shR R⟩

theorem rescale {x : ℕ → E5} (R : RR x) {c : ℕ → ℝ} (hc : ∀ v, 0 < c v) : RR (fun v => c v • x v) := by
  obtain ⟨h, R⟩ := R
  refine ⟨h, fun f hf v hv => ?_⟩
  obtain ⟨k1, k2⟩ := R f hf v hv
  show 0 ≤ h f ⬝ᵥ (c v • x v) ∧ (h f ⬝ᵥ (c v • x v) = 0 ↔ _)
  rw [dotProduct_smul, smul_eq_mul]
  refine ⟨mul_nonneg (hc v).le k1, ?_⟩
  rw [mul_eq_zero, or_iff_right (hc v).ne']
  exact k2

theorem sg4 (v : ℕ) : sg (sg (sg (sg v))) = v := by
  by_cases h : v < 20
  · interval_cases v <;> rfl
  · have e : sg v = v := List.getD_eq_default _ _ (by simpa using not_lt.mp h)
    rw [e, e, e, e]

theorem s44 (i : ℕ) : s4 (s4 (s4 (s4 i))) = i := by
  by_cases h : i < 4
  · interval_cases i <;> rfl
  · have e : s4 i = i := List.getD_eq_default _ _ (by simpa using not_lt.mp h)
    rw [e, e, e, e]

theorem ys4 (y : ℕ → E5) : ys (ys (ys (ys y))) = y := funext fun v => congrArg y (sg4 v)

/-! ## Linear relations -/
theorem cmp3 {a b c : E5} (hi : LinearIndependent ℝ ![a, b, c]) {p q r : ℝ} (e : p • a + q • b + r • c = 0) : p = 0 ∧ q = 0 ∧ r = 0 := by
  rw [Fintype.linearIndependent_iff] at hi
  have k := hi ![p, q, r] (by rw [Fin.sum_univ_three]; exact e)
  exact ⟨k 0, k 1, k 2⟩

theorem cmp4 {a b c d : E5} (hi : LinearIndependent ℝ ![a, b, c, d]) {p q r s : ℝ} (e : p • a + q • b + r • c + s • d = 0) : p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0 := by
  rw [Fintype.linearIndependent_iff] at hi
  have k := hi ![p, q, r, s] (by rw [Fin.sum_univ_four]; exact e)
  exact ⟨k 0, k 1, k 2, k 3⟩

theorem cmp5 {a b c d f : E5} (hi : LinearIndependent ℝ ![a, b, c, d, f]) {p q r s t : ℝ} (e : p • a + q • b + r • c + s • d + t • f = 0) :
    p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0 ∧ t = 0 := by
  rw [Fintype.linearIndependent_iff] at hi
  have k := hi ![p, q, r, s, t] (by rw [Fin.sum_univ_five]; exact e)
  exact ⟨k 0, k 1, k 2, k 3, k 4⟩

/-- the table conditions of `quad` -/
def qchk (a b c d f g e1 e2 e3 u u2 : ℕ) : Bool :=
  ((inc f a && inc f b && inc f c && inc f d) && (inc g a && inc g b && inc g c && inc g d)) &&
  ((inc e1 a && inc e1 b && ofc e1 c && ofc e1 d) && (inc e2 b && inc e2 c && ofc e2 a && ofc e2 d)) &&
  ((inc e3 c && inc e3 d && ofc e3 a && ofc e3 b) && (ofc f u && inc g u && ofc g u2))

/-- four consecutive vertices of a 2-face -/
theorem quad {x h : ℕ → E5} (R : Re Tab20 20 F20 x h) (a b c d f g e1 e2 e3 u u2 : ℕ) (e : qchk a b c d f g e1 e2 e3 u u2 = true) :
    ∃ p q r : ℝ, 0 < p ∧ 0 < q ∧ 0 < r ∧ x d = p • x a - q • x b + r • x c := by
  simp only [qchk, Bool.and_eq_true] at e
  obtain ⟨⟨⟨⟨⟨⟨fa, fb⟩, fc⟩, fd⟩, ⟨⟨ga, gb⟩, gc⟩, gd⟩, ⟨⟨⟨ea, eb⟩, ec⟩, ed⟩, ⟨⟨ib, ic⟩, ia⟩, id'⟩, ⟨⟨⟨jc, jd⟩, ja⟩, jb⟩, ⟨fu, gu⟩, gu2⟩ := e
  have hc : x c ≠ 0 := Z.ne_of_dot (pq R e1 c ec)
  have hi : LinearIndependent ℝ ![x a, x b, x c] :=
    Z.li3 (p := h e2) (q := h e3) (pq R e2 a ia).ne' (zq R e2 b ib) (zq R e2 c ic) (pq R e3 b jb).ne' (zq R e3 c jc) hc
  have hf : LinearIndependent ℝ ![h f, h g] := by
    refine Z.li2 (p := x u) ?_ ?_ (Z.ne_of_dot' (pq R g u2 gu2))
    · rw [dotProduct_comm]; exact (pq R f u fu).ne'
    · rw [dotProduct_comm]; exact zq R g u gu
  obtain ⟨p, q, r, k⟩ := Z.in_plane hi hf (zq R f a fa) (zq R f b fb) (zq R f c fc) (zq R f d fd) (zq R g a ga) (zq R g b gb) (zq R g c gc) (zq R g d gd)
  have val : ∀ y : E5, y ⬝ᵥ x d = p * (y ⬝ᵥ x a) + q * (y ⬝ᵥ x b) + r * (y ⬝ᵥ x c) := by
    intro y; rw [k, dotProduct_add, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_smul]; rfl
  have k1 := val (h e1)
  have k2 := val (h e2)
  have k3 := val (h e3)
  rw [zq R e1 a ea, zq R e1 b eb, mul_zero, mul_zero, zero_add, zero_add] at k1
  rw [zq R e2 b ib, zq R e2 c ic, mul_zero, mul_zero, add_zero, add_zero] at k2
  rw [zq R e3 c jc, zq R e3 d jd, mul_zero, add_zero] at k3
  have hr : 0 < r := Z.pl (k1 ▸ pq R e1 d ed) (pq R e1 c ec)
  have hp : 0 < p := Z.pl (k2 ▸ pq R e2 d id') (pq R e2 a ia)
  have hq : q < 0 := by
    by_contra h0
    have a1 := mul_nonneg (not_lt.mp h0) (pq R e3 b jb).le
    have a2 := mul_pos hp (pq R e3 a ja)
    linarith
  exact ⟨p, -q, r, hp, by linarith, hr, by rw [neg_smul, sub_neg_eq_add]; exact k⟩

theorem getD_pos : ∀ (L : List ℝ) (_ : ∀ c ∈ L, 0 < c) (v : ℕ), 0 < L.getD v 1
  | [], _, v => by simp
  | c :: L, h, 0 => by simpa using h c (by simp)
  | c :: L, h, v + 1 => by simpa using getD_pos L (fun d hd => h d (List.mem_cons_of_mem _ hd)) v

theorem frame {a b c d f a' b' c' d' f' : E5} (hi : LinearIndependent ℝ ![a, b, c, d, f]) (hi' : LinearIndependent ℝ ![a', b', c', d', f']) :
    ∃ e : E5 ≃ₗ[ℝ] E5, e a = a' ∧ e b = b' ∧ e c = c' ∧ e d = d' ∧ e f = f' := by
  obtain ⟨g, hg⟩ := Z.exists_frame hi
  obtain ⟨g', hg'⟩ := Z.exists_frame hi'
  have k : ∀ i : Fin 5, g (Pi.single i 1) = ![a, b, c, d, f] i ∧ g' (Pi.single i 1) = ![a', b', c', d', f'] i := by
    intro i
    rw [hg, hg']
    fin_cases i <;> simp [Pi.single_apply]
  have k2 : ∀ i : Fin 5, (g.symm.trans g') (![a, b, c, d, f] i) = ![a', b', c', d', f'] i := by
    intro i
    rw [← (k i).1, ← (k i).2, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  exact ⟨g.symm.trans g', k2 0, k2 1, k2 2, k2 3, k2 4⟩

end R20
end PT4
