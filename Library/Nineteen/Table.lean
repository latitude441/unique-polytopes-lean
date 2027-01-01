/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwentyOne.Model
public import Library.Hub.NMain

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Nineteen.Table: the table R19 (19 vertices, 26 facets), its signs, four consecutive vertices of a 2-face, five independent vertices, scaling and linear change.
SOURCE: a longer proof in words that is not in this repository, the table. Same steps as Library.Twenty.Table and Library.Twenty.Shift.
HAND PROOF. `quad`: the forms f, g contain a, b, c, d, so these four lie in a space of dimension 3 and d = p a - q b + r c. The forms of facets on ab, bc, cd
give p, q, r > 0. `indep5`: the forms 12, 13, 15, 14, 0 are triangular on the vertices 0, 10, 8, 7, 16.
FIDELITY. Statements on one configuration of vectors in R^5 with the table R19: h_f(x_v) >= 0, and = 0 exactly when v is in the facet f.
-/

namespace PT4
namespace R19
open T21

/-- the facets of R19 -/
def Tab19 : List (List Nat) := [[0, 2, 3, 4, 5], [0, 3, 4, 7, 8], [1, 2, 3, 8, 11], [0, 2, 3, 10, 11], [0, 4, 5, 10, 11], [1, 3, 6, 8, 12], [3, 4, 6, 8, 12, 14], [1, 2, 3, 4, 5, 9, 15], [1, 2, 6, 7, 10, 12, 15], [0, 2, 5, 9, 14, 15], [0, 2, 10, 14, 15], [1, 3, 4, 9, 12, 14, 15], [1, 2, 6, 7, 8, 10, 16], [0, 3, 7, 8, 11, 16], [2, 8, 10, 11, 16], [0, 4, 7, 11, 13, 16], [7, 10, 12, 13, 15, 16], [4, 6, 8, 9, 14, 17], [0, 5, 9, 10, 14, 17], [6, 7, 12, 13, 14, 17], [4, 5, 7, 8, 9, 13, 18], [4, 5, 11, 13, 16, 18], [5, 9, 10, 11, 17, 18], [6, 7, 8, 9, 13, 17, 18], [10, 11, 14, 15, 16, 17, 18], [12, 13, 14, 15, 16, 17, 18]]
/-- the numbers of the facets -/
def F19 : List Nat := List.range 26

/-- incidence of facet f and vertex v, and its negation, as Booleans -/
def inc (f v : ℕ) : Bool := decide (f < 26) && decide (v < 19) && (Tab19.getD f []).contains v
def ofc (f v : ℕ) : Bool := decide (f < 26) && decide (v < 19) && !(Tab19.getD f []).contains v

section
variable {x h : ℕ → E5}

theorem zq (R : Re Tab19 19 F19 x h) (f v : ℕ) (i : inc f v = true) : h f ⬝ᵥ x v = 0 := by
  simp only [inc, Bool.and_eq_true, decide_eq_true_eq] at i
  exact (R f (List.mem_range.mpr i.1.1) v i.1.2).2.mpr i.2

theorem pq (R : Re Tab19 19 F19 x h) (f v : ℕ) (i : ofc f v = true) : 0 < h f ⬝ᵥ x v := by
  simp only [ofc, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at i
  have k := R f (List.mem_range.mpr i.1.1) v i.1.2
  refine lt_of_le_of_ne k.1 fun h0 => ?_
  have k2 := k.2.mp h0.symm
  rw [i.2] at k2
  exact Bool.false_ne_true k2

theorem indep5 (R : Re Tab19 19 F19 x h) : LinearIndependent ℝ ![x 0, x 10, x 8, x 7, x 16] := by
  refine Z.tri _ ![h 12, h 13, h 15, h 14, h 0] (fun i => ?_) (fun i j hij => ?_)
  · fin_cases i
    · exact (pq R 12 0 rfl).ne'
    · exact (pq R 13 10 rfl).ne'
    · exact (pq R 15 8 rfl).ne'
    · exact (pq R 14 7 rfl).ne'
    · exact (pq R 0 16 rfl).ne'
  · fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact zq R 12 _ rfl
      | exact zq R 13 _ rfl
      | exact zq R 15 _ rfl
      | exact zq R 14 _ rfl

theorem rescale (R : Re Tab19 19 F19 x h) {c : ℕ → ℝ} (hc : ∀ v, 0 < c v) : Re Tab19 19 F19 (fun v => c v • x v) h := by
  refine fun f hf v hv => ?_
  obtain ⟨k1, k2⟩ := R f hf v hv
  show 0 ≤ h f ⬝ᵥ (c v • x v) ∧ (h f ⬝ᵥ (c v • x v) = 0 ↔ _)
  rw [dotProduct_smul, smul_eq_mul]
  refine ⟨mul_nonneg (hc v).le k1, ?_⟩
  rw [mul_eq_zero, or_iff_right (hc v).ne']
  exact k2

/-- a linear change of the points and the forms -/
theorem change (R : Re Tab19 19 F19 x h) (e : E5 ≃ₗ[ℝ] E5) : ∃ h', Re Tab19 19 F19 (fun v => e (x v)) h' := by
  refine ⟨fun f i => h f ⬝ᵥ e.symm (fun j => if i = j then 1 else 0), fun f hf v hv => ?_⟩
  have h2 : (fun i => h f ⬝ᵥ e.symm (fun j => if i = j then 1 else 0)) ⬝ᵥ e (x v) = h f ⬝ᵥ x v := by
    have h1 := LinearMap.pi_apply_eq_sum_univ ((HubN.dl (h f)).comp e.symm.toLinearMap) (e (x v))
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, smul_eq_mul, HubN.dl_apply] at h1
    rw [h1]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  show 0 ≤ _ ⬝ᵥ e (x v) ∧ (_ ⬝ᵥ e (x v) = 0 ↔ _)
  rw [h2]
  exact R f hf v hv
end

theorem cmp4 {a b c d : E5} (hi : LinearIndependent ℝ ![a, b, c, d]) {p q r s : ℝ} (e : p • a + q • b + r • c + s • d = 0) : p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0 := by
  rw [Fintype.linearIndependent_iff] at hi
  have k := hi ![p, q, r, s] (by rw [Fin.sum_univ_four]; exact e)
  exact ⟨k 0, k 1, k 2, k 3⟩

/-- the table conditions of `quad` -/
def qchk (a b c d f g e1 e2 e3 u u2 : ℕ) : Bool :=
  ((inc f a && inc f b && inc f c && inc f d) && (inc g a && inc g b && inc g c && inc g d)) &&
  ((inc e1 a && inc e1 b && ofc e1 c && ofc e1 d) && (inc e2 b && inc e2 c && ofc e2 a && ofc e2 d)) &&
  ((inc e3 c && inc e3 d && ofc e3 a && ofc e3 b) && (ofc f u && inc g u && ofc g u2))

/-- four consecutive vertices of a 2-face -/
theorem quad {x h : ℕ → E5} (R : Re Tab19 19 F19 x h) (a b c d f g e1 e2 e3 u u2 : ℕ) (e : qchk a b c d f g e1 e2 e3 u u2 = true) :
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

end R19
end PT4
