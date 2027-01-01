/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Solution
public import UniquePolytopes.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The flag count of P(a,b), exactly

HAND PROOF. Write `S = f_03 - 4 f_3`, the sum of `|V(F)| - 4` over all facets `F`. Proposition 12.7 of the paper gives `f_0` exactly, and it gives an upper bound for `S`, so a lower bound for
`4 (f_0 + f_3) - f_03 = 4 f_0 - S`. It remains to show that `S` is at least this bound. (1) Each facet of a 4-polytope has at least 4 vertices, so no term is negative. (2) A facet at an open cell of the grid has the two sides of the column, the two sides of the
row and the caps with this cell in the rim. So its excess is the number of these caps, and the sum of these excesses is the sum of the numbers of rim cells of the caps, because rim cells are open. Each cap of the completion has at least 6 rim cells,
the three level caps have 4 more each, and four of the six caps of each gadget have 4 rim cells: this gives `6 |C_0| + 12 + 16 ab`. (3) The `7ab` marked facets have five vertices each, excess 1. They are different from each other and from the facets
at the cells, because each contains a cap without rim cells or two caps that no cell has. The sum of (2) and (3) is the upper bound of the paper.
So `4 (f_0 + f_3) - f_03 = ab - 102 a - 84 b - 1190 = (a - 84)(b - 102) - 9758`.
Each integer occurs: for `a = 85` the value is `b - 9860`, and for `a = 83` it is `-b - 9656`. For `z >= -9860` take `a = 85`, `b = z + 9860`; for `z < -9860` take `a = 83`, `b = -z - 9656`.

PRINTED TEXT.
Proposition 12.7:
(a) For $P(a,b)$ we have $f_0=6ab+102a+84b+1201$ and
$$4(f_0+f_3)-f_{03}=ab-102a-84b-1190=(a-84)(b-102)-9758 .$$
(b) For each integer $z$ there is a projectively unique $4$-polytope that is not a pyramid, has a realization over $\mathbb{Q}$ and has $4(f_0+f_3)-f_{03}=z$.

STATEMENTS.
* `flag_exact` : the equation `4 (f_0 + f_3) - f_03 = ab - 102a - 84b - 1190` for all natural numbers `a`, `b` (0 allowed) and each `P` that is `P(a,b)`. The facets are the sets of the names of the vertices of a facet, and `f_03` counts the pairs of a facet and a vertex on it.
* `every_integer` : for each integer `z` there is a projectively unique 4-polytope that is not a pyramid and has `4 (f_0 + f_3) - f_03 = z`. The definitions are those of `UniquePolytopes.Challenge`.

Fidelity. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the printed statement.
* `flag_exact` : has the second equation of part (a), also for `a = 0` and `b = 0`; WEAKER than part (a), because the formula for `f_0` is not in it. That formula is `UniquePolytopes.prop_acncount`.
* `every_integer` : WEAKER than part (b), because the realization over the rational numbers is not in it; `every_integer_rational` has it. STRONGER than Theorem 1.5 (a).
-/

namespace UniquePolytopes.Strength

open PT4.Red (T)
open PT4.Arith PT4.Acn

section
noncomputable section

abbrev Nms (a b : ℕ) := Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅
abbrev Cps (a b : ℕ) := Kap (Gi a b) (17 * a + 1) (14 * b + 1) ∅
abbrev Hst (a b : ℕ) := {c : Ix0 // c.Ok (17 * a + 1) (14 * b + 1) (∅ : Finset ℝ).card}
abbrev Cel (a b : ℕ) := ZMod (nn (17 * a + 1) ∅) × ZMod (mm (14 * b + 1))

/-! ### 1. A lower count of incidences -/

/-- Different labels give different sets with the property `P`, and each set with the property has at least four elements. Then the extra elements of the labelled sets add up. -/
theorem incidence_ge {V L : Type} [Finite V] [Fintype L] (P : Set V → Prop) (four : ∀ Z, P Z → 4 ≤ Z.ncard) (face : L → {Z : Set V // P Z})
    (inj : Function.Injective face) (weight : L → ℕ) (big : ∀ l, 4 + weight l ≤ (face l).1.ncard) :
    4 * Nat.card {Z : Set V // P Z} + ∑ l, weight l ≤ Nat.card {p : {Z : Set V // P Z} × V // p.2 ∈ p.1.1} := by
  classical
  let : Fintype {Z : Set V // P Z} := Fintype.ofFinite _
  have count : Nat.card {p : {Z : Set V // P Z} × V // p.2 ∈ p.1.1} = ∑ F : {Z : Set V // P Z}, F.val.ncard := by
    rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun (F : {Z : Set V // P Z}) (v : V) => v ∈ F.val), Nat.card_sigma]
    rfl
  have h1 : ∑ l, weight l ≤ ∑ F : {Z : Set V // P Z}, (F.val.ncard - 4) := by
    calc ∑ l, weight l ≤ ∑ l, ((face l).1.ncard - 4) := Finset.sum_le_sum fun l _ => by have := big l; omega
      _ = ∑ F ∈ Finset.univ.map ⟨face, inj⟩, (F.val.ncard - 4) := by rw [Finset.sum_map]; rfl
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h2 : ∑ F : {Z : Set V // P Z}, F.val.ncard = ∑ F : {Z : Set V // P Z}, (4 + (F.val.ncard - 4)) :=
    Finset.sum_congr rfl fun F _ => by have := four F.1 F.2; omega
  rw [count, h2, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card, mul_comm]
  exact Nat.add_le_add_left h1 _

/-- a facet of a 4-polytope has at least four vertices -/
theorem four_le {ι : Type} [Finite ι] (v : ι → Fin 4 → ℝ) (hv : PU6.IsPolytope v) (Z : Set ι) (hZ : PT4Fin.IsFacet v Z) : 4 ≤ Z.ncard := by
  classical
  let : Fintype ι := Fintype.ofFinite _
  have h := ((PT4Fin.isFacet_iff v hv Z).1 hZ).2
  have : Fintype (PT4Fin.hom v '' Z) := Fintype.ofFinite _
  have h1 := finrank_span_le_card (R := ℝ) (PT4Fin.hom v '' Z)
  rw [h, ← Set.ncard_eq_toFinset_card'] at h1
  exact h1.trans (Set.ncard_image_le (Set.toFinite _))

/-! ### 2. The rims have at least the listed cells -/

theorem list_ge {n m : ℕ} [NeZero n] [NeZero m] (S : Set (ZMod n × ZMod m)) (L : List (ℤ × ℤ)) (hL : L.Nodup) (i j : ℤ)
    (h : ∀ y ∈ L, ∃ t r : ℕ, (t : ℤ) = i + y.1 ∧ (r : ℤ) = j + y.2 ∧ t < n ∧ r < m ∧ ((t : ZMod n), (r : ZMod m)) ∈ S) : L.length ≤ S.ncard := by
  classical
  choose t r h1 h2 h3 h4 h5 using h
  let f : {y // y ∈ L.toFinset} → ZMod n × ZMod m := fun y => ((t y.1 (List.mem_toFinset.1 y.2) : ZMod n), (r y.1 (List.mem_toFinset.1 y.2) : ZMod m))
  have hf : Function.Injective f := by
    rintro ⟨y, hy⟩ ⟨y', hy'⟩ e
    have hy1 := List.mem_toFinset.1 hy
    have hy1' := List.mem_toFinset.1 hy'
    have e1 : t y hy1 = t y' hy1' := by
      have := congrArg (fun p : ZMod n × ZMod m => p.1.val) e
      simpa only [f, ZMod.val_natCast_of_lt (h3 _ _)] using this
    have e2 : r y hy1 = r y' hy1' := by
      have := congrArg (fun p : ZMod n × ZMod m => p.2.val) e
      simpa only [f, ZMod.val_natCast_of_lt (h4 _ _)] using this
    have a1 := h1 y hy1; have a2 := h1 y' hy1'; have a3 := h2 y hy1; have a4 := h2 y' hy1'
    refine Subtype.ext (Prod.ext ?_ ?_)
    · show y.1 = y'.1; rw [e1] at a1; omega
    · show y.2 = y'.2; rw [e2] at a3; omega
  rw [← List.toFinset_card_of_nodup hL, ← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_range_of_injective hf]
  show (Set.range f).ncard ≤ S.ncard
  exact Set.ncard_le_ncard (by rintro _ ⟨y, rfl⟩; exact h5 _ _) (Set.toFinite _)

theorem tabG' : ∀ κ : Fin 6, (rg κ).Nodup ∧ (rg κ).length = (if (κ : ℕ) < 4 then 4 else 0) ∧
    ∀ y ∈ rg κ, Pz κ y.1 y.2 = 0 ∧ -10 ≤ y.1 ∧ y.1 ≤ 5 ∧ -5 ≤ y.2 ∧ y.2 ≤ 8 := by decide +kernel

theorem tabH' : ∀ κ : Fin 7, (rh κ).Nodup ∧ (rh κ).length = (if (κ : ℕ) < 4 then 6 else 10) ∧
    ∀ y ∈ rh κ, Hz κ y.1 y.2 = 0 ∧ hb κ 0 ≤ y.1 + 1 ∧ y.1 ≤ hb κ 1 + 1 ∧ hb κ 2 ≤ y.2 + 1 ∧ y.2 ≤ hb κ 3 + 1 := by decide +kernel

variable {a b : ℕ}

def rimSet (c : Cps a b) : Set (Cel a b) := {x | rim (17 * a + 1) (14 * b + 1) ∅ (gad a b) c x.1 x.2}

theorem rim_gad_ge (g : Gi a b) : (if (g.2.2 : ℕ) < 4 then 4 else 0) ≤ (rimSet (.inl g) : Set (Cel a b)).ncard := by
  obtain ⟨t1, t2, t3⟩ := tabG' g.2.2
  rw [← t2]
  refine list_ge _ _ t1 (12 + 17 * (g.1 : ℕ)) (6 + 14 * (g.2.1 : ℕ)) fun y hy => ?_
  obtain ⟨z, b1, b2, b3, b4⟩ := t3 y hy
  have g1 := g.1.isLt
  have g2 := g.2.1.isLt
  obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = 12 + 17 * (g.1 : ℕ) + y.1 := ⟨(12 + 17 * ((g.1 : ℕ) : ℤ) + y.1).toNat, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = 6 + 14 * (g.2.1 : ℕ) + y.2 := ⟨(6 + 14 * ((g.2.1 : ℕ) : ℤ) + y.2).toNat, by omega⟩
  have lt : t < nn (17 * a + 1) ∅ := by rw [nA_eq]; omega
  have lr : r < mm (14 * b + 1) := by rw [mB_eq]; omega
  refine ⟨t, r, ht, hr, lt, lr, ?_⟩
  show (gad a b g).F (col (17 * a + 1) ∅ (t : ZMod (nn (17 * a + 1) ∅)).val) (((r : ZMod (mm (14 * b + 1))).val : ℕ) : ℝ) = 0
  rw [ZMod.val_natCast_of_lt lt, ZMod.val_natCast_of_lt lr, col0 lt, gad_int g _ _ ht hr, z, Int.cast_zero]

theorem rim_shape_ge (d : Hst a b) (κ : Fin 7) (i j : ℤ) (k : ℝ) (hF : ∀ t r : ℕ, (cap0 (17 * a + 1) (14 * b + 1) ∅ d.1).F t r = k * (Hz κ (t - i) (r - j) : ℤ))
    (hB : 1 ≤ i + hb κ 0 ∧ i + hb κ 1 ≤ (17 * a + 1 : ℕ) + 99 ∧ 1 ≤ j + hb κ 2 ∧ j + hb κ 3 ≤ (14 * b + 1 : ℕ) + 99) :
    (if (κ : ℕ) < 4 then 6 else 10) ≤ (rimSet (.inr d) : Set (Cel a b)).ncard := by
  obtain ⟨t1, t2, t3⟩ := tabH' κ
  rw [← t2]
  refine list_ge _ _ t1 i j fun y hy => ?_
  obtain ⟨z, b1, b2, b3, b4⟩ := t3 y hy
  obtain ⟨c1, c2, c3, c4⟩ := hB
  obtain ⟨t, ht⟩ : ∃ t : ℕ, (t : ℤ) = i + y.1 := ⟨(i + y.1).toNat, by omega⟩
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = j + y.2 := ⟨(j + y.2).toNat, by omega⟩
  have lt : t < nn (17 * a + 1) ∅ := by rw [nA_eq]; push_cast at c2; omega
  have lr : r < mm (14 * b + 1) := by rw [mB_eq]; push_cast at c4; omega
  refine ⟨t, r, ht, hr, lt, lr, ?_⟩
  show (cap0 (17 * a + 1) (14 * b + 1) ∅ d.1).F (col (17 * a + 1) ∅ (t : ZMod (nn (17 * a + 1) ∅)).val) (((r : ZMod (mm (14 * b + 1))).val : ℕ) : ℝ) = 0
  rw [ZMod.val_natCast_of_lt lt, ZMod.val_natCast_of_lt lr, col0 lt, hF, show (t : ℤ) - i = y.1 by omega, show (r : ℤ) - j = y.2 by omega, z, Int.cast_zero, mul_zero]

theorem rim_host_ge (d : Hst a b) : 6 + xw d.1 ≤ (rimSet (.inr d) : Set (Cel a b)).ncard := by
  obtain ⟨c, hc⟩ := d
  by_cases h1 : c = .L1
  · subst h1
    refine rim_shape_ge ⟨.L1, hc⟩ 4 ((17 * a + 1 : ℕ) + 40) ((14 * b + 1 : ℕ) + 45) 1 (fun t r => ?_) ?_
    · simp only [cap0, Ell.F, Hz, hs]; push_cast; simp; ring
    · simp [hb]; omega
  by_cases h2 : c = .L2
  · subst h2
    refine rim_shape_ge ⟨.L2, hc⟩ 5 ((17 * a + 1 : ℕ) + 48) ((14 * b + 1 : ℕ) + 45) 1 (fun t r => ?_) ?_
    · simp only [cap0, Ell.F, Hz, hs]; push_cast; simp; ring
    · simp [hb]; omega
  by_cases h3 : c = .L3
  · subst h3
    refine rim_shape_ge ⟨.L3, hc⟩ 6 ((17 * a + 1 : ℕ) + 47) ((14 * b + 1 : ℕ) + 56) 1 (fun t r => ?_) ?_
    · simp only [cap0, Ell.F, Hz, hs]; push_cast; simp; ring
    · simp [hb]; omega
  have x0 : xw c = 0 := by cases c <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h2 | exact absurd rfl h3
  obtain ⟨κ, i, j, k, -, hF, hB, hκ, -⟩ := host_shape ⟨c, hc⟩
  have hκ : (κ : ℕ) < 4 := by rcases hκ with h | h | h | h; exacts [h, absurd h h1, absurd h h2, absurd h h3]
  have := rim_shape_ge ⟨c, hc⟩ κ i j k hF hB
  rw [ite_eq_left hκ] at this
  show 6 + xw c ≤ _
  rw [x0]; exact this

/-! ### 3. The labelled facets -/

def cset (x : Cel a b) : Set (Nms a b) := {v | Inc (17 * a + 1) (14 * b + 1) ∅ (gad a b) x.1 x.2 v}
def mset (s : Gs a b) : Set (Nms a b) := {v | SI pk pr p1 p2 s v}

theorem sub_one_ne {n : ℕ} (hn : 2 ≤ n) (t : ZMod n) : t - 1 ≠ t := by
  have : Fact (1 < n) := ⟨hn⟩
  intro h
  exact one_ne_zero (α := ZMod n) (by simp at h)

theorem cset_ncard (x : Cel a b) : (cset x).ncard = 4 + {c : Cps a b | x ∈ rimSet c}.ncard := by
  have hn : 2 ≤ nn (17 * a + 1) ∅ := by rw [nA_eq]; omega
  have hm : 2 ≤ mm (14 * b + 1) := by rw [mB_eq]; omega
  rw [ncard_split]
  have h1 : {i | (Sum.inl i : Nms a b) ∈ cset x} = {x.1 - 1, x.1} := by
    ext i
    show x.1 = i ∨ x.1 = i + 1 ↔ i = x.1 - 1 ∨ i = x.1
    rw [eq_sub_iff_add_eq, eq_comm (a := x.1), eq_comm (a := x.1), or_comm]
  have h2 : {i | (Sum.inr (Sum.inl i) : Nms a b) ∈ cset x} = {x.2 - 1, x.2} := by
    ext i
    show x.2 = i ∨ x.2 = i + 1 ↔ i = x.2 - 1 ∨ i = x.2
    rw [eq_sub_iff_add_eq, eq_comm (a := x.2), eq_comm (a := x.2), or_comm]
  rw [h1, h2, Set.ncard_pair (sub_one_ne hn _), Set.ncard_pair (sub_one_ne hm _), ← add_assoc]
  rfl

theorem two_ne {n : ℕ} (hn : 3 ≤ n) (t : ZMod n) : t + 1 ≠ t - 1 := by
  intro h
  have h2 : ((2 : ℕ) : ZMod n) = 0 := by push_cast; linear_combination h
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact absurd (Nat.le_of_dvd two_pos h2) (by omega)

theorem cset_sub {x y : Cel a b} (h : cset x ⊆ cset y) : x = y := by
  have hn : 3 ≤ nn (17 * a + 1) ∅ := by rw [nA_eq]; omega
  have hm : 3 ≤ mm (14 * b + 1) := by rw [mB_eq]; omega
  have key : ∀ {n : ℕ}, 3 ≤ n → ∀ t s : ZMod n, (s = t ∨ s = t + 1) → (s = t - 1 ∨ s = t - 1 + 1) → t = s := by
    intro n hn t s h1 h2
    rcases h1 with h1 | h1
    · exact h1.symm
    · rcases h2 with h2 | h2
      · exact absurd (h1.symm.trans h2) (two_ne hn t)
      · rw [h2, sub_add_cancel]
  refine Prod.ext (key hn _ _ ?_ ?_) (key hm _ _ ?_ ?_)
  · exact h (show (Sum.inl x.1 : Nms a b) ∈ cset x from Or.inl rfl)
  · exact h (show (Sum.inl (x.1 - 1) : Nms a b) ∈ cset x from Or.inr (sub_add_cancel _ _).symm)
  · exact h (show (Sum.inr (Sum.inl x.2) : Nms a b) ∈ cset x from Or.inl rfl)
  · exact h (show (Sum.inr (Sum.inl (x.2 - 1)) : Nms a b) ∈ cset x from Or.inr (sub_add_cancel _ _).symm)

/-- each marked point has a cap without rim cells -/
theorem tabW : ∀ m : Fin 7, 4 ≤ (s1 m : ℕ) ∨ 4 ≤ (s2 m : ℕ) := by decide +kernel

theorem mset_not_cset (s : Gs a b) (x : Cel a b) : ¬ mset s ⊆ cset x := by
  intro h
  have e : ∀ g : Gi a b, 4 ≤ (g.2.2 : ℕ) → (Sum.inr (Sum.inr (Sum.inl g)) : Nms a b) ∈ mset s → False := by
    intro g hg hs
    have h1 := rim_gad g
    rw [ite_eq_right (by omega)] at h1
    have h2 : x ∈ {x : Cel a b | rim (17 * a + 1) (14 * b + 1) ∅ (gad a b) (.inl g) x.1 x.2} := h hs
    rw [Nat.le_zero, Set.ncard_eq_zero (Set.toFinite _)] at h1
    rw [h1] at h2
    exact h2
  rcases tabW s.2.2 with k | k
  · exact e (p1 s) k (Or.inl rfl)
  · exact e (p2 s) k (Or.inr rfl)

theorem tabNe : ∀ m : Fin 7, s1 m ≠ s2 m := by decide +kernel

theorem mset_ncard (s : Gs a b) : (mset s).ncard = 5 := by
  refine le_antisymm (si_card s) ?_
  have hk : pk s < nn (17 * a + 1) ∅ := by have := ((gad_spc a b).box s).2.1; rw [nA_eq]; omega
  have hr := (gad_spc a b).box s
  have hr' : pr s < mm (14 * b + 1) := by rw [mB_eq]; omega
  rw [ncard_split]
  have h1 : 1 ≤ {i | (Sum.inl i : Nms a b) ∈ mset s}.ncard := by
    refine (Set.ncard_pos (Set.toFinite _)).2 ⟨((pk s : ℕ) : ZMod _), ZMod.val_natCast_of_lt hk⟩
  have h2 : 2 ≤ {i | (Sum.inr (Sum.inl i) : Nms a b) ∈ mset s}.ncard := by
    have : ({((pr s - 1 : ℕ) : ZMod (mm (14 * b + 1))), ((pr s : ℕ) : ZMod (mm (14 * b + 1)))} : Set _) ⊆ {i | (Sum.inr (Sum.inl i) : Nms a b) ∈ mset s} := by
      rintro _ (rfl | rfl)
      · show ZMod.val _ + 1 = pr s ∨ _; left; rw [ZMod.val_natCast_of_lt (by omega)]; omega
      · show _ ∨ ZMod.val _ = pr s; right; rw [ZMod.val_natCast_of_lt hr']
    refine le_trans (le_of_eq (Set.ncard_pair ?_).symm) (Set.ncard_le_ncard this (Set.toFinite _))
    intro h
    have := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hr'] at this
    omega
  have h3 : 2 ≤ {c | (Sum.inr (Sum.inr c) : Nms a b) ∈ mset s}.ncard := by
    have : ({Sum.inl (p1 s), Sum.inl (p2 s)} : Set (Cps a b)) ⊆ {c | (Sum.inr (Sum.inr c) : Nms a b) ∈ mset s} := by
      rintro _ (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
    refine le_trans (le_of_eq (Set.ncard_pair ?_).symm) (Set.ncard_le_ncard this (Set.toFinite _))
    intro h
    exact tabNe s.2.2 (congrArg (fun g : Gi a b => g.2.2) (Sum.inl.inj h))
  omega

theorem tabKR : ∀ m m' : Fin 7, sk m = sk m' → sr m = sr m' → m = m' := by decide +kernel

theorem mset_inj {s s' : Gs a b} (h : mset s = mset s') : s = s' := by
  have hk : pk s < nn (17 * a + 1) ∅ := by have := ((gad_spc a b).box s).2.1; rw [nA_eq]; omega
  have hr := (gad_spc a b).box s
  have hr2 := (gad_spc a b).box s'
  have hr' : pr s < mm (14 * b + 1) := by rw [mB_eq]; omega
  have e1 : pk s = pk s' := by
    have : (Sum.inl ((pk s : ℕ) : ZMod _) : Nms a b) ∈ mset s := ZMod.val_natCast_of_lt hk
    rw [h] at this
    exact (ZMod.val_natCast_of_lt hk).symm.trans this
  have e2 : pr s = pr s' := by
    have h1 : (Sum.inr (Sum.inl ((pr s : ℕ) : ZMod _)) : Nms a b) ∈ mset s := Or.inr (ZMod.val_natCast_of_lt hr')
    have h2 : (Sum.inr (Sum.inl ((pr s - 1 : ℕ) : ZMod _)) : Nms a b) ∈ mset s := Or.inl (by rw [ZMod.val_natCast_of_lt (by omega)]; omega)
    rw [h] at h1 h2
    have h1 : ZMod.val _ + 1 = pr s' ∨ ZMod.val _ = pr s' := h1
    have h2 : ZMod.val _ + 1 = pr s' ∨ ZMod.val _ = pr s' := h2
    rw [ZMod.val_natCast_of_lt hr'] at h1
    rw [ZMod.val_natCast_of_lt (by omega)] at h2
    omega
  obtain ⟨-, -, b1, b2⟩ := tabB s.2.2
  obtain ⟨-, -, b1', b2'⟩ := tabB s'.2.2
  obtain ⟨i, j, m⟩ := s
  obtain ⟨i', j', m'⟩ := s'
  simp only [pk, pr] at e1 e2 b1 b2 b1' b2'
  have i1 : (i : ℕ) = i' := by omega
  have j1 : (j : ℕ) = j' := by omega
  have := tabKR m m' (by omega) (by omega)
  rw [Fin.ext i1, Fin.ext j1, this]

theorem cset_facet (x : Cel a b) (o : ok (17 * a + 1) (14 * b + 1) ∅ (gad a b) x.1 x.2) : PT4Fin.IsFacet (acn a b) (cset x) := by
  have hA := gad_sys a b
  refine ⟨face_cell hA o, inc_ne_univ _ _, fun Z' hZ hsub => ?_⟩
  by_cases hu : Z' = Set.univ
  · exact Or.inr hu
  left
  have hn : 3 ≤ nn (17 * a + 1) ∅ := by rw [nA_eq]; omega
  have hm : 3 ≤ mm (14 * b + 1) := by rw [mB_eq]; omega
  obtain ⟨p, q, hp, hq, ev⟩ := point_of hA hZ hu
  have cA : ∃ t, t < nn (17 * a + 1) ∅ ∧ p = pt t := by
    have two : 2 ≤ {i : ZMod (nn (17 * a + 1) ∅) | sv (nn (17 * a + 1) ∅) i.val p = 0}.ncard := by
      refine le_trans (le_of_eq (Set.ncard_pair (sub_one_ne (by omega) x.1)).symm) (Set.ncard_le_ncard ?_ (Set.toFinite _))
      rintro i hi
      have : (Sum.inl i : Nms a b) ∈ cset x := by
        rcases hi with rfl | rfl
        · exact Or.inr (sub_add_cancel _ _).symm
        · exact Or.inl rfl
      have := (ev _).2.2 (hsub this)
      rwa [T_inl] at this
    rcases PP_cases hn hp with hv | ⟨i, j, u, e, h0, h1, rfl⟩ | hi
    · exact hv
    · have := sides_le1 hn e h0 h1; omega
    · rw [sides_0 hi] at two; omega
  have cB : ∃ t, t < mm (14 * b + 1) ∧ q = pt t := by
    have two : 2 ≤ {i : ZMod (mm (14 * b + 1)) | sv (mm (14 * b + 1)) i.val q = 0}.ncard := by
      refine le_trans (le_of_eq (Set.ncard_pair (sub_one_ne (by omega) x.2)).symm) (Set.ncard_le_ncard ?_ (Set.toFinite _))
      rintro i hi
      have : (Sum.inr (Sum.inl i) : Nms a b) ∈ cset x := by
        rcases hi with rfl | rfl
        · exact Or.inr (sub_add_cancel _ _).symm
        · exact Or.inl rfl
      have := (ev _).2.2 (hsub this)
      rwa [T_inr] at this
    rcases PP_cases hm hq with hv | ⟨i, j, u, e, h0, h1, rfl⟩ | hi
    · exact hv
    · have := sides_le1 hm e h0 h1; omega
    · rw [sides_0 hi] at two; omega
  obtain ⟨t, ht, rfl⟩ := cA
  obtain ⟨r, hr, rfl⟩ := cB
  let y : Cel a b := (t, r)
  have tx : y.1.val = t := ZMod.val_natCast_of_lt ht
  have rx : y.2.val = r := ZMod.val_natCast_of_lt hr
  have o' : ok (17 * a + 1) (14 * b + 1) ∅ (gad a b) y.1 y.2 := by
    intro c
    unfold PT4.Arith.val
    rw [tx, rx, col0 ht, ← T_vec]
    exact (ev (.inr (.inr c))).1
  have e : Z' = cset y := by
    ext v
    show v ∈ Z' ↔ Inc (17 * a + 1) (14 * b + 1) ∅ (gad a b) y.1 y.2 v
    rw [← (ev v).2, ← (PT4.Acn.form_val hA o' v).2]
    unfold TT
    rw [tx, rx, col0 ht]
  rw [e] at hsub ⊢
  rw [cset_sub hsub]

theorem mset_facet (s : Gs a b) : PT4Fin.IsFacet (acn a b) (mset s) := by
  have hv := (acnode_family a b).1
  let : Fintype (Nms a b) := Fintype.ofFinite _
  have pr0 : ∀ F, PT4Fin.IsFacet (acn a b) F → mset s ⊆ F → F = mset s := by
    intro F hF hsub
    rcases classify hF.1 hF.2.1 hF.2.2 with ⟨t, r, -, e⟩ | ⟨s', e⟩ | h
    · rw [e] at hsub; exact absurd hsub (mset_not_cset s (t, r))
    · refine (Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)).symm
      rw [mset_ncard]
      have := mset_ncard s'
      rw [e]; exact this.le
    · have := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [mset_ncard] at this; omega
  have in_facet : ∀ Z, PU6.IsFace (acn a b) Z → Z ≠ Set.univ → ∃ F, PT4Fin.IsFacet (acn a b) F ∧ Z ⊆ F := by
    intro Z h1 h2
    obtain ⟨F, hF⟩ := PL.F2.face_in_facet (acn a b) hv Z h1 h2
    exact ⟨F.1, (PT4Fin.isFacet_iff _ hv _).2 F.2, hF⟩
  have hf : PU6.IsFace (acn a b) (mset s) := face_spec (gad_sys a b) (gad_spc a b) s
  have hne : mset s ≠ Set.univ := by
    intro h
    have : (Sum.inr (Sum.inr (Sum.inr ⟨.L1, trivial⟩)) : Nms a b) ∈ mset s := by rw [h]; trivial
    exact this
  refine ⟨hf, hne, fun Z' h1 h2 => ?_⟩
  by_cases hu : Z' = Set.univ
  · exact Or.inr hu
  obtain ⟨F, hF, hs⟩ := in_facet Z' h1 hu
  rw [pr0 F hF (h2.trans hs)] at hs
  exact Or.inl (Set.Subset.antisymm hs h2)

/-! ### 4. The sums -/

theorem mult_sum : ∑ x : Cel a b, {c : Cps a b | x ∈ rimSet c}.ncard = ∑ᶠ c : Cps a b, (rimSet c).ncard := by
  classical
  let : Fintype (Cps a b) := Fintype.ofFinite _
  rw [finsum_eq_sum_of_fintype]
  simp only [ncard_sum, rimSet, Set.mem_ofPred_eq]
  rw [Finset.sum_comm]

theorem xw_sum_ge (a b : ℕ) [Fintype (Hst a b)] : 12 ≤ ∑ d : Hst a b, xw d.1 := by
  classical
  let A : Finset (Hst a b) := {⟨.L1, trivial⟩, ⟨.L2, trivial⟩, ⟨.L3, trivial⟩}
  have : ∑ d ∈ A, xw d.1 = 12 := by
    rw [Finset.sum_insert (by rw [Finset.mem_insert, Finset.mem_singleton]; rintro (h | h) <;> cases congrArg Subtype.val h),
      Finset.sum_insert (by rw [Finset.mem_singleton]; intro h; cases congrArg Subtype.val h), Finset.sum_singleton]; rfl
  rw [← this]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

theorem mult_total (a b : ℕ) : 16 * (a * b) + (6 * Nat.card (Hst a b) + 12) ≤ ∑ x : Cel a b, {c : Cps a b | x ∈ rimSet c}.ncard := by
  classical
  let : Fintype (Hst a b) := Fintype.ofFinite _
  let : Fintype (Cps a b) := Fintype.ofFinite _
  rw [mult_sum, finsum_eq_sum_of_fintype]
  have e : ∑ c : Cps a b, (rimSet c : Set (Cel a b)).ncard = ∑ g : Gi a b, (rimSet (.inl g) : Set (Cel a b)).ncard + ∑ d : Hst a b, (rimSet (.inr d) : Set (Cel a b)).ncard := by
    convert Fintype.sum_sum_type _
  rw [e]
  refine add_le_add ?_ ?_
  · refine le_trans ?_ (Finset.sum_le_sum fun g _ => rim_gad_ge g)
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_six]
    exact le_of_eq (by simp; ring)
  · refine le_trans ?_ (Finset.sum_le_sum fun d _ => rim_host_ge d)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, Nat.card_eq_fintype_card]
    exact Nat.add_le_add_left (xw_sum_ge a b) _

theorem excess_ge (a b : ℕ) :
    4 * Nat.card {Z : Set (Nms a b) // PT4Fin.IsFacet (acn a b) Z} + (16 * (a * b) + (6 * Nat.card (Hst a b) + 12) + 7 * (a * b)) ≤
      Nat.card {p : {Z : Set (Nms a b) // PT4Fin.IsFacet (acn a b) Z} × Nms a b // p.2 ∈ p.1.1} := by
  classical
  have hv := (acnode_family a b).1
  let O : Cel a b → Prop := fun x => ok (17 * a + 1) (14 * b + 1) ∅ (gad a b) x.1 x.2
  let face : {x : Cel a b // O x} ⊕ Gs a b → {Z : Set (Nms a b) // PT4Fin.IsFacet (acn a b) Z} :=
    Sum.elim (fun x => ⟨cset x.1, cset_facet x.1 x.2⟩) fun s => ⟨mset s, mset_facet s⟩
  let weight : {x : Cel a b // O x} ⊕ Gs a b → ℕ := Sum.elim (fun x => {c : Cps a b | x.1 ∈ rimSet c}.ncard) fun _ => 1
  have inj : Function.Injective face := by
    rintro (x | s) (y | s') h <;> have h := congrArg Subtype.val h
    · exact congrArg Sum.inl (Subtype.ext (cset_sub (le_of_eq h)))
    · exact absurd (le_of_eq h.symm) (mset_not_cset s' x.1)
    · exact absurd (le_of_eq h) (mset_not_cset s y.1)
    · exact congrArg Sum.inr (mset_inj h)
  have big : ∀ l, 4 + weight l ≤ (face l).1.ncard := by
    rintro (x | s)
    · exact (cset_ncard x.1).ge
    · exact (mset_ncard s).ge
  refine le_trans (Nat.add_le_add_left ?_ _) (incidence_ge _ (four_le (acn a b) hv) face inj weight big)
  rw [Fintype.sum_sum_type]
  refine add_le_add ?_ (le_of_eq ?_)
  · refine (mult_total a b).trans (le_of_eq ?_)
    rw [← Fintype.sum_subtype_add_sum_subtype O]
    have z : ∑ x : {x // ¬ O x}, {c : Cps a b | x.1 ∈ rimSet c}.ncard = 0 := by
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [Set.ncard_eq_zero (Set.toFinite _)]
      ext c
      exact ⟨fun h => x.2 (PT4.Acn.rim_ok (gad_sys a b) c _ _ h), fun h => h.elim⟩
    rw [z, add_zero]; rfl
  · show _ = ∑ _s : Gs a b, 1
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_one]
    ring

end
end

/-! ### 5. The theorems -/

open PT4.PapForm PL.U3

/-- **The exact flag number of `P(a,b)`.** `4 (f_0 + f_3) - f_03 = ab - 102a - 84b - 1190`. -/
theorem flag_exact (a b : ℕ) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) :
    4 * ((Nat.card (NmP a b) : ℤ) + Nat.card {Z : Set (NmP a b) // PT4Fin.IsFacet P Z}) -
      Nat.card {p : {Z : Set (NmP a b) // PT4Fin.IsFacet P Z} × NmP a b // p.2 ∈ p.1.1} = (a * b : ℤ) - 102 * a - 84 * b - 1190 := by
  obtain ⟨⟨n0, -⟩, low⟩ := prop_acncount a b hP
  refine le_antisymm ?_ low
  have iso := proj_combIso (model_proj hP.isModel)
  have h := excess_ge a b
  unfold Hst at h
  rw [host_card_eq, comb_f3 iso, comb_f03 iso] at h
  rw [n0]
  have hi : ((_ : ℕ) : ℤ) ≤ _ := Int.ofNat_le.2 h
  push_cast at hi ⊢
  linarith only [hi]

open UniquePolytopes.Challenge in
/-- **Every integer occurs.** For each integer `z` there is a projectively unique `4`-polytope that is not a pyramid and has `4 (f_0 + f_3) - f_03 = z`. -/
theorem every_integer (z : ℤ) : ∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ), IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ IsPyramid v ∧
    4 * ((f0 v : ℤ) + f3 v) - f03 v = z := by
  classical
  have key : ∀ a b : ℕ, ∃ (ι : Type) (_ : Fintype ι) (v : ι → Fin 4 → ℝ), IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ IsPyramid v ∧
      4 * ((f0 v : ℤ) + f3 v) - f03 v = (a * b : ℤ) - 102 * a - 84 * b - 1190 := by
    intro a b
    obtain ⟨⟨P, hP⟩, h⟩ := prop_acnunique a b
    obtain ⟨h1, h2, h3⟩ := h P hP
    have : Finite (NmP a b) := Nat.finite_of_card_ne_zero (by rw [(prop_acncount a b hP).1.1]; omega)
    let : Fintype (NmP a b) := Fintype.ofFinite _
    refine ⟨NmP a b, inferInstance, P, h1, h2, fun k => h3 ((Solution.isPyramid_iff P h1).1 k), ?_⟩
    rw [← flag_exact a b hP]
    have e : ∀ Z : Set (NmP a b), PT4Fin.IsFacet P Z ↔ _ := PT4Fin.isFacet_iff P h1
    have e1 : f3 P = Nat.card {Z : Set (NmP a b) // PT4Fin.IsFacet P Z} := (Nat.card_congr (Equiv.subtypeEquivRight e)).symm
    have e2 : f03 P = Nat.card {p : {Z : Set (NmP a b) // PT4Fin.IsFacet P Z} × NmP a b // p.2 ∈ p.1.1} :=
      (Nat.card_congr (((Equiv.subtypeEquivRight e).prodCongr (Equiv.refl _)).subtypeEquiv fun _ => Iff.rfl)).symm
    rw [e1, e2]; rfl
  by_cases hz : -9860 ≤ z
  · obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = z + 9860 := ⟨(z + 9860).toNat, by omega⟩
    obtain ⟨ι, f, v, h1, h2, h3, h4⟩ := key 85 b
    exact ⟨ι, f, v, h1, h2, h3, by rw [h4, hb]; push_cast; ring⟩
  · obtain ⟨b, hb⟩ : ∃ b : ℕ, (b : ℤ) = -z - 9656 := ⟨(-z - 9656).toNat, by omega⟩
    obtain ⟨ι, f, v, h1, h2, h3, h4⟩ := key 83 b
    exact ⟨ι, f, v, h1, h2, h3, by rw [h4, hb]; push_cast; ring⟩

end UniquePolytopes.Strength

#print axioms UniquePolytopes.Strength.flag_exact
#print axioms UniquePolytopes.Strength.every_integer
