/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlagCounterexample.Closure
public import Library.FlagInequality.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Proposition 12.7 (the inequality) and the second half of Proposition 12.6 (P(a,b) is not a pyramid), Projectively unique polytopes in every dimension at least four: their number and their fields of realization.

Objects. P(a,b), its vertices, cells, rims and special points are as in the file Library.FlagCounterexample.Closure: N1 = 17a+1, M1 = 14b+1, n = 17a+102 and m = 14b+102 are the numbers of sides of the two polygons, there are 6ab gadget caps, and H is the number of host caps. f_0 is the number of vertices, f_3 the number of facets, and f_03 the number of pairs (facet, vertex on it).

two_le. A set {x,y} has at most two elements.

list_count. If all elements of a set S of cells, moved by (-i,-j), are in a list L, then |S| is at most the length of L.

rim_gad. A gadget cap of the first four kinds has at most 4 rim cells, and one of the last two kinds has none. A rim cell lies in the small box of the copy (zero_box), so the question is one about integer points in a fixed 16 x 14 box; the lists are checked there (tabRg, tabLg).
rim_host. A host cap has at most 6 rim cells, and at most 10 if it is one of the three level caps. By host_shape each host cap is a positive multiple of a moved copy of one of seven integer quadratic functions, whose zeros lie in a 17 x 17 box (hz_box); the lists are checked there (tabRh, tabLh).
host_card. H <= 5*(N1 + M1) + 987. The host caps are listed: 3(M1+99) + (M1+98) + (M1+97) caps for the rows, 3(N1+99) + (N1+98) + (N1+97) for the columns, and three level caps.

inc_card. A cell (t,r) has at most 4 + rc(t,r) vertices, where rc(t,r) is the number of caps with (t,r) in the rim: the two sides t, t-1, the two sides r, r-1, and these caps.
si_card. The vertex set of a special point has at most 1 + 2 + 2 = 5 elements.

acn_count. Let F be a facet. By classify (Library.FlagCounterexample.Closure) F is the vertex set of a cell, and then |F| <= 4 + rc of this cell; or F is the vertex set of a special point, and then |F| <= 4 + 1; or |F| <= 4. Different facets are different sets, so each cell and each special point is used at most once. Sum over all facets:
 f_03 <= 4*f_3 + (sum of rc over all cells) + 7ab.
The sum of rc is the number of pairs (cap, rim cell), so it is at most 4*(4ab) + 6H + 3*4 = 16ab + 6H + 12 by rim_gad, rim_host and xw_sum. Also f_0 = (17a+102) + (14b+102) + 6ab + H. So
 f_03 + ab <= 4*f_3 + 24ab + 6H + 12 = 4*(f_0 + f_3) + 2H + 12 - 4*(17a + 14b + 204).
Here H <= 5*(17a + 14b + 2) + 987 = 85a + 70b + 997. So the right side is at most 4*(f_0 + f_3) + 102a + 84b + 1190.

acn_not_pyramid. Suppose that a facet contains all vertices but one, i0. By point_of there are points p, q of the two polygons such that all vertices different from i0 have the value 0 at (p,q). For the side t of the first polygon this value is sv_t(p) = p_2 - (2t+1)*p_1 + t(t+1) (for t+1 < n). At least one of the triples (0,1,2) and (3,4,5) of sides does not contain i0. If sv_t(p) = sv_(t+1)(p) = sv_(t+2)(p) = 0, the differences give p_1 = t+1 and p_1 = t+2, a contradiction.

=== STATEMENTS
* two_le : For all elements x, y of a type, the set {x,y} has at most 2 elements.
  Reader verdict: FAITHFUL
* acn_count : For all natural numbers a, b (0 is allowed): f_03 + ab <= 4*(f_0 + f_3) + 102a + 84b + 1190. Here f_0 is the number of vertices of P(a,b), f_3 is the number of facets, taken as the faces Z (sets of vertices on which a valid affine inequality is an equality) whose vectors (1,v) span a space of dimension 4, and f_03 is the number of pairs of a facet and a vertex in it. The formula for f_0 in terms of a and b is not part of the statement.
  Reader verdict: FAITHFUL
* acn_not_pyramid : For all natural numbers a, b the polytope P(a,b) is not a pyramid: there is no vertex i such that the set of all vertices different from i is a facet.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module PT4.Red PT4.Arith Topology

namespace PT4.Acn

/-! ## 1. Rim cells of one cap -/
def rg : Fin 6 → List (ℤ × ℤ) := ![[(-10, 3), (-5, 6), (-4, 2), (-2, 5)], [(-4, 7), (-2, 5), (-1, 8), (2, 6)], [(1, -3), (3, -4), (4, 0), (5, -1)], [(-4, -2), (-3, 1), (-2, -5), (-1, 0)], [], []]

def rh : Fin 7 → List (ℤ × ℤ) := ![[(-1, 0), (2, 0), (0, 1), (0, -1), (1, 1), (1, -1)], [(0, -1), (0, 2), (1, 0), (-1, 0), (1, 1), (-1, 1)], [(2, 0), (-2, 0), (1, 1), (1, -1), (-1, 1), (-1, -1)],
  [(0, 2), (0, -2), (1, 1), (1, -1), (-1, 1), (-1, -1)], [(0, 8), (0, -8), (1, 7), (1, -7), (-1, 7), (-1, -7), (2, 2), (2, -2), (-2, 2), (-2, -2)],
  [(0, 8), (0, -8), (2, 7), (2, -7), (-2, 7), (-2, -7), (4, 2), (4, -2), (-4, 2), (-4, -2)], [(8, 0), (-8, 0), (7, 1), (7, -1), (-7, 1), (-7, -1), (2, 2), (2, -2), (-2, 2), (-2, -2)]]

theorem tabRg : ∀ κ : Fin 6, ∀ u : Fin 16, ∀ v : Fin 14, Pz κ ((u : ℕ) - 10) ((v : ℕ) - 5) = 0 → ((((u : ℕ) : ℤ) - 10, ((v : ℕ) : ℤ) - 5) : ℤ × ℤ) ∈ rg κ := by decide +kernel

theorem tabRh : ∀ κ : Fin 7, ∀ u v : Fin 17, Hz κ ((u : ℕ) - 8) ((v : ℕ) - 8) = 0 → ((((u : ℕ) : ℤ) - 8, ((v : ℕ) : ℤ) - 8) : ℤ × ℤ) ∈ rh κ := by decide +kernel

theorem tabLg : ∀ κ : Fin 6, (rg κ).length ≤ if (κ : ℕ) < 4 then 4 else 0 := by decide +kernel

theorem tabLh : ∀ κ : Fin 7, (rh κ).length ≤ 10 ∧ ((κ : ℕ) < 4 → (rh κ).length ≤ 6) := by decide +kernel

/-- cells that are listed by L, moved by (i, j) -/
theorem list_count {n m : ℕ} [NeZero n] [NeZero m] (S : Set (ZMod n × ZMod m)) (L : List (ℤ × ℤ)) (i j : ℤ) (h : ∀ x ∈ S, (((x.1.val : ℕ) : ℤ) - i, ((x.2.val : ℕ) : ℤ) - j) ∈ L) : S.ncard ≤ L.length := by
  classical
  have hs : S ⊆ ((L.toFinset.image fun y : ℤ × ℤ => ((((i + y.1).toNat : ℕ) : ZMod n), (((j + y.2).toNat : ℕ) : ZMod m)) : Finset (ZMod n × ZMod m)) : Set (ZMod n × ZMod m)) := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_image]
    refine ⟨_, List.mem_toFinset.2 (h x hx), Prod.ext ?_ ?_⟩
    · show (((i + (((x.1.val : ℕ) : ℤ) - i)).toNat : ℕ) : ZMod n) = x.1
      rw [show i + (((x.1.val : ℕ) : ℤ) - i) = ((x.1.val : ℕ) : ℤ) by ring, Int.toNat_natCast, ZMod.natCast_zmod_val]
    · show (((j + (((x.2.val : ℕ) : ℤ) - j)).toNat : ℕ) : ZMod m) = x.2
      rw [show j + (((x.2.val : ℕ) : ℤ) - j) = ((x.2.val : ℕ) : ℤ) by ring, Int.toNat_natCast, ZMod.natCast_zmod_val]
  refine (Set.ncard_le_ncard hs (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  exact Finset.card_image_le.trans (List.toFinset_card_le L)

section

variable {a b : ℕ}

theorem rim_gad (g : Gi a b) : {x : ZMod (nn (17 * a + 1) ∅) × ZMod (mm (14 * b + 1)) | rim (17 * a + 1) (14 * b + 1) ∅ (gad a b) (.inl g) x.1 x.2}.ncard ≤ if (g.2.2 : ℕ) < 4 then 4 else 0 := by
  refine (list_count _ (rg g.2.2) (12 + 17 * (g.1 : ℕ)) (6 + 14 * (g.2.1 : ℕ)) ?_).trans (tabLg g.2.2)
  rintro ⟨t, r⟩ h
  have h0 : (gad a b g).F (col (17 * a + 1) ∅ t.val) (r.val : ℝ) = 0 := h
  rw [col0 (ZMod.val_lt t)] at h0
  obtain ⟨b1, b2, b3, b4⟩ := zero_box g h0.le
  obtain ⟨u, hu⟩ : ∃ u : Fin 16, (t.val : ℤ) = 12 + 17 * (g.1 : ℕ) + ((u : ℕ) - 10) := ⟨⟨t.val - (2 + 17 * (g.1 : ℕ)), by omega⟩, by push_cast; omega⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin 14, (r.val : ℤ) = 6 + 14 * (g.2.1 : ℕ) + ((v : ℕ) - 5) := ⟨⟨r.val - (1 + 14 * (g.2.1 : ℕ)), by omega⟩, by push_cast; omega⟩
  rw [gad_int g _ _ hu hv] at h0
  have := tabRg g.2.2 u v (by exact_mod_cast h0)
  show (((t.val : ℕ) : ℤ) - (12 + 17 * (g.1 : ℕ)), ((r.val : ℕ) : ℤ) - (6 + 14 * (g.2.1 : ℕ))) ∈ rg g.2.2
  rw [hu, hv]
  convert this using 2 <;> ring

/-- the extra number for the three level caps -/
def xw : Ix0 → ℕ
  | .L1 => 4
  | .L2 => 4
  | .L3 => 4
  | _ => 0

theorem rim_host (d : {c : Ix0 // c.Ok (17 * a + 1) (14 * b + 1) (∅ : Finset ℝ).card}) :
    {x : ZMod (nn (17 * a + 1) ∅) × ZMod (mm (14 * b + 1)) | rim (17 * a + 1) (14 * b + 1) ∅ (gad a b) (.inr d) x.1 x.2}.ncard ≤
      6 + xw d.1 := by
  obtain ⟨κ, i, j, k, k0, hF, -, hκ, -⟩ := host_shape d
  have h1 : (rh κ).length ≤ 6 + xw d.1 := by
    obtain ⟨t1, t2⟩ := tabLh κ
    rcases hκ with h | h | h | h
    · exact (t2 h).trans (Nat.le_add_right _ _)
    · rw [h]; exact t1
    · rw [h]; exact t1
    · rw [h]; exact t1
  refine (list_count _ (rh κ) i j ?_).trans h1
  rintro ⟨t, r⟩ h
  have h0 : (cap0 (17 * a + 1) (14 * b + 1) ∅ d.1).F (col (17 * a + 1) ∅ t.val) (r.val : ℝ) = 0 := h
  rw [col0 (ZMod.val_lt t), hF] at h0
  have h2 : Hz κ ((t.val : ℕ) - i) ((r.val : ℕ) - j) = 0 := by exact_mod_cast (mul_eq_zero.1 h0).resolve_left k0.ne'
  obtain ⟨b1, b2, b3, b4⟩ := hz_box κ _ _ h2.le
  obtain ⟨u, hu⟩ : ∃ u : Fin 17, ((t.val : ℕ) : ℤ) - i = (u : ℕ) - 8 := ⟨⟨(((t.val : ℕ) : ℤ) - i + 8).toNat, by omega⟩, by simp only; omega⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin 17, ((r.val : ℕ) : ℤ) - j = (v : ℕ) - 8 := ⟨⟨(((r.val : ℕ) : ℤ) - j + 8).toNat, by omega⟩, by simp only; omega⟩
  rw [hu, hv] at h2
  show (((t.val : ℕ) : ℤ) - i, ((r.val : ℕ) : ℤ) - j) ∈ rh κ
  rw [hu, hv]
  exact tabRh κ u v h2

/-! ## 2. The number of host caps -/
theorem host_card (N1 M1 : ℕ) : Nat.card {c : Ix0 // c.Ok N1 M1 (∅ : Finset ℝ).card} ≤ 5 * (N1 + M1) + 987 := by
  let g : (Fin (M1 + 99) × Fin 3) ⊕ Fin (M1 + 98) ⊕ Fin (M1 + 97) ⊕ (Fin (N1 + 99) × Fin 3) ⊕ Fin (N1 + 98) ⊕ Fin (N1 + 97) ⊕ Fin 3 → Ix0
    | .inl x => .rdom (x.1 + 1) x.2
    | .inr (.inl j) => .rD (j + 1)
    | .inr (.inr (.inl j)) => .rX (j + 2)
    | .inr (.inr (.inr (.inl x))) => .cdom (x.1 + 1) x.2
    | .inr (.inr (.inr (.inr (.inl i)))) => .cD (i + 1)
    | .inr (.inr (.inr (.inr (.inr (.inl i))))) => .cX (i + 2)
    | .inr (.inr (.inr (.inr (.inr (.inr k))))) => if k = 0 then .L1 else if k = 1 then .L2 else .L3
  have hs : {c : Ix0 | c.Ok N1 M1 (∅ : Finset ℝ).card} ⊆ Set.range g := by
    intro c hc
    have hc : c.Ok N1 M1 (∅ : Finset ℝ).card := hc
    cases c with
    | rdom z s => simp only [Ix0.Ok] at hc; exact ⟨.inl (⟨z - 1, by omega⟩, s), by show Ix0.rdom (z - 1 + 1) s = _; rw [Nat.sub_add_cancel hc.1]⟩
    | rD j => simp only [Ix0.Ok] at hc; exact ⟨.inr (.inl ⟨j - 1, by omega⟩), by show Ix0.rD (j - 1 + 1) = _; rw [Nat.sub_add_cancel hc.1]⟩
    | rX j => simp only [Ix0.Ok] at hc; exact ⟨.inr (.inr (.inl ⟨j - 2, by omega⟩)), by show Ix0.rX (j - 2 + 2) = _; rw [Nat.sub_add_cancel hc.1]⟩
    | cdom t s => simp only [Ix0.Ok, Finset.card_empty] at hc; exact ⟨.inr (.inr (.inr (.inl (⟨t - 1, by omega⟩, s)))), by show Ix0.cdom (t - 1 + 1) s = _; rw [Nat.sub_add_cancel hc.1]⟩
    | cD i => simp only [Ix0.Ok] at hc; exact ⟨.inr (.inr (.inr (.inr (.inl ⟨i - 1, by omega⟩)))), by show Ix0.cD (i - 1 + 1) = _; rw [Nat.sub_add_cancel hc.1]⟩
    | cX i => simp only [Ix0.Ok] at hc; exact ⟨.inr (.inr (.inr (.inr (.inr (.inl ⟨i - 2, by omega⟩))))), by show Ix0.cX (i - 2 + 2) = _; rw [Nat.sub_add_cancel hc.1]⟩
    | L1 => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr 0))))), rfl⟩
    | L2 => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr 1))))), rfl⟩
    | L3 => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr 2))))), rfl⟩
  have h1 : Nat.card {c : Ix0 // c.Ok N1 M1 (∅ : Finset ℝ).card} = {c : Ix0 | c.Ok N1 M1 (∅ : Finset ℝ).card}.ncard := rfl
  rw [h1]
  refine (Set.ncard_le_ncard hs (Set.finite_range g)).trans ?_
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  rw [Set.ncard_univ]
  simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

/-! ## 3. Sums -/
theorem ncard_sum {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] : {x | P x}.ncard = ∑ x, if P x then 1 else 0 := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_setOf, Finset.card_filter]

theorem sum_inj {α β : Type} [Fintype α] [DecidableEq β] {f : α → β} (hf : Function.Injective f) (y : β) (k : ℕ) : ∑ x, (if y = f x then k else 0) ≤ k := by
  by_cases h : ∃ x, y = f x
  · obtain ⟨x, rfl⟩ := h
    rw [Finset.sum_eq_single x (fun z _ hz => if_neg fun e => hz (hf e.symm)) (fun h => absurd (Finset.mem_univ x) h), if_pos rfl]
  · rw [Finset.sum_eq_zero fun x _ => if_neg fun e => h ⟨x, e⟩]; exact Nat.zero_le k

theorem two_le {α : Type} (x y : α) : ({x, y} : Set α).ncard ≤ 2 := (Set.ncard_insert_le x {y}).trans (by rw [Set.ncard_singleton])

open Classical in
/-- number of the vertices on a cell -/
theorem inc_card [Fintype (Kap (Gi a b) (17 * a + 1) (14 * b + 1) ∅)] (t : ZMod (nn (17 * a + 1) ∅)) (r : ZMod (mm (14 * b + 1))) :
    {v | Inc (17 * a + 1) (14 * b + 1) ∅ (gad a b) t r v}.ncard ≤ 4 + ∑ c : Kap (Gi a b) (17 * a + 1) (14 * b + 1) ∅, if rim (17 * a + 1) (14 * b + 1) ∅ (gad a b) c t r then 1 else 0 := by
  rw [ncard_split, ← ncard_sum]
  have h1 : {i | (Sum.inl i : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) ∈ {v | Inc (17 * a + 1) (14 * b + 1) ∅ (gad a b) t r v}}.ncard ≤ 2 := by
    refine (Set.ncard_le_ncard (t := {t, t - 1}) ?_ (Set.toFinite _)).trans (two_le _ _)
    intro i hi
    have hi : t = i ∨ t = i + 1 := hi
    rcases hi with h | h
    · left; exact h.symm
    · right; exact eq_sub_of_add_eq h.symm
  have h2 : {j | (Sum.inr (Sum.inl j) : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) ∈ {v | Inc (17 * a + 1) (14 * b + 1) ∅ (gad a b) t r v}}.ncard ≤ 2 := by
    refine (Set.ncard_le_ncard (t := {r, r - 1}) ?_ (Set.toFinite _)).trans (two_le _ _)
    intro i hi
    have hi : r = i ∨ r = i + 1 := hi
    rcases hi with h | h
    · left; exact h.symm
    · right; exact eq_sub_of_add_eq h.symm
  have h3 : {c | (Sum.inr (Sum.inr c) : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) ∈ {v | Inc (17 * a + 1) (14 * b + 1) ∅ (gad a b) t r v}} = {c | rim (17 * a + 1) (14 * b + 1) ∅ (gad a b) c t r} := rfl
  rw [h3]; omega

/-- number of the vertices at a special point -/
theorem si_card (s : Gs a b) : {v : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅ | SI pk pr p1 p2 s v}.ncard ≤ 5 := by
  rw [ncard_split]
  have h1 : {i | (Sum.inl i : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) ∈ {v | SI pk pr p1 p2 s v}}.ncard ≤ 1 := by
    rw [Set.ncard_le_one_iff]
    intro i j hi hj
    have hi : i.val = pk s := hi
    have hj : j.val = pk s := hj
    exact ZMod.val_injective _ (hi.trans hj.symm)
  have h2 : {j | (Sum.inr (Sum.inl j) : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) ∈ {v | SI pk pr p1 p2 s v}}.ncard ≤ 2 := by
    refine (Set.ncard_le_ncard (t := {((pr s - 1 : ℕ) : ZMod (mm (14 * b + 1))), ((pr s : ℕ) : ZMod (mm (14 * b + 1)))}) ?_ (Set.toFinite _)).trans (two_le _ _)
    intro j hj
    have hj : j.val + 1 = pr s ∨ j.val = pr s := hj
    rcases hj with h | h
    · left; rw [← h, Nat.add_sub_cancel, ZMod.natCast_zmod_val]
    · right; show j = _; rw [← h, ZMod.natCast_zmod_val]
  have h3 : {c | (Sum.inr (Sum.inr c) : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) ∈ {v | SI pk pr p1 p2 s v}}.ncard ≤ 2 := by
    refine (Set.ncard_le_ncard (t := {Sum.inl (p1 s), Sum.inl (p2 s)}) ?_ (Set.toFinite _)).trans (two_le _ _)
    intro c hc
    rcases c with g | d
    · have hc : g = p1 s ∨ g = p2 s := hc
      rcases hc with h | h
      · left; rw [h]
      · right; show Sum.inl g = _; rw [h]
    · exact (hc : False).elim
  omega

theorem xw_sum {H : Type} [Fintype H] (f : H → Ix0) (hf : Function.Injective f) : ∑ d, xw (f d) ≤ 12 := by
  classical
  have h : ∀ d, xw (f d) = (if Ix0.L1 = f d then 4 else 0) + ((if Ix0.L2 = f d then 4 else 0) + if Ix0.L3 = f d then 4 else 0) := by
    intro d; cases f d <;> simp [xw]
  rw [Finset.sum_congr rfl fun d _ => h d, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have := sum_inj hf Ix0.L1 4
  have := sum_inj hf Ix0.L2 4
  have := sum_inj hf Ix0.L3 4
  omega

open Classical in
/-- THE COUNT: f03 + ab <= 4 (f0 + f3) + 102a + 84b + 1190 for P(a,b) -/
theorem acn_count (a b : ℕ) :
    Nat.card {p : PT4Fin.Fct (acn a b) × Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅ // p.2 ∈ p.1.1} + a * b ≤
      4 * (Nat.card (Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) + Nat.card (PT4Fin.Fct (acn a b))) + 102 * a + 84 * b + 1190 := by
  haveI : Fintype {c : Ix0 // c.Ok (17 * a + 1) (14 * b + 1) (∅ : Finset ℝ).card} := Fintype.ofFinite _
  haveI : Fintype (PT4Fin.Fct (acn a b)) := Fintype.ofFinite _
  have hs := PT4Fin.span_of_affine (acn a b) (acnode_family a b).1.1
  let rc : ZMod (nn (17 * a + 1) ∅) × ZMod (mm (14 * b + 1)) → ℕ := fun x => ∑ c : Kap (Gi a b) (17 * a + 1) (14 * b + 1) ∅, if rim (17 * a + 1) (14 * b + 1) ∅ (gad a b) c x.1 x.2 then 1 else 0
  have key : ∀ F : PT4Fin.Fct (acn a b), F.1.ncard ≤ 4 + ((∑ x : ZMod (nn (17 * a + 1) ∅) × ZMod (mm (14 * b + 1)), if {v | Inc (17 * a + 1) (14 * b + 1) ∅ (gad a b) x.1 x.2 v} = F.1 then rc x else 0) +
      ∑ s : Gs a b, if {v : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅ | SI pk pr p1 p2 s v} = F.1 then 1 else 0) := by
    intro F
    obtain ⟨f1, f2, f3⟩ := PT4Fin.Fct.isFacet (acn a b) hs F
    rcases classify f1 f2 f3 with ⟨t, r, -, e⟩ | ⟨s, e⟩ | h
    · have h1 := Finset.single_le_sum (f := fun x : ZMod (nn (17 * a + 1) ∅) × ZMod (mm (14 * b + 1)) => if {v | Inc (17 * a + 1) (14 * b + 1) ∅ (gad a b) x.1 x.2 v} = F.1 then rc x else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (t, r))
      have h2 : (if {v | Inc (17 * a + 1) (14 * b + 1) ∅ (gad a b) t r v} = F.1 then rc (t, r) else 0) = rc (t, r) := if_pos e.symm
      have h3 : F.1.ncard ≤ 4 + rc (t, r) := by rw [e]; exact inc_card t r
      have h1' : (if {v | Inc (17 * a + 1) (14 * b + 1) ∅ (gad a b) t r v} = F.1 then rc (t, r) else 0) ≤ _ := h1
      rw [h2] at h1'
      omega
    · have h1 := Finset.single_le_sum (f := fun s : Gs a b => if {v : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅ | SI pk pr p1 p2 s v} = F.1 then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
      have h2 : (if {v : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅ | SI pk pr p1 p2 s v} = F.1 then 1 else 0) = 1 := if_pos e.symm
      have h3 : F.1.ncard ≤ 5 := by rw [e]; exact si_card s
      have h1' : (if {v : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅ | SI pk pr p1 p2 s v} = F.1 then 1 else 0) ≤ _ := h1
      rw [h2] at h1'
      omega
    · omega
  have tot : Nat.card {p : PT4Fin.Fct (acn a b) × Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅ // p.2 ∈ p.1.1} = ∑ F : PT4Fin.Fct (acn a b), F.1.ncard := by
    rw [Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype fun (F : PT4Fin.Fct (acn a b)) (v : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) => v ∈ F.1), Nat.card_sigma]
    rfl
  have s1 := Finset.sum_le_sum fun F (_ : F ∈ Finset.univ) => key F
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at s1
  have s2 : ∑ F : PT4Fin.Fct (acn a b), ∑ x : ZMod (nn (17 * a + 1) ∅) × ZMod (mm (14 * b + 1)), (if {v | Inc (17 * a + 1) (14 * b + 1) ∅ (gad a b) x.1 x.2 v} = F.1 then rc x else 0) ≤ ∑ x, rc x := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun x _ => sum_inj Subtype.val_injective _ _
  have s3 : ∑ F : PT4Fin.Fct (acn a b), ∑ s : Gs a b, (if {v : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅ | SI pk pr p1 p2 s v} = F.1 then 1 else 0) ≤ 7 * (a * b) := by
    rw [Finset.sum_comm]
    refine (Finset.sum_le_sum fun s _ => sum_inj Subtype.val_injective _ _).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, mul_one]
    exact le_of_eq (by ring)
  have s4 : ∑ x, rc x ≤ 16 * (a * b) + (6 * Fintype.card {c : Ix0 // c.Ok (17 * a + 1) (14 * b + 1) (∅ : Finset ℝ).card} + 12) := by
    show ∑ x, ∑ c, _ ≤ _
    rw [Finset.sum_comm, Fintype.sum_sum_type]
    refine add_le_add ?_ ?_
    · refine (Finset.sum_le_sum (g := fun g : Gi a b => if (g.2.2 : ℕ) < 4 then 4 else 0) fun g _ => ?_).trans ?_
      · rw [← ncard_sum]; exact rim_gad g
      · rw [Fintype.sum_prod_type]
        simp only [Fintype.sum_prod_type, Fin.sum_univ_six, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        exact le_of_eq (by simp; ring)
    · refine (Finset.sum_le_sum (g := fun d => 6 + xw d.1) fun d _ => ?_).trans ?_
      · rw [← ncard_sum]; exact rim_host d
      · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
        exact Nat.add_le_add_left (xw_sum _ Subtype.val_injective) _
  have hK := host_card (17 * a + 1) (14 * b + 1)
  have f0 : Nat.card (Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) = (17 * a + 102) + ((14 * b + 102) + (6 * (a * b) + Fintype.card {c : Ix0 // c.Ok (17 * a + 1) (14 * b + 1) (∅ : Finset ℝ).card})) := by
    rw [Nat.card_sum, Nat.card_sum, Nat.card_sum, Nat.card_zmod, Nat.card_zmod, nA_eq, mB_eq]
    simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [Nat.card_eq_fintype_card] at hK
  rw [tot, f0, Nat.card_eq_fintype_card (α := PT4Fin.Fct (acn a b))]
  omega

/-! ## 4. No pyramid; the end theorem -/
theorem acn_not_pyramid (a b : ℕ) : ¬ PT4FlagP.IsPyramid (acn a b) := by
  rintro ⟨i₀, h1, h2, -⟩
  have n1 := nA_eq a
  obtain ⟨p, q, hp, hq, hx⟩ := point_of (gad_sys a b) h1 h2
  have z : ∀ t : ℕ, t < nn (17 * a + 1) ∅ → (Sum.inl ((t : ℕ) : ZMod (nn (17 * a + 1) ∅)) : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) ≠ i₀ → sv (nn (17 * a + 1) ∅) t p = 0 := by
    intro t ht hne
    have := (hx (.inl ((t : ℕ) : ZMod (nn (17 * a + 1) ∅)))).2.2 hne
    rwa [T_inl, ZMod.val_natCast_of_lt ht] at this
  have three : ∀ t : ℕ, t + 3 < nn (17 * a + 1) ∅ → (∀ u : ℕ, t ≤ u → u ≤ t + 2 → (Sum.inl ((u : ℕ) : ZMod (nn (17 * a + 1) ∅)) : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) ≠ i₀) → False := by
    intro t ht h
    have e0 := z t (by omega) (h t (by omega) (by omega))
    have e1 := z (t + 1) (by omega) (h (t + 1) (by omega) (by omega))
    have e2 := z (t + 2) (by omega) (h (t + 2) (by omega) (by omega))
    simp only [sv, show t + 1 < nn (17 * a + 1) ∅ by omega, show t + 1 + 1 < nn (17 * a + 1) ∅ by omega, show t + 2 + 1 < nn (17 * a + 1) ∅ by omega, if_true] at e0 e1 e2
    push_cast at e0 e1 e2
    linarith
  by_cases h : ∃ u : ℕ, u ≤ 2 ∧ (Sum.inl ((u : ℕ) : ZMod (nn (17 * a + 1) ∅)) : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) = i₀
  · obtain ⟨u, hu, e⟩ := h
    refine three 3 (by omega) fun w w1 w2 => ?_
    rw [← e]
    exact fun k => cast_ne (by omega : w < nn (17 * a + 1) ∅) (by omega : u < nn (17 * a + 1) ∅) (by omega) (Sum.inl_injective k)
  · exact three 0 (by omega) fun w _ w2 e => h ⟨w, by omega, e⟩

end

end PT4.Acn
