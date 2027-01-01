/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GridForms.Host
public import Library.LocalSystems.Families
public import Library.LocalSystems.FourVerticesSystem

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # The printed set C₀ of an arithmetic system, and the four vertices of the other facets

The set `PT4.PapForm.C0` is the printed set: for each column x with a number t the three caps D'_x are at the rows q + 1 + 4 s + 2 (t mod 2), and q = M₁ + 60 if N₁ - 3 ≤ x ≤ N₁ + 37, else q = M₁. So the block q depends on the value x. In `PT4.PapLay.C0` it depends on the number t. The two sets are different if and only if four or more columns other than 0 are in [N₁ - 3, N₁), for example for N₁ = 10 and Y = {19/2}.

HAND PROOF. Let C be the union of the printed set and of C₁. Lemma 10.3 (`PT4.PapForm.lemma_10_3`) is for the printed set. It gives (G1), (G2), (G3), rigid caps, and no hole cell in the first or the last row or column. So by `four_vertices` only the condition `CondX` remains: if two neighbouring cells are hole cells of two different caps w and w', and w is 0 at a point between them, then w' > 0 at this point.
(a) Two caps of C₁: this is the first part of (A5).
(b) One cap of C₁ and one cap of the printed set: their hole cells are not neighbours, since the first are at x < N₁, z < M₁, and the second at x > N₁ or z > M₁.
(c) Two caps of the printed set: `sepXP`. Two caps D'_x, D'_x' with neighbouring columns x, x' have t and t' of different parity, so in one block their hole cells are in different rows. Different blocks are 60 rows apart. A column x with a number ≤ N₁ + |Y| - 2 has only neighbours < N₁, and there the row services, the level caps and the caps D, X of the integer columns are in other rows. The columns from the number N₁ + |Y| - 1 on have the same blocks in the two sets. All these are linear inequalities between integers (`QS` gives the blocks), and the remaining pairs are those of `sepX`. For two caps D, X above each other the values are computed as before (`dx_val`, `dx_edge`).

FIDELITY. `System` is the printed definition of an arithmetic system and `A5` the printed condition (A5). There is no condition on the columns in [N₁ - 3, N₁). -/

open PT4.Red PT4.Arith PT4.Cls PT4.PapLay

namespace PT4.LocSys

section
variable {N1 M1 k : ℕ} {q : ℕ → ℕ} {t y z t' y' z' : ℤ}

/-- for a name that is not a D'_x the hole cells are those of `Hol` -/
theorem holP_eq {c : Ix0} (hd : ∀ u s, c ≠ .cdom u s) (h : PT4.PapForm.HolP N1 M1 k q t y z c) : Hol N1 M1 k t y z c := by
  cases c with
  | cdom u s => exact (hd u s rfl).elim
  | _ => exact h

/-- the hole cells of a cap of the printed set are at x > N₁ or z > M₁. HAND PROOF. For D'_x the row is at least q + 1 and q ≥ M₁; the other caps are those of `hol_out`. -/
theorem holP_out (hq : PT4.PapForm.QS N1 M1 k q) (hc : Cl N1 k t y) {c : Ix0} (o : c.Ok N1 M1 k) (h : PT4.PapForm.HolP N1 M1 k q t y z c) : 2 * (N1 : ℤ) < y ∨ (M1 : ℤ) < z := by
  cases c with
  | cdom u s => right; have a := hq u o.2; simp only [PT4.PapForm.HolP, hC] at h; push_cast at h; omega
  | _ => exact hol_out hc (holP_eq (fun u s e => by cases e) h)

/-- two caps D'_x, D'_x' of the printed set with neighbouring hole cells are equal. HAND PROOF. Neighbouring columns have numbers of different parity, and different blocks are 60 rows apart. -/
theorem p_cdom_cdom (hq : PT4.PapForm.QS N1 M1 k q) (nb : Nb t y z t' y' z') {j : ℕ} {s : Fin 3} {j' : ℕ} {s' : Fin 3} (o : (Ix0.cdom j s).Ok N1 M1 k) (o' : (Ix0.cdom j' s').Ok N1 M1 k)
    (h : PT4.PapForm.HolP N1 M1 k q t y z (.cdom j s)) (h' : PT4.PapForm.HolP N1 M1 k q t' y' z' (.cdom j' s')) : j = j' ∧ s = s' := by
  unfold Nb at nb
  simp only [PT4.PapForm.HolP, hC] at h h'
  have k1 := s.isLt; have k2 := s'.isLt; have a := hq j o.2; have a' := hq j' o'.2
  push_cast at h h'
  have e1 : j = j' := by rcases nb with nb | nb | nb <;> omega
  subst e1
  exact ⟨rfl, Fin.ext (by rcases nb with nb | nb | nb <;> omega)⟩

set_option maxHeartbeats 2000000 in
/-- a hole cell of a cap D'_x of the printed set is no neighbour of a hole cell of another kind of cap. HAND PROOF. The linear inequalities of (c) of the heading. -/
theorem p_cdom_other (hq : PT4.PapForm.QS N1 M1 k q) (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (nb : Nb t y z t' y' z') {j : ℕ} {s : Fin 3} {c : Ix0} (hd : ∀ u s, c ≠ .cdom u s) (o : (Ix0.cdom j s).Ok N1 M1 k)
    (h : PT4.PapForm.HolP N1 M1 k q t y z (.cdom j s)) (h' : Hol N1 M1 k t' y' z' c) (hr' : Rf M1 z' c) : False := by
  have a := hq j o.2
  have k1 := s.isLt
  unfold Cl at hc hc'; unfold Nb at nb
  simp only [PT4.PapForm.HolP, hC] at h
  push_cast at h
  cases c with
  | cdom u s' => exact hd u s' rfl
  | rdom i s' => have := PR_spec N1 M1 i; simp only [Hol, hD] at h'; push_cast at h'; rcases nb with nb | nb | nb <;> omega
  | rD i => have := PR_spec N1 M1 i; simp only [Hol, hD'] at h'; push_cast at h'; rcases nb with nb | nb | nb <;> omega
  | rX i => have := PR_spec N1 M1 i; simp only [Hol, hX'] at h'; push_cast at h'; rcases nb with nb | nb | nb <;> omega
  | cD i => have := PC_spec N1 M1 i; simp only [Hol, hD] at h'; push_cast at h'; rcases nb with nb | nb | nb <;> omega
  | cX i => have := PC_spec N1 M1 i; simp only [Hol, hX] at h'; push_cast at h'; rcases nb with nb | nb | nb <;> omega
  | L1 => simp only [Hol, bx, Rf] at h' hr'; rcases nb with nb | nb | nb <;> omega
  | L2 => simp only [Hol, bx, Rf] at h' hr'; rcases nb with nb | nb | nb <;> omega
  | L3 => simp only [Hol, bx, Rf] at h' hr'; rcases nb with nb | nb | nb <;> omega

/-- neighbouring cells, exchanged -/
theorem nb_symm (nb : Nb t y z t' y' z') : Nb t' y' z' t y z := by unfold Nb at nb ⊢; omega

/-- hole cells of two different caps of the printed set are neighbours only for two caps D, X of the column services, above each other. HAND PROOF. (c) of the heading. -/
theorem sepXP (hq : PT4.PapForm.QS N1 M1 k q) (hc : Cl N1 k t y) (hc' : Cl N1 k t' y') (nb : Nb t y z t' y' z') {c c' : Ix0} (o : c.Ok N1 M1 k) (o' : c'.Ok N1 M1 k) (h : PT4.PapForm.HolP N1 M1 k q t y z c) (hr : Rf M1 z c)
    (h' : PT4.PapForm.HolP N1 M1 k q t' y' z' c') (hr' : Rf M1 z' c') : c = c' ∨ (IsDX c ∧ IsDX c' ∧ t = t' ∧ y = y' ∧
      ((z' = z + 1 ∧ z = rw_ N1 M1 c + 1 ∧ z' = rw_ N1 M1 c' - 1) ∨ (z = z' + 1 ∧ z = rw_ N1 M1 c - 1 ∧ z' = rw_ N1 M1 c' + 1))) := by
  by_cases d : ∃ u s, c = .cdom u s
  · obtain ⟨u, s, rfl⟩ := d
    by_cases d' : ∃ u s, c' = .cdom u s
    · obtain ⟨u', s', rfl⟩ := d'
      obtain ⟨e1, e2⟩ := p_cdom_cdom hq nb o o' h h'
      rw [e1, e2]; exact Or.inl rfl
    · have d' : ∀ u s, c' ≠ .cdom u s := fun u s e => d' ⟨u, s, e⟩
      exact (p_cdom_other hq hc hc' nb d' o h (holP_eq d' h') hr').elim
  · have d : ∀ u s, c ≠ .cdom u s := fun u s e => d ⟨u, s, e⟩
    by_cases d' : ∃ u s, c' = .cdom u s
    · obtain ⟨u', s', rfl⟩ := d'
      exact (p_cdom_other hq hc' hc (nb_symm nb) d o' h' (holP_eq d h) hr).elim
    · have d' : ∀ u s, c' ≠ .cdom u s := fun u s e => d' ⟨u, s, e⟩
      exact sepX hc hc' nb (holP_eq d h) hr (holP_eq d' h') hr'

end

section
variable {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ C : Finset Ell}

/-- the data of Lemma 10.3 for an arithmetic system -/
theorem dat_of (hs : System N1 M1 Y C₁) : PT4.PapForm.Dat N1 M1 Y (C₁ : Set Ell) := ⟨hs.hN, hs.hM, hs.hY, C₁.finite_toSet, hs.caps⟩

/-- a rigid cap in the two notations. HAND PROOF. The two functions are equal. -/
theorem rigid_of {n m : ℕ} {x z : ℕ → ℝ} {w : Ell} (h : PT4.PapForm.Rigid n m x z w) : Rigid n m x z w := fun e he => by
  obtain ⟨k, hk⟩ := h e fun t r a b c => he t a r b c
  refine ⟨k, fun y s => ?_⟩
  rw [hk, ← ev_cap]; simp only [ev, Pi.smul_apply, smul_eq_mul]; ring

/-- an open cell in the two notations -/
theorem opn_of (hC : ∀ w, w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁) {x z : ℕ → ℝ} {t r : ℕ} (h : PT4.PapForm.OpenC x z (PT4.PapForm.C0 N1 M1 Y ∪ (C₁ : Set Ell)) t r) : Opn x z C t r :=
  fun w hw => not_lt.1 (h w ((hC w).1 hw))

/-- each cap is a cap and is rigid. HAND PROOF. Lemma 10.3 (a) for the printed set, (A3) for C₁. -/
theorem p_caps (hs : System N1 M1 Y C₁) (hC : ∀ w, w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁) : ∀ w ∈ C, IsCap w ∧ Rigid (nn N1 Y) (mm M1) (col N1 Y) row w := fun w hw => by
  rcases (hC w).1 hw with h | h
  · have := (PT4.PapForm.lemma_10_3 (dat_of hs) hs.A1).1.2 w h
    exact ⟨this.1, rigid_of this.2⟩
  · exact ⟨hs.caps w h, hs.A3 w h⟩

/-- (G1). HAND PROOF. Lemma 10.3 and (A2). -/
theorem p_g1 (hs : System N1 M1 Y C₁) (hC : ∀ w, w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁) : G1 (nn N1 Y) (mm M1) (col N1 Y) row C := by
  obtain ⟨a, b, c⟩ := (PT4.PapForm.lemma_10_3 (dat_of hs) hs.A1).2.2.2.2.2.2.2.2.2 ⟨fun w hw => by
      obtain ⟨t, ht, r, hr, h⟩ := hs.A2hole w hw
      exact ⟨t, r, ht, hr, h⟩, fun w hw w' hw' ne t r ht hr => hs.A2disj w hw w' hw' ne t ht r hr, fun w hw w' hw' t r ht hr h => hs.A2rim w hw w' hw' t ht r hr h.1 h.2⟩
  refine ⟨fun w hw => ?_, fun w hw w' hw' ne t ht r hr => b w ((hC w).1 hw) w' ((hC w').1 hw') ne t r ht hr, fun w hw t ht r hr h => opn_of hC (c w ((hC w).1 hw) t r ht hr h)⟩
  obtain ⟨t, r, ht, hr, h⟩ := a w ((hC w).1 hw)
  exact ⟨t, ht, r, hr, h⟩

/-- three numbers of a set with three or more elements, in increasing order. HAND PROOF. For two numbers a, b the set has an element other than a and b. -/
theorem three_of {S : ℕ → Prop} {n : ℕ} (h : 3 ≤ {t | t < n ∧ S t}.ncard) : ∃ t₁ t₂ t₃, t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < n ∧ S t₁ ∧ S t₂ ∧ S t₃ := by
  have pick : ∀ a b : ℕ, ∃ t, (t < n ∧ S t) ∧ t ≠ a ∧ t ≠ b := fun a b => by
    have lt : ({a, b} : Set ℕ).ncard < {t | t < n ∧ S t}.ncard := by
      have := Set.ncard_insert_le a ({b} : Set ℕ)
      rw [Set.ncard_singleton] at this
      omega
    obtain ⟨t, ht, q⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard lt
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at q
    exact ⟨t, ht, q⟩
  exact three_sorted fun a b => by obtain ⟨t, h1, h2⟩ := pick a b; exact ⟨t, h1.1, h1.2, h2⟩

/-- (G2). HAND PROOF. Lemma 10.3 (b). -/
theorem p_g2 (hs : System N1 M1 Y C₁) (hC : ∀ w, w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁) : G2 (nn N1 Y) (mm M1) (col N1 Y) row C := by
  obtain ⟨a, b⟩ := PT4.PapForm.g2 (dat_of hs) hs.A1
  refine ⟨fun r hr => ?_, fun t ht => ?_⟩
  · obtain ⟨t₁, t₂, t₃, h1, h2, h3, o1, o2, o3⟩ := three_of (a r hr)
    exact ⟨t₁, t₂, t₃, h1, h2, h3, opn_of hC o1, opn_of hC o2, opn_of hC o3⟩
  · obtain ⟨t₁, t₂, t₃, h1, h2, h3, o1, o2, o3⟩ := three_of (b t ht)
    exact ⟨t₁, t₂, t₃, h1, h2, h3, opn_of hC o1, opn_of hC o2, opn_of hC o3⟩

/-- numbers that are not equal and not neighbours, in the two notations -/
theorem far_of {n i j : ℕ} (hi : i + 2 ≤ n) (hj : j + 2 ≤ n) (h : i ≠ j ∧ ¬ PT4.PapForm.Nb n i j) : Far n i j := by
  refine ⟨h.1, fun e => h.2 (Or.inl ?_), fun e => h.2 (Or.inr ?_)⟩
  · show (i + 1) % n = j % n
    rw [e, Nat.mod_eq_of_lt (by omega)]
  · show (j + 1) % n = i % n
    rw [e, Nat.mod_eq_of_lt (by omega)]

/-- (G3). HAND PROOF. Lemma 10.3 (b). -/
theorem p_g3 (hs : System N1 M1 Y C₁) (hC : ∀ w, w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁) : G3 (nn N1 Y) (mm M1) (col N1 Y) row C := by
  refine ⟨fun r h1 h2 => ?_, fun t h1 h2 => ?_⟩
  · obtain ⟨i, hi, far, F⟩ := PT4.PapForm.g3r (dat_of hs) hs.A1 r h1 h2
    refine ⟨i, hi, fun k l kl => far_of (hi k) (hi l) (far k l kl), fun k => ?_⟩
    obtain ⟨w, hw, f⟩ := F k
    exact ⟨w, (hC w).2 hw, fun t s ht hs' => ⟨opn_of hC (f t ht s hs').1, (f t ht s hs').2⟩⟩
  · obtain ⟨i, hi, far, F⟩ := PT4.PapForm.g3c (dat_of hs) hs.A1 t h1 h2
    refine ⟨i, hi, fun k l kl => far_of (hi k) (hi l) (far k l kl), fun k => ?_⟩
    obtain ⟨w, hw, f⟩ := F k
    exact ⟨w, (hC w).2 hw, fun s r hs' hr => ⟨opn_of hC (f s hs' r hr).1, (f s hs' r hr).2⟩⟩

/-- the caps D and X of the column services are the same in the two sets -/
theorem capP_dx {c : Ix0} (h : IsDX c) : PT4.PapForm.capP N1 M1 Y c = cap0 N1 M1 Y c := by
  cases c with
  | cdom u s => exact h.elim
  | _ => rfl

/-- the rows of the hole cells of the level caps -/
theorem rfP {c : Ix0} {x : ℝ} {r : ℕ} (h : (PT4.PapForm.capP N1 M1 Y c).F x r < 0) : Rf M1 r c := by
  cases c with
  | cdom u s => trivial
  | _ => exact rf_of (X := Y) h

/-- the condition `CondX` for the printed set and a family with (A5). HAND PROOF. (a), (b), (c) of the heading. -/
theorem condXP (hs : System N1 M1 Y C₁) (h5 : A5 N1 M1 Y C₁) (hC : ∀ w, w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁) : CondX (nn N1 Y) (mm M1) (col N1 Y) row C := by
  have hg : PT4.Arith.Good N1 Y := hs.hY
  have hq := PT4.PapForm.qs (M1 := M1) hg hs.hN
  have mem := PT4.PapForm.mem_C0 (M1 := M1) hg hs.hN
  intro w hw w' hw' ne t r t' r' ht hr ht' hr' nbr hh hh' θ t0 t1 h0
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
  rcases (hC w).1 hw with i | d <;> rcases (hC w').1 hw' with j | d'
  · obtain ⟨c, o, rfl⟩ := (mem w).1 i
    obtain ⟨c', o', rfl⟩ := (mem w').1 j
    have h1 := (PT4.PapForm.signsP hg o ht r).1 hh
    have h1' := (PT4.PapForm.signsP hg o' ht' r').1 hh'
    have q := sepXP hq ce ce' nb o o' h1 (rfP hh) h1' (rfP hh')
    obtain ⟨a, a', e1, -, e3⟩ := q.resolve_left fun q => ne (by rw [q])
    obtain rfl : t = t' := by exact_mod_cast e1
    have rr : ∀ r : ℕ, row r = ((r : ℤ) : ℝ) := fun r => by simp [row]
    rw [capP_dx a] at h0
    rw [capP_dx a']
    rw [rr, rr] at h0 ⊢
    have v := dx_val (N1 := N1) (M1 := M1) (X := Y) a (x := col N1 Y t) (z := (r : ℤ)) (by omega)
    have v' := dx_val (N1 := N1) (M1 := M1) (X := Y) a' (x := col N1 Y t) (z := (r' : ℤ)) (by omega)
    have s1 : (((r : ℤ) : ℝ) + (((r : ℤ) : ℝ) - (rw_ N1 M1 c : ℝ))) = ((r' : ℤ) : ℝ) := by
      have : (r : ℤ) + (r - rw_ N1 M1 c) = r' := by omega
      exact_mod_cast this
    have s2 : (((r' : ℤ) : ℝ) + (((r' : ℤ) : ℝ) - (rw_ N1 M1 c' : ℝ))) = ((r : ℤ) : ℝ) := by
      have : (r' : ℤ) + (r' - rw_ N1 M1 c') = r := by omega
      exact_mod_cast this
    rw [s1] at v; rw [s2] at v'
    rw [v.2] at h0; rw [v'.2]
    exact dx_edge v.1 v'.1 h0
  · exfalso
    obtain ⟨c, o, rfl⟩ := (mem w).1 i
    have b := small d' hh'
    have o := holP_out hq ce o ((PT4.PapForm.signsP hg o ht r).1 hh)
    unfold Nb at nb; omega
  · exfalso
    obtain ⟨c, o, rfl⟩ := (mem w').1 j
    have b := small d hh
    have o := holP_out hq ce' o ((PT4.PapForm.signsP hg o ht' r').1 hh')
    unfold Nb at nb; omega
  · -- both in C₁
    have dis := Set.disjoint_left.1 (h5.proj w d w' d' ne)
    by_contra k
    rw [not_lt] at k
    rcases nbr with ⟨rfl, q⟩ | ⟨rfl, -⟩
    · obtain ⟨σ, hσ, e⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ row r' = row r + σ := by
        rcases q with rfl | rfl
        · exact ⟨1, by norm_num, by simp [row]⟩
        · exact ⟨-1, by norm_num, by simp [row]⟩
      have mv : ∀ w : Ell, (1 - θ) * w.F (col N1 Y t) (row r) + θ * w.F (col N1 Y t) (row r') = w.F (col N1 Y t) (row r + θ * σ) + w.mu * (θ * (1 - θ)) := fun w => by
        rw [e]; simp only [Ell.F]; linear_combination w.mu * θ * (1 - θ) * hσ
      rw [mv] at h0 k
      have p1 := mul_pos (hs.caps w d).2.1 (mul_pos t0 (sub_pos.2 t1))
      have p2 := mul_pos (hs.caps w' d').2.1 (mul_pos t0 (sub_pos.2 t1))
      exact dis (a := row r + θ * σ) ⟨_, by linarith⟩ ⟨_, by linarith⟩
    · exact dis (a := row r) ⟨_, hh.le⟩ ⟨_, hh'.le⟩

/-- no hole cell in the first or the last row or column. HAND PROOF. Lemma 10.3 for the printed set, (A1) and (A5) for C₁. -/
theorem noBorderP (hs : System N1 M1 Y C₁) (h5 : A5 N1 M1 Y C₁) (hC : ∀ w, w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁) : NoBorder (nn N1 Y) (mm M1) (col N1 Y) row C := by
  have hg : PT4.Arith.Good N1 Y := hs.hY
  intro w hw t ht r hr h
  rcases (hC w).1 hw with i | i
  · exact (PT4.PapForm.lemma_10_3 (dat_of hs) hs.A1).2.2.2.2.2.1 w i t r ht hr h
  · refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩
    · subst e; exact absurd (h5.col0 w i r hr) (not_lt.2 h.le)
    · have b := box hs i h.le
      rcases col_cases hg ht with q | q
      · simp only [nn] at e; omega
      · rw [q.2.2, e] at b; simp only [nn] at b; have b1 := b.1; rw [Nat.cast_sub (by omega)] at b1; push_cast at b1; linarith
    · subst e; exact absurd (h5.row0 w i t ht) (not_lt.2 h.le)
    · have b := box hs i h.le; simp only [mm] at e; omega

/-- LEMMA (four vertices), for the printed set C₀ and each arithmetic system with (A5). C is the union of the printed set `PT4.PapForm.C0` and of C₁.
Printed words: "For an arithmetic system with (A5) each facet of P(C) that is not the facet of an open cell has exactly four vertices."
HAND PROOF. See the heading and the lemma `four_vertices`. FIDELITY. See the heading. The set C is a finite set with exactly the elements of C₀ ∪ C₁; `exists_union` shows that it exists. p is each polytope with `IsP`, the description of P(C) in the theorem on completion. -/
theorem four_vertices_system (hs : System N1 M1 Y C₁) (h5 : A5 N1 M1 Y C₁) (hC : ∀ w, w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁) {p : Name (nn N1 Y) (mm M1) C → Fin 4 → ℝ}
    (hp : IsP (nn N1 Y) (mm M1) (col N1 Y) row C p) {Z : Set (Name (nn N1 Y) (mm M1) C)} (hZ : IsFacet p Z) :
    (∃ t < nn N1 Y, ∃ r < mm M1, Opn (col N1 Y) row C t r ∧ Z = {i | fun_ (nn N1 Y) (mm M1) (col N1 Y) row C i (col N1 Y t) (row r) = 0}) ∨ Z.ncard = 4 :=
  four_vertices (fun a b h h' => col_mono hs.hY h h') (fun a b h _ => by simp only [row]; exact_mod_cast h) (fun w hw => (p_caps hs hC w hw).1) (p_g1 hs hC) (p_g2 hs hC) (noBorderP hs h5 hC) (condXP hs h5 hC)
    (by simp only [nn]; omega) (by simp only [mm]; omega) hp hZ

/-- the union of the printed set C₀ and of C₁ is a finite set. HAND PROOF. Lemma 10.3 (a). -/
theorem exists_union (hs : System N1 M1 Y C₁) : ∃ C : Finset Ell, ∀ w, w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁ := by
  classical
  have f := (PT4.PapForm.lemma_10_3 (dat_of hs) hs.A1).1.1
  exact ⟨f.toFinset ∪ C₁, fun w => by rw [Finset.mem_union, Set.Finite.mem_toFinset]⟩

end

end PT4.LocSys
