/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

OBJECTS. A cell is a vector t = (t_0, ..., t_m) of residues modulo n. For a centre c the box Bx q c is the set of the cells c + (a_0, ..., a_m) mod n with integers |a_i| < 150(m+1)q. The free region Fr is the set of the cells t such that for each l = 1, ..., m the residue t_0 - 3 t_l is the class of an integer between 52 and n - 5.

packing_dim. Put X = 300(m+1)q, L = floor(n/16), Y = X/2 = 150(m+1)q. The hypothesis on M says that M is at most the number of functions from the m+1 coordinates to {0, ..., floor(L/X) - 1}; choose an injective map i -> (p_0, ..., p_m) from the M labels to these functions. The centre of the label i has the coordinate b_j + p_j X + Y at the place j, where b_0 = floor(n/2) and b_j = 0 for j >= 1.
The boxes are in Fr. A cell of the box has coordinates b_j + s_j with 0 < s_j < L, because p_j X + Y - Y >= 0 and p_j X + Y + Y <= (floor(L/X)) X <= L, with strict inequalities for the offsets. So t_0 - 3 t_l is the class of floor(n/2) + s_0 - 3 s_l, which lies between floor(n/2) - 3L and floor(n/2) + L. As L <= n/16 and n >= 200, this is between 52 and n - 5.
The boxes are disjoint. If a cell is in the boxes of the labels i and i', the integer representatives b_j + s_j and b_j + s'_j of its coordinates are both in [0, n), so they are equal (Lean lemma DPack.eq_mod). Then s_j = s'_j lies strictly inside the block number p_j and strictly inside the block number p'_j of length X, so p_j = p'_j (DPack.block). This holds for all j, and injectivity gives i = i'.

=== STATEMENTS
* packing_dim : Let n >= 200, m, M and q >= 1 be naturals with M <= (floor(floor(n/16)/(300(m+1)q)))^(m+1). There are M centres c_i in (Z/n)^(m+1) such that every cell of the box of c_i, that is every c_i + a mod n with integers |a_j| < 150(m+1)q, is in the free region (for each l = 1, ..., m the residue t_0 - 3 t_l is the class of an integer from 52 to n - 5), and a cell that is in the boxes of c_i and c_j forces i = j.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.Dim
open PT4.Cap

namespace DPack

/-- congruent integers in [0, n) are equal -/
theorem eq_mod {n : ℕ} {a b : ℤ} (h : (a : ZMod n) = (b : ZMod n)) (a0 : 0 ≤ a) (a1 : a < n) (b0 : 0 ≤ b) (b1 : b < n) : a = b := by
  have h1 := (ZMod.intCast_eq_intCast_iff' a b n).1 h
  rwa [Int.emod_eq_of_lt a0 a1, Int.emod_eq_of_lt b0 b1] at h1

/-- the block number is determined -/
theorem block {l l' X u u' : ℤ} (h : l * X + u = l' * X + u') (u0 : 0 < u) (u1 : u < X) (v0 : 0 < u') (v1 : u' < X) : l = l' := by
  rcases lt_trichotomy l l' with h1 | h1 | h1
  · exfalso
    have : (l + 1) * X ≤ l' * X := mul_le_mul_of_nonneg_right (by omega) (by linarith)
    linarith
  · exact h1
  · exfalso
    have : (l' + 1) * X ≤ l * X := mul_le_mul_of_nonneg_right (by omega) (by linarith)
    linarith

end DPack
open DPack

section
variable {k n : ℕ}

/-- (C4) module PT4DimPack. Text (6.1): pairwise disjoint boxes in the free region. -/
theorem packing_dim {m : ℕ} (hn : 200 ≤ n) (q M : ℕ) (hq : 1 ≤ q) (hM : M ≤ (n / 16 / (300 * (m + 1) * q)) ^ (m + 1)) :
    ∃ c : Fin M → Ce (m + 1) n, (∀ i t, Bx q (c i) t → Fr t) ∧ ∀ i j t, Bx q (c i) t → Bx q (c j) t → i = j := by
  obtain ⟨X, hX⟩ : ∃ X, X = 300 * (m + 1) * q := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = n / 16 := ⟨_, rfl⟩
  rw [← hX, ← hL] at hM
  obtain ⟨φ⟩ : Nonempty (Fin M ↪ (Fin (m + 1) → Fin (L / X))) := Function.Embedding.nonempty_of_card_le (by simpa using hM)
  -- the half side
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = 150 * ((m + 1 : ℕ) : ℤ) * (q : ℤ) := ⟨_, rfl⟩
  have hXY : (X : ℤ) = 2 * Y := by rw [hX, hY]; push_cast; ring
  have hl : ∀ l : Fin (L / X), ((l : ℕ) : ℤ) * X + X ≤ L := by
    intro l
    have h1 : ((l : ℕ) + 1) * X ≤ L := (Nat.mul_le_mul_right _ l.2).trans (Nat.div_mul_le_self _ _)
    have h2 : (((l : ℕ) + 1 : ℕ) : ℤ) * X ≤ L := by exact_mod_cast h1
    push_cast at h2; linarith
  -- the places of a cell as integers
  let b : Fin (m + 1) → ℤ := fun j => if j = 0 then ((n / 2 : ℕ) : ℤ) else 0
  let P : Fin M → Fin (m + 1) → ℤ → ℤ := fun i j a => b j + ((((φ i j : Fin (L / X)) : ℕ) : ℤ) * X + (Y + a))
  let c : Fin M → Ce (m + 1) n := fun i j => ((P i j 0 : ℤ) : ZMod n)
  have e : ∀ i j (a : ℤ), c i j + (a : ZMod n) = ((P i j a : ℤ) : ZMod n) := by
    intro i j a; simp only [c, P]; push_cast; ring
  have r : ∀ i j a, |a| < Y → 0 < P i j a - b j ∧ P i j a - b j < L := by
    intro i j a ha
    obtain ⟨a0, a1⟩ := abs_lt.1 ha
    have h1 := hl (φ i j)
    have h0 : 0 ≤ (((φ i j : Fin (L / X)) : ℕ) : ℤ) * X := by positivity
    simp only [P]
    constructor <;> linarith
  have hb : ∀ j, 0 ≤ b j ∧ b j + L ≤ n := by
    intro j; simp only [b]; split_ifs <;> constructor <;> omega
  refine ⟨c, fun i t ⟨a, ha, ht⟩ l => ?_, fun i i' t ⟨a, ha, ht⟩ ⟨a', ha', ht'⟩ => ?_⟩
  · rw [← hY] at ha
    have h0 := r i 0 (a 0) (ha 0)
    have h1 := r i l.succ (a l.succ) (ha l.succ)
    have b0 : b 0 = ((n / 2 : ℕ) : ℤ) := if_pos rfl
    have b1 : b l.succ = 0 := if_neg (Fin.succ_ne_zero l)
    rw [b0] at h0
    rw [b1] at h1
    refine ⟨(P i 0 (a 0) - 3 * P i l.succ (a l.succ)).toNat, by omega, by omega, ?_⟩
    rw [ht, ht, e, e, ← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
    push_cast; ring
  · rw [← hY] at ha ha'
    refine φ.injective (funext fun j => Fin.ext ?_)
    have h := ht' j
    rw [ht, e, e] at h
    have h0 := r i j _ (ha j)
    have h1 := r i' j _ (ha' j)
    have h2 := hb j
    have h3 : P i j (a j) = P i' j (a' j) := eq_mod h (by linarith) (by linarith) (by linarith) (by linarith)
    obtain ⟨a0, a1⟩ := abs_lt.1 (ha j)
    obtain ⟨a0', a1'⟩ := abs_lt.1 (ha' j)
    have h4 : (((φ i j : Fin (L / X)) : ℕ) : ℤ) = (((φ i' j : Fin (L / X)) : ℕ) : ℤ) := by
      refine block (X := X) (u := Y + a j) (u' := Y + a' j) ?_ (by linarith) (by linarith) (by linarith) (by linarith)
      simp only [P] at h3; linarith
    exact_mod_cast h4

end

end PT4.Dim

#print axioms PT4.Dim.packing_dim
