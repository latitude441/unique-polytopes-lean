/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlagCounterexample.FacA

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. The columns are 0, 1, ..., n-1 with n = N1 + 101 and the rows are 0, ..., m-1 with m = M1 + 101 (the case without further columns). A vector (x0, ..., x4) of R^5 stands for the function x0 + x1 x + x2 x^2 + x3 z + x4 z^2. The vertices are the sides of the two polygons and the caps: for a column i < n-1 the function (x - i)(x - i - 1), for the last column i = n-1 the function x (n - 1 - x), in the same way for the rows, and the given caps. For p, q in R^2 let T_(p,q)(x) = x0 + p1 x1 + p2 x2 + q1 x3 + q2 x4. Let s_n(t,p) = p2 - (2t+1) p1 + t(t+1) for t < n-1 and s_n(n-1,p) = (n-1) p1 - p2. The polygon PP(n) is the set of the p with s_n(t,p) >= 0 for all t < n. The points of R^4 are the vertex vectors divided by a height, the sum of the forms of all valid cells; it is a linear form that is > 0 at all vertex vectors (vec_pos).

T_inl, T_inr. The coefficients of (x - i)(x - i - 1) are i(i+1), -(2i+1), 1, and those of x (n-1-x) are 0, n-1, -1. So T at the vertex of the column i is s_n(i,p); in the same way T at the vertex of the row j is s_m(j,q).

lead. Let n >= 3 and let y0, y1, y2 satisfy y2 - y1 >= 0, (n-1) y1 - y2 >= 0 and y2 - (2n-3) y1 + (n-2)(n-1) y0 >= 0. The first two add to (n-2) y1 >= 0, so y1 >= 0. The last two add to (n-2)(n-1) y0 >= (n-2) y1 >= 0, so y0 >= 0. If y0 = 0, then y1 = 0, and then y2 >= 0 and -y2 >= 0, so y2 = 0.

point_of. Let Z be a face of the polytope that is not the set of all vertices. So there is an affine function on R^4 that is >= 0 at all vertices and is 0 exactly on Z. Multiply by the height: this gives a linear form phi on R^5 that is >= 0 at all vertex vectors and is 0 exactly for those in Z. Let y0, ..., y4 be its coefficients. The values of phi at the vertices of the columns 0, n-1 and n-2 are the three numbers of lead for (y0, y1, y2). The rows 0, m-1 and m-2 give the same for (y0, y3, y4). So y0 >= 0. If y0 = 0, then all y are 0, so phi = 0 and Z is the set of all vertices, a contradiction. So y0 > 0. Put p = (y1/y0, y2/y0) and q = (y3/y0, y4/y0). Then T_(p,q) = phi/y0. This form is >= 0 at all vertex vectors and is 0 exactly on Z. By T_inl and T_inr its values at the vertices of the columns and rows are the numbers s_n(t,p) and s_m(r,q), so p lies in PP(n) and q in PP(m).

=== STATEMENTS
* T_inl : For all p, q in R^2 and each column label i in Z/n, n = N1 + 101 (no further columns, any family of caps): T_(p,q) at the vertex vector of the column i is s_n(i,p), where i is read as a number from 0 to n-1, s_n(t,p) = p2 - (2t+1) p1 + t(t+1) for t + 1 < n, and s_n(t,p) = (n-1) p1 - p2 otherwise.
  Reader verdict: FAITHFUL
* T_inr : For all p, q in R^2 and each row label j in Z/m, m = M1 + 101: T_(p,q) at the vertex vector of the row j is s_m(j,q), with the same function s.
  Reader verdict: FAITHFUL
* point_of : Let N1, M1 and a family of caps C with a set K of indices satisfy the layout conditions Sys with no further columns: positive coefficients; each cap is > 0 where x >= N1 or z >= M1; no cap is negative at a cell (integers x in 0..N1 and z in 0..M1) at which a cap is 0; each cap with index in K is determined up to a factor by the cells at which it is 0. Let Z be the vertex set of a face of the polytope in R^4, that is, the set of the vertices at which some affine function that is >= 0 at all vertices is 0, and let Z not be the set of all vertices. Then there are p in the polygon PP(N1 + 101) and q in the polygon PP(M1 + 101) such that for every vertex v the form T_(p,q) is >= 0 at the vector of v, and it is 0 there if and only if v lies in Z.
  Reader verdict: FAITHFUL
-/

open Module PT4.Red PT4.Arith Topology

namespace PT4.Acn

/-! ## 1. The point of a proper face -/

section
variable {ι : Type} {N1 M1 : ℕ} {C : ι → Ell} {K : ι → Prop}

theorem T_inl (p q : ℝ × ℝ) (i : ZMod (nn N1 ∅)) : T p q (vec N1 M1 ∅ C (.inl i)) = sv (nn N1 ∅) i.val p := by
  have hi := ZMod.val_lt i
  have e : T p q (vec N1 M1 ∅ C (.inl i)) = side (nn N1 ∅) (fun t => (t : ℝ)) i.val 0 + p.1 * side (nn N1 ∅) (fun t => (t : ℝ)) i.val 1 + p.2 * side (nn N1 ∅) (fun t => (t : ℝ)) i.val 2 := by
    rw [← side_col, ← side_col, ← side_col]; simp [T, vec]
  rw [e]
  by_cases h : i.val + 1 < nn N1 ∅
  · simp [side, sv, h]; ring
  · have hn : ((nn N1 ∅ : ℕ) : ℝ) = i.val + 1 := by exact_mod_cast (by omega : nn N1 ∅ = i.val + 1)
    simp only [side, sv, h, if_false, hn]; simp; ring

theorem T_inr (p q : ℝ × ℝ) (j : ZMod (mm M1)) : T p q (vec N1 M1 ∅ C (.inr (.inl j))) = sv (mm M1) j.val q := by
  have hi := ZMod.val_lt j
  have e : T p q (vec N1 M1 ∅ C (.inr (.inl j))) = side (mm M1) (fun t => (t : ℝ)) j.val 0 + q.1 * side (mm M1) (fun t => (t : ℝ)) j.val 1 + q.2 * side (mm M1) (fun t => (t : ℝ)) j.val 2 := by
    simp [T, vec]
  rw [e]
  by_cases h : j.val + 1 < mm M1
  · simp [side, sv, h]; ring
  · have hn : ((mm M1 : ℕ) : ℝ) = j.val + 1 := by exact_mod_cast (by omega : mm M1 = j.val + 1)
    simp only [side, sv, h, if_false, hn]; simp; ring

/-- three sides give the sign of the constant -/
theorem lead {n : ℕ} (hn : 3 ≤ n) {y0 y1 y2 : ℝ} (a0 : 0 ≤ y2 - y1) (a1 : 0 ≤ ((n : ℝ) - 1) * y1 - y2) (a2 : 0 ≤ y2 - (2 * ((n : ℝ) - 2) + 1) * y1 + ((n : ℝ) - 2) * ((n : ℝ) - 2 + 1) * y0) :
    0 ≤ y0 ∧ (y0 = 0 → y1 = 0 ∧ y2 = 0) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have b1 : 0 ≤ y1 := by
    by_contra q
    have : ((n : ℝ) - 2) * y1 < 0 := mul_neg_of_pos_of_neg (by linarith) (not_le.1 q)
    linarith
  have pp : 0 < ((n : ℝ) - 2) * ((n : ℝ) - 2 + 1) := mul_pos (by linarith) (by linarith)
  have b2 : 0 ≤ ((n : ℝ) - 2) * y1 := mul_nonneg (by linarith) b1
  refine ⟨?_, fun h => ?_⟩
  · by_contra q
    have := mul_neg_of_pos_of_neg pp (not_le.1 q)
    linarith
  · rw [h, mul_zero, add_zero] at a2
    have : ((n : ℝ) - 2) * y1 = 0 := le_antisymm (by linarith) b2
    have c1 := (mul_eq_zero.1 this).resolve_left (by linarith)
    rw [c1] at a0 a1
    exact ⟨c1, by linarith⟩

theorem point_of (hA : Sys N1 M1 ∅ C K) {Z : Set (Vtx ι N1 M1 ∅)} (hZ : PU6.IsFace (pol N1 M1 ∅ C) Z) (hne : Z ≠ Set.univ) :
    ∃ p q, PP (nn N1 ∅) p ∧ PP (mm M1) q ∧ ∀ v, 0 ≤ T p q (vec N1 M1 ∅ C v) ∧ (T p q (vec N1 M1 ∅ C v) = 0 ↔ v ∈ Z) := by
  obtain ⟨b, c, hpos, hZ⟩ := hZ
  let φ : Dual ℝ (Fin 5 → ℝ) := b • hL N1 M1 ∅ C + ∑ k : Fin 4, c k • LinearMap.proj k.succ
  have hφ : ∀ v, φ (vec N1 M1 ∅ C v) = hgt N1 M1 ∅ C (vec N1 M1 ∅ C v) * (b + ∑ k, c k * pol N1 M1 ∅ C v k) := by
    intro v
    have hp := vec_pos hA v
    simp only [φ, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.proj_apply, hL_apply, smul_eq_mul, mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      show c k * vec N1 M1 ∅ C v k.succ = _ * (c k * (vec N1 M1 ∅ C v k.succ / _))
      field_simp
  have hφ0 : ∀ v, 0 ≤ φ (vec N1 M1 ∅ C v) ∧ (φ (vec N1 M1 ∅ C v) = 0 ↔ v ∈ Z) := by
    intro v
    rw [hφ v, hZ]
    refine ⟨mul_nonneg (vec_pos hA v).le (hpos v), ?_⟩
    rw [mul_eq_zero]
    exact ⟨fun h => h.resolve_left (vec_pos hA v).ne', Or.inr⟩
  obtain ⟨y0, hy0⟩ : ∃ y, y = φ (Pi.single 0 1) := ⟨_, rfl⟩
  obtain ⟨y1, hy1⟩ : ∃ y, y = φ (Pi.single 1 1) := ⟨_, rfl⟩
  obtain ⟨y2, hy2⟩ : ∃ y, y = φ (Pi.single 2 1) := ⟨_, rfl⟩
  obtain ⟨y3, hy3⟩ : ∃ y, y = φ (Pi.single 3 1) := ⟨_, rfl⟩
  obtain ⟨y4, hy4⟩ : ∃ y, y = φ (Pi.single 4 1) := ⟨_, rfl⟩
  have hd : ∀ e : Fin 5 → ℝ, φ e = e 0 * y0 + e 1 * y1 + e 2 * y2 + e 3 * y3 + e 4 * y4 := by
    intro e; rw [dual5 φ e, hy0, hy1, hy2, hy3, hy4]
  have n3 : 3 ≤ nn N1 ∅ := by simp only [nn]; omega
  have m3 : 3 ≤ mm M1 := by simp only [mm]; omega
  -- the three sides
  have L1 := lead (y0 := y0) (y1 := y1) (y2 := y2) n3 (by
      have := (hφ0 (.inl ((0 : ℕ) : ZMod (nn N1 ∅)))).1
      rw [hd, vecV (by omega)] at this
      simp at this; linarith) (by
      have := (hφ0 (.inl ((nn N1 ∅ - 1 : ℕ) : ZMod (nn N1 ∅)))).1
      rw [hd] at this
      have v : ((nn N1 ∅ - 1 : ℕ) : ZMod (nn N1 ∅)).val = nn N1 ∅ - 1 := ZMod.val_natCast_of_lt (by omega)
      have e : ∀ x : ℝ × ℝ, T x (0, 0) (vec N1 M1 ∅ C (.inl ((nn N1 ∅ - 1 : ℕ) : ZMod (nn N1 ∅)))) = ((nn N1 ∅ : ℕ) - 1) * x.1 - x.2 := by
        intro x; rw [T_inl, v]; simp only [sv, show ¬ (nn N1 ∅ - 1 + 1 < nn N1 ∅) by omega, if_false]
      have e0 := e (0, 0); have e1 := e (1, 0); have e2 := e (0, 1)
      have z3 : vec N1 M1 ∅ C (.inl ((nn N1 ∅ - 1 : ℕ) : ZMod (nn N1 ∅))) 3 = 0 := rfl
      have z4 : vec N1 M1 ∅ C (.inl ((nn N1 ∅ - 1 : ℕ) : ZMod (nn N1 ∅))) 4 = 0 := rfl
      simp only [T, zero_mul, one_mul, add_zero, mul_zero, mul_one, sub_zero, zero_sub] at e0 e1 e2
      rw [z3, z4, e0, show vec N1 M1 ∅ C (.inl ((nn N1 ∅ - 1 : ℕ) : ZMod (nn N1 ∅))) 1 = (nn N1 ∅ : ℕ) - 1 by linarith,
        show vec N1 M1 ∅ C (.inl ((nn N1 ∅ - 1 : ℕ) : ZMod (nn N1 ∅))) 2 = -1 by linarith] at this
      linarith) (by
      have := (hφ0 (.inl ((nn N1 ∅ - 2 : ℕ) : ZMod (nn N1 ∅)))).1
      rw [hd, vecV (by omega), Nat.cast_sub (by omega : 2 ≤ nn N1 ∅)] at this
      simp at this; push_cast at this ⊢; simp only [Finset.card_empty, Nat.cast_zero, add_zero]; linarith)
  have L2 := lead (y0 := y0) (y1 := y3) (y2 := y4) m3 (by
      have := (hφ0 (.inr (.inl ((0 : ℕ) : ZMod (mm M1))))).1
      rw [hd, vecU (by omega)] at this
      simp at this; linarith) (by
      have := (hφ0 (.inr (.inl ((mm M1 - 1 : ℕ) : ZMod (mm M1))))).1
      rw [hd] at this
      have v : ((mm M1 - 1 : ℕ) : ZMod (mm M1)).val = mm M1 - 1 := ZMod.val_natCast_of_lt (by omega)
      have e : ∀ x : ℝ × ℝ, T (0, 0) x (vec N1 M1 ∅ C (.inr (.inl ((mm M1 - 1 : ℕ) : ZMod (mm M1))))) = ((mm M1 : ℕ) - 1) * x.1 - x.2 := by
        intro x; rw [T_inr, v]; simp only [sv, show ¬ (mm M1 - 1 + 1 < mm M1) by omega, if_false]
      have e0 := e (0, 0); have e1 := e (1, 0); have e2 := e (0, 1)
      have z3 : vec N1 M1 ∅ C (.inr (.inl ((mm M1 - 1 : ℕ) : ZMod (mm M1)))) 1 = 0 := rfl
      have z4 : vec N1 M1 ∅ C (.inr (.inl ((mm M1 - 1 : ℕ) : ZMod (mm M1)))) 2 = 0 := rfl
      simp only [T, zero_mul, one_mul, add_zero, mul_zero, mul_one, sub_zero, zero_sub] at e0 e1 e2
      rw [z3, z4, e0, show vec N1 M1 ∅ C (.inr (.inl ((mm M1 - 1 : ℕ) : ZMod (mm M1)))) 3 = (mm M1 : ℕ) - 1 by linarith,
        show vec N1 M1 ∅ C (.inr (.inl ((mm M1 - 1 : ℕ) : ZMod (mm M1)))) 4 = -1 by linarith] at this
      linarith) (by
      have := (hφ0 (.inr (.inl ((mm M1 - 2 : ℕ) : ZMod (mm M1))))).1
      rw [hd, vecU (by omega), Nat.cast_sub (by omega : 2 ≤ mm M1)] at this
      simp at this; push_cast at this ⊢; linarith)
  have p0 : 0 < y0 := by
    refine lt_of_le_of_ne L1.1 fun h => hne ?_
    obtain ⟨u1, u2⟩ := L1.2 h.symm
    obtain ⟨u3, u4⟩ := L2.2 h.symm
    refine Set.eq_univ_of_forall fun v => (hφ0 v).2.1 ?_
    rw [hd, ← h, u1, u2, u3, u4]; ring
  have hT : ∀ e : Fin 5 → ℝ, T (y1 / y0, y2 / y0) (y3 / y0, y4 / y0) e = φ e / y0 := by
    intro e; rw [hd]; simp only [T]; field_simp
  have fin : ∀ v, 0 ≤ T (y1 / y0, y2 / y0) (y3 / y0, y4 / y0) (vec N1 M1 ∅ C v) ∧ (T (y1 / y0, y2 / y0) (y3 / y0, y4 / y0) (vec N1 M1 ∅ C v) = 0 ↔ v ∈ Z) := by
    intro v
    rw [hT]
    refine ⟨div_nonneg (hφ0 v).1 p0.le, ?_⟩
    rw [div_eq_zero_iff, ← (hφ0 v).2]
    exact ⟨fun h => h.resolve_right p0.ne', Or.inl⟩
  refine ⟨_, _, fun t ht => ?_, fun r hr => ?_, fin⟩
  · have := (fin (.inl ((t : ℕ) : ZMod (nn N1 ∅)))).1
    rwa [T_inl, ZMod.val_natCast_of_lt ht] at this
  · have := (fin (.inr (.inl ((r : ℕ) : ZMod (mm M1))))).1
    rwa [T_inr, ZMod.val_natCast_of_lt hr] at this

end

end PT4.Acn

#print axioms PT4.Acn.point_of
