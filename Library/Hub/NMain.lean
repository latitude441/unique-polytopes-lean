/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.DimSix.Main
public import Library.Hub.Model

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The file fixes finite index types for the family of polytopes with n + 17 vertices.

Objects. V is the set of vertex names s_i, A_k, Z_k and F is the set of names of linear forms f_i, L_k, M_k, Om, W, U (i, k are natural numbers). For a length n, the names that are present are given by Ok and OkF: s_i for i < 15, A_k for 2k <= n + 1, Z_k for 2k <= n; f_i for i < 21, L_k for 1 <= k and 2k + 2 <= n, M_k for 3 <= k and 2k + 1 <= n, Om always, W for even n, U for odd n.

mem_forms. forms n is the finite set of the names f_i (i < 21), L_k (k < n), M_k (k < n), Om, W, U that satisfy OkF n. For each kind, OkF n puts the number i or k below the bound 21 or n that is used in the list. So the filter takes away nothing that is allowed, and membership is the condition OkF n.

toV_ok, toV_inj, toV_surj. The type Vx n is the disjoint union of an index set with 15 elements, one with floor((n+1)/2) + 1 elements and one with floor(n/2) + 1 elements. The map toV takes these to s_i, A_k, Z_k. The inequality k < floor((n+1)/2) + 1 is the same as 2k <= n + 1, and k < floor(n/2) + 1 is the same as 2k <= n. So toV has values in the present names (toV_ok), and each present name is a value (toV_surj). Names of different kinds are different, and in one kind the number determines the index (toV_inj).

card_Vx. The number of elements is 15 + floor((n+1)/2) + 1 + floor(n/2) + 1 = n + 17, because the two integer parts have the sum n.

dl_apply. dl(u) is the linear form that is the sum of u_i times the i-th coordinate. Its value at y is the sum of u_i y_i.

=== STATEMENTS
* mem_forms : For every natural number n and every form name f: f is in the finite set forms n if and only if OkF n f holds, that is, f is f_i with i < 21, or L_k with 1 <= k and 2k + 2 <= n, or M_k with 3 <= k and 2k + 1 <= n, or Om, or W with n even, or U with n odd.
  Reader verdict: FAITHFUL
* toV_ok : For every natural number n and every v in the index type Vx n, the vertex name toV(v) satisfies Ok n: it is s_i with i < 15, or A_k with 2k <= n + 1, or Z_k with 2k <= n.
  Reader verdict: FAITHFUL
* toV_inj : For every natural number n the map toV from Vx n to the vertex names is injective.
  Reader verdict: FAITHFUL
* toV_surj : For every natural number n and every vertex name v with Ok n v there is u in Vx n with toV(u) = v.
  Reader verdict: FAITHFUL
* card_Vx : For every natural number n the type Vx n has exactly n + 17 elements.
  Reader verdict: FAITHFUL
* dl_apply : For all u, y in R^5 the linear form dl(u) has the value sum of u_i y_i (i = 0, ..., 4) at y.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4

namespace HubN

/-! ## finite index types -/
/-- the forms of length n -/
noncomputable def forms (n : ℕ) : Finset F := by
  classical
  exact ((Finset.range 21).image F.f ∪ (Finset.range n).image F.L ∪ (Finset.range n).image F.M ∪ {F.Om, F.W, F.U}).filter (OkF n)

theorem mem_forms {n : ℕ} (f : F) : f ∈ forms n ↔ OkF n f := by
  rcases f with i | k | k | _ | _ | _ <;> simp [forms, OkF] <;> omega

/-- the vertices of length n -/
abbrev Vx (n : ℕ) := Fin 15 ⊕ Fin ((n + 1) / 2 + 1) ⊕ Fin (n / 2 + 1)

def toV {n : ℕ} : Vx n → V
  | .inl i => .s i | .inr (.inl k) => .A k | .inr (.inr k) => .Z k

theorem toV_ok {n : ℕ} (v : Vx n) : Ok n (toV v) := by
  rcases v with i | k | k
  · exact i.2
  · have h : (k : ℕ) < (n + 1) / 2 + 1 := k.2
    show 2 * (k : ℕ) ≤ n + 1; omega
  · have h : (k : ℕ) < n / 2 + 1 := k.2
    show 2 * (k : ℕ) ≤ n; omega

theorem toV_inj {n : ℕ} : Function.Injective (toV : Vx n → V) := by
  rintro (i | k | k) (j | m | m) h <;> simp only [toV, V.s.injEq, V.A.injEq, V.Z.injEq, reduceCtorEq] at h <;> rw [Fin.ext h]

theorem toV_surj {n : ℕ} (v : V) (hv : Ok n v) : ∃ u : Vx n, toV u = v := by
  rcases v with i | k | k
  · exact ⟨.inl ⟨i, hv⟩, rfl⟩
  · have h : 2 * k ≤ n + 1 := hv
    exact ⟨.inr (.inl ⟨k, by omega⟩), rfl⟩
  · have h : 2 * k ≤ n := hv
    exact ⟨.inr (.inr ⟨k, by omega⟩), rfl⟩

theorem card_Vx (n : ℕ) : Fintype.card (Vx n) = n + 17 := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; omega

/-! ## homogeneous polytope and projective uniqueness -/
/-- a vector as a linear form -/
noncomputable def dl (u : E5) : Dual ℝ E5 := ∑ i, u i • LinearMap.proj i

theorem dl_apply (u y : E5) : dl u y = u ⬝ᵥ y := by simp [dl, dotProduct]

end HubN

end PT4
