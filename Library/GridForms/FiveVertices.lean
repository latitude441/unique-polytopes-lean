/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.FlagCounterexample.End
public import Library.GridForms.Facets
public import Library.GridForms.Model

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 12.5 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization" (theorem five_gen).

Objects. Let a, b be natural numbers, N1 = 17a + 1, M1 = 14b + 1. The columns are 0, ..., N1 + 100 and the rows 0, ..., M1 + 100. The functions F(x, z) = e0 + e1 x + e2 x^2 + e3 z + e4 z^2 are given by their coefficients e in R^5. The names are v_t (one for each column), u_r (one for each row), the caps (i, j, kappa) with i < a, j < b and kappa one of the six caps R1, R2, R3, R4, W1, W2, moved by (12 + 17i, 6 + 14j), and the names of the caps C0. vec(name) is the coefficient vector of the function. The seven points of Table 12.1 are s_nu = (k + tau, l) with
  nu:   1   2   3   4   5   6   7
  k:    0  -2   1   1  -2  -2  -1
  tau: 1/10 1/4 2/5 9/10 1/5 3/5 9/10
  l:    0   3   4   0   1   4   5
and the two caps with the value 0 at s_nu are W1, W2 for nu = 1, 2, 3; R3, W1 for nu = 4; R4, W1 for nu = 5; R1, W2 for nu = 6; R2, W2 for nu = 7. In the copy (i, j) the point s_nu is inside the grid edge from (k', l') to (k' + 1, l') with k' = 12 + 17i + k and l' = 6 + 14j + l. The value of a function F at such a point is edgeVal = (1 - tau) F(k', l') + tau F(k' + 1, l').

acn_model. The polytope P(a, b) (acn) is defined from the functions by a linear bijection Theta: by construction vec(y) is the positive number l(y) times Theta(1, vertex y). The statement records this property.

five_gen. Let p be a family of points of R^4 over the names with vec(y) = l(y) Theta(1, p_y), l(y) > 0, for some linear bijection Theta. Fix a copy (i, j) and a point s_nu.
The tables. tab_num is a finite check: it compares the numbering of the seven points here with the numbering that the construction uses. So (k', l') and tau are those of the special point of the construction, and edgeVal is the linear form of this special point.
Signs and zeros. By the lemma spec_val this form is >= 0 at all functions of the names, and it is 0 exactly at v_k', u_(l'-1), u_l' and the two caps of the copy named above. For the side functions this holds because v_k' is the only v that is 0 at both columns k' and k' + 1, and u_r is 0 in the row l' exactly for r = l' - 1 and r = l'. For the caps of the same copy the values are the finite table of the unit. All other caps are positive at both ends of the grid edge. So the zero set is the set 'five', and the first and the third claims hold.
Facet. By face_form the zero set is the index set of a face of p. It is a proper face: v_(k'+1) is not in it. The functions v_k', u_(l'-1), u_l' and the first of the two caps, w, are linearly independent: let c0 v_k' + c1 u_(l'-1) + c2 u_l' + c3 w = 0. At the cell (k', l') the first three functions are 0, and w is not 0 there (tab_ne, a finite check). So c3 = 0. The coefficients of x^2, z and z^2 then give c0 = 0, c1 = 0 and c2 = 0. So the face contains four affinely independent points, its dimension is 3, and it is a facet (facet_of).
Number. The five names are different: l' - 1 and l' are different modulo M1 + 101, and the two caps are different by the table. So the facet has exactly five vertices.

=== STATEMENTS
* acn_model : For all natural numbers a, b there are a linear bijection Theta from R x R^4 to R^5 and a real function l on the names of the polytope P(a, b) such that for every name y, l(y) > 0 and vec(y) = l(y) Theta(1, P(a,b)_y). Here vec(y) is the coefficient vector (of 1, x, x^2, z, z^2) of the function with the name y, for the columns 0, ..., 17a + 101 and the rows 0, ..., 14b + 101, and P(a,b)_y in R^4 is the point with the name y in the definition of the family acn(a, b).
  Reader verdict: FAITHFUL
* five_gen : Let a, b be natural numbers, p a family of points of R^4 over the names of P(a, b), Theta a linear bijection from R x R^4 to R^5 and l a function on the names with l(y) > 0 and vec(y) = l(y) Theta(1, p_y) for all names y. Let i < a, j < b and nu one of the seven point numbers, with tau = tau_nu, k' = 12 + 17i + k_nu, l' = 6 + 14j + l_nu, where (k, 20 tau, l) for nu = 1, ..., 7 is (0,2,0), (-2,5,3), (1,8,4), (1,18,0), (-2,4,1), (-2,12,4), (-1,18,5). For a name y let E(y) = (1 - tau) F_y(k', l') + tau F_y(k' + 1, l'), where F_y is the function of y. Then: E(y) >= 0 for all names y; the set {y : E(y) = 0} is a facet of p (it is the index set of a face, and the direction space of its points has dimension 3); this set is equal to {v_k', u_(l'-1), u_l', the two caps of the copy (i, j) named for nu}, which are W1 and W2 for nu = 1, 2, 3, R3 and W1 for nu = 4, R4 and W1 for nu = 5, R1 and W2 for nu = 6, R2 and W2 for nu = 7; and it has exactly 5 elements. (The statement does not assume that p is the vertex list of a polytope.)
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module PT4.Red PT4.Arith PT4.Acn

namespace PT4.PapForm

/-- (12.4): the value F[e] at the point e = (k + tau, l) inside the grid edge of (k,l), (k+1,l) -/
def edgeVal (k : ℝ) (τ : ℝ) (l : ℝ) (F : ℝ → ℝ → ℝ) : ℝ := (1 - τ) * F k l + τ * F (k + 1) l

/-- the places of s_1, .., s_7 in Table 12.1: s = (k + tau, l) -/
def kk : Fin 7 → ℤ := ![0, -2, 1, 1, -2, -2, -1]

def nt : Fin 7 → ℤ := ![2, 5, 8, 18, 4, 12, 18]

noncomputable def tt (ν : Fin 7) : ℝ := (nt ν : ℝ) / 20

def ll : Fin 7 → ℤ := ![0, 3, 4, 0, 1, 4, 5]

/-- the two caps with the value 0 at s_nu: 0, .., 5 are R1, R2, R3, R4, W1, W2 -/
def z1 : Fin 7 → Fin 6 := ![4, 4, 4, 2, 3, 0, 1]

def z2 : Fin 7 → Fin 6 := ![5, 5, 5, 4, 4, 5, 5]

/-- the number of the point in the list -/
def num : Fin 7 → Fin 7 := ![0, 1, 2, 5, 6, 3, 4]

theorem tab_num : ∀ ν : Fin 7, kk ν = (sk (num ν) : ℕ) - 2 ∧ nt ν = sn (num ν) ∧ ll ν = (sr (num ν) : ℕ) ∧ z1 ν = s1 (num ν) ∧ z2 ν = s2 (num ν) ∧ z1 ν ≠ z2 ν := by decide +kernel

theorem tab_ne : ∀ ν : Fin 7, Pz (z1 ν) (kk ν) (ll ν) ≠ 0 := by decide +kernel

section

variable {a b : ℕ}

/-- the cell (k,l) of the point s_nu of the copy (i,j) -/
def kC (i : Fin a) (ν : Fin 7) : ℤ := 12 + 17 * (i : ℕ) + kk ν

def lC (j : Fin b) (ν : Fin 7) : ℤ := 6 + 14 * (j : ℕ) + ll ν

/-- P(a,b) is the polytope of the functions: one linear bijection maps the vector of each function to a positive multiple of (1, vertex) -/
theorem acn_model (a b : ℕ) : ∃ (Θ : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)) (l : _ → ℝ), ∀ v, 0 < l v ∧
    vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) v = l v • Θ (1, acn a b v) :=
  ⟨tht (gad_sys a b), _, fun v => ⟨vec_pos (gad_sys a b) v, tht_pol (gad_sys a b) v⟩⟩

/-- the five names -/
def five (i : Fin a) (j : Fin b) (ν : Fin 7) : Set (Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅) :=
  {.inl ((kC i ν : ℤ) : ZMod _), .inr (.inl ((lC j ν - 1 : ℤ) : ZMod _)), .inr (.inl ((lC j ν : ℤ) : ZMod _)),
    .inr (.inr (.inl (i, j, z1 ν))), .inr (.inr (.inl (i, j, z2 ν)))}

/-- Lemma 12.5 for every polytope p with these vertex names that is a chart of the functions, as in Lemma 8.1(a) -/
theorem five_gen (a b : ℕ) (p : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅ → Fin 4 → ℝ) (Θ : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)) (l : Vtx (Gi a b) (17 * a + 1) (14 * b + 1) ∅ → ℝ) (hl : ∀ v, 0 < l v)
    (hv : ∀ v, vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) v = l v • Θ (1, p v)) (i : Fin a) (j : Fin b) (ν : Fin 7) :
    (∀ v, 0 ≤ edgeVal (kC i ν) (tt ν) (lC j ν) (fn (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) v))) ∧
    IsFacet p {v | edgeVal (kC i ν) (tt ν) (lC j ν) (fn (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) v)) = 0} ∧
    {v | edgeVal (kC i ν) (tt ν) (lC j ν) (fn (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) v)) = 0} = five i j ν ∧
    {v | edgeVal (kC i ν) (tt ν) (lC j ν) (fn (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) v)) = 0}.ncard = 5 := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := tab_num ν
  obtain ⟨-, -, b1, b2⟩ := tabB (num ν)
  have hi := i.isLt
  have hj := j.isLt
  set s : Gs a b := (i, j, num ν) with hs
  have ek : kC i ν = (pk s : ℕ) := by simp only [kC, pk, hs, n1]; push_cast; ring
  have el : lC j ν = (pr s : ℕ) := by simp only [lC, pr, hs, n3]; push_cast; ring
  have r1 : 1 ≤ pr s := by simp only [pr]; omega
  have bk : pk s + 2 < 17 * a + 1 := by simp only [pk, hs]; omega
  have bl : pr s + 1 < 14 * b + 1 := by simp only [pr, hs]; omega
  have nA : nn (17 * a + 1) ∅ = 17 * a + 102 := by simp only [nn, Finset.card_empty]
  have mB : mm (14 * b + 1) = 14 * b + 102 := rfl
  -- the value is the form of the library
  have ev : ∀ e : Fin 5 → ℝ, edgeVal (kC i ν) (tt ν) (lC j ν) (fn e) = PT4.Red.T (spt (px s) (pk s)) (pt (pr s : ℝ)) e := by
    intro e
    rw [ek, el, pk_px]
    simp only [edgeVal, fn, PT4.Red.T, spt, pt, tt, n2, hs]
    push_cast; ring
  have val := fun v => spec_val (gad_spc a b) s v
  have zero : ∀ v, edgeVal (kC i ν) (tt ν) (lC j ν) (fn (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) v)) = 0 ↔ v ∈ five i j ν := by
    intro v
    rw [ev, (val v).2]
    have vk : ((pk s : ℕ) : ZMod (nn (17 * a + 1) ∅)).val = pk s := ZMod.val_natCast_of_lt (by omega)
    have vl : ((pr s : ℕ) : ZMod (mm (14 * b + 1))).val = pr s := ZMod.val_natCast_of_lt (by omega)
    have vl' : ((pr s - 1 : ℕ) : ZMod (mm (14 * b + 1))).val = pr s - 1 := ZMod.val_natCast_of_lt (by omega)
    have cl' : ((lC j ν - 1 : ℤ) : ZMod (mm (14 * b + 1))) = ((pr s - 1 : ℕ) : ZMod (mm (14 * b + 1))) := by
      rw [el, Nat.cast_sub r1]; push_cast; ring
    have ck : ((kC i ν : ℤ) : ZMod (nn (17 * a + 1) ∅)) = ((pk s : ℕ) : ZMod _) := by rw [ek, Int.cast_natCast]
    have cl : ((lC j ν : ℤ) : ZMod (mm (14 * b + 1))) = ((pr s : ℕ) : ZMod _) := by rw [el, Int.cast_natCast]
    simp only [five, Set.mem_insert_iff, Set.mem_singleton_iff, ck, cl, cl']
    rcases v with t | r | c | d
    · simp only [SI, Sum.inl.injEq, reduceCtorEq, or_false]
      exact ⟨fun h => ZMod.val_injective _ (h.trans vk.symm), fun h => by rw [h, vk]⟩
    · simp only [SI, reduceCtorEq, false_or, Sum.inr.injEq, Sum.inl.injEq, or_false]
      constructor
      · rintro (h | h)
        · exact .inl (ZMod.val_injective _ (by rw [vl']; omega))
        · exact .inr (ZMod.val_injective _ (by rw [vl]; omega))
      · rintro (h | h)
        · left; rw [h, vl']; omega
        · right; rw [h, vl]
    · simp only [SI, reduceCtorEq, false_or, Sum.inr.injEq, Sum.inl.injEq, p1, p2, hs, n4, n5]
    · simp only [SI, reduceCtorEq, false_or, Sum.inr.injEq]
  have hset : {v | edgeVal (kC i ν) (tt ν) (lC j ν) (fn (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) v)) = 0} = five i j ν := Set.ext zero
  refine ⟨fun v => by rw [ev]; exact (val v).1, ?_, hset, ?_⟩
  · have hf : PU6.IsFace p {v | edgeVal (kC i ν) (tt ν) (lC j ν) (fn (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) v)) = 0} :=
      face_form Θ _ p l hl hv (TL (spt (px s) (pk s)) (pt (pr s : ℝ))) _ fun v => by
        show 0 ≤ PT4.Red.T _ _ _ ∧ (PT4.Red.T _ _ _ = 0 ↔ _ = 0)
        rw [ev]; exact ⟨(val v).1, Iff.rfl⟩
    have mem : ∀ v, v ∈ five i j ν → v ∈ {v | edgeVal (kC i ν) (tt ν) (lC j ν) (fn (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) v)) = 0} := fun v h => (zero v).2 h
    have wk : vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) (.inl ((kC i ν : ℤ) : ZMod _)) = ![(pk s : ℝ) * (pk s + 1), -(2 * pk s + 1), 1, 0, 0] := by
      rw [ek, Int.cast_natCast]; exact vecV (by omega)
    have wl : vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) (.inr (.inl ((lC j ν : ℤ) : ZMod _))) = ![(pr s : ℝ) * (pr s + 1), 0, 0, -(2 * pr s + 1), 1] := by
      rw [el, Int.cast_natCast]; exact vecU (by omega)
    have wl' : vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) (.inr (.inl ((lC j ν - 1 : ℤ) : ZMod _))) = ![((pr s : ℝ) - 1) * pr s, 0, 0, -(2 * pr s - 1), 1] := by
      have e : ((lC j ν - 1 : ℤ) : ZMod (mm (14 * b + 1))) = ((pr s - 1 : ℕ) : ZMod (mm (14 * b + 1))) := by
        rw [el, Nat.cast_sub r1]; push_cast; ring
      rw [e, vecU (by omega)]
      have : ((pr s - 1 : ℕ) : ℝ) = (pr s : ℝ) - 1 := by rw [Nat.cast_sub r1, Nat.cast_one]
      rw [this]
      ext q
      fin_cases q <;> simp <;> ring
    have cap : fn (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) (.inr (.inr (.inl (i, j, z1 ν))))) (pk s) (pr s) ≠ 0 := by
      have h := T_vec (gad a b (i, j, z1 ν)) (pk s) (pr s)
      have h' : fn (gad a b (i, j, z1 ν)).vec (pk s) (pr s) = (gad a b (i, j, z1 ν)).F (pk s) (pr s) := by rw [← h]; simp only [fn, PT4.Red.T, pt]; ring
      show fn (gad a b (i, j, z1 ν)).vec (pk s) (pr s) ≠ 0
      rw [h', (ends i j (num ν) (z1 ν)).1, ← n1, ← n3]
      exact_mod_cast tab_ne ν
    refine facet_of Θ _ _ _ hl hv hf ?_
      ![.inl ((kC i ν : ℤ) : ZMod _), .inr (.inl ((lC j ν - 1 : ℤ) : ZMod _)), .inr (.inl ((lC j ν : ℤ) : ZMod _)), .inr (.inr (.inl (i, j, z1 ν)))] ?_ ?_
    · refine ⟨.inl ((pk s + 1 : ℕ) : ZMod _), fun h => ?_⟩
      have h : edgeVal (kC i ν) (tt ν) (lC j ν) (fn (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) (.inl ((pk s + 1 : ℕ) : ZMod _)))) = 0 := h
      rw [ev, (val _).2] at h
      have h : ((pk s + 1 : ℕ) : ZMod (nn (17 * a + 1) ∅)).val = pk s := h
      rw [ZMod.val_natCast_of_lt (by omega)] at h
      omega
    · intro q
      apply mem
      fin_cases q
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl rfl)))
    · intro c hc
      rw [Fin.sum_univ_four] at hc
      change c 0 • vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) (.inl ((kC i ν : ℤ) : ZMod _)) + c 1 • vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) (.inr (.inl ((lC j ν - 1 : ℤ) : ZMod _))) +
        c 2 • vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) (.inr (.inl ((lC j ν : ℤ) : ZMod _))) + c 3 • vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) (.inr (.inr (.inl (i, j, z1 ν)))) = 0 at hc
      rw [wk, wl, wl'] at hc
      generalize vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) (.inr (.inr (.inl (i, j, z1 ν)))) = w at hc cap
      have h0 := congrFun hc 0
      have h1 := congrFun hc 1
      have h2 := congrFun hc 2
      have h3 := congrFun hc 3
      have h4 := congrFun hc 4
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, zero_add, mul_one] at h0 h1 h2 h3 h4
      have c3 : c 3 = 0 := by
        have : c 3 * fn w (pk s) (pr s) = 0 := by
          simp only [fn]; linear_combination h0 + (pk s : ℝ) * h1 + (pk s : ℝ) ^ 2 * h2 + (pr s : ℝ) * h3 + (pr s : ℝ) ^ 2 * h4
        exact (mul_eq_zero.1 this).resolve_right cap
      rw [c3] at h0 h1 h2 h3 h4
      have c0 : c 0 = 0 := by linarith
      have c1 : c 1 = 0 := by linear_combination h3 / 2 + (2 * (pr s : ℝ) + 1) / 2 * h4
      have c2 : c 2 = 0 := by linarith
      intro q
      fin_cases q
      exacts [c0, c1, c2, c3]
  · rw [hset]
    have ne1 : ((lC j ν - 1 : ℤ) : ZMod (mm (14 * b + 1))) ≠ ((lC j ν : ℤ) : ZMod (mm (14 * b + 1))) := by
      intro h
      have : ((1 : ℕ) : ZMod (mm (14 * b + 1))) = 0 := by push_cast at h ⊢; linear_combination -h
      rw [ZMod.natCast_eq_zero_iff] at this
      have := Nat.le_of_dvd one_pos this
      omega
    unfold five
    rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_insert_of_notMem (by simpa using ne1), Set.ncard_insert_of_notMem (by simp),
      Set.ncard_insert_of_notMem (fun h => n6 (congrArg (fun p => p.2.2) (Sum.inl.inj (Sum.inr.inj (Sum.inr.inj (Set.mem_singleton_iff.1 h)))))), Set.ncard_singleton]

end

end PT4.PapForm
