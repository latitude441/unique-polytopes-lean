/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.DegreeGrowth
public import UniquePolytopes.ShortProofs.Count

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Many types over each real number field

HAND PROOF. Let `K` be a real number field. The proof of Proposition 11.2 gives finitely many caps and columns that force a generator of `K`. For a number `n` and a map `f` from `{1..n}` to itself add, in `n` further bands of rows,
the chord cap for the integer columns `f(i), f(i)+1, f(i)+2, f(i)+3`. These caps add no column that is not an integer. The result is an arithmetic system. All these systems have the same rows and the same columns, and
their completions are projectively unique polytopes `P_f` with at most `a + b n` vertices and the least field `K`.
Let `P_f` and `P_g` be combinatorially equivalent to one `P_h`, and let the two isomorphisms have the same values at the vertices of four consecutive integer columns and of four consecutive rows. Then the composed isomorphism from
`P_f` to `P_g` fixes these eight names. It is induced by a linear map `G` of the 5-dimensional space of functions `F`, which multiplies the eight functions by positive factors. Four consecutive functions
`q_s = (y-s)(y-s-1)` satisfy `q_{s+3} = q_s - 3 q_{s+1} + 3 q_{s+2}`, and three of them are a basis of the polynomials in `y` of degree at most 2. So `G` is a scalar there, and in the same way on the polynomials in `z`. The
constants lie in both spaces, so `G` is one scalar. Hence each cap of `P_f` is a positive multiple of a function of `P_g`. It is not a function of `y` alone or of `z` alone. It is not a multiple of a cap of the completion, because two different caps of `P_f`
have no common hole cell. So it is a cap in the same band of `P_g`, with the same centre, and `f = g`.
So each type contains at most `(a + b n)^8` of the `n^n` polytopes. For `N` large take the largest `n` with `a + b n <= N`. Then `n >= N/(2b) >= N^(3/4)`, and `n^n / N^8 >= N^(cN)` with `c = 1/(8b)`.

PLACE. A weaker form of Proposition 11.6, which the paper does not print: "Let K be a real number field. There is a number gamma > 0 such that for all sufficiently large N there are at least N^(gamma N) combinatorial types of projectively unique 4-polytopes with at most N vertices and with the least field of
realization K." Proposition 11.6 has the exponent (4-e)N for each e > 0 and exactly N vertices; this is `field_count_four` in the module `FieldCountFour`, which is stronger. The module `DenseSystem` uses lemmas of this file. `CLAIMS.tsv` has no row for `field_count`.

STATEMENTS.
* `field_count` : for each subfield `K` of finite degree over `Q` there are `c > 0` and `N0` such that for each `N >= N0` there is a list of `k >= N^(cN)` polytopes with the properties of the text above, no two of them combinatorially equivalent. The constant depends on `K`.

Fidelity. The reader saw the Lean statements without their comments and without the paper: `field_count` is the SAME as the text above.
-/

namespace UniquePolytopes.Strength

open Module PT4.PapSys
open PT4.Fld (pt OK chord chord_F chord_ok)

/-! ### 1. The projective map of an isomorphism, on functions -/

section maps
open PT4.PapLay PT4.Arith

variable {n m : ℕ} {x z : ℕ → ℝ} {C C' : Finset PT4.Arith.Ell}

/-- the coefficients of the function of a name -/
theorem iso_lin {p : Name n m C → Fin 4 → ℝ} {p' : Name n m C' → Fin 4 → ℝ} (hp : IsP n m x z C p) (hp' : IsP n m x z C' p')
    {σ : Name n m C ≃ Name n m C'} (h : PU6.IsProjIso p p' σ) :
    ∃ G : (Fin 5 → ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ), ∀ i (e e' : Fin 5 → ℝ), (∀ y s, ev e y s = fun_ n m x z C i y s) →
      (∀ y s, ev e' y s = fun_ n m x z C' (σ i) y s) → ∃ k : ℝ, 0 < k ∧ G e = k • e' := by
  obtain ⟨Θ, h1⟩ := hp.bij
  obtain ⟨Θ', h2⟩ := hp'.bij
  obtain ⟨g, l, h3⟩ := h
  refine ⟨(Θ.trans g).trans Θ'.symm, fun i e e' he he' => ?_⟩
  obtain ⟨e1, a1, k1, b1, c1⟩ := h1 i
  obtain ⟨e2, a2, k2, b2, c2⟩ := h2 (σ i)
  obtain rfl : e = e1 := ev_inj fun y s => (he y s).trans (a1 y s).symm
  obtain rfl : e' = e2 := ev_inj fun y s => (he' y s).trans (a2 y s).symm
  obtain ⟨b3, c3⟩ := h3 i
  refine ⟨k1 * l i * k2⁻¹, by positivity, ?_⟩
  have c4 : ((1 : ℝ), p' (σ i)) = k2⁻¹ • Θ' e' := by rw [c2, smul_smul, inv_mul_cancel₀ b2.ne', one_smul]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, c1, map_smul, c3, c4, LinearEquiv.symm_apply_eq]
  simp only [map_smul, smul_smul, mul_assoc]

/-- the coefficients of `(y - s) (y - s - 1)` -/
def qc (s : ℝ) : Fin 5 → ℝ := ![s * (s + 1), -(2 * s + 1), 1, 0, 0]

/-- the coefficients of `(z - s) (z - s - 1)` -/
def qr (s : ℝ) : Fin 5 → ℝ := ![s * (s + 1), 0, 0, -(2 * s + 1), 1]

/-- four factors that agree -/
theorem four {s k0 k1 k2 k3 : ℝ} (h0 : k3 * ((s + 3) * (s + 4)) = k0 * (s * (s + 1)) - 3 * (k1 * ((s + 1) * (s + 2))) + 3 * (k2 * ((s + 2) * (s + 3))))
    (h1 : k3 * (2 * s + 7) = k0 * (2 * s + 1) - 3 * (k1 * (2 * s + 3)) + 3 * (k2 * (2 * s + 5))) (h2 : k3 = k0 - 3 * k1 + 3 * k2) :
    k1 = k0 ∧ k2 = k0 := by
  have a : k2 = k3 := by linear_combination (-1 / 6 : ℝ) * (h0 - s * (s + 1) * h2 - (s + 1) * (h1 - (2 * s + 1) * h2))
  have b : k1 = k3 := by linear_combination (1 / 6 : ℝ) * (h1 - (2 * s + 1) * h2) + 2 * a
  have c : k0 = k3 := by linear_combination -h2 + 3 * b - 3 * a
  exact ⟨b.trans c.symm, a.trans c.symm⟩

theorem frame (G : (Fin 5 → ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ)) (c d : ℝ) (hc : ∀ j : Fin 4, ∃ k : ℝ, 0 < k ∧ G (qc (c + (j : ℕ))) = k • qc (c + (j : ℕ)))
    (hr : ∀ j : Fin 4, ∃ k : ℝ, 0 < k ∧ G (qr (d + (j : ℕ))) = k • qr (d + (j : ℕ))) : ∃ a : ℝ, 0 < a ∧ ∀ e, G e = a • e := by
  obtain ⟨k0, p0, e0⟩ := hc 0
  obtain ⟨k1, p1, e1⟩ := hc 1
  obtain ⟨k2, p2, e2⟩ := hc 2
  obtain ⟨k3, p3, e3⟩ := hc 3
  obtain ⟨l0, r0, f0⟩ := hr 0
  obtain ⟨l1, r1, f1⟩ := hr 1
  obtain ⟨l2, r2, f2⟩ := hr 2
  obtain ⟨l3, r3, f3⟩ := hr 3
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, show ((3 : Fin 4) : ℕ) = 3 from rfl, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, add_zero] at e0 e1 e2 e3 f0 f1 f2 f3
  have third : ∀ s : ℝ, qc (s + 3) = qc s - (3 : ℝ) • qc (s + 1) + (3 : ℝ) • qc (s + 2) := by
    intro s; funext i; fin_cases i <;> simp [qc] <;> ring
  have third' : ∀ s : ℝ, qr (s + 3) = qr s - (3 : ℝ) • qr (s + 1) + (3 : ℝ) • qr (s + 2) := by
    intro s; funext i; fin_cases i <;> simp [qr] <;> ring
  have E := e3
  rw [third c, map_add, map_sub, map_smul, map_smul, e0, e1, e2, ← third c] at E
  have F := f3
  rw [third' d, map_add, map_sub, map_smul, map_smul, f0, f1, f2, ← third' d] at F
  have E0 := congrFun E 0; have E1 := congrFun E 1; have E2 := congrFun E 2
  have F0 := congrFun F 0; have F1 := congrFun F 3; have F2 := congrFun F 4
  simp [qc] at E0 E1 E2
  simp [qr] at F0 F1 F2
  obtain ⟨rfl, rfl⟩ : k1 = k0 ∧ k2 = k0 := four (s := c) (k3 := k3) (by linear_combination -E0) (by linear_combination E1) (by linear_combination -E2)
  obtain ⟨rfl, rfl⟩ : l1 = l0 ∧ l2 = l0 := four (s := d) (k3 := l3) (by linear_combination -F0) (by linear_combination F1) (by linear_combination -F2)
  have w0 : (![1, 0, 0, 0, 0] : Fin 5 → ℝ) = (1 / 2 : ℝ) • (qc c - (2 : ℝ) • qc (c + 1) + qc (c + 2)) := by
    funext i; fin_cases i <;> simp [qc] <;> ring
  have w0' : (![1, 0, 0, 0, 0] : Fin 5 → ℝ) = (1 / 2 : ℝ) • (qr d - (2 : ℝ) • qr (d + 1) + qr (d + 2)) := by
    funext i; fin_cases i <;> simp [qr] <;> ring
  have w1 : (![0, 1, 0, 0, 0] : Fin 5 → ℝ) = (1 / 2 : ℝ) • (qc c - qc (c + 1)) + (c + 1) • ![1, 0, 0, 0, 0] := by
    funext i; fin_cases i <;> simp [qc] <;> ring
  have w2 : (![0, 0, 1, 0, 0] : Fin 5 → ℝ) = qc c + (2 * c + 1) • ![0, 1, 0, 0, 0] - (c * (c + 1)) • ![1, 0, 0, 0, 0] := by
    funext i; fin_cases i <;> simp [qc]
  have w3 : (![0, 0, 0, 1, 0] : Fin 5 → ℝ) = (1 / 2 : ℝ) • (qr d - qr (d + 1)) + (d + 1) • ![1, 0, 0, 0, 0] := by
    funext i; fin_cases i <;> simp [qr] <;> ring
  have w4 : (![0, 0, 0, 0, 1] : Fin 5 → ℝ) = qr d + (2 * d + 1) • ![0, 0, 0, 1, 0] - (d * (d + 1)) • ![1, 0, 0, 0, 0] := by
    funext i; fin_cases i <;> simp [qr]
  have g0 : G (![1, 0, 0, 0, 0]) = k2 • ![1, 0, 0, 0, 0] := by
    rw [w0]; simp only [map_smul, map_add, map_sub, e0, e1, e2]; module
  have g0' : G (![1, 0, 0, 0, 0]) = l2 • ![1, 0, 0, 0, 0] := by
    rw [w0']; simp only [map_smul, map_add, map_sub, f0, f1, f2]; module
  obtain rfl : k2 = l2 := by
    have := congrFun (g0.symm.trans g0') 0
    simpa using this
  have g1 : G (![0, 1, 0, 0, 0]) = k2 • ![0, 1, 0, 0, 0] := by
    rw [w1]; simp only [map_smul, map_add, map_sub, e0, e1, g0]; module
  have g2 : G (![0, 0, 1, 0, 0]) = k2 • ![0, 0, 1, 0, 0] := by
    rw [w2]; simp only [map_smul, map_add, map_sub, e0, g0, g1]; module
  have g3 : G (![0, 0, 0, 1, 0]) = k2 • ![0, 0, 0, 1, 0] := by
    rw [w3]; simp only [map_smul, map_add, map_sub, f0, f1, g0]; module
  have g4 : G (![0, 0, 0, 0, 1]) = k2 • ![0, 0, 0, 0, 1] := by
    rw [w4]; simp only [map_smul, map_add, map_sub, f0, g0, g3]; module
  refine ⟨k2, p2, fun e => ?_⟩
  have sg : (Pi.single 0 1 : Fin 5 → ℝ) = ![1, 0, 0, 0, 0] ∧ (Pi.single 1 1 : Fin 5 → ℝ) = ![0, 1, 0, 0, 0] ∧ (Pi.single 2 1 : Fin 5 → ℝ) = ![0, 0, 1, 0, 0] ∧
      (Pi.single 3 1 : Fin 5 → ℝ) = ![0, 0, 0, 1, 0] ∧ (Pi.single 4 1 : Fin 5 → ℝ) = ![0, 0, 0, 0, 1] := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (funext i; fin_cases i <;> simp)
  have h : (G : (Fin 5 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ)) = k2 • LinearMap.id := by
    refine (Pi.basisFun ℝ (Fin 5)).ext fun i => ?_
    fin_cases i <;> simp only [Pi.basisFun_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearEquiv.coe_coe]
    exacts [sg.1 ▸ g0, sg.2.1 ▸ g1, sg.2.2.1 ▸ g2, sg.2.2.2.1 ▸ g3, sg.2.2.2.2 ▸ g4]
  simpa using LinearMap.congr_fun h e

end maps

/-! ### 2. The caps of a system are determined by its functions -/

section caps
open PT4.PapLay PT4.Arith

theorem ell_eq {w w' : PT4.Arith.Ell} {k : ℝ} (h : ∀ y s, w.F y s = k * w'.F y s) (h1 : 0 < w.la) (h2 : 0 < w.mu) : w.c = w'.c ∧ w.d = w'.d := by
  have a0 := h 0 0
  have a1 := h 1 0
  have a2 := h (-1) 0
  have a3 := h 0 1
  have a4 := h 0 (-1)
  simp only [PT4.Arith.Ell.F] at a0 a1 a2 a3 a4
  have b1 : w.la = k * w'.la := by linear_combination (a1 + a2 - 2 * a0) / 2
  have b2 : w.mu = k * w'.mu := by linear_combination (a3 + a4 - 2 * a0) / 2
  constructor
  · apply mul_left_cancel₀ h1.ne'
    linear_combination (a2 - a1) / 4 - w'.c * b1
  · apply mul_left_cancel₀ h2.ne'
    linear_combination (a4 - a3) / 4 - w'.d * b2

variable {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ C₁' : Finset PT4.Arith.Ell}

/-- four columns and four rows -/
def mark (N1 M1 : ℕ) (Y : Finset ℝ) (C : Finset PT4.Arith.Ell) : Fin 4 ⊕ Fin 4 → Name (nn N1 Y) (mm M1) C
  | .inl q => .inl ⟨N1 + Y.card + q, by have := q.2; simp only [nn]; omega⟩
  | .inr q => .inr (.inl ⟨q, by have := q.2; simp only [mm]; omega⟩)

theorem mark_col (hs : System N1 M1 Y C₁) (q : Fin 4) (C : Finset PT4.Arith.Ell) (y s : ℝ) :
    ev (qc ((N1 : ℝ) + (q : ℕ))) y s = fun_ (nn N1 Y) (mm M1) (col N1 Y) row C (mark N1 M1 Y C (.inl q)) y s := by
  have h := q.2
  have h1 := col_big (N1 := N1) (X := Y) hs.hY q (by omega)
  have h2 := col_big (N1 := N1) (X := Y) hs.hY (q + 1) (by omega)
  have h3 : N1 + Y.card + (q : ℕ) + 1 < nn N1 Y := by simp only [nn]; omega
  simp only [mark, fun_, vfun, h3, ite_true]
  rw [h1, show N1 + Y.card + (q : ℕ) + 1 = N1 + Y.card + (q + 1) by omega, h2]
  simp only [ev, qc, Matrix.cons_val]; push_cast; ring

theorem mark_row (q : Fin 4) (C : Finset PT4.Arith.Ell) (y s : ℝ) :
    ev (qr ((0 : ℝ) + (q : ℕ))) y s = fun_ (nn N1 Y) (mm M1) (col N1 Y) row C (mark N1 M1 Y C (.inr q)) y s := by
  have h := q.2
  have h3 : (q : ℕ) + 1 < mm M1 := by simp only [mm]; omega
  simp only [mark, fun_, vfun, h3, ite_true, row]
  simp only [ev, qr, Matrix.cons_val]; push_cast; ring

/-- an isomorphism that fixes the marks does not change the functions, up to positive factors -/
theorem same_functions (hs : System N1 M1 Y C₁) (hs' : System N1 M1 Y C₁')
    {σ : Name (nn N1 Y) (mm M1) (CC N1 M1 Y C₁) ≃ Name (nn N1 Y) (mm M1) (CC N1 M1 Y C₁')} (h : PU6.IsProjIso (pp hs) (pp hs') σ)
    (fixed : ∀ q, σ (mark N1 M1 Y _ q) = mark N1 M1 Y _ q) (i) : ∃ k : ℝ, 0 < k ∧ ∀ y s,
      fun_ (nn N1 Y) (mm M1) (col N1 Y) row (CC N1 M1 Y C₁) i y s = k * fun_ (nn N1 Y) (mm M1) (col N1 Y) row (CC N1 M1 Y C₁') (σ i) y s := by
  obtain ⟨G, hG⟩ := iso_lin (isP hs) (isP hs') h
  obtain ⟨a, ha, sc⟩ := frame G N1 0
    (fun q => hG (mark N1 M1 Y _ (.inl q)) _ _ (mark_col hs q _) (by rw [fixed]; exact mark_col hs q _))
    (fun q => hG (mark N1 M1 Y _ (.inr q)) _ _ (mark_row q _) (by rw [fixed]; exact mark_row q _))
  obtain ⟨_, h1⟩ := (isP hs).bij
  obtain ⟨_, h2⟩ := (isP hs').bij
  obtain ⟨e, he, -⟩ := h1 i
  obtain ⟨e', he', -⟩ := h2 (σ i)
  obtain ⟨k, hk, E⟩ := hG i e e' he he'
  rw [sc] at E
  refine ⟨a⁻¹ * k, by positivity, fun y s => ?_⟩
  have E' : e = (a⁻¹ * k) • e' := by rw [mul_smul, ← E, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  rw [← he, ← he', E']
  simp only [ev, Pi.smul_apply, smul_eq_mul]; ring

theorem same_caps (hs : System N1 M1 Y C₁) (hs' : System N1 M1 Y C₁')
    {σ : Name (nn N1 Y) (mm M1) (CC N1 M1 Y C₁) ≃ Name (nn N1 Y) (mm M1) (CC N1 M1 Y C₁')} (h : PU6.IsProjIso (pp hs) (pp hs') σ)
    (fixed : ∀ q, σ (mark N1 M1 Y _ q) = mark N1 M1 Y _ q) {w : PT4.Arith.Ell} (hw : w ∈ C₁) : ∃ w' ∈ C₁', w.c = w'.c ∧ w.d = w'.d := by
  classical
  have hwC : w ∈ CC N1 M1 Y C₁ := Finset.mem_union_right _ hw
  obtain ⟨la, mu, -⟩ := hs.caps w hw
  obtain ⟨k, hk, E⟩ := same_functions hs hs' h fixed (.inr (.inr ⟨w, hwC⟩))
  generalize σ (.inr (.inr ⟨w, hwC⟩)) = j at E
  rcases j with t | r | ⟨w', hw'⟩
  · exfalso
    have a0 := E 0 0; have a1 := E 0 1; have a2 := E 0 (-1)
    simp only [fun_, PT4.Arith.Ell.F] at a0 a1 a2
    nlinarith
  · exfalso
    have a0 := E 0 0; have a1 := E 1 0; have a2 := E (-1) 0
    simp only [fun_, PT4.Arith.Ell.F] at a0 a1 a2
    nlinarith
  · have E : ∀ y s, w.F y s = k * w'.F y s := E
    rcases Finset.mem_union.1 hw' with h0 | h1
    · exfalso
      have h0' : w' ∈ CC N1 M1 Y C₁ := Finset.mem_union_left _ h0
      obtain ⟨t, ht, r, hr, neg⟩ := hs.A2hole w hw
      have neg' : w'.F (col N1 Y t) (row r) < 0 := by
        rw [E] at neg; by_contra hc; push Not at hc; nlinarith [mul_nonneg hk.le hc]
      by_cases ew : w = w'
      · subst ew
        obtain ⟨c, hc⟩ := mem_C0.1 h0
        have := (kapEquiv hs).injective (a₁ := .inl ⟨w, hw⟩) (a₂ := .inr c) (Subtype.ext hc.symm)
        cases this
      · exact (g1 hs).2.1 w hwC w' h0' ew t ht r hr ⟨neg, neg'⟩
    · exact ⟨w', h1, ell_eq E la mu⟩

end caps

/-! ### 3. The family -/

/-- the caps that force the generator of the field -/
theorem base (K : Subfield ℝ) (hK : FiniteDimensional ℚ K) : ∃ (S : List PT4.Fld.Ell) (B : Set ℝ), B.Finite ∧ (∀ w ∈ S, OK w B) ∧
    (∀ A a, Hyp S B A a → ∀ x ∈ B, a x = pt x) ∧ ∀ (T : ℕ) (L : Subfield ℝ), (∀ b ∈ B, (∀ k : ℤ, b ≠ k) → b + T ∈ L) ↔ K ≤ L := by
  let K' : IntermediateField ℚ ℝ := K.toIntermediateField (fun q => by simp)
  have : FiniteDimensional ℚ K' := by
    let e : K ≃+* K' := RingEquiv.refl _
    exact FiniteDimensional.of_injective (e.symm.toAddMonoidHom.toRatLinearMap) e.symm.injective
  obtain ⟨b, gen⟩ := Field.exists_primitive_element ℚ K'
  have generated : IntermediateField.adjoin ℚ {(b : ℝ)} = K' := by
    have e := congrArg (IntermediateField.map K'.val) gen
    rw [IntermediateField.adjoin_map] at e
    simpa [← AlgHom.fieldRange_eq_map] using e
  have alg : IsAlgebraic ℤ (b : ℝ) := by
    have hq : IsAlgebraic ℚ (b : ℝ) := (Algebra.IsAlgebraic.isAlgebraic b).algebraMap (A := ℝ)
    exact (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr hq
  obtain ⟨G, hn, hz⟩ := alg
  obtain ⟨S, B, fin, ok, sub, mem, fix⟩ := PT4.PapSys.rigid (K := K') b.2 hn hz
  refine ⟨S, B, fin, ok, fix, fun T L => ⟨fun h => ?_, fun h x hx _ => L.add_mem (h (sub x hx)) (natCast_mem L T)⟩⟩
  have hb : (b : ℝ) ∈ L := by
    by_cases hk : ∀ k : ℤ, (b : ℝ) ≠ k
    · simpa using L.sub_mem (h _ mem hk) (natCast_mem L T)
    · push Not at hk
      obtain ⟨k, hk⟩ := hk
      rw [hk]; exact intCast_mem L k
  let L' : IntermediateField ℚ ℝ := L.toIntermediateField (fun q => by simp)
  have : K' ≤ L' := by
    rw [← generated]; exact IntermediateField.adjoin_simple_le_iff.2 hb
  exact this

/-- the chord cap for the integer columns `j, j + 1, j + 2, j + 3` -/
noncomputable def dc (j : ℕ) : PT4.Fld.Ell := chord j (j + 3) (j + 1) (j + 2)

/-- the integers `-1, ..., n + 3` -/
def Zc (n : ℕ) : Set ℝ := {x | ∃ k : ℤ, -1 ≤ k ∧ k ≤ n + 3 ∧ x = k}

theorem Zc_fin (n : ℕ) : (Zc n).Finite := by
  refine ((Set.finite_Icc (-1 : ℤ) (n + 3)).image fun k : ℤ => (k : ℝ)).subset ?_
  rintro x ⟨k, h1, h2, rfl⟩
  exact ⟨k, ⟨h1, h2⟩, rfl⟩

theorem dc_ok {n j : ℕ} (h : j < n) : OK (dc j) (Zc n) := by
  refine chord_ok (n := (j : ℤ) - 1) (by ring) (by nlinarith) ?_ ?_
  · rw [chord_F]; push_cast; nlinarith
  · rintro s (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨j, by omega, by omega, by push_cast; ring⟩
    · exact ⟨j + 3, by omega, by omega, by push_cast; ring⟩
    · exact ⟨j + 1, by omega, by omega, by push_cast; ring⟩
    · exact ⟨j + 2, by omega, by omega, by push_cast; ring⟩
    · exact ⟨j - 1, by omega, by omega, by push_cast; ring⟩

open PT4.PapLay PT4.Arith in
theorem family (K : Subfield ℝ) (hK : FiniteDimensional ℚ K) : ∃ a b : ℕ, 1 ≤ b ∧ ∀ n : ℕ,
    ∃ (I : (Fin n → Fin n) → Type) (_ : ∀ f, Fintype (I f)) (v : ∀ f, I f → Fin 4 → ℝ),
      (∀ f, Challenge.IsPolytope (v f) ∧ Challenge.ProjectivelyUnique (v f) ∧ Fintype.card (I f) ≤ a + b * n ∧
        ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v f) L ↔ K ≤ L) ∧
      ∀ f₀, Nat.card {f // Challenge.CombEquiv (v f₀) (v f)} ≤ (a + b * n) ^ 8 := by
  classical
  obtain ⟨S, B, fin, ok, fix, fld⟩ := base K hK
  obtain ⟨H0, hH⟩ := PT4.Fld.list_bound S (fun w => w.rho / w.mu + 1)
  obtain ⟨R0, hR⟩ := PT4.Fld.list_bound S (fun w => w.rho / w.la + 1 + w.c)
  obtain ⟨lo, hlo⟩ := fin.bddBelow
  obtain ⟨up, hup⟩ := fin.bddAbove
  obtain ⟨T0, hT⟩ := exists_nat_gt (-lo)
  obtain ⟨U0, hU⟩ := exists_nat_gt up
  let x0 := (XX fin (T0 + 2)).card
  let s := S.length
  let H := H0 + 3
  refine ⟨12 * (R0 + T0 + U0 + 12 + 2 * s * H + 1 + x0 + 110) + s, 12 * (2 + 2 * H) + 1, by omega, fun n => ?_⟩
  let Sx : (Fin n → Fin n) → List PT4.Fld.Ell := fun f => S ++ List.ofFn fun i => dc (f i)
  have len : ∀ f, (Sx f).length = s + n := fun f => by simp [Sx, s]
  have fin' : (B ∪ Zc n).Finite := fin.union (Zc_fin n)
  have mS : ∀ f, ∀ w ∈ Sx f, w ∈ S ∨ ∃ i, w = dc (f i) := by
    intro f w hw
    rcases List.mem_append.1 hw with h | h
    · exact .inl h
    · obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 h
      exact .inr ⟨i, rfl⟩
  let N1 := 1 + (R0 + n + 5) + (T0 + 2) + (U0 + n + 4)
  let M1 := 2 * (s + n) * H + 1
  let X := XX fin' (T0 + 2)
  have hs : ∀ f, System N1 M1 X (PP (Sx f) H (T0 + 2)) := by
    intro f
    have h := placementE (S := Sx f) fin' ?_ ?_ 1 le_rfl H (R0 + n + 5) (T0 + 2) (U0 + n + 4) ?_ ?_ ?_ ?_
    · rw [len f] at h; exact h
    · intro w hw
      rcases mS f w hw with h | ⟨i, rfl⟩
      · exact (ok w h).mono Set.subset_union_left
      · exact (dc_ok (f i).2).mono Set.subset_union_right
    · intro A a hy x hx
      rcases hx with hx | ⟨k, h1, h2, rfl⟩
      · exact fix A a (hy.mono (List.subset_append_left _ _) Set.subset_union_left) x hx
      · exact hy.2.2.1 k (hy.1 (.inr ⟨k, h1, h2, rfl⟩))
    · intro w hw
      rcases mS f w hw with h | ⟨i, rfl⟩
      · have := hH w h; simp only [H]; push_cast; linarith
      · simp only [H, dc, chord]; push_cast
        have : (0 : ℝ) ≤ H0 := Nat.cast_nonneg _
        ring_nf; linarith
    · intro w hw
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      rcases mS f w hw with h | ⟨i, rfl⟩
      · have := hR w h; push_cast; linarith
      · have h1 : (0 : ℝ) ≤ R0 := Nat.cast_nonneg _
        have h2 : ((f i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (f i).2
        simp only [dc, chord]; push_cast
        ring_nf; linarith
    · intro x hx
      push_cast
      rcases hx with hx | ⟨k, h1, h2, rfl⟩
      · linarith [hlo hx]
      · have : (-1 : ℝ) ≤ k := by exact_mod_cast h1
        have : (0 : ℝ) ≤ T0 := Nat.cast_nonneg _
        linarith
    · intro x hx
      push_cast
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      rcases hx with hx | ⟨k, h1, h2, rfl⟩
      · linarith [hup hx]
      · have : (k : ℝ) ≤ n + 3 := by exact_mod_cast h2
        have : (0 : ℝ) ≤ U0 := Nat.cast_nonneg _
        linarith
  have cX : X.card ≤ x0 := by
    refine Finset.card_le_card fun x hx => ?_
    obtain ⟨b, hb, hk, h⟩ := (mem_XX _ _ _).1 hx
    refine (mem_XX _ _ _).2 ⟨b, ?_, hk, h⟩
    rcases hb with hb | ⟨k, _, _, rfl⟩
    exacts [hb, absurd rfl (hk k)]
  have card : ∀ f, Fintype.card (Name (nn N1 X) (mm M1) (CC N1 M1 X (PP (Sx f) H (T0 + 2)))) ≤
      12 * (R0 + T0 + U0 + 12 + 2 * s * H + 1 + x0 + 110) + s + (12 * (2 + 2 * H) + 1) * n := by
    intro f
    refine (pp_props (hs f)).2.2.1.trans ?_
    have h1 := card_PP (Sx f) H (T0 + 2)
    rw [len f] at h1
    calc _ ≤ 12 * (N1 + M1 + x0 + 110) + (s + n) := by omega
      _ = _ := by simp only [N1, M1]; ring
  refine ⟨fun f => Name (nn N1 X) (mm M1) (CC N1 M1 X (PP (Sx f) H (T0 + 2))), fun f => inferInstance, fun f => pp (hs f), fun f => ?_, fun f₀ => ?_⟩
  · obtain ⟨h1, h2, -, h4⟩ := pp_props (hs f)
    refine ⟨h1, h2, card f, fun L => ?_⟩
    rw [h4 L, ← fld (T0 + 2) L]
    constructor
    · exact fun h b hb hk => h _ ((mem_XX _ _ _).2 ⟨b, .inl hb, hk, rfl⟩)
    · intro h y hy
      obtain ⟨b, hb, hk, rfl⟩ := (mem_XX _ _ _).1 hy
      rcases hb with hb | ⟨k, _, _, rfl⟩
      exacts [h b hb hk, absurd rfl (hk k)]
  · let F := {f // Challenge.CombEquiv (pp (hs f₀)) (pp (hs f))}
    have maps : ∀ f : F, ∃ σ, PU6.IsCombIso (pp (hs f.1)) (pp (hs f₀)) σ := fun f => PT4.Cap.Cnt.ce_symm f.2
    choose σ hσ using maps
    have inj : Function.Injective (fun f : F => fun q => σ f (mark N1 M1 X _ q)) := by
      intro f f' e
      let ρ := (σ f).trans (σ f').symm
      have hρ : PU6.IsCombIso (pp (hs f.1)) (pp (hs f'.1)) ρ := PT4.G.comb_trans (hσ f) (PT4.G.comb_symm (hσ f'))
      have fixed : ∀ q, ρ (mark N1 M1 X _ q) = mark N1 M1 X _ q := fun q =>
        (congrArg (σ f').symm (congrFun e q)).trans ((σ f').symm_apply_apply _)
      have pr := (pp_props (hs f.1)).2.1 _ _ (pp_props (hs f'.1)).1 ρ hρ
      refine Subtype.ext (funext fun i => ?_)
      have hi : s + (i : ℕ) < (Sx f.1).length := by rw [len]; omega
      obtain ⟨w', hw', c1, c2⟩ := same_caps (hs f.1) (hs f'.1) pr fixed (w := capAt (Sx f.1) H (T0 + 2) ⟨s + i, hi⟩)
        (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      obtain ⟨⟨i', hi'⟩, -, rfl⟩ := Finset.mem_image.1 hw'
      have hpos : ((H : ℕ) : ℝ) ≠ 0 := by simp only [H]; positivity
      have ii : s + (i : ℕ) = i' := by
        have := mul_right_cancel₀ hpos c2
        have : ((s + (i : ℕ) : ℕ) : ℝ) = i' := by linarith
        exact_mod_cast this
      subst ii
      have g : ∀ (f : Fin n → Fin n) (h : s + (i : ℕ) < (Sx f).length), (Sx f).get ⟨s + i, h⟩ = dc (f i) := by
        intro f h
        simp only [Sx, List.get_eq_getElem]
        rw [List.getElem_append_right (by simp [s])]
        simp [s]
      simp only [capAt] at c1
      rw [g, g] at c1
      simp only [dc, chord] at c1
      have : ((f.1 i : ℕ) : ℝ) = (f'.1 i : ℕ) := by linarith
      exact Fin.ext (by exact_mod_cast this)
    rw [Nat.card_eq_fintype_card]
    refine (Fintype.card_le_of_injective _ inj).trans ?_
    rw [Fintype.card_fun]
    have e8 : Fintype.card (Fin 4 ⊕ Fin 4) = 8 := by simp
    rw [e8]
    exact Nat.pow_le_pow_left (card f₀) 8

/-! ### 4. The count -/

theorem numbers (a b : ℕ) (hb : 1 ≤ b) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∃ n : ℕ, 0 < a + b * n ∧ a + b * n ≤ N ∧
    ((N : ℝ) ^ ((1 / (8 * b) : ℝ) * N) + 1) * (N : ℝ) ^ 8 ≤ (n : ℝ) ^ n := by
  refine ⟨2 * a + (2 * b) ^ 4 + 48 * b + 2, fun N hN => ?_⟩
  obtain ⟨n, hn1, hn2⟩ : ∃ n, a + b * n ≤ N ∧ N < a + b * n + b := by
    refine ⟨(N - a) / b, ?_, ?_⟩
    · have := Nat.mul_div_le (N - a) b; omega
    · have := Nat.lt_mul_div_succ (N - a) (show 0 < b by omega)
      rw [mul_add, mul_one] at this; omega
  have B : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hN' : (2 * a + (2 * b) ^ 4 + 48 * b + 2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn2' : (N : ℝ) < a + b * n + b := by exact_mod_cast hn2
  have a0 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have p4 : (0 : ℝ) ≤ (2 * b) ^ 4 := by positivity
  have N1 : (1 : ℝ) < N := by nlinarith
  have N0 : (0 : ℝ) < N := by linarith
  have half : (N : ℝ) / (2 * b) ≤ n := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have root : (N : ℝ) ^ (3 / 4 : ℝ) ≤ N / (2 * b) := by
    rw [le_div_iff₀ (by positivity)]
    have q : (2 * b : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h4 : (2 * (b : ℝ)) ^ (4 : ℕ) ≤ N := by nlinarith
      calc (2 * b : ℝ) = ((2 * (b : ℝ)) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
    calc (N : ℝ) ^ (3 / 4 : ℝ) * (2 * b) ≤ (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by gcongr
      _ = N := by rw [← Real.rpow_add N0]; norm_num
  have npos : 0 < n := by
    have : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) half
    exact_mod_cast this
  refine ⟨n, by positivity, hn1, ?_⟩
  have big : (N : ℝ) ^ ((3 / (8 * b) : ℝ) * N) ≤ (n : ℝ) ^ n := by
    calc (N : ℝ) ^ ((3 / (8 * b) : ℝ) * N) = ((N : ℝ) ^ (3 / 4 : ℝ)) ^ ((N : ℝ) / (2 * b)) := by
          rw [← Real.rpow_mul N0.le]; congr 1; field_simp; ring
      _ ≤ ((N : ℝ) ^ (3 / 4 : ℝ)) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le (Real.one_le_rpow N1.le (by norm_num)) half
      _ ≤ (n : ℝ) ^ (n : ℝ) := Real.rpow_le_rpow (by positivity) (root.trans half) (by positivity)
      _ = _ := Real.rpow_natCast _ _
  refine le_trans ?_ big
  have e1 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 / (8 * b) : ℝ) * N) := Real.one_le_rpow N1.le (by positivity)
  have e2 : (2 : ℝ) ≤ N := by nlinarith
  calc ((N : ℝ) ^ ((1 / (8 * b) : ℝ) * N) + 1) * (N : ℝ) ^ 8 ≤ ((N : ℝ) ^ ((1 / (8 * b) : ℝ) * N) * N) * (N : ℝ) ^ 8 := by
        gcongr; nlinarith
    _ = (N : ℝ) ^ ((1 / (8 * b) : ℝ) * N + 9) := by
        rw [Real.rpow_add N0, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    _ ≤ _ := by
        refine Real.rpow_le_rpow_of_exponent_le N1.le ?_
        have : (9 : ℝ) ≤ (2 / (8 * b)) * N := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
        have e : (3 / (8 * b) : ℝ) * N = (1 / (8 * b)) * N + (2 / (8 * b)) * N := by ring
        linarith

/-- **For each real number field the number of projectively unique 4-polytopes grows superexponentially.** -/
theorem field_count (K : Subfield ℝ) (hK : FiniteDimensional ℚ K) : ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (k : ℕ) (V : Fin k → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin 4 → ℝ), (N : ℝ) ^ (c * N) ≤ k ∧
      (∀ t, Challenge.IsPolytope (v t) ∧ Challenge.ProjectivelyUnique (v t) ∧ Fintype.card (V t) ≤ N ∧
        ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v t) L ↔ K ≤ L) ∧
      ∀ t t', t ≠ t' → ¬ Challenge.CombEquiv (v t) (v t') := by
  classical
  obtain ⟨a, b, hb, fam⟩ := family K hK
  obtain ⟨N0, hN0⟩ := numbers a b hb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  refine ⟨1 / (8 * b), by positivity, N0, fun N hN => ?_⟩
  obtain ⟨n, pos, le, est⟩ := hN0 N hN
  obtain ⟨I, fI, v, h1, h2⟩ := fam n
  let k := ⌈(N : ℝ) ^ ((1 / (8 * b) : ℝ) * N)⌉₊
  have size : k * (a + b * n) ^ 8 ≤ Fintype.card (Fin n → Fin n) := by
    rw [Fintype.card_fun, Fintype.card_fin]
    have h3 : (k : ℝ) ≤ (N : ℝ) ^ ((1 / (8 * b) : ℝ) * N) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h4 : ((a + b * n : ℕ) : ℝ) ≤ N := by exact_mod_cast le
    have : ((k * (a + b * n) ^ 8 : ℕ) : ℝ) ≤ (n : ℝ) ^ n := by
      refine le_trans ?_ est
      rw [Nat.cast_mul, Nat.cast_pow]; gcongr
    exact_mod_cast this
  obtain ⟨φ, hφ⟩ := PT4.Cap.Cnt.classes (fun f g => Challenge.CombEquiv (v f) (v g))
    (fun _ => PT4.Cap.Cnt.ce_refl _) (fun _ _ h => PT4.Cap.Cnt.ce_symm h) (fun _ _ _ h h' => PT4.Cap.Cnt.ce_trans h h')
    _ (pow_pos pos 8) h2 k size
  refine ⟨k, fun t => I (φ t), fun t => fI _, fun t => v (φ t), Nat.le_ceil _, fun t => ?_, hφ⟩
  obtain ⟨p1, p2, p3, p4⟩ := h1 (φ t)
  exact ⟨p1, p2, p3.trans le, p4⟩

end UniquePolytopes.Strength

#print axioms UniquePolytopes.Strength.field_count
