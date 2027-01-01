/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.DegreeGrowth
public import UniquePolytopes.ShortProofs.Count
public import UniquePolytopes.Remarks.CapPool

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # Steps for the count over a field of large degree

HAND PROOF. The steps are those of the count of polytopes over a given field: a large grid of lattice layouts with one free cap in each, the choice of the free caps, and the test that different choices give different polytopes. Here the given
arithmetic system can depend on the number N of vertices. `UniquePolytopes/Remarks/DegreeCount.lean` puts the steps together and gives the whole hand proof.
FIDELITY. These are helpers. The Lean statements decide. -/

namespace UniquePolytopes.DegreeSteps

open UniquePolytopes.Strength

open Module PT4.PapSys
open PT4.Fld (pt OK chord chord_F chord_ok)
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

end caps

end UniquePolytopes.DegreeSteps

namespace UniquePolytopes.DegreeSteps

open UniquePolytopes.Strength

open PT4.PapLay PT4.Arith PT4.PapSys
variable {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ C₁' : Finset Ell}
open Classical in
theorem extend {n1 m1 : ℕ} (hs : System N1 M1 Y C₁) (small : ∀ w ∈ C₁, ∀ x z : ℝ, (n1 : ℝ) ≤ x ∨ (m1 : ℝ) ≤ z → 0 < w.F x z) (E : Finset Ell) (cap : ∀ w ∈ E, IsCap w)
    (box : ∀ w ∈ E, ∀ x z : ℝ, w.F x z ≤ 0 → ((n1 : ℝ) ≤ x ∧ x < N1) ∧ (m1 : ℝ) ≤ z ∧ z < M1) (hole : ∀ w ∈ E, ∃ p q : ℕ, w.F p q < 0)
    (disj : ∀ w ∈ E, ∀ w' ∈ E, w ≠ w' → ∀ x z : ℝ, w.F x z ≤ 0 → 0 < w'.F x z)
    (rig : ∀ w ∈ E, ∀ e : Fin 5 → ℝ, (∀ p q : ℤ, w.F p q = 0 → ev e p q = 0) → ∃ k : ℝ, ∀ y s, ev e y s = k * w.F y s) : System N1 M1 Y (C₁ ∪ E) := by
  have cell : ∀ {p q : ℕ}, (p : ℝ) < N1 → (q : ℝ) < M1 → ∃ t < nn N1 Y, col N1 Y t = p ∧ q < mm M1 := by
    intro p q h h'
    have h : p < N1 := by exact_mod_cast h
    have h' : q < M1 := by exact_mod_cast h'
    obtain ⟨t, ht, e⟩ := col_surj hs.hY (x := (p : ℝ)) (Or.inr ⟨p, by omega, rfl⟩)
    exact ⟨t, ht, e, by simp only [mm]; omega⟩
  have sep : ∀ w ∈ C₁ ∪ E, ∀ w' ∈ C₁ ∪ E, w ≠ w' → (w ∈ E ∨ w' ∈ E) → ∀ x z : ℝ, w.F x z ≤ 0 → 0 < w'.F x z := by
    intro w hw w' hw' ne h x z hz
    by_cases h1 : w ∈ E
    · by_cases h2 : w' ∈ E
      · exact disj w h1 w' h2 ne x z hz
      · exact small w' ((Finset.mem_union.1 hw').resolve_right h2) x z (Or.inl (box w h1 x z hz).1.1)
    · have h2 := h.resolve_left h1
      by_contra hc
      exact absurd (small w ((Finset.mem_union.1 hw).resolve_right h1) x z (Or.inl (box w' h2 x z (not_lt.1 hc)).1.1)) (not_lt.2 hz)
  refine ⟨hs.hN, hs.hM, hs.hY, fun w hw => ?_, fun w hw x z h => ?_, fun w hw => ?_, fun w hw w' hw' ne t ht r hr h => ?_, fun w hw w' hw' t ht r hr h h' => ?_, fun w hw => ?_, fun α c i f => hs.A4 α c i fun w hw => f w (Finset.mem_union_left _ hw)⟩
  · rcases Finset.mem_union.1 hw with h | h
    exacts [hs.caps w h, cap w h]
  · rcases Finset.mem_union.1 hw with h' | h'
    · exact hs.A1 w h' x z h
    · by_contra hc
      obtain ⟨⟨-, a⟩, -, b⟩ := box w h' x z (not_lt.1 hc)
      rcases h with h | h <;> linarith
  · rcases Finset.mem_union.1 hw with h | h
    · exact hs.A2hole w h
    · obtain ⟨p, q, hpq⟩ := hole w h
      obtain ⟨⟨-, a⟩, -, b⟩ := box w h _ _ hpq.le
      obtain ⟨t, ht, e, hq⟩ := cell a b
      exact ⟨t, ht, q, hq, by rw [e]; exact hpq⟩
  · by_cases k : w ∈ E ∨ w' ∈ E
    · exact absurd (sep w hw w' hw' ne k _ _ h.1.le) (not_lt.2 h.2.le)
    · push Not at k
      exact hs.A2disj w ((Finset.mem_union.1 hw).resolve_right k.1) w' ((Finset.mem_union.1 hw').resolve_right k.2) ne t ht r hr h
  · by_cases ne : w = w'
    · subst ne; rw [h] at h'; exact lt_irrefl _ h'
    by_cases k : w ∈ E ∨ w' ∈ E
    · exact absurd (sep w hw w' hw' ne k _ _ h.le) (not_lt.2 h'.le)
    · push Not at k
      exact hs.A2rim w ((Finset.mem_union.1 hw).resolve_right k.1) w' ((Finset.mem_union.1 hw').resolve_right k.2) t ht r hr h h'
  · rcases Finset.mem_union.1 hw with h | h
    · exact hs.A3 w h
    · intro e he
      refine rig w h e fun p q hpq => ?_
      obtain ⟨⟨a0, a⟩, b0, b⟩ := box w h _ _ hpq.le
      have p0 : 0 ≤ p := by have : (0 : ℝ) ≤ p := (Nat.cast_nonneg n1).trans a0
                            exact_mod_cast this
      have q0 : 0 ≤ q := by have : (0 : ℝ) ≤ q := (Nat.cast_nonneg m1).trans b0
                            exact_mod_cast this
      lift p to ℕ using p0
      lift q to ℕ using q0
      simp only [Int.cast_natCast] at *
      obtain ⟨t, ht, e1, hq⟩ := cell a b
      have := he t ht q hq (by rw [e1]; exact hpq)
      rw [e1] at this; exact this

/-- as `same_caps`, with the whole function -/
theorem same_cap_fun (hs : System N1 M1 Y C₁) (hs' : System N1 M1 Y C₁')
    {σ : Name (nn N1 Y) (mm M1) (CC N1 M1 Y C₁) ≃ Name (nn N1 Y) (mm M1) (CC N1 M1 Y C₁')} (h : PU6.IsProjIso (pp hs) (pp hs') σ)
    (fixed : ∀ q, σ (mark N1 M1 Y _ q) = mark N1 M1 Y _ q) {w : Ell} (hw : w ∈ C₁) : ∃ w' ∈ C₁', ∃ k : ℝ, 0 < k ∧ ∀ y s, w.F y s = k * w'.F y s := by
  classical
  have hwC : w ∈ CC N1 M1 Y C₁ := Finset.mem_union_right _ hw
  obtain ⟨la, mu, -⟩ := hs.caps w hw
  obtain ⟨k, hk, E⟩ := same_functions hs hs' h fixed (.inr (.inr ⟨w, hwC⟩))
  generalize σ (.inr (.inr ⟨w, hwC⟩)) = j at E
  rcases j with t | r | ⟨w', hw'⟩
  · exfalso
    have a0 := E 0 0; have a1 := E 0 1; have a2 := E 0 (-1)
    simp only [fun_, Ell.F] at a0 a1 a2
    nlinarith
  · exfalso
    have a0 := E 0 0; have a1 := E 1 0; have a2 := E (-1) 0
    simp only [fun_, Ell.F] at a0 a1 a2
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
    · exact ⟨w', h1, k, hk, E⟩

theorem c0_disj (hs : System N1 M1 Y C₁) : Disjoint (C0 N1 M1 Y) C₁ := by
  classical
  rw [Finset.disjoint_left]
  intro w h0 hw
  obtain ⟨c, hc⟩ := mem_C0.1 h0
  have := (kapEquiv hs).injective (a₁ := .inl ⟨w, hw⟩) (a₂ := .inr c) (Subtype.ext hc.symm)
  cases this

/-- two caps with the same function are equal -/
theorem ell_ext {w w' : Ell} (h : ∀ y s, w.F y s = w'.F y s) (h1 : 0 < w.la) (h2 : 0 < w.mu) : w = w' := by
  obtain ⟨c1, c2⟩ := ell_eq (w := w) (w' := w') (k := 1) (fun y s => by rw [h, one_mul]) h1 h2
  have a0 := h 0 0; have a1 := h 1 0; have a2 := h (-1) 0; have a3 := h 0 1; have a4 := h 0 (-1)
  simp only [Ell.F] at a0 a1 a2 a3 a4
  have b1 : w.la = w'.la := by linear_combination (a1 + a2 - 2 * a0) / 2
  have b2 : w.mu = w'.mu := by linear_combination (a3 + a4 - 2 * a0) / 2
  have b3 : w.rho = w'.rho := by rw [c1, c2, b1, b2] at a0; linarith
  cases w; cases w'
  exact Ell.mk.injEq .. |>.mpr ⟨b1, b2, b3, c1, c2⟩

/-- the cap moved by `(p,q)` -/
noncomputable def tr (p q : ℕ) (w : Ell) : Ell := ⟨w.la, w.mu, w.rho, w.c + p, w.d + q⟩

theorem tr_F (p q : ℕ) (w : Ell) (x z : ℝ) : (tr p q w).F x z = w.F (x - p) (z - q) := by simp only [tr, Ell.F]; ring

/-- the centre of square number `k` -/
def cx (n1 r s k : ℕ) : ℕ := n1 + 2 * r + 5 * r * (k % s)

def cz (m1 r s k : ℕ) : ℕ := m1 + 2 * r + 5 * r * (k / s)

theorem near {r a b : ℕ} {x n : ℝ} (hr : 0 < r) (h : |x - ((n + 2 * r + 5 * r * a : ℝ))| < 2 * r) (h' : |x - ((n + 2 * r + 5 * r * b : ℝ))| < 2 * r) : a = b := by
  have R : (0 : ℝ) < r := by exact_mod_cast hr
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  obtain ⟨h3, h4⟩ := abs_lt.1 h'
  have k1 : (a : ℝ) < b + 1 := by
    by_contra hc; push Not at hc
    nlinarith
  have k2 : (b : ℝ) < a + 1 := by
    by_contra hc; push Not at hc
    nlinarith
  have k1 : a < b + 1 := by exact_mod_cast k1
  have k2 : b < a + 1 := by exact_mod_cast k2
  omega

end UniquePolytopes.DegreeSteps
