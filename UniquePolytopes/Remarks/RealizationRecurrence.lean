/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.KappaForced

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Section 1, the idea: the parallel chords give one recurrence, in each realization

HAND PROOF. (1) `parallels_give_recurrence`. Let `e_i = α_{i+1} - α_i`. The chord `α_{i-1}α_{i+2}` is parallel to `α_iα_{i+1}`, so `e_{i-1} + e_i + e_{i+1}` is a multiple of `e_i`, and `e_{i-1} + e_{i+1} = κ_i e_i` with a number `κ_i`. The chord `α_{i-1}α_{i+3}` is parallel to `α_iα_{i+2}`, so
`e_{i-1} + e_i + e_{i+1} + e_{i+2} = c (e_i + e_{i+1})`. The left side is `κ_i e_i + κ_{i+1} e_{i+1}`. As `e_i` and `e_{i+1}` are independent, `κ_i = c = κ_{i+1}`. So all `κ_i` are equal.
(2) `closed_recurrence`. The facet forms of the open cells exist for each realization `Q`, and Lemma 4.2 gives the point `o` and the points `α_t`, `β_r`. By Lemma 5.2 there is an injective affine map that carries the point `(cos tθ, sin tθ)`, `θ = 2π/n`, to `α_t`. For the points of the circle
the recurrence holds with `2 cos θ`, by the addition theorem. An affine map keeps it. As `α_{i+1} ≠ α_i`, no other number is possible. The same is true for `β_r`.
(3) `chain_recurrence`. By Proposition 8.2 the forms, the point `o` and the points `α`, `β` exist for each realization `Q`. The rest is `caps_force_two`.

FIDELITY. Printed: "In both cases the parallel chords give e_{i-1}+e_{i+1} = κe_i for the edge vectors e_i of the polar polygon, with one number κ. In the first case the polygon closes up after n steps, and this forces κ = 2cos(2π/n). In the second case there is only an open chain of edges, and further caps force κ = 2."
Lean: `parallels_give_recurrence` is the first sentence for any points `α_0, …, α_N` of a real vector space with the two families of parallel chords and with independent consecutive edge vectors. `closed_recurrence` is the first case, for the polytopes `P_{n,T}` of Section 3 (`n ≥ 42` prime to 5) and for each polytope `Q` with the
same face lattice: polar points `α_t`, `β_r` as in Lemma 4.2 exist, and for all such points the recurrence holds with the number `κ` if and only if `κ = 2cos(2π/n)`. Its proof takes Lemma 5.2, which has its own proof from the parallel chords of Lemma 5.1. `chain_recurrence` is the second case, with the hypotheses of Proposition 9.1 on the caps:
for each polytope `Q` with the same face lattice the polar points exist, and for all such points the recurrence holds on the chain of the integer columns (and of the integer rows) if and only if `κ = 2`. No published theorem enters as a hypothesis.

Reader verdict (the Lean statements were read without the printed text, and then compared with it): `parallels_give_recurrence` SAME as the sentence that the parallel chords give one number κ; the independence of consecutive edges is a hypothesis, which the paper has from convexity. `closed_recurrence` SAME, for the closed polygon. `chain_recurrence` SAME, for the open chain; that the polytopes of the paper meet its hypotheses on the caps is not a part of it.
-/

namespace UniquePolytopes.Recurrence

open Module
open scoped Affine

section parallels
variable {E : Type*} [AddCommGroup E] [Module ℝ E]

theorem multiple_of_parallel {p q r s : E} (h : line[ℝ, p, q] ∥ line[ℝ, r, s]) : ∃ c : ℝ, q - p = c • (s - r) := by
  have h1 := h.direction_eq
  rw [direction_affineSpan, direction_affineSpan] at h1
  have h2 : q -ᵥ p ∈ vectorSpan ℝ {r, s} := by rw [← h1]; exact vsub_rev_mem_vectorSpan_pair ℝ p q
  obtain ⟨c, hc⟩ := mem_vectorSpan_pair_rev.1 h2
  exact ⟨c, hc.symm⟩

/-- **The parallel chords give the recurrence, with one number `κ`.** -/
theorem parallels_give_recurrence {N : ℤ} (α : ℤ → E) (h1 : ∀ i, 1 ≤ i → i ≤ N - 2 → line[ℝ, α (i - 1), α (i + 2)] ∥ line[ℝ, α i, α (i + 1)])
    (h2 : ∀ i, 2 ≤ i → i ≤ N - 2 → line[ℝ, α (i - 2), α (i + 2)] ∥ line[ℝ, α (i - 1), α (i + 1)])
    (ind : ∀ i, 1 ≤ i → i ≤ N - 1 → LinearIndependent ℝ ![α i - α (i - 1), α (i + 1) - α i]) :
    ∃ κ : ℝ, ∀ i, 1 ≤ i → i ≤ N - 2 → (α i - α (i - 1)) + (α (i + 2) - α (i + 1)) = κ • (α (i + 1) - α i) := by
  have k : ∀ i, ∃ κ : ℝ, 1 ≤ i → i ≤ N - 2 → (α i - α (i - 1)) + (α (i + 2) - α (i + 1)) = κ • (α (i + 1) - α i) := fun i => by
    by_cases h : 1 ≤ i ∧ i ≤ N - 2
    · obtain ⟨c, hc⟩ := multiple_of_parallel (h1 i h.1 h.2)
      refine ⟨c - 1, fun _ _ => ?_⟩
      rw [sub_smul, ← hc, one_smul]; abel
    · exact ⟨0, fun a b => absurd ⟨a, b⟩ h⟩
  choose κ hκ using k
  have step : ∀ i, 1 ≤ i → i + 1 ≤ N - 2 → κ (i + 1) = κ i := fun i a b => by
    obtain ⟨c, hc⟩ := multiple_of_parallel (h2 (i + 1) (by omega) b)
    have e1 := hκ i a (by omega)
    have e2 := hκ (i + 1) (by omega) b
    have li := ind (i + 1) (by omega) (by omega)
    simp only [show i + 1 - 2 = i - 1 by ring, show i + 1 - 1 = i by ring, show i + 1 + 1 = i + 2 by ring] at hc e2 li
    have z : (κ i - c) • (α (i + 1) - α i) + (κ (i + 1) - c) • (α (i + 2) - α (i + 1)) = 0 := by
      have e3 : c • (α (i + 1) - α i) + c • (α (i + 2) - α (i + 1)) = α (i + 1 + 2) - α (i - 1) := by rw [hc, ← smul_add]; congr 1; abel
      rw [sub_smul, sub_smul, ← e1, ← e2]
      calc _ = (α i - α (i - 1) + (α (i + 2) - α (i + 1))) + (α (i + 1) - α i + (α (i + 1 + 2) - α (i + 2))) - (c • (α (i + 1) - α i) + c • (α (i + 2) - α (i + 1))) := by abel
        _ = 0 := by rw [e3]; abel
    have := LinearIndependent.pair_iff.1 li _ _ z
    linarith [this.1, this.2]
  refine ⟨κ 1, fun i a b => ?_⟩
  have all : ∀ j : ℕ, (1 : ℤ) + j ≤ N - 2 → κ (1 + j) = κ 1 := fun j => by
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      push_cast at hj ⊢
      rw [← add_assoc, step (1 + j) (by omega) (by omega), ih (by omega)]
  have := all (i - 1).toNat (by omega)
  rw [show (1 : ℤ) + ((i - 1).toNat : ℤ) = i by omega] at this
  rw [← this]; exact hκ i a b

end parallels

section closed
open PT4.Cap PT4.Lnk PT4.PapForm PaperU
variable {n : ℕ} {S : Finset (Cl n)}

/-- the recurrence for the points of the circle -/
theorem circle_recurrence [NeZero n] (i : ZMod n) (k : Fin 2) :
    (a i k - a (i - 1) k) + (a (i + 2) k - a (i + 1) k) = 2 * Real.cos (2 * Real.pi / n) * (a (i + 1) k - a i k) := by
  have s : ∀ e : ℤ, Real.cos (ang (i + (e : ZMod n))) = Real.cos (ang i + e * th n) ∧ Real.sin (ang (i + (e : ZMod n))) = Real.sin (ang i + e * th n) := fun e => by
    obtain ⟨m, hm⟩ := Ker.ang_add i e
    rw [hm]; exact ⟨Real.cos_add_int_mul_two_pi _ _, Real.sin_add_int_mul_two_pi _ _⟩
  have m1 := s (-1)
  have p1 := s 1
  have p2 := s 2
  push_cast at m1 p1 p2
  rw [← sub_eq_add_neg] at m1
  have e1 : ang i + -1 * th n = ang i - th n := by ring
  have e2 : ang i + 2 * th n = ang i + 1 * th n + th n := by ring
  have e3 : ang i = ang i + 1 * th n - th n := by ring
  have c1 : Real.cos (ang i - th n) + Real.cos (ang i + 1 * th n) = 2 * Real.cos (th n) * Real.cos (ang i) := by rw [one_mul, Real.cos_sub, Real.cos_add]; ring
  have c2 : Real.sin (ang i - th n) + Real.sin (ang i + 1 * th n) = 2 * Real.cos (th n) * Real.sin (ang i) := by rw [one_mul, Real.sin_sub, Real.sin_add]; ring
  have c3 : Real.cos (ang i) + Real.cos (ang i + 2 * th n) = 2 * Real.cos (th n) * Real.cos (ang i + 1 * th n) := by
    rw [e2]; nth_rewrite 1 [e3]; rw [Real.cos_sub, Real.cos_add (ang i + 1 * th n)]; ring
  have c4 : Real.sin (ang i) + Real.sin (ang i + 2 * th n) = 2 * Real.cos (th n) * Real.sin (ang i + 1 * th n) := by
    rw [e2]; nth_rewrite 1 [e3]; rw [Real.sin_sub, Real.sin_add (ang i + 1 * th n)]; ring
  show _ = 2 * Real.cos (th n) * _
  fin_cases k
  · show (Real.cos (ang i) - Real.cos (ang (i - 1))) + (Real.cos (ang (i + 2)) - Real.cos (ang (i + 1))) = 2 * Real.cos (th n) * (Real.cos (ang (i + 1)) - Real.cos (ang i))
    rw [m1.1, p1.1, p2.1, e1]
    linear_combination c3 - c1
  · show (Real.sin (ang i) - Real.sin (ang (i - 1))) + (Real.sin (ang (i + 2)) - Real.sin (ang (i + 1))) = 2 * Real.cos (th n) * (Real.sin (ang (i + 1)) - Real.sin (ang i))
    rw [m1.2, p1.2, p2.2, e1]
    linear_combination c4 - c2

/-- an affine image of the regular polygon has the recurrence with exactly one number -/
theorem image_recurrence [NeZero n] {E : Type*} [AddCommGroup E] [Module ℝ E] {γ : (ℝ × ℝ) →ᵃ[ℝ] E} (inj : Function.Injective γ) {α : ZMod n → E}
    (hα : ∀ t, γ (a t 0, a t 1) = α t) (ne : α 0 ≠ α 1) (κ : ℝ) :
    (∀ i, (α i - α (i - 1)) + (α (i + 2) - α (i + 1)) = κ • (α (i + 1) - α i)) ↔ κ = 2 * Real.cos (2 * Real.pi / n) := by
  have L : ∀ p q, γ p - γ q = γ.linear (p - q) := fun p q => (γ.linear_apply_vsub p q).symm
  have key : ∀ i, (α i - α (i - 1)) + (α (i + 2) - α (i + 1)) = (2 * Real.cos (2 * Real.pi / n)) • (α (i + 1) - α i) := fun i => by
    rw [← hα, ← hα, ← hα, ← hα, L, L, L, ← map_add, ← map_smul]
    congr 1
    exact Prod.ext (circle_recurrence i 0) (circle_recurrence i 1)
  constructor
  · intro h
    have h1 := h 0
    rw [key 0, ← sub_eq_zero, ← sub_smul, zero_add] at h1
    rcases smul_eq_zero.1 h1 with h2 | h2
    · linarith
    · exact absurd (sub_eq_zero.1 h2).symm ne
  · rintro rfl; exact key

/-- **The first case: the closed polygon.** Let `Q` be a polytope with the face lattice of `P_{n,T}`. Facet forms `ψ`, a point `o` and polar points `α_t`, `β_r` as in Lemma 4.2 exist. For all such data the edge vectors `e_i = α_{i+1} - α_i` satisfy `e_{i-1} + e_{i+1} = κ e_i` for all `i`
if and only if `κ = 2cos(2π/n)`, and the same is true for the points `β_r`. -/
theorem closed_recurrence (hn : 42 ≤ n) (h5 : n.Coprime 5) (hS : Allowed S) {κ' : Type} (q : κ' → Fin 4 → ℝ) (hq : PU6.IsPolytope q) (σ : PT4.Lnk.Vx n S ≃ κ') (hσ : PU6.IsCombIso (P S) q σ) :
    (∃ (ψ : Cl n → Dual ℝ R5) (o : R5) (α : ZMod n → Dual ℝ (VV (S := S) fun b => (1, q (σ b)))) (β : ZMod n → Dual ℝ (UU (S := S) fun b => (1, q (σ b)))),
      CellForms S (fun b => (1, q (σ b))) ψ ∧ Centre42 S (fun b => (1, q (σ b))) ψ o α β) ∧
    ∀ (ψ : Cl n → Dual ℝ R5) (o : R5) (α : ZMod n → Dual ℝ (VV (S := S) fun b => (1, q (σ b)))) (β : ZMod n → Dual ℝ (UU (S := S) fun b => (1, q (σ b)))),
      CellForms S (fun b => (1, q (σ b))) ψ → Centre42 S (fun b => (1, q (σ b))) ψ o α β → ∀ κ : ℝ,
        ((∀ i, (α i - α (i - 1)) + (α (i + 2) - α (i + 1)) = κ • (α (i + 1) - α i)) ↔ κ = 2 * Real.cos (2 * Real.pi / n)) ∧
        ((∀ i, (β i - β (i - 1)) + (β (i + 2) - β (i + 1)) = κ • (β (i + 1) - β i)) ↔ κ = 2 * Real.cos (2 * Real.pi / n)) := by
  have : NeZero n := ⟨by omega⟩
  constructor
  · obtain ⟨ψ, hψ⟩ := forms_exist hn q σ hσ
    obtain ⟨o, c, α, β, -, -, -, -, h1, h2⟩ := UniquePolytopes.lem_centre hn h5 hS q σ hσ ψ hψ
    exact ⟨_, o, α, β, h1, h2⟩
  · intro ψ o α β hψ hc κ
    obtain ⟨⟨γ, i1, -, g1⟩, γ', i2, -, g2⟩ := UniquePolytopes.lem_regular hn h5 hS q σ hσ ψ hψ o α β hc
    obtain ⟨p1, p2⟩ := UniquePolytopes.lem_parallel hn h5 hS q hq σ hσ ψ hψ o α β hc
    exact ⟨image_recurrence i1 g1 (by simpa using (p1 0).1.2.1) κ, image_recurrence i2 g2 (by simpa using (p2 0).1.2.1) κ⟩

end closed

section chain
open PT4.Arith PT4.PapForm PaperU
variable {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set Ell}

/-- **The second case: the open chain.** Let the caps contain those of Proposition 9.1, and let `Q` be a polytope with the face lattice of `P`. Facet forms `ψ`, a point `o` and polar points `α_t`, `β_r` as in Proposition 8.2 exist. For all such data the recurrence holds on the chain
`A k`, `0 ≤ k ≤ N`, of the points of the integer columns if and only if `κ = 2`, and the same is true for the integer rows. -/
theorem chain_recurrence (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (hc : ∀ w ∈ CC, IsCap w)
    (g2 : G2 n m x z CC) (g3 : G3 n m x z CC) (g4 : G4 n m x z CC) {p : Nm n m CC → Fin 4 → ℝ} (hp : IsModel n m x z CC p)
    {μ : Type} (q : μ → Fin 4 → ℝ) (hq : PU6.IsPolytope q) (σ : Nm n m CC ≃ μ) (hσ : PU6.IsCombIso p q σ)
    {N M : ℤ} (hcol : ∀ k : ℤ, 0 ≤ k → k ≤ N → ∃ t, t < n ∧ x t = k) (hrow : ∀ k : ℤ, 0 ≤ k → k ≤ M → ∃ r, r < m ∧ z r = k)
    (hD : ∀ i : ℤ, 1 ≤ i → i ≤ N - 2 → ∃ j : ℝ, HasCap n m x z CC (fD i j) (cD i j))
    (hX : ∀ i : ℤ, 2 ≤ i → i ≤ N - 2 → ∃ j : ℝ, HasCap n m x z CC (fX i j) (cX i j))
    (hD' : ∀ j : ℤ, 1 ≤ j → j ≤ M - 2 → ∃ i : ℝ, HasCap n m x z CC (fD' i j) (cD' i j))
    (hX' : ∀ j : ℤ, 2 ≤ j → j ≤ M - 2 → ∃ i : ℝ, HasCap n m x z CC (fX' i j) (cX' i j))
    {c d c' e e' : ℤ} (hc4 : 4 ≤ c ∧ c ≤ N - 4) (hd4 : 4 ≤ d ∧ d ≤ N - 4) (hc8 : 8 ≤ c' ∧ c' ≤ M - 8) (he8 : 8 ≤ e ∧ e ≤ N - 8) (he4 : 4 ≤ e' ∧ e' ≤ M - 4)
    (hL1 : HasCap n m x z CC (fL1 c c') (cL1 c c')) (hL2 : HasCap n m x z CC (fL2 d c') (cL2 d c')) (hL3 : HasCap n m x z CC (fL3 e e') (cL3 e e')) :
    (∃ (ψ : ZMod n → ZMod m → Dual ℝ E5) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ))), CellForms8 x z (Xq q σ) ψ ∧ Centre8 x z (Xq q σ) ψ o α β) ∧
    ∀ (ψ : ZMod n → ZMod m → Dual ℝ E5) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ))), CellForms8 x z (Xq q σ) ψ → Centre8 x z (Xq q σ) ψ o α β →
      (∀ A : ℤ → Dual ℝ (V8 (Xq q σ)), (∀ (k : ℤ) (t : ZMod n), 0 ≤ k → k ≤ N → x t.val = k → A k = α t) → ∀ κ : ℝ,
        (∀ i : ℤ, 1 ≤ i → i ≤ N - 2 → (A i - A (i - 1)) + (A (i + 2) - A (i + 1)) = κ • (A (i + 1) - A i)) ↔ κ = 2) ∧
      ∀ B : ℤ → Dual ℝ (U8 (Xq q σ)), (∀ (k : ℤ) (r : ZMod m), 0 ≤ k → k ≤ M → z r.val = k → B k = β r) → ∀ κ : ℝ,
        (∀ i : ℤ, 1 ≤ i → i ≤ M - 2 → (B i - B (i - 1)) + (B (i + 2) - B (i + 1)) = κ • (B (i + 1) - B i)) ↔ κ = 2 := by
  constructor
  · obtain ⟨-, -, ψ, o, α, β, h1, h2, -, -⟩ := prop_8_2_a hn hm g2 g3 g4 hp q hq σ hσ
    exact ⟨ψ, o, α, β, h1, h2⟩
  · intro ψ o α β hψ C
    exact UniquePolytopes.KappaForced.caps_force_two hn hm hx hz hc g2 g3 g4 hp q hq σ hσ ψ hψ o α β C hcol hrow hD hX hD' hX' hc4 hd4 hc8 he8 he4 hL1 hL2 hL3

end chain

end UniquePolytopes.Recurrence
