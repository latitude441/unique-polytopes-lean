/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ComplexSolutions.NormalizedSystem
public import Library.PaperForms.AcnodePrinted

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Proposition 12.8 (c), Projectively unique polytopes in every dimension at least four: their number and their fields of realization. The count of the vertices and the inequality for the flag numbers are Proposition 12.7 with a = b = t.

Objects. P is a polytope P(t,t): a family of points of R^4 over the names of the columns, the rows and the caps, made as in the paper (IsPab). N is the number of the vertices, F3 the number of the facets and I the number of the pairs of a facet and a vertex on it. Facet forms are numbers (b_F, a_F) such that b_F + a_F . x is >= 0 at all vertices and 0 exactly at the vertices of the facet F. The unknowns of the normalized system are the 5 coordinates of a vector for each vertex and of a form for each facet. The equations are: form times vector is 0 for each of the I incident pairs; the vectors of five chosen vertices, whose homogeneous vectors are independent, keep their coordinates (25 equations); and for each edge of a chosen spanning tree of the graph of the non-incident pairs one equation that fixes the value of the form at the vector (N + F3 - 1 equations). The base point is the realization: the vectors (1, P_i) and the facet forms. The local dimension at a point is the Krull dimension of the local ring of the complex solution scheme there.

counts. The theorem printed_Pab with a = b = t gives N = 6t^2 + 102t + 84t + 1201 = 6t^2 + 186t + 1201 and t^2 - 102t - 84t - 1190 <= 4(N + F3) - I. Only the names of the counted sets are changed.

gap. By printed_Pab polytopes P(t,t) exist, and each of them is a projectively unique polytope and not a pyramid. Facet forms exist (exists_forms), and a choice of five vertices and a spanning tree exists because P is not a pyramid (exists_norm). Now take any facet forms and any such choice. The base point solves the system (sys_zero). There are 5(N + F3) unknowns and I + 25 + (N + F3 - 1) equations, and Krull's height theorem gives that the local dimension at a common zero is at least the number of the unknowns minus the number of the equations, that is 4(N + F3) - I - 24 (dim_bound). With counts this is at least t^2 - 186t - 1190 - 24 = t^2 - 186t - 1214. Finally one_real_point gives a neighbourhood of the base point in the real points in which it is the only solution; this uses that P is projectively unique.

ratio. Let c < 1/6. Take a natural number m > 1632/(1 - 6c), and t0 = max(m, 1000). Let t >= t0. Then t^2 - 186t - 1214 >= 0, so it is a natural number n, and by gap the local dimension is at least n. We have (1 - 6c) t > 1632, so (1 - 6c) t^2 >= 1632 t. Also c (186t + 1201) <= (186t + 1201)/6. So n - c N = (1 - 6c) t^2 - 186t - 1214 - c (186t + 1201) >= 1632t - 186t - 1214 - 31t - 1201/6 > 0. So c N <= n.

=== STATEMENTS
* counts : For each natural number t (0 included) and each polytope P = P(t,t) made as in the paper (IsPab t t P: a linear bijection from the functions with 5 coefficients to R x R^4 whose first coordinate is the height H, the sum of the chosen forms, sends each listed function y to H(y) times (1, P_y)), the number of the vertices is N = 6t^2 + 186t + 1201, and the integer inequality t^2 - 186t - 1190 <= 4(N + F3) - I holds, where F3 is the number of the facets of P and I the number of the pairs (facet, vertex on it).
  Reader verdict: FAITHFUL
* gap : For each natural number t (0 included) there is a P with IsPab t t P, and for every such P: N = 6t^2 + 186t + 1201; facet forms (b, a) exist; a normalization exists (five vertices with independent homogeneous vectors, and a spanning tree of the graph on vertices and facets whose edges are non-incident pairs); and for all facet forms (b, a) and all normalizations: (1) the realization (the vectors (1, P_i) and the facet forms) is a zero of all equations of the normalized complex system; (2) for each natural number n with n <= 4(N + F3) - I - 24 the local dimension of the complex solution scheme at the realization is at least n; (3) for each natural number n with n <= t^2 - 186t - 1214 the local dimension there is at least n; (4) there is an open set U of real points that contains the realization, and each real point of U that solves the system is the realization. Local dimension means the Krull dimension of the local ring of the polynomial ring over C at the point modulo the equations; (2) and (3) say nothing if the bound is negative.
  Reader verdict: FAITHFUL
* ratio : For each real number c < 1/6 there is a natural number t0 such that for all t >= t0, all P with IsPab t t P, all facet forms and all normalizations there is a natural number n with c N <= n, N the number of the vertices of P, and n at most the local dimension of the normalized complex system at the realization. The bound is a lower bound only, and c may be 0 or negative.
  Reader verdict: FAITHFUL
-/

/-! # The gap between the complex dimension and the real realization space for the polytopes P(t,t)

SOURCE. Proposition 12.8 (c) of the paper (label prop:cxdim), from Propositions 12.6 and 12.7.

HAND PROOF. Propositions 12.6 and 12.7 (Library.PaperForms.AcnodeFamily, Library.PaperForms.AcnodePrinted) with a = b = t give N, E and that P(t,t) is projectively unique and not a pyramid. `dim_bound` (Library.ComplexSolutions.NormalizedSystem) with d = 4 gives the local dimension >= E - 24 >= t^2 - 186 t - 1214.
`one_real_point` gives the one real point. For c < 1/6 the inequality c (6t^2 + 186t + 1201) <= t^2 - 186t - 1214 holds for all large t, because the coefficient 1 - 6c of t^2 is positive.
FIDELITY. `IsPab t t P`: P is the printed polytope P(t,t). The statements hold for every choice of the facet forms and every normalization (five independent vertex vectors, spanning tree), and such choices exist. `LocDim` is the Krull dimension of the
local ring of the complex solution scheme at the realization. `ratio`: for each c < 1/6 and all large t some natural number n has c N <= n <= local dimension; this is "liminf >= 1/6". The bound is a lower bound only. Uniform in t.
-/

open MvPolynomial Module Topology PL.U3
open PT4Fin PT4FlagC PT4FlagP

namespace PL.F2

/-- the counts for P(t,t) -/
theorem counts (t : ℕ) (P : NmP t t → Fin 4 → ℝ) (hP : IsPab t t P) :
    Nat.card (NmP t t) = 6 * t ^ 2 + 186 * t + 1201 ∧
    (t : ℤ) ^ 2 - 186 * t - 1190 ≤ 4 * ((Nat.card (NmP t t) : ℤ) + Nat.card (Fct P)) - Nat.card {p : Fct P × NmP t t // p.2 ∈ p.1.1} := by
  obtain ⟨⟨h1, -, -⟩, ⟨h2, -⟩, h3⟩ := (printed_Pab t t).2 P hP
  have h2' : Nat.card (NmP t t) = 6 * t ^ 2 + 186 * t + 1201 := by rw [h2]; ring
  have : Finite (NmP t t) := Nat.finite_of_card_ne_zero (by rw [h2']; omega)
  obtain ⟨g1, g2⟩ := f3_fct h1
  refine ⟨h2', ?_⟩
  rw [g1, g2]
  refine le_trans (le_of_eq ?_) h3
  ring

/-- **The gap for P(t,t).** N = 6t^2 + 186t + 1201; the normalized complex system has at the realization the local dimension at least t^2 - 186t - 1214; and near the realization it has only one real point. -/
theorem gap (t : ℕ) : (∃ P, IsPab t t P) ∧ ∀ P, IsPab t t P →
    Nat.card (NmP t t) = 6 * t ^ 2 + 186 * t + 1201 ∧ (∃ b a, FacetForms P b a) ∧ (∃ B T, IsNorm P B T) ∧
    ∀ b a, FacetForms P b a → ∀ B T, IsNorm P B T →
      (∀ k, eval (toC (base P b a)) (sys P b a B T k) = 0) ∧
      (∀ n : ℕ, (n : ℤ) ≤ 4 * ((Nat.card (NmP t t) : ℤ) + Nat.card (Fct P)) - Nat.card {p : Fct P × NmP t t // p.2 ∈ p.1.1} - 24 →
        (n : WithBot ℕ∞) ≤ LocDim (Ideal.span (Set.range (sys P b a B T))) (toC (base P b a))) ∧
      (∀ n : ℕ, (n : ℤ) ≤ (t : ℤ) ^ 2 - 186 * t - 1214 → (n : WithBot ℕ∞) ≤ LocDim (Ideal.span (Set.range (sys P b a B T))) (toC (base P b a))) ∧
      ∃ U : Set (Vars P → ℝ), IsOpen U ∧ base P b a ∈ U ∧ ∀ z ∈ U, (∀ k, eval (toC z) (sys P b a B T k) = 0) → z = base P b a := by
  refine ⟨(printed_Pab t t).1, fun P hP => ?_⟩
  obtain ⟨⟨h1, h2, h3⟩, -, -⟩ := (printed_Pab t t).2 P hP
  obtain ⟨hN, hE⟩ := counts t P hP
  have : Finite (NmP t t) := Nat.finite_of_card_ne_zero (by rw [hN]; omega)
  have := Fintype.ofFinite (NmP t t)
  refine ⟨hN, exists_forms P, exists_norm P h1 h3, fun b a hf B T hBT => ?_⟩
  have key : ∀ n : ℕ, (n : ℤ) ≤ 4 * ((Nat.card (NmP t t) : ℤ) + Nat.card (Fct P)) - Nat.card {p : Fct P × NmP t t // p.2 ∈ p.1.1} - 24 →
      (n : WithBot ℕ∞) ≤ LocDim (Ideal.span (Set.range (sys P b a B T))) (toC (base P b a)) := fun n hn => dim_bound hf hBT n (by
    have e : (4 + 1) ^ 2 = 25 := rfl
    rw [e]
    omega)
  exact ⟨sys_zero hf, key, fun n hn => key n (by linarith), one_real_point h1 h2 hf hBT⟩

/-- **The ratio 1/6.** For each c < 1/6 and all large t the local complex dimension of the normalized system of P(t,t) is at least c times the number of the vertices. -/
theorem ratio (c : ℝ) (hc : c < 1 / 6) : ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ P, IsPab t t P → ∀ b a, FacetForms P b a → ∀ B T, IsNorm P B T →
    ∃ n : ℕ, c * Nat.card (NmP t t) ≤ n ∧ (n : WithBot ℕ∞) ≤ LocDim (Ideal.span (Set.range (sys P b a B T))) (toC (base P b a)) := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1632 / (1 - 6 * c))
  have hpos : 0 < 1 - 6 * c := by linarith
  refine ⟨max m 1000, fun t ht P hP b a hf B T hBT => ?_⟩
  obtain ⟨hN, -, -, h⟩ := (gap t).2 P hP
  obtain ⟨-, -, h2, -⟩ := h b a hf B T hBT
  have t1 : 1000 ≤ t := le_trans (le_max_right _ _) ht
  have t2 : (m : ℝ) ≤ t := by exact_mod_cast le_trans (le_max_left _ _) ht
  have t3 : (1000 : ℝ) ≤ t := by exact_mod_cast t1
  have z0 : (0 : ℤ) ≤ (t : ℤ) ^ 2 - 186 * t - 1214 := by
    have : (1000 : ℤ) ≤ t := by exact_mod_cast t1
    nlinarith
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le z0
  refine ⟨n, ?_, h2 n hn.ge⟩
  have hn' : (n : ℝ) = (t : ℝ) ^ 2 - 186 * t - 1214 := by exact_mod_cast hn.symm
  rw [hn', hN]
  push_cast
  have k1 : 1632 < (1 - 6 * c) * t := by
    have := (div_lt_iff₀ hpos).1 (lt_of_lt_of_le hm t2)
    linarith
  have k2 : 1632 * (t : ℝ) ≤ (1 - 6 * c) * t * t := mul_le_mul_of_nonneg_right k1.le (by linarith)
  have k3 : c * (186 * t + 1201) ≤ 1 / 6 * (186 * t + 1201) := mul_le_mul_of_nonneg_right hc.le (by linarith)
  nlinarith

end PL.F2

#print axioms PL.F2.gap
#print axioms PL.F2.ratio
