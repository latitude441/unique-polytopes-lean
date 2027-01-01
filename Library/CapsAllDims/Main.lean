/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsPyramids.Main
public import Library.CapsAllDims.Core
public import Library.CapsAllDims.CoreOdd
public import Library.CapsAllDims.Arith

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Remark 1.3(b) of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization".

Objects. A point configuration v = (v_1, ..., v_N) in R^d is a polytope if the points span R^d affinely and no point is in the convex hull of the others. A set of indices is a face if it is the zero set of an affine function that is >= 0 at all points. Two configurations are combinatorially equivalent if a bijection of the indices preserves faces in both directions. v is projectively unique if each such bijection onto a polytope w with a finite index set is given by a projective map: a linear bijection of R x R^d that maps (1, v_i) to a positive multiple of (1, w_{sigma(i)}).

Cr_pos. The constant is Cr(g, k, D) = ((5 ((g + 2k)!)^2)^k)^k)^D. Each factor is a positive integer, so Cr >= 1.

The finite form of the count. For a prime n >= 200 that is large with respect to the dimension there are B n + a fixed vertices (the vertices of k regular n-gons, the forced caps for the pairs of planes, and for odd d two apexes and two linking caps) and M general caps. The general caps are in M disjoint boxes of the grid (Z/n)^k, each with a half side of the order q. A general cap is determined by D cells in its box (D = 2k for d = 2k, and D = 2k + 1 for d = 2k + 1), and at most C = Cr tuples of cells give the same ray; so there are S possible caps for each box as soon as C S <= (2q + 1)^(D k). All S^M choices give polytopes that are projectively unique (in the odd case by odd_poly). If two of them are combinatorially equivalent, then a projective map carries one to the other. This map is determined by the images of a frame of f vertices, and each image is one of at most B n + a + M S vectors. So each class has at most (B n + a + M S)^f members, and there are K pairwise inequivalent polytopes with B n + a + M vertices for each K with K (B n + a + M S)^f <= S^M. This is the statement core_even for d = 2k and core_odd for d = 2k + 1.

count_dim. Let e > 0, k >= 2, and let N be large. In many_of_core one takes a prime n of the order of N / A with a large constant A, and q with q^k of the order n^(k-1), such that the M boxes fit into the grid and B n + a + M = N. So most of the N vertices are general caps. Then S is, up to a constant factor, q^(D k), which is of the order n^(D(k-1)), so S^M is at least N^((D(k-1) - e/2) N) for large N; the constants and the divisor (B n + a + M S)^f, which is only a fixed power of N to the exponent f(D(k-1) + 1), are absorbed by the other half of e. This gives the exponent (D (k-1) - e) N with D = d. The two cases are many_two_k (d = 2k) and many_two_k_one (d = 2k + 1); in both k = floor(d/2) >= 2 because d >= 4, and many_dim joins them.

=== STATEMENTS
* Cr_pos : For all natural numbers g, k, D the natural number Cr(g, k, D) = (((5 ((g + 2k)!)^2)^k)^k)^D is at least 1.
  Reader verdict: FAITHFUL
* count_dim : Let d >= 4 be a natural number and e > 0 real. Then there is a natural number N_0 such that for each N >= N_0 there are a natural number K and K families v_1..v_K of N points in R^d with: K >= N^((d (floor(d/2) - 1) - e) N) (real power of the real number N); each v_t is a polytope (the N points span R^d affinely and are convexly independent, so all N points are vertices) and is projectively unique (each bijection of its indices with the finite index set of another polytope in R^d that preserves faces in both directions is given by a projective map); and v_t and v_t' are not combinatorially equivalent for t different from t'.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4.Dim

open PT4.Cap

theorem Cr_pos (g k D : ℕ) : 1 ≤ Cr g k D := by
  have h : 0 < Cr g k D := by unfold Cr Cst; positivity
  exact h

/-- d = 2k, exponent 2k(k-1) -/
theorem many_two_k (k : ℕ) (hk : 2 ≤ k) : Pyr.Many (2 * (k : ℝ) * ((k : ℝ) - 1)) (2 * k) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h := many_of_core (m + 1) (2 * (m + 1)) (9 * m + 1) 0 (3 * (m + 1)) _ (2 * (m + 1)) hk (by omega) (by omega) (Cr_pos _ _ _) (core_even m (by omega))
  convert h using 1
  push_cast; ring

/-- d = 2k + 1, exponent (2k+1)(k-1) -/
theorem many_two_k_one (k : ℕ) (hk : 2 ≤ k) : Pyr.Many ((2 * (k : ℝ) + 1) * ((k : ℝ) - 1)) (2 * k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have h := many_of_core (m + 1) (2 * (m + 1) + 1) (9 * m + 1) 4 (3 * (m + 1) + 2) _ (2 * (m + 1) + 1) hk (by omega) (by omega) (Cr_pos _ _ _) (core_odd m (by omega))
  convert h using 1
  push_cast; ring

/-- all d >= 4, exponent d(k-1), k = d / 2 -/
theorem many_dim (d : ℕ) (hd : 4 ≤ d) : Pyr.Many ((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1)) d := by
  have hk : 2 ≤ d / 2 := by omega
  rcases (by omega : d = 2 * (d / 2) ∨ d = 2 * (d / 2) + 1) with e | e
  · have h := many_two_k (d / 2) hk
    rw [← e] at h
    have e' : (d : ℝ) = 2 * ((d / 2 : ℕ) : ℝ) := by exact_mod_cast e
    rwa [← e'] at h
  · have h := many_two_k_one (d / 2) hk
    rw [← e] at h
    have e' : (d : ℝ) = 2 * ((d / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast e
    rwa [← e'] at h

/-- **For each d ≥ 4, with k = [d/2], for each ε > 0 and all large N there are at least N^((d(k-1)-ε)N) projectively unique d-polytopes with exactly N vertices, no two of them combinatorially equivalent.** -/
theorem count_dim (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ K ∧
      (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ ∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t') := many_dim d hd ε hε

end PT4.Dim
