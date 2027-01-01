/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.CoreGen
public import Library.CapsAllDims.Even
public import Library.CapsAllDims.Many
public import Library.CapsAllDims.Pack

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. Let k = m + 1 >= 2 and d = 2k. The polytopes are free sums of k regular n-gons (n prime) with caps: 9m + 1 families of n fixed vertices (k polygons and 8 families of caps for each of the m pairs of the first polygon with another one), and M further general caps. CoreP is the explicit finite form of the count: it takes as numbers the number k of polygons, the number D of cells of a general cap, the number B n + a of fixed vertices, the size f of a projective frame of fixed vertices, a constant C and the dimension.

The theorem is the result core_even_of applied to three results.
(1) even_poly: for n >= 55 with 3 a unit modulo n, and for each admissible family w of general caps, the fixed vectors together with w are the vertices of a projectively unique polytope.
(2) many_even: for a prime n > (2k+1)! and q >= 1 with 6300 k^2 q <= n, each box with centre c and scale q holds a finite set of at least (2q+1)^(2k k)/C general caps, where C = Cr(1,k,2k).
(3) packing_dim: for n >= 200, any M <= (n/16/(300 k q))^k boxes can be placed pairwise disjoint in the free region.

The argument of core_even_of is this. Place M pairwise disjoint boxes by (3), take S caps in each box by (2), and choose one cap in each box: this gives S^M polytopes, all projectively unique by (1). Two choices that give combinatorially equivalent polytopes are related by a projective map, and this map is fixed by the images of a frame of f = 3k fixed vertices (three consecutive vertices of each polygon) among the B n + a + M vertices. The counting lemma count_core then gives K polytopes of pairwise different types whenever K (B n + a + M S)^f <= S^M.

=== STATEMENTS
* core_even : Let m >= 1, k = m + 1, D = 2k, B = 9m + 1, f = 3k, C = Cr(1,k,2k) and d = 2k (with C = ((5 ((1 + 2k)!)^2)^k)^k raised to the power 2k). Then for every prime n with n >= 200 and (2k+1)! < n, and all natural numbers q, M, S, K with q >= 1, 6300 k^2 q <= n, C S <= (2q+1)^(2k k), M + 2 <= (n/16/(300 k q))^k (divisions of natural numbers, rounded down) and K (B n + M S)^f <= S^M: there are K labelled families of B n + M points in R^d, each family the vertices without repetition of a d-dimensional projectively unique polytope, such that no two different families are combinatorially equivalent. Projectively unique is meant in the labelled sense: each isomorphism of face lattices onto the face lattice of a polytope in R^d is induced by a projective transformation.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.Dim
open PT4.Cap

/-- (N1) module PT4DimCore. Text (6.2) and Section 7 "Classes", from (R6), (C3), (C4): the finite form for d = 2k, k = m + 1. -/
theorem core_even (m : ℕ) (hm : 1 ≤ m) : CoreP (m + 1) (2 * (m + 1)) (9 * m + 1) 0 (3 * (m + 1)) (Cr 1 (m + 1) (2 * (m + 1))) (2 * (m + 1)) :=
  core_even_of m hm (fun hn h3 w hw => even_poly hn h3 hm w hw) (fun hn q hq hqn c => many_even (by omega) hn q hq hqn c) (fun hn q M hq hM => packing_dim hn q M hq hM)

end PT4.Dim

#print axioms PT4.Dim.core_even
