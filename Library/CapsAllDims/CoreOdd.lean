/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.CoreOddGen
public import Library.CapsAllDims.Odd
public import Library.CapsAllDims.ManyOdd
public import Library.CapsAllDims.Pack
public import Library.CapsAllDims.Link

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. Let k = m + 1 with m >= 1, and let d = 2 k + 1. The property CoreP(k, D, B, a, f, C, d) is the following finite count. For every prime n and all natural numbers q, M, S, K with n >= 200, (D + 1)! < n, q >= 1, 6300 k^2 q <= n, C S <= (2 q + 1)^(D k), M + 2 <= floor(floor(n / 16) / (300 k q))^k and K (B n + a + M S)^f <= S^M, there are K families of B n + a + M points in R^d, each of them a projectively unique d-polytope, and no two of them are combinatorially equivalent. The floors are the divisions of natural numbers. The theorem core_odd is this property with D = 2 k + 1, B = 9 m + 1, a = 4, f = 3 k + 2, C = Cr(2, k, 2 k + 1) and d = 2 k + 1, where Cr(g, k, D) = (Cst^k)^D and Cst = (5 ((g + 2 k)!)^2)^k.

The polytopes. They are free sums of k regular n-gons and a segment with caps, in homogeneous coordinates in the space (R^2)^k x R x R of dimension d + 1. There are B n = k n + 8 m n vectors for the vertices of the polygons and for the forced caps of the pairs of polygons (0, l), and a = 4 further fixed vectors: the two ends of the segment and two linking caps. There are M places, and at each of them one more cap is chosen from a list of S caps.

The four inputs. core_odd is the theorem `core_odd_of` with its four hypotheses filled in.
(1) `odd_poly`: for n >= 55 with 3 invertible modulo n, a list of admissible caps gives a homogeneous polytope that is projectively unique.
(2) `many_odd`: for a prime n > (2 k + 2)! and 6300 k^2 q <= n, for each cell c there is a finite set W of caps that lie in the box with the centre c and the half side 150 k q, with (2 q + 1)^((2 k + 1) k) <= C |W|.
(3) `packing_dim`: for n >= 200 and M <= floor(floor(n / 16) / (300 k q))^k there are M pairwise disjoint boxes in the free region, where no forced cap has a hole cell.
(4) `link_caps`: for odd n >= 64 each box has a linking cap, which is determined up to a factor by its level sets on the cells of each sign, and the parts of the linking caps of two different centres in the product (R^2)^k of the planes are linearly independent.

The argument of `core_odd_of`. Use (3) for M + 2 boxes. Two of them receive the linking caps of (4). For each of the other M boxes, (2) and C S <= (2 q + 1)^((2 k + 1) k) give S different caps in the box. So there are S^M choices. In each choice the caps are admissible: the boxes are disjoint, so a cell where one cap is negative is in one box only, and the boundary cells of a cap in its box are valid. By (1) each choice is a projectively unique polytope. It remains to bound how often a type occurs (`count_core`). By projective uniqueness an equivalence of two choices is induced by a linear isomorphism up to positive factors. The frame consists of three vertices of each polygon and the two ends of the segment, so it has 3 k + 2 vectors; a linear map that is known on the frame up to positive factors is known up to one positive factor (`frame_odd`). All vectors that occur in the choices belong to one list of B n + 4 + M S vectors, so there are at most (B n + 4 + M S)^(3 k + 2) possible images of the frame. For a fixed choice, the image of the frame determines the other choice, since the form of the centre cell of a box is negative at the cap of this box only. So each class has at most (B n + 4 + M S)^(3 k + 2) elements, and the inequality for K gives K choices of pairwise different types.
In the step (2) the condition (D + 1)! < n of CoreP is the condition (2 k + 2)! < n.

=== STATEMENTS
* core_odd : For every natural number m >= 1, put k = m + 1. Then CoreP(k, 2 k + 1, 9 m + 1, 4, 3 k + 2, Cr(2, k, 2 k + 1), 2 k + 1) holds. In full: for every prime n with n >= 200 and (2 k + 2)! < n, and all natural numbers q, M, S, K with q >= 1, 6300 k^2 q <= n, Cr(2, k, 2 k + 1) S <= (2 q + 1)^((2 k + 1) k), M + 2 <= (n / 16 / (300 k q))^k (divisions of natural numbers, rounded down) and K ((9 m + 1) n + 4 + M S)^(3 k + 2) <= S^M, there are K families v_0, ..., v_(K-1), each with (9 m + 1) n + 4 + M points in R^(2 k + 1), such that each v_t is a polytope (convex position, full affine span) and projectively unique, and v_t, v_t' are not combinatorially equivalent for t not equal to t'. Here Cr(2, k, D) = (((5 ((2 + 2 k)!)^2)^k)^k)^D. Only the dimensions 2 k + 1 >= 5 occur.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.Dim
open PT4.Cap

/-- (N1') module PT4DimCoreO, from (R7), (C3'), (C4), (C5): the finite form for d = 2k + 1 (two apexes and two linking caps are fixed). -/
theorem core_odd (m : ℕ) (hm : 1 ≤ m) : CoreP (m + 1) (2 * (m + 1) + 1) (9 * m + 1) 4 (3 * (m + 1) + 2) (Cr 2 (m + 1) (2 * (m + 1) + 1)) (2 * (m + 1) + 1) :=
  core_odd_of m hm (fun hn h3 w hw => odd_poly hn h3 hm w hw) (fun hn q hq hqn c => many_odd (by omega) hn q hq hqn c) (fun hn q M hq hM => packing_dim hn q M hq hM)
    (fun hn ho q hq => link_caps (by omega) hn ho q hq)

end PT4.Dim

#print axioms PT4.Dim.core_odd
