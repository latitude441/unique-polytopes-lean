/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwentyOne.Closure

@[expose] public section

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The file is a finite certificate, checked by evaluation, for the uniqueness of the 4-polytope with 21 vertices.

Objects. The labels 0, ..., 20 are the vertices and 50, ..., 74 are the facets; a finite table says which vertex is on which facet, and the facet 71 is not used. A realization gives a vector X_a in R^5 for each label, with X_a . X_b = 0 if a is on b and X_a . X_b > 0 if a is off b. H is the type of polynomials with integer coefficients (written in nested form) in finitely many parameters, and evaluation at a point r gives a real number. KN is a list of 18 pairs (label, vector of five polynomials): the objects that are found one after the other. NZ is a list of 11 polynomials, the factors.

The procedure `run`. It starts with p known objects and n known factors: X_t is a nonzero multiple of the vector w_t(r) for the first p entries (t, w_t) of KN, and the first n polynomials of NZ are not 0 at r. It then reads a list of events. An event of the first kind gives the next object t. It names four labels on t and one label off t, and `run` checks: the four labels are independent, by a triangular pattern of the on/off table; for each of the four labels g, the label g is known and the vector w_t of the list has the dot product 0, as polynomials, with the vector of g, or a multiple of w_t by a nonzero integer and known factors is a combination of vectors of known objects on g, so that X_g . w_t(r) = 0 in both cases;
 and the dot product of w_t with one known vector is an integer times a product of known factors, so w_t(r) is not 0. The vectors orthogonal to four independent vectors in R^5 form a line, so X_t is a nonzero multiple of w_t(r). An event of the second kind gives the next factor: two known objects a, b that are off each other, and an integer polynomial q such that the dot product of their vectors is N q as polynomials for the next factor N. Since X_a . X_b is not 0, N(r) is not 0. So if `run` returns true, the statement "known" is true for all objects and factors at the end (the lemma run_sound).

r0 and r1. The lists L0 and L1 are the events. L0 starts with the 13 objects of the normalization and no factor. L1 starts with 16 objects and 6 factors and ends with all 18 objects and all 11 factors. Both checks are true by evaluation.

The procedure `sgn`. For two known objects a, b that are off each other, X_a . X_b > 0. X_a = s_a w_a(r), and w_a . w_b = k (product of factors) as polynomials, k a nonzero integer. So s_a s_b k (product of factors) > 0. `sgn` checks this form for each entry (a, b, k, factors) of a list and multiplies all these inequalities. Squares are dropped: the result is the list of the numbers of the scalars s_a and factors (factor i has the number 100 + i) with odd multiplicity, and the sign (true if the product of the integers k is negative). So the product of the listed quantities has that sign (the lemma sgn_sound).

g0 to g4. For the lists G0, ..., G4 all scalars s_a cancel, and one factor remains. The five results say: factor 5 is positive, factor 4 is negative, factor 9 is negative, factor 10 is positive and factor 8 is positive at r. (The factors are numbered from 0.) These are finite evaluations. For example, G4 has the six pairs (0,7), (0,10), (4,9), (4,10), (5,7), (5,9): each of the six objects is in exactly two pairs, the product of the integers is 1, and only factor 8 is in the list, once.

=== STATEMENTS
* r0 : The check `run` returns true for the lists KN (18 objects) and NZ (11 factors), the list of events L0, and the start with 13 known objects and 0 known factors.
  AI reader verdict: FAITHFUL
* r1 : The check `run` returns true for the lists KN and NZ, the list of events L1, and the start with 16 known objects and 6 known factors.
  AI reader verdict: FAITHFUL
* g0 : The sign check `sgn` for KN and NZ with 18 known objects and 11 known factors accepts the list G0, and its result is the list [105] with the sign bit false: the odd part of the product is factor 5 of NZ (numbered from 0), and it is positive.
  AI reader verdict: FAITHFUL
* g1 : The sign check `sgn` for KN and NZ with 18 known objects and 11 known factors accepts the list G1, and its result is the list [104] with the sign bit true: the odd part of the product is factor 4 of NZ, and it is negative.
  AI reader verdict: FAITHFUL
* g2 : The sign check `sgn` for KN and NZ with 18 known objects and 11 known factors accepts the list G2, and its result is the list [109] with the sign bit true: the odd part of the product is factor 9 of NZ, and it is negative.
  AI reader verdict: FAITHFUL
* g3 : The sign check `sgn` for KN and NZ with 18 known objects and 11 known factors accepts the list G3, and its result is the list [110] with the sign bit false: the odd part of the product is factor 10 of NZ, and it is positive.
  AI reader verdict: FAITHFUL
* g4 : The sign check `sgn` for KN and NZ with 18 known objects and 11 known factors accepts the list G4, and its result is the list [108] with the sign bit false: the odd part of the product is factor 8 of NZ, and it is positive.
  AI reader verdict: FAITHFUL
-/

namespace PT4
namespace T21
open H
namespace Rw
set_option maxRecDepth 1000000
-- No time limit in this file: the kernel evaluates long certificates of polynomial identities.
set_option maxHeartbeats 0
def KN : List (Nat × HV) := [(0, H% "0", H% "0", H% "0", H% "0", H% "1"),
  (1, H% "1", H% "0", H% "0", H% "0", H% "0"),
  (3, H% "0", H% "0", H% "0", H% "1", H% "0"),
  (7, H% "0", H% "1", H% "0", H% "0", H% "0"),
  (14, H% "0", H% "0", H% "1", H% "0", H% "0"),
  (15, H% "1", H% "1", H% "1", H% "1", H% "1"),
  (57, H% "1", H% ". 0 -1", H% "0", H% "0", H% ". -1 1"),
  (60, H% "0", H% "0", H% "0", H% ". . 0 -1 0", H% "1"),
  (55, H% ". 0 -1", H% ". . . . . . 0 1 0 0 0 0 . . . . 1 -1 0 0 1", H% ". 0 . . . . 0 1 0 0 -1", H% "0", H% "0"),
  (50, H% "0", H% "0", H% "1", H% "0", H% "0"),
  (53, H% "0", H% "0", H% "-1", H% "0", H% "1"),
  (54, H% "1", H% "-1", H% "0", H% "0", H% "0"),
  (16, H% ". . . 0 1 0 0", H% ". . . 0 1 0 0", H% "1", H% ". . . . . 0 1 0 0 0 0", H% ". . . 0 1 0 0"),
  (13, H% ". 0 . . 0 . . . 0 -1 0 0 . . 0 1 0", H% ". 0 . . 0 . . . 0 -1 0 0 . . 0 1 0", H% ". . 0 . . . . . 0 1 0 0 0 0 . . 0 . . . 0 -1 0 0 . . 0 1 0", H% ". 0 . . . . 0 -1 0 0 1", H% ". 0 . . 0 . . . 0 -1 0 0 . . 0 1 0"),
  (62, H% "0", H% "0", H% "0", H% ". . . 0 -1 0 0", H% ". . . . . 0 1 0 0 0 0"),
  (10, H% ". . . . . . 0 -1 0 0 0 0 . . . . . . -1 1 0 1 0 0 0", H% ". 0 . . . . -1 1 0 0 0", H% ". . . . . . 0 -1 0 0 0 0 . . . . -1 1 0 0 0", H% ". . . . . . 0 -1 0 0 0 0 . . . . -1 1 0 0 0", H% ". . . . . . 0 -1 0 0 0 0 . . . . -1 1 0 0 0"),
  (17, H% ". . . 0 . . . . 0 -1 0 0 0 0 . . . 0 . . . . -1 1 0 1 0 0 . . . . 0 1 . . 0 -1 0 0 . . . -1 1 0 0", H% ". 0 . . . . 0 1 -1 0 . . . -1 1 0 0", H% ". . . . . . 0 -1 0 0 0 0 . . . . -1 1 0 0 0", H% ". . . . . 0 . . 0 -1 0 0 0 0 . . . . . 0 -1 . . 0 1 0 0 0 0", H% ". . . 0 . . . . 0 -1 0 0 0 0 . . . 0 . . -1 1 0 0 0"),
  (56, H% "0", H% ". . . 0 . . . . 0 1 0 0 0 . . . . 0 . . 0 -1 0 0 0 0 . . . 0 . . 1 -1 0 . . . . 0 -1 . . 0 1 0 0 0 0", H% "0", H% ". . 0 . . 0 . . . . 0 -1 0 0 0 0 . . 0 . . . 0 -1 . . 0 1 0 0 . . 0 . . 1 -1 0 0", H% ". . 0 . . . . 0 . . 0 1 0 0 0 0 . . . . 0 1 -1 . . . . 0 1 . . 0 -1 0 0 0 . . . -1 1 0 0")]
def NZ : List H := [H% ". . . . . . 0 1 0 0 0 0 0",
  H% ". . 0 1 0",
  H% ". . . 0 -1 . . . . 0 1 0 0 0 0",
  H% ". 0 1",
  H% ". . . . 0 -1 0 0 1",
  H% ". -1 1",
  H% ". . . . . . 0 -1 0 0 0 0 . . . . -1 1 0 0 0",
  H% ". . . 0 . . . . 0 1 0 0 0 0 . . . . 0 1 . . 0 -1 0 0 . . . -1 1 0 0",
  H% ". . -1 1 0",
  H% ". . . -1 1 0 0",
  H% ". . . 0 1 0 0"]
def L0 : List Ev := [.nz 5 8 (H% "1"),
  .nz 2 7 (H% "-1"),
  .obj 50 (.K 60 3 7) (.K 54 10 11) (.K 55 14 8) (.K 57 0 6) 10 (-1) [0, 1],
  .nz 7 12 (H% "-1"),
  .nz 1 8 (H% "-1"),
  .nz 4 8 (H% ". 0 -1"),
  .obj 0 (.K 1 65 1) (.K 7 54 3) (.K 14 63 4) (.K 16 50 12) 13 (1) [2, 3, 4],
  .nz 0 6 (H% "1"),
  .obj 50 (.S 61 3 (1) [] [(1, H% ". 0 . . . . . . 0 1 0 0 0 0 0"), (3, H% ". . . . . . 0 1 0 0 0 0 0"), (5, H% ". . . . . . 0 -1 0 0 0 0 . . . . -1 1 0 0 0")]) (.K 53 13 10) (.K 55 14 8) (.K 57 0 6) 11 (1) [0, 5]]
theorem r0 : run KN NZ L0 13 0 = true := by decide +kernel
def L1 : List Ev := [.nz 9 15 (H% "1"),
  .obj 50 (.K 57 11 6) (.K 55 16 8) (.S 63 1 (1) [0] [(5, H% ". . . 0 . . . . 0 . 0 1 0 0 0 0 . . . . 0 . . . 0 1 0 0 . . . . 0 1 0 . . . 0 -2 0 0 0 0 . . . . . . 0 -1 0 . 1 -1 . . . . 0 1 0 . -1 1 0 0 . . . . -1 1 . . 1 -1 0 0 0"), (12, H% ". . . . . . 0 . 0 -1 0 0 0 0 . . . . . . 0 -1 0 . . . 0 1 0 0 0 0 0"), (15, H% ". . . 0 . . . . 0 1 0 0 0 0 . . . . 0 1 . . 0 -1 0 0 . . . -1 1 0 0")]) (.K 62 0 14) 4 (1) [6],
  .obj 0 (.K 1 57 1) (.K 14 55 4) (.K 13 62 13) (.K 17 50 16) 3 (1) [2, 6],
  .nz 2 17 (H% ". . 0 -1 0"),
  .nz 5 7 (H% "-1"),
  .nz 10 12 (H% "1"),
  .nz 2 14 (H% "-1")]
theorem r1 : run KN NZ L1 16 6 = true := by decide +kernel
def G0 : List (Nat × Nat × Int × List Nat) := [(2, 7, -1, [1]), (2, 17, -1, [1, 7]), (3, 11, -1, []), (3, 17, 1, [2, 6]), (5, 7, -1, [8]), (5, 8, 1, [0]), (12, 7, -1, [2]), (12, 8, 1, [7]), (15, 7, -1, [8, 6]), (15, 11, 1, [0, 5])]
theorem g0 : sgn KN NZ 18 11 G0 = some ([105], false) := by decide +kernel
def G1 : List (Nat × Nat × Int × List Nat) := [(0, 6, 1, [5]), (0, 10, 1, []), (1, 6, 1, []), (1, 8, -1, [3]), (2, 7, -1, [1]), (2, 17, -1, [1, 7]), (3, 11, -1, []), (3, 17, 1, [2, 6]), (4, 8, -1, [3, 4]), (4, 10, -1, []), (5, 7, -1, [8]), (5, 8, 1, [0]), (12, 7, -1, [2]), (12, 8, 1, [7]), (15, 7, -1, [8, 6]), (15, 11, 1, [0, 5])]
theorem g1 : sgn KN NZ 18 11 G1 = some ([104], true) := by decide +kernel
def G2 : List (Nat × Nat × Int × List Nat) := [(4, 9, 1, []), (4, 10, -1, []), (12, 9, 1, []), (12, 10, 1, [9])]
theorem g2 : sgn KN NZ 18 11 G2 = some ([109], true) := by decide +kernel
def G3 : List (Nat × Nat × Int × List Nat) := [(2, 7, -1, [1]), (2, 14, -1, [10]), (4, 8, -1, [3, 4]), (4, 10, -1, []), (5, 8, 1, [0]), (5, 9, 1, []), (12, 7, -1, [2]), (12, 9, 1, []), (13, 10, -1, [0, 1]), (13, 14, 1, [2, 3, 4])]
theorem g3 : sgn KN NZ 18 11 G3 = some ([110], false) := by decide +kernel
def G4 : List (Nat × Nat × Int × List Nat) := [(0, 7, 1, []), (0, 10, 1, []), (4, 9, 1, []), (4, 10, -1, []), (5, 7, -1, [8]), (5, 9, 1, [])]
theorem g4 : sgn KN NZ 18 11 G4 = some ([108], false) := by decide +kernel
end Rw
end T21
end PT4
