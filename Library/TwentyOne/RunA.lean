/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.TwentyOne.Closure

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

What the file is. It is a list of certificates for the first part of the reconstruction of a 4-polytope with 21 vertices from its table of incidences. Each statement is a finite computation with integer polynomials that the kernel of Lean evaluates. The meaning of an accepted run is given by the theorems run_sound and zer_sound of the imported file.

Objects. The labels 0, ..., 20 are the vertices, and the labels 50 + j with 0 <= j <= 24, j not 21, are the facets j; the table lists the vertices on each facet. A realization X gives a vector of R^5 for each label, such that the scalar product of a vertex vector and a facet vector is 0 for an incident pair and positive for every other pair of a vertex and a facet with these labels. The polynomials are in the variables x, P, y, u, K, C with integer coefficients.
KN is a list of 28 pairs (label, vector of five polynomials). In the order of the list the labels are 0, 1, 3, 7, 14, 15, 57, 60, 55, 16 (the ten start objects), then 50, 53, 54, 62, 13, 8, 10, then 17, 56, 63, 11, 61, 19, then 74, 64, 52, 70, 9. For example the vectors of the labels 0, 1, 3, 7, 14 are the unit vectors number 5, 1, 4, 2, 3, that of 15 is (1,1,1,1,1), that of 57 is (1,-x,0,0,x-1) and that of 16 is (u-y-1, u-y-1, -y, K, u-y-1).
NZ is a list of 14 polynomials: x, u, P, y-u+1, u-1, x-1, x-u (the seven start factors), then C, xu-x-C, then a = Cu - Cy - C - u^2 x + u x^2 + ux - x^2 and b = K(P+ux) - u^2 x + uxy + ux and P+ux, and then K-u+y+1 and b + Py.

The checks. A state (p, n) means: the vector X of each of the first p labels of KN is a nonzero multiple of the listed vector, evaluated at a point r, and the first n polynomials of NZ are not 0 at r.
An object event raises p by one. It is accepted if four other objects g_1, ..., g_4 of the table are incident with the new object, their vectors are linearly independent by a triangular pattern of incident and not incident pairs, and the listed vector w of the new object is orthogonal to each g_i. The orthogonality is shown in one of two ways: g_i is a known object and the scalar product is the zero polynomial; or a nonzero integer times a product of known nonzero factors times w is a combination of known vectors incident with g_i. Moreover w is not the zero vector, since its product with a known vector is a nonzero constant times a product of known factors. Then the new vector X and w both lie on the line of the vectors orthogonal to g_1, ..., g_4, so X is a nonzero multiple of w.
A factor event raises n by one. It is accepted if the scalar product of the listed vectors of two known objects that are not incident is a multiple of the next polynomial of NZ. As the product of the two vectors X is positive, this polynomial is not 0 at r.

r0, r1, r2. The lists L0, L1, L2 contain 7, 6 and 5 object events and 2, 3 and 2 factor events. They lead from the state (10, 7) to (17, 9), then to (23, 12), and then to (28, 14). Each statement says that all events of its list are accepted.
z0. The label 9 (a vertex) and the label 70 (the facet 20) are the last and the last but one member of KN, and they are incident. The scalar product of their listed vectors is -1 times the product of the factors number 5, 6, 11, 10 of NZ, that is (x-1)(x-u)(P+ux)b, times the polynomial Z0. As the factors are not 0 in the state (28, 14), Z0 is 0 at r. Written out,
  Z0 = -CK(P+ux) + CPx - CPy - CP + Cu^2 x + Cu^2 - Cuxy - 2Cux - u^3 x + u^2 x^2 + u^2 x - u x^2.

=== STATEMENTS
* r0 : The check run(KN, NZ, L0, 10, 7) is accepted: each of the 9 events of the list L0 passes the test evOk, when the first 10 members of the list KN of labelled vectors and the first 7 members of the list NZ of polynomials count as known at the start, and each object event adds the next member of KN and each factor event the next member of NZ. (The Lean statement is an equation "... = true" for a computable function on integer polynomials; it does not mention a realization.)
  Reader verdict: FAITHFUL
* r1 : The check run(KN, NZ, L1, 17, 9) is accepted: each of the 9 events of the list L1 passes the test evOk, when the first 17 members of KN and the first 9 members of NZ count as known at the start.
  Reader verdict: FAITHFUL
* r2 : The check run(KN, NZ, L2, 23, 12) is accepted: each of the 7 events of the list L2 passes the test evOk, when the first 23 members of KN and the first 12 members of NZ count as known at the start.
  Reader verdict: FAITHFUL
* z0 : The check zerOk(KN, NZ, 28, 14, 27, 26, -1, [5,6,11,10], Z0) is accepted: the members of KN with the numbers 27 and 26 (counted from 0; the vertex 9 and the facet with the label 70) are incident in the table, all numbers are in range, and the scalar product of their two vectors of polynomials is equal to -1 times the product of the members 5, 6, 11, 10 of NZ times the polynomial Z0, as an identity of polynomials.
  Reader verdict: FAITHFUL
-/

namespace PT4
namespace T21
open H
namespace Aa
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
def KN : List (Nat × HV) := [(0, H% "0", H% "0", H% "0", H% "0", H% "1"),
  (1, H% "1", H% "0", H% "0", H% "0", H% "0"),
  (3, H% "0", H% "0", H% "0", H% "1", H% "0"),
  (7, H% "0", H% "1", H% "0", H% "0", H% "0"),
  (14, H% "0", H% "0", H% "1", H% "0", H% "0"),
  (15, H% "1", H% "1", H% "1", H% "1", H% "1"),
  (57, H% "1", H% ". 0 -1", H% "0", H% "0", H% ". -1 1"),
  (60, H% "0", H% "0", H% "0", H% ". . 0 -1 . . . . 0 -1 0 0 0", H% ". 0 . . . . 0 1 0 0 0"),
  (55, H% ". 0 -1", H% ". . . . . . 0 1 0 0 0 0 . . . . 1 -1 0 0 1", H% ". 0 . . . . 0 1 0 0 -1", H% "0", H% "0"),
  (16, H% ". . . . -1 1 -1 0 0", H% ". . . . -1 1 -1 0 0", H% ". . . 0 -1 0 0", H% ". . . . . 0 1 0 0 0 0", H% ". . . . -1 1 -1 0 0"),
  (50, H% "0", H% "0", H% "1", H% "0", H% "0"),
  (53, H% "0", H% "0", H% "-1", H% "0", H% "1"),
  (54, H% "1", H% "-1", H% "0", H% "0", H% "0"),
  (62, H% "0", H% "0", H% "0", H% ". . . . 1 -1 1 0 0", H% ". . . . . 0 1 0 0 0 0"),
  (13, H% ". 0 . . 0 . . . 0 -1 0 0 . . . . 0 . 0 -1 0 1 . . . . 0 1 0 0 0", H% ". 0 . . 0 . . . 0 -1 0 0 . . . . 0 . 0 -1 0 1 . . . . 0 1 0 0 0", H% ". . 0 . . . . . 0 1 0 0 0 0 . . . . 0 . . . 0 1 0 0 0 . . . 0 -1 0 0 . . . . 0 . 0 -1 0 1 . . . . 0 1 0 0 0", H% ". 0 . 0 . . . . 0 . 0 -1 0 0 . . . . 0 1 0 0 0", H% ". 0 . . 0 . . . 0 -1 0 0 . . . . 0 . 0 -1 0 1 . . . . 0 1 0 0 0"),
  (8, H% ". . 0 -1 . . . . 0 -1 0 0 0", H% ". . 0 -1 . . . . 0 -1 0 0 0", H% "0", H% ". 0 . . . . 0 -1 0 0 0", H% "0"),
  (10, H% ". . . . . . 0 -1 0 0 0 0 . . . . . . -1 1 0 1 0 0 0", H% ". 0 . . . . -1 1 0 0 0", H% ". . . . . . 0 -1 0 0 0 0 . . . . -1 1 0 0 0", H% ". . . . . . 0 -1 0 0 0 0 . . . . -1 1 0 0 0", H% ". . . . . . 0 -1 0 0 0 0 . . . . -1 1 0 0 0"),
  (17, H% ". . . . . . 0 -1 0 . . . 0 1 0 0 . . . . 0 -1 0 0 0 0 . . . . . . -1 1 0 . . . 2 -1 0 -1 . . . . -1 1 0 1 0 0 . . . . 0 . -1 1 0 0 . . . . 1 -1 0 0 0", H% ". 0 . . . . -1 1 . . -1 1 0 0 . . . . 1 -1 0 0 0", H% ". . . 0 . . . . 0 -1 0 0 0 0 . . . 0 . . -1 1 0 0 0", H% ". . . . . 0 . . 0 1 0 0 0 0 . . . . . 0 1 . . 0 -1 0 0 0 0", H% ". . . . . . 0 -1 0 . . . 0 1 0 0 . . . . 0 -1 0 0 0 0 . . . . -1 . 2 -1 . . -1 1 0 0 0"),
  (56, H% "0", H% ". . 0 . . . . 0 . . 0 1 0 0 0 0 . . . . 0 . . . 0 1 . . 0 1 0 . . . 0 -1 0 0 . . 0 . . . 0 1 0 0 0 . . . . 0 1 . . 0 -1 0 0 0 . . . . 0 . . 1 1 . . -2 -1 1 . . 0 . 1 -1 0 0 0", H% "0", H% ". . 0 . . . . . 0 -1 0 . . . 0 1 0 0 . . . . 0 -1 0 0 0 0 . . . . 0 . . . 0 -1 0 . . . 0 1 0 0 . . 0 . . . 0 -1 0 0 0 . . . 0 . 1 -1 0 0 . . . . 0 . 0 . 1 -1 0 . . . -1 1 0 0 . . . . 0 . -1 1 0 0 0", H% ". . 0 . . . . 0 . . 0 -1 0 0 0 0 . . . . 0 . . 0 . . 0 -1 0 0 0 . . . . 0 -1 . . 0 1 0 0 0 . . . . 0 . . -1 -1 . . 1 1 0 . . 0 . -1 1 0 0 . . . . 0 . 1 -1 0 0 0"),
  (63, H% ". . . . . -1 -1 1 -1 0 0", H% ". 0 . . . . . 1 1 -1 1 0 0", H% ". . . . 0 . . 1 1 -1 . . 0 1 0 0 . . . . . -1 -1 1 -1 0 0", H% ". . . . 0 . -1 1 0 0 . . . . 1 -1 0 0 0", H% ". . . . . 1 1 . . -1 -1 0 . . 1 -1 0 0 . . . . -1 1 0 0 0"),
  (11, H% ". . . . . . 0 1 0 0 . . . . 0 1 0 0 0 0 . . . . . . 1 -2 0 -1 . . . . 1 -1 0 -1 0 0 . . . . . . -1 1 0 1 0 0 0", H% ". 0 . . . . 1 -1 . . 1 -1 0 0 . . . . -1 1 0 0 0", H% ". . . . . . 0 1 0 0 . . . . 0 1 0 0 0 0 . . . . . . 1 -1 0 -1 . . 1 -1 0 0 . . . . -1 1 0 0 0", H% ". . . . . 0 . . 0 -1 0 0 0 0 . . . . . 0 -1 . . 0 1 0 0 0 0", H% ". . . . . . 0 1 0 . . . 0 -1 0 0 . . . . 0 1 0 0 0 0 . . . . 1 . -2 1 . . 1 -1 0 0 0"),
  (61, H% "0", H% "0", H% ". . . . . -1 -1 1 -1 0 0", H% ". . . . 0 -1 0 0 1", H% ". . . . . 1 1 0 1 0 -1"),
  (19, H% ". 0 . . . . 1 -1 1 0 0", H% ". . . . 0 -1 0 0 . . . 2 1 0 -1", H% ". 0 . . . 1 1 0 -1", H% ". 0 . . . . . 0 -1 0 0 0 0", H% ". 0 . . . . 1 -1 1 0 0"),
  (74, H% ". 0 . . . . 0 . 0 . 1 -1 0 . . . . -1 -1 1 -1 0 . . . . 0 . . -2 -1 2 . . 0 -1 0 0 0", H% ". 0 . . 0 . . . . 1 1 -1 1 0 . . . . 0 . . 1 1 -1 . . 0 1 0 0 0", H% ". . 0 . . . 0 . . 1 1 -1 . . 0 1 0 0 . . . . 0 . 0 . . 1 1 -1 . . 0 . 0 1 0 . . . . -1 -1 1 -1 0 . . . . 0 . . -1 -1 1 . . 0 -1 0 0 0", H% ". . 0 . . . 0 . -1 1 0 0 . . . . 0 . 0 . -1 1 0 . . . 1 -1 0 0 . . . . 0 . 1 -1 0 0 0", H% ". . 0 . . . 0 . . 0 -1 0 . . 0 -1 0 0 . . . . 0 . 0 . . -1 -1 1 . . 0 . 0 -1 0 . . . . 0 1 0 1 0 . . . . 0 . . 1 1 -1 . . 0 1 0 0 0"),
  (64, H% ". 0 . . . . 0 . 0 -1 0 0 . . . . 0 1 0 0 0", H% "0", H% ". . 0 . . . . 1 1 -1 1 0 . . . . 0 . . 1 1 -1 . . 0 1 0 0 0", H% ". . 0 . . . 0 1 0 0 . . . . 0 . 0 1 0 -1 . . . . 0 -1 0 0 0", H% ". . 0 . . . . -1 -1 0 -1 0 . . . . 0 . . -1 -1 1 . . 0 -1 0 1 0"),
  (52, H% ". 0 . . . . 0 . 0 -1 0 . . . . 1 1 0 1 0 . . . . 0 . . 2 1 0 . . 0 1 0 -1 . . . . 0 -1 0 0 0", H% ". 0 . . 0 . . . . -1 -1 0 -1 0 . . . . 0 . . -1 -1 1 . . 0 -1 0 1 0", H% "0", H% ". . 0 . . . 0 1 0 0 . . . . 0 . 0 1 0 . . . -1 -1 0 0 . . . . 0 . -1 -1 0 1 . . . . 0 1 0 0 0", H% "0"),
  (70, H% ". 0 . . . . 0 . 0 . 1 -1 . . 0 . 0 1 0 . . . . -1 -1 1 . . . -2 -1 1 -1 0 . . . . 0 . . -2 -1 . 1 1 . . 0 . . -3 -1 0 . . 0 -1 0 . . . . 1 1 -1 1 0 . . . . 0 . . 2 1 -2 . . 0 2 0 0 0", H% ". 0 . . 0 . . . . 1 1 -1 . . . 2 1 -1 1 0 . . . . 0 . . 1 1 -1 . . 0 . . 2 1 -1 . . 0 1 0 . . . . -1 -1 1 -1 0 . . . . 0 . . -1 -1 1 . . 0 -1 0 0 0", H% "0", H% ". . 0 . . . 0 . -1 1 . . 0 -1 0 0 . . . . 0 . 0 . -1 1 . . 0 . 0 -1 0 . . . 1 . 0 -1 . . 1 1 0 0 . . . . 0 . 1 . 0 -1 . . 0 . 1 1 0 . . . -1 1 -1 0 . . . . 0 . -1 1 . . 0 -1 0 0 0", H% ". . 0 . . . 0 . . 0 -1 0 0 0 . . . . 0 . 0 . . -1 -1 1 . . 0 . 0 -1 0 . . . . 0 1 . . 0 1 0 0 0 . . . . 0 . . 1 1 . . 0 1 -1 . . 0 . 1 1 0 . . . . 0 -1 0 0 0 . . . . 0 . . -1 -1 1 . . 0 -1 0 0 0"),
  (9, H% ". . 0 . . . 0 . 0 . . . 0 1 0 0 0 0 . . . . 0 . 0 . 0 . . . 0 1 0 0 0 . . . 0 . . . 0 -1 0 . . . 1 -1 0 -1 0 0 . . . . 0 . 0 . . . 0 -1 0 . . . 1 -1 0 -1 0 . . . 0 . . . -1 1 0 1 0 0 . . . . 0 . 0 . . . -1 1 0 1 0 0 0", H% ". 0 . . 0 . . . 0 . 0 . 1 -1 0 0 . . . . 0 . 0 . 0 . 1 -1 0 . . . 0 . -1 1 0 0 . . . . 0 . 0 . -1 1 0 0 0", H% ". . 0 . . . 0 . 0 . . . 0 1 0 0 0 0 . . . . 0 . 0 . 0 . . . 0 1 0 0 0 . . . 0 . . . 0 -1 0 . 1 -1 0 0 . . . . 0 . 0 . . . 0 -1 0 . 1 -1 0 . . . 0 . -1 1 0 0 . . . . 0 . 0 . -1 1 0 0 0", H% ". 0 . . . . 0 . 0 . 0 . . . 0 1 0 0 0 . . . 0 . . . 0 -1 . . 0 -1 0 0 . . 0 . . . 0 -1 0 0 0 0 . . . . 0 . 0 . . . 0 -2 . . 0 -1 0 . 1 -1 . . 0 . 0 . . . 0 -1 0 0 0 . . . 0 . . . 0 1 0 0 0 0 . . . . 0 . 0 . . . -1 1 0 1 0 0 0", H% ". . 0 . . . 0 . 0 . . . 0 1 0 0 0 . . . . . 0 -1 . . 0 -1 0 0 . . . . 0 -1 0 0 0 0 . . . . 0 . 0 . 0 . . . 0 1 0 0 0 . . . 0 . . . 0 -3 . . 0 -2 0 . 1 -1 . . 0 . . . 0 -2 0 0 0 . . . . . 0 1 0 0 0 0 . . . . 0 . 0 . . . 0 -2 . . 0 \
-1 0 . 1 -1 . . 0 . 0 . . . 0 -1 0 0 0 . . . 0 . . . -1 2 0 1 0 0 . . . . 0 . 0 . . . -1 1 0 1 0 0 0")]
def NZ : List H := [H% ". 0 1",
  H% ". . . . 0 1 0 0 0",
  H% ". . 0 1 0",
  H% ". . . . 1 -1 1 0 0",
  H% ". . . . -1 1 0 0 0",
  H% ". -1 1",
  H% ". . . . 0 -1 0 0 1",
  H% ". . . . . . 0 1 0 0 0 0 0",
  H% ". . . . . . 0 -1 0 0 0 0 . . . . -1 1 0 0 0",
  H% ". . . . . . 0 -1 0 . . . 0 1 0 0 . . . . 0 -1 0 0 0 0 . . . . 0 . 1 -1 0 0 . . . . -1 1 0 0 0",
  H% ". . 0 . . . . 0 1 0 0 0 . . . . 0 . . 1 1 -1 . . 0 1 0 0 0",
  H% ". . 0 1 . . . . 0 1 0 0 0",
  H% ". . . . . 1 1 -1 1 0 0",
  H% ". . 0 . . . . 0 1 0 1 0 . . . . 0 . . 1 1 -1 . . 0 1 0 0 0"]
def L0 : List Ev := [.obj 2 (.K 0 53 0) (.K 3 60 2) (.K 1 64 1) (.K 7 51 3) 4 (1) [],
  .obj 0 (.K 3 61 2) (.K 1 64 1) (.K 7 54 3) (.K 15 50 5) 0 (1) [],
  .obj 1 (.K 0 57 0) (.K 14 53 4) (.K 3 61 2) (.K 15 50 5) 1 (1) [],
  .obj 0 (.K 1 65 1) (.K 7 54 3) (.K 14 63 4) (.K 16 50 9) 2 (1) [3],
  .obj 50 (.K 60 3 7) (.K 54 10 12) (.K 55 14 8) (.K 57 0 6) 2 (1) [1, 6, 0, 0],
  .obj 51 (.S 52 3 (1) [0, 6] [(0, H% ". 0 . . 0 . . . 0 -1 0 0 . . . . 0 . 0 -1 0 1 . . . . 0 1 0 0 0"), (4, H% ". . 0 . . . . . 0 1 0 0 0 0 . . . . 0 . . . 0 1 0 0 0 . . . 0 -1 0 0 . . . . 0 . 0 -1 0 1 . . . . 0 1 0 0 0"), (14, H% "-1")]) (.K 54 1 12) (.K 50 5 10) (.K 53 0 11) 2 (-1) [1, 0],
  .obj 50 (.S 61 3 (1) [] [(1, H% ". 0 . . . . . . 0 1 0 0 0 0 0"), (3, H% ". . . . . . 0 1 0 0 0 0 0"), (5, H% ". . . . . . 0 -1 0 0 0 0 . . . . -1 1 0 0 0")]) (.K 53 13 11) (.K 55 14 8) (.K 57 0 6) 3 (1) [4, 0],
  .nz 5 8 (H% "1"),
  .nz 7 16 (H% ". . 0 -1 0")]
theorem r0 : run KN NZ L0 10 7 = true := by decide +kernel
def L1 : List Ev := [.obj 50 (.K 57 11 6) (.K 55 16 8) (.S 63 1 (1) [7] [(5, H% ". . . . . . 0 . 0 1 0 . . . 0 . 0 -1 0 0 . . . . 0 . 0 1 0 0 0 0 . . . . . . 0 1 0 . . . 0 -3 0 . . . 0 2 0 0 . . . . 0 1 0 . . . 0 -1 0 0 0 0 . . . . . . 0 1 0 . . . -1 -1 0 . 2 -1 0 0 . . . . 1 . -2 1 0 0 0"), (9, H% ". . . . . . 0 . 0 1 0 0 0 0 . . . . . . 0 1 0 . . . 0 -1 0 0 0 0 0"), (16, H% ". . . . . . 0 1 0 . . . 0 -1 0 0 . . . . 0 1 0 0 0 0 . . . . 0 . -1 1 0 0 . . . . 1 -1 0 0 0")]) (.K 62 0 13) 11 (-1) [4, 8],
  .nz 8 9 (H% "1"),
  .obj 0 (.K 1 57 1) (.K 14 55 4) (.K 13 62 14) (.K 17 50 17) 5 (1) [2, 9],
  .nz 7 9 (H% "-1"),
  .obj 0 (.S 11 57 (1) [0, 10] [(8, H% ". . 0 . . . . 0 . 1 1 . . 0 -1 0 . . . 0 1 0 0 0 . . . . 0 . . 1 . 2 1 . . -2 -2 1 . . 0 . . 2 2 -2 . . 0 1 0 0 0"), (13, H% ". . 0 . . . . . 0 -1 . . 0 -1 0 . . . 0 1 0 0 . . . . 0 -1 0 0 0 0 . . . . 0 . . . 0 -1 . . 0 -1 0 . . . 0 1 0 0 . . 0 . . . 0 -1 0 0 0 . . . 0 . 1 -1 0 0 . . 0 . . . -1 1 0 0 0"), (18, H% ". . . . . -1 -1 1 -1 0 0")]) (.K 17 54 17) (.K 15 62 5) (.K 16 50 9) 2 (-1) [4, 6],
  .obj 50 (.S 51 17 (1) [] [(0, H% ". . . . 0 . . . 0 -1 0 0 0 0 . . . . . . 0 1 0 . -1 1 0 0 . . . . 1 -1 0 0 0"), (2, H% ". . . . . . 0 -1 . . 0 -1 0 0 . . . . 0 -1 0 0 0 0 . . . . . . -1 1 -1 . . 1 1 0 . . -1 1 0 0 . . . . 1 -1 0 0 0"), (16, H% ". . . -1 -1 0 1")]) (.K 55 1 8) (.K 62 13 13) (.K 56 0 18) 11 (-1) [6, 8],
  .obj 0 (.K 15 62 5) (.K 7 56 3) (.K 1 51 1) (.K 11 50 20) 2 (1) [6],
  .obj 50 (.S 65 11 (1) [] [(4, H% ". 0 . 1 -1"), (3, H% ". . . . 0 -1 0 0 . . . . 1 1 0 0 -1"), (9, H% ". 0 -1")]) (.K 62 10 13) (.K 61 16 21) (.K 63 0 19) 11 (1) [0, 6],
  .nz 2 7 (H% "-1")]
theorem r1 : run KN NZ L1 17 9 = true := by decide +kernel
def L2 : List Ev := [.obj 0 (.K 8 63 15) (.K 15 62 5) (.K 16 61 9) (.K 19 50 22) 2 (-1) [4, 6, 11],
  .obj 0 (.K 7 74 3) (.K 8 61 15) (.K 15 62 5) (.K 19 50 22) 1 (1) [1, 0, 6],
  .nz 1 19 (H% "-1"),
  .obj 1 (.S 6 54 (1) [12, 11] [(10, H% ". . 0 . 0 . . . 0 . . 1 1 -1 . . 0 1 0 0 . . 0 . . . 0 . 0 . . 1 1 -1 . . 0 . 0 1 0 . . . . -1 -1 . . 0 -1 1 . . -1 -1 0 0 . . 0 . . . 0 . . -1 -1 . . 0 -1 1 . . 0 . -1 -1 0 . . . . 1 1 -1 1 0 . . 0 . . . 0 . . 1 1 -1 . . 0 1 0 0 \
0"), (23, H% ". . 0 . . . . -1 -1 0 -1 0 . . . . 0 . . -1 -1 1 . . 0 -1 0 1 0"), (24, H% ". . 0 . . . 0 . . 0 1 0 . . 0 1 0 0 . . . . 0 . 0 . . 1 1 -1 . . 0 . 0 1 0 . . . . 0 -1 0 -1 0 . . . . 0 . . -1 -1 1 . . 0 -1 0 0 0")]) (.K 0 70 0) (.K 8 56 15) (.K 14 50 4) 5 (1) [2, 5, 6],
  .nz 0 23 (H% ". . . . 0 -1 0 0 1"),
  .obj 0 (.S 6 54 (1) [13] [(10, H% ". . 0 . 0 . . . 0 . . 0 . -1 -1 . . 0 1 0 . . 0 . . 0 -1 0 0 0 . . 0 . . . 0 . 0 . . -1 . -3 -2 . . 2 3 -1 . . 0 . 0 . . -2 -3 2 . . 0 . 0 -1 0 . . . . 0 . 1 1 . . 0 . 0 1 . . 0 -1 0 . . . 0 1 . . 0 1 0 0 0 . . . . 0 . 0 . 0 . . \
-1 . -2 -1 . . 2 2 -1 . . 0 . 0 . 0 . . -2 -2 2 . . 0 . 0 . 0 -1 0 . . . 0 . . 1 . 3 2 . . -1 . 0 2 . . -1 -3 1 . . 0 . . 2 3 . . 0 3 -2 . . 0 . 1 1 0 . . . . 0 . -1 -1 . . 0 1 0 . . . 0 -1 0 0 0 . . . . 0 . 0 . . 1 . 2 1 . . -1 . \
0 1 . . -1 -2 1 . . 0 . 0 . . 2 2 . . 0 2 -2 . . 0 . 0 . 1 1 0 . . . 0 . . -1 . -3 -2 . . 2 3 -1 . . 0 . . -2 -3 2 . . 0 -1 0 0 . . . . 0 . 0 . . -1 . -2 -1 . . 2 2 -1 . . 0 . 0 . . -2 -2 2 . . 0 . 0 -1 0 0 0"), (23, H% ". . 0 . . . . 0 1 0 0 0 . . . . 0 . . 1 1 -1 . . 0 1 0 . . . . 0 -1 0 0 0 . . . . 0 . . -1 -1 1 . . 0 -1 0 0 0"), (25, H% ". . 0 . . 0 . . . -1 -1 1 -1 0 . . . 0 . . 0 . . -1 -1 1 . . 0 -1 0 0 0")]) (.K 8 57 15) (.K 14 63 4) (.K 16 50 9) 0 (-1) [5, 6, 10],
  .obj 50 (.S 51 13 (1) [] [(0, H% ". . 0 . 0 . . . . . 0 -1 . . 0 -1 0 0 . . . . 0 -1 0 0 0 0 . . 0 . . . 0 . . . 0 -2 . . 0 -2 0 0 . . 0 . . . 0 -2 0 0 0 . . . . . 0 1 0 0 0 0 . . . . 0 . 0 . . . 0 -1 . . 0 -1 0 0 . . 0 . 0 . . . 0 -1 0 0 0 . . . 0 . . . 0 2 0 0 0 \
0 . . . . 0 . 0 . . . 0 1 0 0 0 0 0"), (2, H% ". . 0 . . . 0 . 0 . . . 0 -1 0 0 0 0 . . 0 . . . 0 . . 0 . . 0 -1 0 . -1 1 . . 0 . . . 0 -1 0 0 0 0 . . . . 0 . 0 . . . 0 -1 . . 0 -1 0 0 . . 0 . 0 . . . 0 -1 0 0 0 . . . 0 . . . 1 1 0 -1 0 0 . . . . 0 . 0 . . . 0 1 0 0 0 0 0"), (16, H% ". . 0 . . . 0 . 0 -1 0 0 . . . . 0 . 0 . 0 -1 0 . . . 0 1 0 0 . . . . 0 . 0 1 0 0 0")]) (.K 55 14 8) (.K 60 0 7) (.K 52 1 25) 3 (1) [1, 4, 0, 6, 11]]
theorem r2 : run KN NZ L2 23 12 = true := by decide +kernel
def Z0 : H := H% ". . . . 0 . 0 . . . 0 1 0 0 0 . . . . . 0 -1 . . 0 -1 0 0 . . . . 0 -1 0 0 0 0 . . . . 0 . . . 0 -2 . . 0 -1 0 . . . 1 1 0 -1 . . 0 . . . 0 -1 0 0 0 . . . . . 0 1 0 0 0 0 . . . . 0 . -1 1 0 0 0"
theorem z0 : zerOk KN NZ 28 14 27 26 (-1) [5, 6, 11, 10] Z0 = true := by decide +kernel
end Aa
end T21
end PT4
#print axioms PT4.T21.Aa.r0
