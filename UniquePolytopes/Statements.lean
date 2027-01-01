/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.ComplexSolutions.NotToric
public import Library.PaperForms.MainTheorems
public import Library.PaperForms.Pyramids
public import Library.PaperForms.CapTable
public import Library.PaperForms.Polygon
public import Library.PaperForms.IntegerPoints
public import Library.PaperForms.SixCaps
public import Library.PaperForms.AcnodePrinted
public import Library.GridForms.SameCap
public import Library.GridForms.Parallel
public import Library.GridForms.Model
public import Library.GridForms.Host
public import Library.GridForms.EdgeFacets
public import Library.GridLayout.Completion
public import Library.GridLayout.CapLemma
public import Library.GridLayout.FieldSystem
public import Library.TwentyOne.Main

@[expose] public section

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorems 1.1, 1.2, Remark 1.3, Theorems 1.4 and 1.5, Lemmas 2.1, 3.1, 3.2, Theorem 3.4, Lemmas 3.5, 3.6, 4.1, 4.2, 5.1, 5.2, 8.1, Propositions 8.2 and 9.1, Theorem 10.2, Lemmas 10.3 and 11.1, Proposition 11.2, Lemmas 12.2, 12.3, 12.5 and Propositions 12.6 to 12.9 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization".

This file only states the numbered results. Each proof is one application of a theorem that is proved elsewhere in the library. The arguments of those theorems are described here.

OBJECTS.
A polytope is given by its vertices v : I -> R^d. IsPolytope v means that the affine span of the points is R^d and that the points are convexly independent as an indexed family (no v_i is in the convex hull of the others, so different names have different points). A set Z of names is a face if it is the set of names where some affine inequality that is valid for all points is an equality. A combinatorial isomorphism from v to w is a bijection s of the names such that Z is a face of v if and only if s(Z) is a face of w. CombEquiv means that one exists. ProjectivelyUnique v means: for every polytope w with a finite set of names and every combinatorial isomorphism s from v to w, there is a linear automorphism of R x R^d that sends each (1, v_i) to a positive multiple of (1, w_(s i)). This is the labelled form: the projective map realizes the given isomorphism.
Fix n and put th = 2 pi / n. Let a_t = (cos t th, sin t th) and v_t = (cos((t+1/2) th), sin((t+1/2) th)) / cos(th/2), indices modulo n. A cell is a pair (t, r) of residues modulo n, and phi_(t,r)(y, z) = 1 - a_t . y - a_r . z on R^2 x R^2. The five kinds of caps, with c = cos th, are D(i,j) = (v_i, 2 a_j)/(1+2c), D'(i,j) = (2 a_i, v_j)/(1+2c), X(i,j) = (a_i, (1+2c) a_j)/(2c(1+c)), X'(i,j) = ((1+2c) a_i, a_j)/(2c(1+c)) and O(i,j) = (a_i, a_j)/(1+c). For a set S of cells CapSet S consists of X(i,j) for i-5j = 0, X'(i,j) for i-5j = 8, D(i,j) for i-5j = 19 or 22, D'(i,j) for i-5j = 16 or 31, and O(i,j) for (i,j) in S. Points S consists of the points (v_t, 0), (0, v_t) and CapSet S. The set S is called Allowed if each (i,j) in S satisfies i - 5j = r modulo n with r odd, 37 <= r and r + 11 <= n. A cell is open if phi of the cell is >= 0 at all points of CapSet S.

thm_main. (every_number_all_dim) Each N >= 384 is N = 8n + k with n >= 48 prime to 5 and k <= 15. There are enough allowed cells for a set S with k elements, and thm_PnT gives a projectively unique 4-polytope with 8n + k vertices. A pyramid over a projectively unique polytope is projectively unique (lem_pyramid_pu), so d - 4 pyramids give dimension d and N + (d-4) vertices. Polytopes with different numbers of vertices are not combinatorially equivalent, which gives the infinite sequence.

thm_count and thm_strong_dim. (count_dim) In dimension d the caps can be chosen in many ways: a packing of disjoint boxes and an independent choice of a position in each box give at least N^((E - e) N) labelled choices up to equivalence, where E = d (floor(d/2) - 1), for all large N. Two different choices give polytopes that are not combinatorially equivalent after division by the number of possible identifications. This is thm_strong_dim. Because E >= 4 >= 1 for d >= 4, the same family proves thm_count with the exponent (1 - e) N; it is not proved here from the polytopes of thm_PnT.

thm_strong_hub. (every_vertex_number_all_dim) There are projectively unique 4-polytopes with 21 vertices and with 22 vertices and a family that covers all larger numbers; pyramids give all d >= 4 and all vertex numbers >= d + 17.

thm_field. (real_fields_many) Let K be a real number field. An arithmetic system over a grid is built with a finite set Y of real points that generates K. The polytope over this grid is projectively unique, and it has a realization with coordinates in a subfield L of R if and only if Y is in L, that is, K is in L. The reason for the last statement: if Y is in L, all columns and rows have places in L; each cap is known up to a factor from the linear equations of its rim, which have coefficients in L, so the vertices can be taken with coordinates in L. Conversely, let a realization have all coordinates in L. By the projective uniqueness it is a linear image, with positive factors, of the polytope over the grid. The facet forms and their restrictions alpha_t to the span V of the column vertices can be taken with coefficients in L, and up to factors the alpha_t are the image of the points (1, x_t, x_t^2) of a conic. The cross ratio of the columns 0, 1, 2 and x_t, seen from the column 3 on this conic, is a quotient of products of determinants of the alpha's, in which the factors cancel; so it is in L. It determines x_t by a rational formula, so x_t is in L. The existence of the arithmetic system for Y is used by reference. Grids of different sizes give different numbers of vertices, so there are infinitely many types.

thm_flag_false. (thm_flag_a) For the polytopes P(a,b) of Section 12, prop_acncount gives f_03 + ab - 102a - 84b - 1190 <= 4(f_0 + f_3). With a = b = k + 400 the difference is k^2 + 614k + 84410 > k. The polytopes are projectively unique and are not pyramids. This proves the first part. For a given real C all large parameters violate 4(f_0 + f_3) - C <= f_03, and different vertex numbers separate the types.

thm_flag_iso. (thm_flag_b) Consider the incidence equations a_F . x_i = 0 over C in the 5(f_0 + f_3) coordinates of vectors x_i and forms a_F. Fix five independent vertices (25 equations) and the values on a spanning tree of the graph that joins i and F when i is not in F (f_0 + f_3 - 1 equations). This graph is connected because the polytope is not a pyramid. The height theorem bounds the dimension of the solution set at the given point from below by 5(f_0+f_3) - f_03 - 25 - (f_0+f_3-1) = 4(f_0+f_3) - f_03 - 24. If the polytope is isolated over C, this dimension is 0.

lem_holes. Put b(s) = c - cos(s th). Then b(0) = -(1-c), b(1) = b(-1) = 0, b(2) = b(-2) = (1-c)(1+2c), and all other values are larger. A direct calculation gives (1+2c) phi_(t,r)(D(i,j)) = (1 - a_t . v_i) + 2 b(r-j), 2c(1+c) phi_(t,r)(X(i,j)) = b(t-i) + (1+2c) b(r-j) and (1+c) phi_(t,r)(O(i,j)) = b(t-i) + b(r-j) + (1-c). The signs are read off from the values of b. D' and X' follow by the exchange of the two factors. (Lean lemma cap_sign.) Only n >= 7 is used.

thm_PnT. (theorem1, theorem1_hull) The holes of the caps are disjoint and rims are not covered, so each point has cells whose forms vanish at it and are >= 0 at all others; lem_kernel shows that these forms determine the point. This gives convex position and the number 8n + |S|. For uniqueness see lem_planes, lem_centre and lem_regular: the two factors of any realization are affinely regular n-gons, a linear map takes the vertices (v_t,0) and (0,v_t) to their places, and the rim equations then fix each cap.

lem_kernel. Let (s, z) be in the common kernel of the forms of the open cells that vanish at x. If x = (v_t, 0), column t has at least three open cells, so a_r . z takes one value at three points a_r of the circle, hence z = 0, and the two columns through v_t give y = s v_t. If x = (0, v_r), exchange the two factors. If x is a cap, all cells of its rim are open, and s = a_t . y + a_r . z for each of them. For D(i,j) the cells (i,j+1) and (i,j-1) give that z is a multiple mu a_j, and the cells (i,j+1) and (i+1,j+1) give that y is a multiple nu v_i. The cells (i,j+1) and (i-1,j) then give s = nu + c mu and s = (2c-1) nu + mu. For X(i,j) the cells (i+2,j) and (i-2,j) give y = nu a_i, the cells (i+1,j+1) and (i+1,j-1) give z = mu a_j, and s = cos(2 th) nu + mu = c nu + c mu. For O(i,j) the cells (i+1,j), (i-1,j) and (i,j+1), (i,j-1) give y = nu a_i and z = mu a_j, and s = c nu + mu = nu + c mu. For D' and X' exchange the two factors. In each case the two equations for (s, nu, mu) are independent, because c is not 1. So the common kernel is a line, and it contains (1, x).

lem_facets, lem_planes, lem_centre, lem_regular. For an open cell phi_(t,r) is >= 0 on all points and is 0 exactly at v_(t-1), v_t, u_(r-1), u_r and at the caps with the cell in the rim; the first four are affinely independent, so the face is a facet. In a second realization Q the pairs of dominoes in each row and column force the spans V and U of the two polygons to have dimension 3. Then V and U meet in a line; dividing each facet form by its value at a vector o of this line makes the restriction to V depend only on t and the restriction to U only on r. Parallel chords and convexity force the forms alpha_t to be an affine image of the regular n-gon.

prop_reduction and prop_integer. Here the grid has columns at real numbers x_0 < ... < x_(n-1) and rows at z_0 < ... < z_(m-1), and the caps are ellipses. prop_reduction repeats the last paragraph for such a grid. For its part (c), the affine maps make alpha_t(y) a combination of 1, x_t, x_t^2 with coefficients linear in y, and beta_r(y') a combination of 1, z_r, z_r^2 with coefficients linear in y'. The sum of the two is a function of the form f(x) + g(z), f and g of degree at most 2, that depends only on y + y', because alpha_t(o) = beta_r(o) = 1. This defines G. It is injective, because the alpha_t span the dual of V and the beta_r the dual of U, so it is an isomorphism of spaces of dimension 5. The function of a column vertex is 0 at open cells of two neighbouring columns with at least three rows each; so g is constant and f + g is a multiple of (x - x_t)(x - x_(t+1)). The rows are the same, and a rigid cap is by definition known from the zeros at its rim. The factors are positive, because both functions are positive at some open cell. For prop_integer let f be the affine function on the plane of the alpha_t and g the one on the plane of the beta_r that a cap defines; f(alpha_x) + g(beta_z) = 0 on the rim, and f, g are not both constant. The caps of kinds D and X give one common number k for the second differences, and the two caps L1 and L2 give k^2 = k + 2, so k = 2 because k is positive. Hence alpha_i = p + i u + i^2 w with independent u, w. The caps of the kinds D', X' and L3 give the same for the rows. So the integer columns are the affine image of the points (k, k^2).

lem_gadget. (a) Complete the squares in the six quadratic functions; this gives the strict bounds. Hence only finitely many integer points matter, and (b) and the table of values in (c) are finite checks of integers. For the caps 0 to 3 the rim equations have rank 4 in the five coefficients of F, so F is a multiple of the cap. (c) At each of the seven special points exactly two of the caps vanish; the five linear conditions for W1 (points 1 to 5) and for W2 (points 1, 2, 3, 6, 7) have rank 4. (d) Two caps that vanish at the same inner point of an edge have proportional values at its ends; this occurs only at the seven points, and never on a vertical edge. (e) Each of the ten sums is a positive quadratic function, by completing squares.

lem_acnode. Write t_1 = 1/10 + x, t_2 = 1/4 + y, t_3 = 2/5 + z. The ten linear conditions on the coefficients leave the two equations 3(x + 30y + 3z) = 10x(4y + z) and 7(x + 30y + 3z) = 5z(x - 30y), and elimination of y gives (28 - 20 z) x^2 - 36 x z + (135 - 150 x) z^2 = 0. Together the sign conditions at (-3,1) and (4,1) give t_1 < 31/85, that is, x < 9/34, and t_3 < 1 gives z < 3/5. In this range the left side is a positive definite form. So x = z = 0, the middle unknown is also 0, part (c) of lem_gadget identifies w_1 and w_2 up to a factor, and the signs make the factors positive.

prop_acncount. P is a projective image of a fixed polytope with the same names (model_proj). The number of names is the sum of the numbers of columns, rows and caps: 17a + 102 columns, 14b + 102 rows, 5(N1 + M1) + 987 caps outside the box with N1 = 17a + 1 and M1 = 14b + 1, and 6ab caps of the gadgets. The sum is 6ab + 102a + 84b + 1201. For the inequality the facets of that polytope and their vertices are counted (acn_count); each of the ab gadgets contributes a surplus of one, and the frame loses 102a + 84b + 1190.

lem_pyramid_pu. (lem_pyramid_a) Let w be a pyramid over v with the apex e. The space R x R^(d+1) is the direct sum of the span B of the base vectors and the line of (1, e), because the apex is not in the affine image of R^d. A set of vertices of w is a face if and only if its part in the base is a face of v: a form that is >= 0 on the base can be given the value 0 or the value 1 at the apex. So each vertex is a face, and w is a polytope. Now let an isomorphism of the face lattices from w to a polytope q be given. The image of the base is a facet of q that contains all vertices but one, so q is a pyramid too, and its base has the faces of v with the same names. The hyperplane of this facet is an affine copy of R^d. As v is projectively unique, a linear bijection between the spans of the two bases takes each vertex vector to a positive multiple of the vector with the same name. It extends by apex vector to apex vector, because in both spaces the span of the base and the line of the apex are complementary. The extension induces the given isomorphism.

lem_pyramid_type. (lem_pyramid_b) Call a vertex a of a polytope free if it can be added to a face or removed from a face, and the result is a face again. An apex is free, because only the part of a set in the base decides if the set is a face. Isomorphisms carry free vertices to free vertices. Let s be an isomorphism from the pyramid w over v to the pyramid w' over v', let b be the image of the apex of w, and let a' be the apex of w'. Both b and a' are free in w'. So the exchange of b and a' carries faces to faces: a set that contains exactly one of the two is changed by removing this one and adding the other one. The map s followed by this exchange is an isomorphism that carries apex to apex. So it gives a bijection of the two bases, and by the rule on the faces of a pyramid it is an isomorphism from v to v'.

lem_samecap. (lemma_3_2) Give the cell (t, r) the class t - 5r modulo n. A step in the first coordinate changes the class by 1 or -1, a step in the second by 5 or -5. The hole cells of a cap at a place of class q have these classes: q, q+1, q-1, q+5, q-5 for X (q = 0) and X' (q = 8); q, q+1 for D (q = 19 and 22); q, q-5 for D' (q = 16 and 31); q for O. So the hole cells of the six fixed families have the eighteen different classes -5, -1, 0, 1, 5, 3, 7, 8, 9, 13, 19, 20, 22, 23, 11, 16, 26, 31, and those of the caps O have odd classes from 37 to n - 11. All these numbers are different modulo n >= 42. Equal cells have equal classes, so the family, the position of the cell in the hole and then the place of the cap are determined, and the caps are equal. For adjacent cells the classes differ by 1 or 5. Two different classes of caps O differ by an even number of at most n - 48, so they do not differ by 1 or 5 modulo n. Such a class differs from the other eighteen classes by at least 6, also modulo n. For two of the eighteen classes a finite table shows that a difference 1 or 5 occurs only for neighbours in one hole: the pairs with difference 1 start at -1, 0, 7, 8, 19, 22, and the pairs with difference 5 start at -5, 0, 3, 8, 11, 26. The difference of the classes determines the direction of the step, so the two cells are in the hole of the same cap.

lem_parallel. (lemma_5_1) Let w = y + y' be the vector of the domino cap D(i,j), with y in V and y' in U. At an open cell (t, r) the facet form has the value alpha_t(y) + beta_r(y'). It is 0 at the rim cells. The rim cells (i-1, j) and (i+2, j) give alpha_(i-1)(y) = alpha_(i+2)(y), and the rim cells (i, j+1) and (i+1, j+1) give alpha_i(y) = alpha_(i+1)(y). The row j has an open cell (t, j) that is not in the rim, and the form of this cell is positive at w. So alpha_t(y) is not equal to alpha_(i-1)(y), and y is not a multiple of o. As V has dimension 3, the linear forms on V that are 0 at o and at y are a space of dimension 1. It contains alpha_(i+1) - alpha_i and alpha_(i+2) - alpha_(i-1). These two differences are not 0, because for two different columns among the ones that occur some v_s is on the facet of one and not on the facet of the other. So they are proportional, and the two lines are parallel. The cross cap X(i,j') with the rim cells (i-2, j'), (i+2, j') and (i-1, j'+1), (i+1, j'+1) gives the second pair of parallel lines in the same way. The caps D' and X' give the statement for beta. For each i the caps D(i,j) and X(i,j') exist for suitable j, j', because 5 is invertible modulo n.

lem_model. (lemma_8_1) Let S be the finite set of linear forms. (1) For each of the functions y in the list the forms of S that are 0 at y have the common kernel spanned by y. For a cap this is a hypothesis. For v_t, let e be a function that is 0 at all open cells of the columns t and t+1. By (G2) the column t has three open cells, so the part of e that depends on z has equal values at three rows; it has degree at most 2, so it is constant. Then e is a polynomial of degree at most 2 in x with the zeros of v_t. The rows are the same. (2) No two functions of the list are proportional: a v depends only on x, a u only on z, a cap on both; two different v have different zeros, because there are at least five columns; for two caps it is a hypothesis. (3) Let H be the sum of the forms of S. It is >= 0 on the list. If it were 0 at y, all forms of S would be 0 at y, and by (1) the function y would be proportional to v_0 and to v_2, against (2). So H > 0 on the list. In the same way the sum G_y of the forms of S that are 0 at y is 0 at y and positive at all other functions of the list. (4) The functions v_0, v_1, v_2, u_0, u_1, u_2 span the space of dimension 5. Choose a linear bijection from this space to R x R^4 with the first coordinate H, and divide the image of each y by H(y). This gives points p_y in R^4 that span R^4 affinely, and by the forms G_y each p_y is a vertex and the points are different. There are n + m + |C| of them. (5) Let s be the open cell (x_t, z_r). The value at s is >= 0 on the list, by the definition of an open cell, and it is 0 exactly at v_(t-1), v_t, u_(r-1), u_r and the caps with s in the rim. The four functions v_(t-1), v_t, u_(r-1), u_r are independent, as their values at the cells next to s show. So this face has dimension 3 and is a facet.

thm_completion. (completion_printed) Let C_0 be the set of the service caps and of the three level caps of Section 10, and let C be its union with C_1. The conditions (G1) to (G4) and the rigidity of the caps in C_0 are lem_host; the caps in C_1 are rigid by (A3). So lem_model with the values at the open cells as the set S gives the polytope P(C). Let q be a polytope with an isomorphism from the face lattice of P(C). By prop_reduction there are the spaces V, U and the forms alpha, beta, and the caps of C_0 contain the caps that prop_integer needs. So after an affine map alpha_k = (k, k^2) for all integer columns k, and the same for all rows. The points alpha are the vertices of a convex polygon in the order of the columns, and each cap w in C_1 gives an affine function f and a polynomial g of degree at most 2 with f(alpha_x) + g(z) = 0 at the rim cells of w and not 0 at some other cell. So (A4) gives alpha_y = (y, y^2) for each y in Y. Now all columns have the standard points, and prop_reduction (c) gives a linear bijection that carries each vertex vector of q to a positive multiple of the function with the same name. This proves projective uniqueness. Let L be a subfield of R. If Y is contained in L, the columns, the rows and the functions v, u have coefficients in L, and each cap is the solution, unique up to a factor, of linear equations with coefficients in L; so a realization with coordinates in L exists. Conversely, let a realization have its coordinates in L. By uniqueness it is a projective image of P(C). The facet forms can be taken with coefficients in L, and up to factors their restrictions to V are the images of the points (1, x, x^2) of a conic. The cross ratio of the columns 0, 1, 2 and y, seen from the column 3 on this conic, is a quotient of products of determinants in which the factors cancel. So it is in L, and it determines y by a rational formula. Hence y is in L.

lem_host. (lemma_10_3) (a) By the criterion (8.2) a cap is rigid if its rim contains the four cells {x, x'} x {z, z'} with x, x' different and z, z' different, and one more cell that is not in the columns x, x' or not in the rows z, z'. For each kind of cap in C_0 five such cells are named, and the formula of the cap gives the value 0 there; for example, for D(i,j) these are (i, j-1), (i, j+1), (i+1, j-1), (i+1, j+1) and (i-1, j). The centre cell of each cap is in its hole. The hole cells and the rim cells of each cap in C_0 are in a short explicit list, and the services are placed such that their positions depend only on the number of the row or of the column modulo 2, 3 and 4. A comparison of the lists shows that a hole cell of one cap of C_0 is not a hole cell or a rim cell of another cap of C_0. All these cells have x >= N_1 or z >= M_1, and there the caps of C_1 are positive by (A1). So the holes of C_0 are disjoint from the holes of C_1, and the rim cells of C_0 are open. The lists have no hole cell in the first or the last column or row. (b) (G4): the last column has no hole cell, so its cells are open, and each open cell is joined along its row to the last column. (G2): three open cells are named for each row and each column, in the columns N_1 + 96, N_1 + 97, N_1 + 98 for most rows, and in the row or column service for the others. (G3): for a row r that is not the first or the last one, its service has three caps D(i, r) whose places i differ by at least 4, and the four cells (i, r-1), (i, r+1), (i+1, r-1), (i+1, r+1) of each are rim cells, so they are open. The columns are the same with D'. (G1): the holes in C_0 are not empty and are disjoint from all other holes by (a). For two caps of C_1 this is (A2). A rim cell of a cap in C_1 is in no hole of C_1 by (A2). It is in no hole of C_0, because the caps of C_1 are positive at the hole cells of C_0 by (A1).

lem_arith_par, lem_arith_new, lem_arith_sum, lem_arith_square. (lemma_a to lemma_d) Here alpha is any family of points as in (A4). A column s is good with the value v if alpha_s = (v, v^2). (a) Let a chord cap have the pairs {x1, x2} and {x3, x4} and the centre row d. Its rim cells are (x1, d), (x2, d) and (x3, d+-1), (x4, d+-1). So f(alpha_(x1)) = f(alpha_(x2)) = -g(d) and f(alpha_(x3)) = f(alpha_(x4)) = -g(d+1) = -g(d-1). If f were constant, g would have the same value at d-1, d, d+1, so it would be constant, and f + g would be 0 at all cells, against (A4). So the linear part of f is not 0, and it is 0 on both chords. Hence the two chords are parallel. (b) Let alpha_s = (a, b) and alpha_(s+1) = (a1, b1). By (a), for each of the three integers j the line through (j-1, (j-1)^2) and (a1, b1) is parallel to the line through (j, j^2) and (a, b). This is the equation (a1 - a - 1) j^2 + (2a + b + 1 - b1) j + (a(b1 - 1) - b(a1 + 1)) = 0. It has three different solutions j, so all coefficients are 0. Thus a1 = a + 1, b1 = b + 2a + 1, and then b = a^2. (c) Let t = v1 + v2 - v. By (a) the line through alpha_c and (v, v^2) has the direction of the chord from (v1, v1^2) to (v2, v2^2), that is (1, v1 + v2) = (1, t + v). So the point (t, t^2) is on this line. In the same way it is on the line through alpha_c and (u, u^2), which has the direction (1, t + u). The values u and v are different because the columns are different. So the two lines meet in one point only, and alpha_c = (t, t^2). (d) Write f = f0 + f1 X + f2 Y and take the rim cells of the square cap: the columns -1 and p^2/2 + 1 in the rows d+-5, the column p + 1 in the rows d+-7 and the column 1 - p in the rows d+-1. The rows d+5 and d-5 give that g is a function of (z - d)^2. The columns -1 and p^2/2 + 1 in one row give f1 = -f2 r'. As 49 + 1 = 2 . 25, the values of f at the columns p+1 and 1-p add to twice the value at the column -1. This gives f2 (r' - p'^2/2) = 0. If f2 = 0, then f1 = 0, then g is constant too, and f + g is 0 at all cells, against (A4). So r' = p'^2/2.

prop_system. (field_system_printed) A real number field K is Q(e) for one number e, and e is a zero of a polynomial p, not 0, with integer coefficients. If e is an integer, no column besides the integers is needed. If not, the caps of lem_arith_new force alpha_e = (t, t^2) and alpha_(e+1) = (t+1, (t+1)^2) for some real t. By lem_arith_sum and lem_arith_square the columns for sums, for integer shifts, for negatives and for squares divided by 2 of columns that are already forced are forced too, with the values that the same operations give. A product is uv = (u+v)^2/2 - u^2/2 - v^2/2. So by induction the column p(e) is forced to have the value p(t). But p(e) = 0 is an integer column, so p(t) = 0. Let b be another real zero of p. Take a natural number m with m |e - b| > 1. The column m e has the value m t. By convexity this value lies between i and i + 1, where i is the integer part of m e; if m e is an integer, the value is m e. So |m t - m e| < 1, and t is not b. Hence t = e, and each column x of the system has alpha_x = (x, x^2). Next, the caps get their centre rows so far from each other that the holes and rims of different caps do not meet, all columns are moved by one integer so that they are positive, and N_1 and M_1 are taken so large that (A1) holds; N_1 can be as large as we want. The move of the columns is an affine map that preserves the parabola and the order, so (A4) stays true. The set Y consists of the columns that are not integers. All of them are in K. If e is not an integer, the sum of e and an integer is in Y, so Q(Y) = K. If e is an integer, then K = Q, and Q(Y) = Q.

lem_five. (lemma_12_5_P) Let e = s_nu be the point (k + tau, l) in the grid edge from (k, l) to (k+1, l), with 0 < tau < 1. Then F[e] = (1 - tau) F(k, l) + tau F(k+1, l). The functions v_t and u_r are >= 0 at all cells. So their value at e is >= 0, and it is 0 only if both cell values are 0. This holds exactly for v_k, u_(l-1) and u_l. The caps of the host and of the other copies are positive at both cells. For the six caps of the copy the values at e are in the table of lem_gadget (c): they are >= 0 and 0 for exactly two caps. So the form F -> F[e] is >= 0 at all vertices and 0 at exactly these five. The functions v_k, u_(l-1), u_l are independent, and each combination of them has the value 0 at both cells. A cap that is 0 at e and not at the two cells is not such a combination. So the five functions span a space of dimension 4, the kernel of the form, and the face is a facet.

prop_acnunique. (printed_Pab) Existence: the sum H of the values at the open cells and at the 7ab points is positive at all functions of the list, and P(a,b) is made as in lem_model. Let Q be a polytope with an isomorphism from the face lattice of P(a,b). All columns and rows are integers. So by lem_host, prop_reduction and prop_integer there is a linear bijection G from R x R^4 to the space of the functions that carries the vectors of the vertices v_t, u_r, of the caps of the host and of the caps R1 to R4 of each copy to positive multiples of the functions with the same names; the caps R1 to R4 are rigid by lem_gadget (b). Take a point s_nu of a copy, inside the grid edge from (k, l) to (k+1, l). The form of the facet of Q that belongs to the facet in lem_five is, after G, 0 at v_k, u_(l-1), u_l and positive at the other vertices. So it is a combination with positive coefficients of the values at the two cells, that is, up to a factor, the value at a point s* inside the same edge. For nu = 4, ..., 7 one of the caps R1 to R4 has the value 0 at s* and at s_nu, and it has only one zero in the edge. So s* = s_nu. Hence the images w_1 and w_2 of the vertices W1 and W2 have zeros at unknown points on the edges 1, 2, 3, the same for both, and at the points 4, 5 or 6, 7, and they are positive at the open cells (-3, 1) and (4, 1) of the copy. By lem_acnode they are positive multiples of W1 and W2. So G induces the given isomorphism. If P(a,b) were a pyramid, some facet would contain all vertices but one. But a facet contains at most four of the vertices v_t, u_r.

prop_cxdim_choice. (exists_forms, exists_norm) A facet is a face, so it is the zero set of a form that is >= 0 at all vertices; choose one form for each facet. The vectors (1, v_i) span R x R^4, so five of them are independent. Join a vertex i and a facet F if i is not in F. This graph is connected. Suppose that it is not. Then the vertices fall into two non-empty sets I1 and I2 such that each facet contains all of I1 or all of I2. Let U1 and U2 be the spans of their vectors. All facet forms are 0 on the intersection of U1 and U2, so this intersection is 0, and dim U1 + dim U2 = 5. So one of the two, say U1, has dimension 1 or 2, and I1 has one or two vertices, because three vertices are never on a line. Then there is a form that is positive at one vertex of I1 and 0 at all other vertices, and the polytope is a pyramid, a contradiction. A connected graph has a spanning tree.

prop_cxdim_real. (one_real_point) Take a neighbourhood of p in which all values a_F . x_i with i not in F stay positive and the vectors x_i stay near the vectors (1, v_i). Let z be a real solution there. The forms a_F are >= 0 at the vectors x_i with the same zeros as for v. By a compactness argument no other form can define a further facet if the vectors are near enough. So the vectors x_i, divided by their first coordinates, are the vertices of a polytope with the same faces and the same names. By projective uniqueness there are a linear bijection g and positive numbers c_i, e_F with x_i = c_i g(1, v_i) and a_F(g(.)) = e_F h_F, where h_F are the facet forms at p. The equations of the tree give c_i e_F = 1 for each edge of the tree. The tree is connected, so all c_i are one number c and all e_F are 1/c. The five fixed vectors give c g = 1. So z = p.

prop_cxdim_dim. (sys_zero, dim_bound) The point p satisfies the equations by its definition. There are 5 (f_0 + f_3) unknowns. There are f_03 incidence equations, 25 equations for the five fixed vertices and f_0 + f_3 - 1 equations for the edges of the tree. By Krull's height theorem the dimension at p is at least the number of the unknowns minus the number of the equations, that is 4 (f_0 + f_3) - f_03 - 24.

prop_cxdim_rate. (gap, ratio) By prop_acncount with a = b = t, f_0 = 6t^2 + 186t + 1201 and 4 (f_0 + f_3) - f_03 >= t^2 - 186t - 1190. So prop_cxdim_dim gives at least n = t^2 - 186t - 1214. Let c < 1/6. Then n - c f_0 = (1 - 6c) t^2 - (186 + 186c) t - (1214 + 1201c). The coefficient of t^2 is positive, so this is >= 0 for all large t.

prop_slack_toric. (flag_of_toric) Let the slack ideal be the kernel of a map x_p -> t^(A_p), where p runs over the pairs (F, i) with i not in F. Let S_p > 0 be the entries of the slack matrix, and for a real vector s let m_s be the matrix with the entries S_p exp(A_p . s) and with 0 at the incident pairs. Each polynomial of the ideal is 0 at S. The ideal is spanned by parts of one degree for the grading by A, and such a part is only multiplied by a factor if S is replaced by m_s. So all polynomials of the ideal, and with them all 6-minors of the slack matrix, are 0 at m_s. For small s the matrix m_s is near S and has the same signs. So it is the slack matrix of a polytope with the same faces and the same names, up to factors, and projective uniqueness gives exp(A_p . s) = c_i e_F for p = (F, i). Let f be in the kernel T of the map x_(F,i) -> c_i r_F. Then f is 0 at the point (exp(A_p . s)) for all small s. This value is a sum of exponential functions of s with the coefficients of the image of f under x_p -> t^(A_p). So this image is 0, and f is in the slack ideal. So the slack ideal contains T. Then all complex solutions of the incidence equations with the same non-incidences have the form of p up to factors c_i, r_F and a linear isomorphism, that is, the polytope is isolated over C, and thm_flag_iso gives the inequality.

prop_slack_not. (slack_not_toric) P(t,t) is projectively unique and not a pyramid (prop_acnunique), and 4 (f_0 + f_3) - f_03 >= t^2 - 186t - 1190 (prop_acncount). For t >= 193 the right side is at least 193 . 7 - 1190 = 161 > 24. So prop_slack_toric excludes a toric slack ideal.

=== STATEMENTS
* thm_main : For each natural d >= 4: (1) for each natural N with 384 + (d-4) <= N there is a family Fin N -> R^d that is a polytope (affinely spanning, convexly independent names) and is projectively unique in the labelled sense; (2) there is a sequence, indexed by the naturals, of finite families in R^d, each a projectively unique polytope, no two of which (different indices) are combinatorially equivalent.
  AI reader verdict: FAITHFUL
* thm_count (the first count of Section 7; Theorem 1.2 itself is `count_four` in `Separate.lean`) : For each natural d >= 4 and each real e > 0 there is N0 such that for all naturals N >= N0 there are a natural K and K families Fin N -> R^d with N^((1-e)N) <= K (real power), all projectively unique polytopes, and pairwise not combinatorially equivalent.
  AI reader verdict: FAITHFUL
* thm_strong_hub : For each natural d >= 4 and each natural v >= d + 17 there is a projectively unique d-polytope given by a family with exactly v names (the names are different points).
  AI reader verdict: FAITHFUL
* thm_strong_dim : For each natural d >= 4 and each real e > 0 there is N0 such that for all naturals N >= N0 there are K and K projectively unique d-polytopes Fin N -> R^d, pairwise not combinatorially equivalent, with N^((d (floor(d/2) - 1) - e) N) <= K (real power; d/2 is the integer quotient).
  AI reader verdict: FAITHFUL
* thm_field : Let K be a subfield of R that is finite-dimensional over Q. There is a sequence of finite families v_t in R^4 such that each v_t is a projectively unique polytope and, for every subfield L of R, some finite polytope in R^4 that is combinatorially equivalent to v_t has all coordinates in L if and only if K is contained in L; and v_s, v_t are not combinatorially equivalent for s different from t.
  AI reader verdict: FAITHFUL
* thm_flag_false : (1) For each natural k there is a finite family in R^4 that is a projectively unique polytope and not a pyramid (no facet contains all names but one) with f_03 + k < 4(f_0 + f_3), where f_0 is the number of names, f_3 the number of facets and f_03 the number of pairs (facet, name in it). (2) For each real C there is a sequence of such polytopes, pairwise not combinatorially equivalent, for each of which 4(f_0 + f_3) - C <= f_03 is false.
  AI reader verdict: FAITHFUL
* thm_flag_iso : Let v be a finite family in R^4 that is a polytope, is not a pyramid and is isolated over C in this sense: for some choice of real facet forms there is a complex polynomial h, not zero at the given vectors and forms, such that all complex solutions of the incidence equations with h not 0 are equivalent under one linear isomorphism and one factor for each point and each form. Then 4(f_0 + f_3) - 24 <= f_03.
  AI reader verdict: FAITHFUL
* lem_holes : Let n >= 42 be prime to 5 (the last condition is not used) and i, j residues modulo n. The hole {phi < 0} and the rim {phi = 0} of the caps are: D(i,j): hole (i,j),(i+1,j); rim (i-1,j),(i+2,j),(i,j+1),(i,j-1),(i+1,j+1),(i+1,j-1). D'(i,j): hole (i,j),(i,j+1); rim (i,j-1),(i,j+2),(i+1,j),(i-1,j),(i+1,j+1),(i-1,j+1). X(i,j): hole (i,j),(i+1,j),(i-1,j),(i,j+1),(i,j-1); rim (i+2,j),(i-2,j) and the four (i+-1, j+-1). X'(i,j): the same hole; rim (i,j+2),(i,j-2) and the four (i+-1, j+-1). O(i,j): hole (i,j); rim (i+1,j),(i-1,j),(i,j+1),(i,j-1).
  AI reader verdict: FAITHFUL
* thm_PnT : Let n >= 42 be prime to 5 and let S be an Allowed finite set of cells. The extreme points of the convex hull of Points S are exactly Points S; Points S has 8n + |S| elements; and there is a family p in R^4 with range Points S that is a projectively unique polytope.
  AI reader verdict: FAITHFUL
* lem_kernel : Let n >= 42 be prime to 5, S Allowed and x in Points S. The intersection of the kernels in R x R^4 of the linear forms (s, w) -> s - (a_t,a_r) . w of all open cells (t,r) with phi_(t,r)(x) = 0 is the line spanned by (1, x).
  AI reader verdict: FAITHFUL
* lem_facets : Let n >= 42 be prime to 5 and S Allowed. (a) For each open cell (t,r): phi_(t,r) >= 0 at all named points; its zero set among the names is v_(t-1), v_t, u_(r-1), u_r and the cap names at which phi_(t,r) is 0; this set is a facet (a face whose affine span has dimension 3). (b) The names have different points, the points affinely span R^4, the extreme points of their convex hull are exactly the points, the number of names and the number of points are 8n + |S|, and the points with cap names are exactly CapSet S.
  AI reader verdict: FAITHFUL
* lem_planes : Let n >= 42 be prime to 5, S Allowed, q a family in R^4 with any name type and s a combinatorial isomorphism from the named points of S to q (q is not assumed to be a polytope). The span of the vectors (1, q(s v_t)), t modulo n, has dimension 3, and so has the span of the (1, q(s u_r)).
  AI reader verdict: FAITHFUL
* lem_centre : With the data of lem_planes let psi be a family of linear forms on R x R^4, one for each cell, such that for each open cell psi is 0 at the vectors of the facet names of the cell and positive at all others. There are a vector o, numbers c_s > 0 for all cells s, forms alpha_t on V and beta_r on U such that V meets U exactly in span{o}, o is not 0, V + U is the whole space, the scaled forms c_s psi_s have again the sign property, o is in V and in U, alpha_t(o) = 1 and beta_r(o) = 1 for all t, r, and for each open cell (t,r) the form c psi_(t,r) restricts to alpha_t on V and to beta_r on U.
  AI reader verdict: FAITHFUL
* lem_regular : With the data of lem_planes, forms psi with the sign property of lem_centre, and any o, alpha, beta with o in V and U, alpha_t(o) = beta_r(o) = 1 and psi_(t,r) restricting to alpha_t and beta_r at open cells: there is an injective affine map from R^2 to the dual of V with image {f : f(o) = 1} that sends (cos t th, sin t th) to alpha_t for all t, and one from R^2 to the dual of U with image {f : f(o) = 1} that sends the same points to beta_r.
  AI reader verdict: FAITHFUL
* prop_reduction : Let n, m >= 5, x strictly increasing on indices below n and z below m, CC a set of ellipse functions that are caps (positive coefficients), with the grid conditions G2, G3, G4 (G1 is not assumed). Let p be any polytope over this grid (IsModel), q a polytope with any name type and s a combinatorial isomorphism from p to q. V, U are the spans of the vectors (1,q) of the column and row vertices. (a) dim V = dim U = 3 and V meets U in span{o} for some o not 0. (b) Forms with the sign property at open cells exist; for each such family phi there are factors c_(t,r) > 0, o, alpha, beta such that c phi has the sign property and restricts to alpha_t on V and beta_r on U with values 1 at o. For each family psi, o, alpha, beta of this kind: V meets U in span{o}; the alpha_t are injective, lie in {f(o) = 1}, are exactly the extreme points of their convex hull, for each s some linear function is >= 0 on them and 0 exactly at alpha_s, alpha_(s+1), and the others are strictly on one side of the line through alpha_s, alpha_(s+1); the same for beta; each w in R x R^4 is y + y' with y in V, y' in U; and psi_(t,r)(y + y') = alpha_t(y) + beta_r(y') at open cells. (c) If there are injective affine maps from R^2 onto {f(o) = 1} in the duals of V and U with (x_t, x_t^2) -> alpha_t and (z_r, z_r^2) -> beta_r for all t and r, there is a linear isomorphism G from R x R^4 to R^5 such that the function 1, x, x^2, z, z^2 with coefficients G(y) has the value psi_(t,r)(y) at (x_t, z_r) for all y and all open cells, and G sends (1,q) of each column vertex, each row vertex, and each rigid cap whose rim cells are all open to a positive multiple of the standard vector of the same name.
  AI reader verdict: FAITHFUL
* prop_integer : With the hypotheses of prop_reduction, forms psi with the sign property, and o, alpha, beta as there; let N, M be integers such that each integer 0 <= k <= N is some x_t and each integer 0 <= k <= M is some z_r. Assume that these seven kinds of caps are present with their rim points, listed after the functions, among the open cells (HasCap): (x-i)(x-i-1)/2 + (z-j)^2 - 1 for 1 <= i <= N-2 and some real j; ((x-i)^2-1)/3 + (z-j)^2 - 1 for 2 <= i <= N-2 and some real j; (x-i)^2 - 1 + (z-j)(z-j-1)/2 for 1 <= j <= M-2 and some real i; (x-i)^2 - 1 + ((z-j)^2-1)/3 for 2 <= j <= M-2 and some real i; 15(x-c)^2 + (z-c')^2 - 64; 15(x-d)^2 + 4(z-c')^2 - 256; (x-e)^2 + 15(z-e')^2 - 64, with integers 4 <= c, d <= N-4, 8 <= c' <= M-8, 8 <= e <= N-8, 4 <= e' <= M-4. The rim points are, in the same order: (i,j+-1), (i+1,j+-1), (i-1,j), (i+2,j); (i+-1,j+-1), (i+-2,j); (i+-1,j), (i+-1,j+1), (i,j-1), (i,j+2); (i+-1,j+-1), (i,j+-2); (c,c'+-8), (c+-1,c'+-7), (c+-2,c'+-2); (d,c'+-8), (d+-2,c'+-7), (d+-4,c'+-2); (e+-8,e'), (e+-7,e'+-1), (e+-2,e'+-2), with all choices of the signs. Then there is an injective affine map from R^2 onto {f(o) = 1} in the dual of V that sends (k, k^2) to alpha_t whenever 0 <= k <= N and x_t = k, and the same for U, beta and 0 <= k <= M.
  AI reader verdict: FAITHFUL
* lem_gadget : For the six functions Cap_0 = 17x^2+78z^2+201x-612z+1444, Cap_1 = 19x^2+81z^2+39x-1047z+3212, Cap_2 = 7x^2+8z^2-41x+30z+52, Cap_3 = 18x^2+5z^2+84x+19z+66, Cap_4 = 120x^2+289z^2-240x-1141z+12, Cap_5 = 40x^2+21z^2-105z-4: (a) Cap <= 0 at real (x,z) implies -11 < x < 6 and -11/2 < z < 17/2. (b) The integer zeros of each function are exactly its listed rim; for the functions 0 to 3 every F = f(x) + g(z) with f, g of degree <= 2 that vanishes at the integer zeros is a real multiple of the function; and all six functions are >= 0 at each rim point and at (-3,1) and (4,1). (c) At the seven points with t = 1/10, 1/4, 2/5, 9/10, 1/5, 3/5, 9/10 on the horizontal edges from (0,0), (-2,3), (1,4), (1,0), (-2,1), (-2,4), (-1,5), where a function takes the interpolated value (1-t)F(k,l) + tF(k+1,l), the values are the listed ones; exactly two functions are 0 at each point and the others are positive; an F as in (b) whose interpolated values at the points 1 to 5 are 0 is a multiple of Cap_4, and at the points 1, 2, 3, 6, 7 of Cap_5. (d) For two different functions, integers k, l and real 0 < t < 1: if both interpolated values on the horizontal edge are 0, then it is one of the seven points; both interpolated values on a vertical edge are never 0. (e) The ten sums Cap_0+Cap_2, Cap_0+3Cap_3, 4Cap_0+Cap_4, Cap_1+Cap_2, Cap_1+Cap_3, 2Cap_1+Cap_4, Cap_2+Cap_3, 2Cap_2+Cap_5, 3Cap_3+Cap_5, Cap_0+Cap_1+Cap_5 are positive at all real (x,z).
  AI reader verdict: FAITHFUL
* lem_acnode : Let t_1, t_2, t_3 be real numbers strictly between 0 and 1 (the condition on t_2 is not used) and w_1, w_2 functions f(x)+g(z) with f, g of degree <= 2. Assume that the interpolated values of w_1 are 0 on the edges of the points 1, 2, 3 at t_1, t_2, t_3 and at the points 4 and 5, that w_1(-3,1) > 0 and w_1(4,1) > 0, that the interpolated values of w_2 are 0 on the edges of the points 1, 2, 3 at t_1, t_2, t_3 and at the points 6 and 7, and w_2(4,1) > 0. Then t_1 = 1/10, t_2 = 1/4, t_3 = 2/5, w_1 is a positive multiple of Cap_4 and w_2 is a positive multiple of Cap_5.
  AI reader verdict: FAITHFUL
* prop_acncount : For all naturals a, b (0 allowed) and each family P in R^4 that is a polytope P(a,b): the number of names is 6ab + 102a + 84b + 1201 and P is injective; and in the integers ab - 102a - 84b - 1190 <= 4(number of names + number of facets) - (number of pairs of a facet and a name in it), where a facet is a maximal proper face.
  AI reader verdict: FAITHFUL
* lem_pyramid_pu : Let v be a finite family in R^d, d any natural number, that is a projectively unique polytope, and let w be a pyramid over v in R^(d+1) (an injective affine map carries v to the base of w, and the apex is not in its image). Then w is a polytope and is projectively unique. The type is that of `PL.U1.lem_pyramid_a`.
  AI reader verdict: STRONGER. Each natural number d, not only d >= 2.
* lem_pyramid_type : Let w and w' be pyramids over the families v and v' in R^d. If w and w' are combinatorially equivalent, then v and v' are. It is not assumed that v and v' are polytopes. The type is that of `PL.U1.lem_pyramid_b`.
  AI reader verdict: STRONGER. Each natural number d, and the two families need not be polytopes.
* lem_samecap : Let n >= 42 be prime to 5 (the last condition is not used), S Allowed, w and w' caps of CapSet S, and s, s' two cells that are equal or adjacent. If s is in the hole of w and s' is in the hole of w', then w = w'. The type is that of `PT4.PapForm.lemma_3_2`.
  AI reader verdict: SAME.
* lem_parallel : With n, S as in thm_PnT, a polytope q with an isomorphism from the face lattice of the named points of S, forms psi with the sign property of lem_centre and o, alpha, beta as there: for each i the points alpha_(i-1), alpha_(i+2) are different, the points alpha_i, alpha_(i+1) are different, and the lines through these two pairs are parallel; the points alpha_(i-2), alpha_(i+2) are different, the points alpha_(i-1), alpha_(i+1) are different, and the lines through these two pairs are parallel. The same holds for beta. The type is that of `PT4.PapForm.lemma_5_1`.
  AI reader verdict: SAME. The forms, the point o and the points alpha_t, beta_r are those of Lemma 4.2, and lem_centre says that they exist.
* lem_model : Let n, m >= 5, x and z strictly increasing, CC a finite set of caps with (G2), no two of them proportional, and S a finite set of linear forms on the space of the functions as in the printed lemma. Then there are a family p in R^4 that is a polytope with the names v_t, u_r, w in CC, a linear bijection and positive factors that carry the function of each name to the vector (1, p of the name); at each open cell the value is >= 0 on all names and 0 exactly at v_(t-1), v_t, u_(r-1), u_r and the caps with the cell in the rim, and these names are a facet; the points are different, and there are n + m + |CC| names. The type is that of `PT4.PapForm.lemma_8_1`.
  AI reader verdict: SAME.
* thm_completion : For each arithmetic system (N1, M1, Y, C1) there are finite sets C0 and C of functions such that C is the union of C0 and C1, each element of C0 is a rigid cap, C satisfies (G1) to (G4), a polytope P(C) exists, and each P(C) is projectively unique and has a realization over a subfield L of R if and only if each y in Y is in L. The type is that of `PT4.PapLay.completion_printed`. The statement does not say which set C0 is, and the proof uses the set `PT4.PapLay.C0`, in which the rows of the caps D'_x depend on the number of the column x. `UniquePolytopes.thm_completion_printed` (`PrintedCompletion.lean`) is the statement for the printed set.
  AI reader verdict: SAME.
* lem_host : Let N1, M1 >= 1, Y a finite set in (0, N1) without integers and C1 a finite set of caps with (A1). For the set C0 of the paper: C0 is finite, and all its elements are rigid caps with a hole cell; the holes of a cap in C0 and of a different cap in C0 or C1 are disjoint; the rim cells of C0 are open; the hole cells and the rim cells of C0 are in columns x >= N1 or in rows z >= M1; no hole cell of C0 is in the first or the last column or row; C satisfies (G2), (G3), (G4), and also (G1) if C1 satisfies (A2). The type is that of `PT4.PapForm.lemma_10_3`.
  AI reader verdict: SAME.
* lem_arith_par : Let columns, rows, C1 and points alpha be as in (A4) (Setting). If a chord cap for the pairs {p, q} and {r, s} with the centre row d is in C1, if p, q, r, s are columns and d-1, d, d+1 are rows, then alpha_p, alpha_q are different, alpha_r, alpha_s are different, and the two lines are parallel. The type is that of `PT4.PapLay.lemma_a`.
  AI reader verdict: SAME.
* lem_arith_new : With Setting, let s be a real number that is not an integer, s and s+1 columns, and let three different integers j < s have chord caps in C1 for the pairs {j-1, s+1} and {j, s}. Then there is a real s' such that s is good with the value s' and s+1 is good with the value s'+1. The type is that of `PT4.PapLay.lemma_b`.
  AI reader verdict: SAME.
* lem_arith_sum : With Setting, let y, y1, y2, e, e1, e2 be good with the values v, v1, v2, u, u1, u2, let y and e be different, c + y = y1 + y2 and c + e = e1 + e2, and let C1 contain chord caps for {c, y}, {y1, y2} and for {c, e}, {e1, e2}. If v1 + v2 - v = u1 + u2 - u, then c is good with this value. The type is that of `PT4.PapLay.lemma_c`.
  AI reader verdict: SAME.
* lem_arith_square : With Setting, let p > 2, let -1 be a column, let p^2/2 + 1, p + 1 and 1 - p be good with the values r' + 1, p' + 1 and 1 - p', and let the square cap for p with the centre row d be in C1, where d-7, ..., d+7 are rows. Then r' = p'^2/2. The type is that of `PT4.PapLay.lemma_d`.
  AI reader verdict: SAME.
* prop_system : For each subfield K of R of finite degree over Q and each natural number N0 there is an arithmetic system (N1, M1, Y, C1) with N0 <= N1 and Q(Y) = K. The type is that of `PT4.PapSys.field_system_printed`.
  AI reader verdict: SAME.
* lem_five : Let a, b be natural numbers, P a polytope P(a,b), and s_nu one of the seven points of a copy, inside the grid edge from (k, l) to (k+1, l). The value at s_nu is >= 0 at all vertices, the set of its zeros is a facet, this set is {v_k, u_(l-1), u_l and the two caps of the copy that the table names}, and it has five elements. It is `PT4.PapForm.lemma_12_5_P` for the polytopes P(a,b).
  AI reader verdict: SAME.
* prop_acnunique : For all natural numbers a, b a polytope P(a,b) exists, and each P(a,b) is a polytope, is projectively unique and is not a pyramid. It is a part of `PL.U3.printed_Pab`.
  AI reader verdict: STRONGER. It also says that P(a,b) exists and is a polytope, and it allows a = 0 and b = 0.
* prop_cxdim_choice : For a finite family v in R^4 that is a polytope and not a pyramid, facet forms exist, and five vertices with independent vectors and a spanning tree of the graph of the non-incident pairs exist. It joins `PL.F2.exists_forms` and `PL.F2.exists_norm`.
  AI reader verdict: SAME. Compared with the sentence before Proposition 12.8 on the choice of the five vertices and of the tree; the proposition itself has no such claim.
* prop_cxdim_real : Let v be a projectively unique 4-polytope, with any facet forms, any five vertices with independent vectors and any spanning tree. There is an open set U of real points that contains p, and p is the only solution of the normalized system in U. It is `PL.F2.one_real_point` in dimension 4.
  AI reader verdict: SAME. Compared with part (a).
* prop_cxdim_dim : With any facet forms, five vertices and tree, p solves the normalized system, and each natural number n <= 4 (f_0 + f_3) - f_03 - 24 is at most the local dimension at p, that is, the Krull dimension of the local ring of the complex solution set at p. It joins `PL.F2.sys_zero` and `PL.F2.dim_bound` in dimension 4.
  AI reader verdict: STRONGER. Compared with part (b): it needs neither projective uniqueness nor "not a pyramid". The dimension is the Krull dimension of the local ring at p.
* prop_cxdim_rate : For each natural t and each P(t,t): f_0 = 6t^2 + 186t + 1201, and for all choices each natural number n <= t^2 - 186t - 1214 is at most the local dimension at p. For each real c < 1/6 there is t0 such that for all t >= t0 and all choices the local dimension at p is at least c f_0. It joins parts of `PL.F2.gap` and `PL.F2.ratio`.
  AI reader verdict: SAME. Compared with part (c). The dimension is the Krull dimension of the local ring at p.
* prop_slack_toric : Let v be a projectively unique 4-polytope that is not a pyramid. If its slack ideal over C is toric, then 4 (f_0 + f_3) <= f_03 + 24. It is `PL.F2.flag_of_toric`.
  AI reader verdict: SAME. Compared with part (a).
* prop_slack_not : For each natural t >= 193 and each P(t,t) the slack ideal over C is not toric. The type is that of `PL.F2.slack_not_toric`.
  AI reader verdict: WEAKER. Missing from part (b): the numbers t from 1 to 192. `ShortProofs.Slack.prop_slack_not_printed` has part (b) for each t >= 1.

=== COMPARISON WITH THE PRINTED TEXT
For all theorems: a polytope is the family of its vertices, so "exactly N vertices" is the number of the names, and different names have different points. "Infinitely many types" is a sequence of polytopes, no two of them combinatorially equivalent. "At least x types" is a list of K >= x polytopes, no two of them combinatorially equivalent. The printed text and each difference are in CORRESPONDENCE.md. In short:
* No difference in content: thm_main, thm_count, thm_strong_hub, thm_strong_dim, thm_field, thm_flag_false, lem_holes, lem_samecap, thm_PnT, lem_kernel, lem_facets, lem_centre, lem_host, prop_system. For thm_count the print is the first count at the beginning of Section 7. The statement of thm_completion agrees with the first sentence of the printed theorem; it does not say that C0 is the set that the paper describes after it. `thm_completion_printed` in `PrintedCompletion.lean` says this. The paper prints thm_strong_hub and thm_strong_dim (Remark 1.3) without a proof; they are proved here. The proof of thm_count is not the printed one; `ShortProofs/Count.lean` has a proof that follows the print.
* thm_flag_iso : "isolated over C" is asked for one choice of the facet forms. The choice has no effect (`definition_12_1` in `Remarks/Definitions.lean`).
* lem_pyramid_pu, lem_pyramid_type : the paper has d >= 2; Lean has each natural number d, and the second one does not need polytopes. The proof of the second one uses the exchange of two free vertices in place of a common facet.
* lem_planes, lem_centre, lem_regular : it is not assumed that q is a polytope; an isomorphism of the face lattices is enough. The forms psi are any forms with the sign property.
* lem_parallel : Lean says also that the two points of each line are different.
* lem_model : parts (a) and (b) are one statement with one linear bijection. Lean says also that the points are different.
* prop_reduction : (G1) is not a hypothesis, because it is not used. The forms and the point o are any ones with the properties of parts (a) and (b).
* prop_integer : the seven caps are given with the list of their rim points, and these are open cells.
* lem_arith_par to lem_arith_square : the conditions that the named numbers are columns or rows are explicit hypotheses. In lem_arith_new Lean does not use that s is not an integer and that j < s.
* lem_gadget, lem_acnode : the numbers of the tables are in the statement. In lem_acnode the condition 0 < t_2 < 1 is a hypothesis that is not used.
* lem_five, prop_acnunique, prop_acncount : a = 0 and b = 0 are allowed; the paper has a, b >= 1. prop_acnunique says also that P(a,b) exists.
* prop_acncount : this is the number of the vertices and the inequality. The equation for 4 (f_0 + f_3) - f_03 in Proposition 12.7 (a) is `flag_exact` in `Remarks/FlagCountExact.lean`, and part (b) is `every_integer_rational` in `Remarks/FlagCountRational.lean`.
* prop_cxdim_choice to prop_cxdim_rate : these are the choice and parts (a), (b), (c) of Proposition 12.8. The dimension at p is the Krull dimension of the local ring at p. prop_cxdim_real and prop_cxdim_dim do not need that the polytope is not a pyramid; prop_cxdim_choice needs it. Parts (d) and (e) are in `Remarks/ComplexFamily.lean`, `Remarks/ProductOfNodes.lean` and `Remarks/JacobianKernel.lean`.
* prop_slack_not : Proposition 12.9 (b) for the polytopes P(t,t) with t >= 193. The full part (b) is `prop_slack_not_printed` in `ShortProofs/Slack.lean`.

=== STATEMENTS OF THE SECOND VERSION
The statements that the second version of the paper adds are not in this file. `SecondVersion.lean` imports them, and `CORRESPONDENCE.md` compares each of them with the printed text. Two of them, in words:
* prop:pabgerm (`Remarks/AllNodes.lean`) : For each P(a,b) and each choice of the five vertices and of the tree the normalized system at p is locally isomorphic to the ab equations of the nodes at 0 (locIso_cubs), so near p the complex solutions are exactly the product of the ab plane curves (germ_nodes). Their dimension at p is ab (dim_nsys). The linearized equations have exactly 2ab independent solutions (lin_nsys), and the flexes modulo the trivial flexes have dimension 2ab (flexes_exact).
* prop:linbound (`Remarks/LinearFlagBound.lean`), for d = 4 : For each projectively unique 4-polytope with at least 7 vertices, f0 + 4 f3 <= f03 + 5, that is, 4 (f0 + f3) - f03 <= 3 f0 + 5 (T1). With at least 7 facets, 4 f0 + f3 <= f03 + 5 (T2). `vertices_iff` and `facets_iff` give the exact scope in each dimension d >= 2.
-/

/-!
# Projectively unique polytopes in every dimension at least four: their number and their fields of realization: all numbered statements

One theorem for each numbered theorem, proposition and lemma of the paper, in the order of the paper. The name follows the label of the
statement in the paper. Each proof is one use of a theorem of `Library/`. `CLAIMS.tsv` lists the printed numbers, and `CORRESPONDENCE.md` compares
each statement with the printed text.

Conventions. A `d`-polytope is the family of its vertices `v : ι → Fin d → ℝ` (`PU6.IsPolytope`). `PU6.ProjectivelyUnique` is the labelled
form of Section 2 of the paper. `T` of the paper is `S` in the statements of Sections 3 to 5.
-/

namespace UniquePolytopes

section
open PU6 (IsPolytope ProjectivelyUnique CombEquiv)

/-- **Theorem 1.1.** For each `d ≥ 4` and each `N ≥ 384 + (d - 4)` there is a projectively unique `d`-polytope with exactly `N` vertices, and there are infinitely many combinatorial types. -/
theorem thm_main (d : ℕ) (hd : 4 ≤ d) :
    (∀ N : ℕ, 384 + (d - 4) ≤ N → ∃ v : Fin N → Fin d → ℝ, IsPolytope v ∧ ProjectivelyUnique v) ∧
    ∃ (V : ℕ → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin d → ℝ), (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧
      ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t) :=
  PL.U1.thm_main d hd

end

section
open PU6 (IsPolytope ProjectivelyUnique CombEquiv)

/-- **The first count (Section 7).** This is Theorem 1.2 with the exponent 1 in place of 4: at least `N ^ ((1 - ε) N)` types of projectively unique `d`-polytopes with exactly `N` vertices, for all large `N`. -/
theorem thm_count (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ ((1 - ε) * N) ≤ K ∧
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧ ∀ t t', t ≠ t' → ¬ CombEquiv (v t) (v t') :=
  PL.U1.thm_count d hd ε hε

end

section
open PU6 (IsPolytope ProjectivelyUnique CombEquiv)

/-- **Remark 1.3 (a).** For each `d ≥ 4` and each `N ≥ d + 17` there is a projectively unique `d`-polytope with exactly `N` vertices. -/
theorem thm_strong_hub (d : ℕ) (hd : 4 ≤ d) (v : ℕ) (hv : d + 17 ≤ v) : ∃ p : Fin v → Fin d → ℝ, PU6.IsPolytope p ∧ PU6.ProjectivelyUnique p :=
  PT4.T21.every_vertex_number_all_dim d hd v hv

end

section
open PU6 (IsPolytope ProjectivelyUnique CombEquiv)

/-- **Remark 1.3 (b).** At least `N ^ ((d (⌊d/2⌋ - 1) - ε) N)` types of projectively unique `d`-polytopes with exactly `N` vertices, for all large `N`. -/
theorem thm_strong_dim (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ (((d : ℝ) * (((d / 2 : ℕ) : ℝ) - 1) - ε) * N) ≤ K ∧
      (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ ∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t') :=
  PT4.Dim.count_dim d hd ε hε

end

section
open PU6 (IsPolytope ProjectivelyUnique CombEquiv)

/-- **Theorem 1.4.** For each real number field `K` there are infinitely many types of projectively unique 4-polytopes that have a realization over a subfield `L` of `ℝ` if and only if `K ≤ L`. -/
theorem thm_field (K : Subfield ℝ) (hK : FiniteDimensional ℚ K) :
    ∃ (V : ℕ → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin 4 → ℝ),
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t) ∧
        ∀ L : Subfield ℝ, (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ), IsPolytope w ∧ CombEquiv (v t) w ∧ ∀ i j, w i j ∈ L) ↔ K ≤ L) ∧
      ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t) :=
  PL.U1.thm_field K hK

end

section
open PU6 (IsPolytope ProjectivelyUnique CombEquiv)
open PL.U1 (f0 f3 f03)

/-- **Theorem 1.5 (a).** Projectively unique 4-polytopes that are not pyramids and violate the flag number inequality by any amount. -/
theorem thm_flag_false :
    (∀ k : ℕ, ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ), IsPolytope v ∧ ProjectivelyUnique v ∧ ¬ PT4FlagP.IsPyramid v ∧
      f03 v + k < 4 * (f0 v + f3 v)) ∧
    ∀ C : ℝ, ∃ (V : ℕ → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin 4 → ℝ),
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t) ∧ ¬ PT4FlagP.IsPyramid (v t) ∧
        ¬ ((4 : ℝ) * (f0 (v t) + f3 (v t)) - C ≤ f03 (v t))) ∧
      ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t) :=
  PL.U1.thm_flag_a

end

section
open PU6 (IsPolytope ProjectivelyUnique CombEquiv)
open PL.U1 (f0 f3 f03)

/-- **Theorem 1.5 (b).** A 4-polytope that is not a pyramid and is isolated over `ℂ` satisfies the flag number inequality. -/
theorem thm_flag_iso {ι : Type} [Fintype ι] (v : ι → Fin 4 → ℝ) (hv : IsPolytope v) (hnp : ¬ PT4FlagP.IsPyramid v)
    (hiso : PT4FlagP.ComplexIsolated v) : (4 : ℝ) * (f0 v + f3 v) - 24 ≤ f03 v :=
  PL.U1.thm_flag_b v hv hnp hiso

end

section
open PU6 (IsPolytope ProjectivelyUnique CombEquiv)
open PL.U1 (IsPyramidOver)

/-- **Lemma 2.1 (a).** The pyramid over a projectively unique `d`-polytope is a projectively unique `(d+1)`-polytope. -/
theorem lem_pyramid_pu {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} (hv : IsPolytope v) (hu : ProjectivelyUnique v)
    {w : Option V → Fin (d + 1) → ℝ} (h : IsPyramidOver v w) : IsPolytope w ∧ ProjectivelyUnique w :=
  PL.U1.lem_pyramid_a hv hu h

end

section
open PU6 (IsPolytope ProjectivelyUnique CombEquiv)
open PL.U1 (IsPyramidOver)

/-- **Lemma 2.1 (b).** If the pyramids over two polytopes are combinatorially equivalent, then so are the polytopes. -/
theorem lem_pyramid_type {V V' : Type} {d : ℕ} {v : V → Fin d → ℝ} {v' : V' → Fin d → ℝ} {w : Option V → Fin (d + 1) → ℝ}
    {w' : Option V' → Fin (d + 1) → ℝ} (h : IsPyramidOver v w) (h' : IsPyramidOver v' w') (hc : CombEquiv w w') : CombEquiv v v' :=
  PL.U1.lem_pyramid_b h h' hc

end

section
open Module
open PT4.Cap (Cl Kind)
open PT4.Lnk (capPt Allowed)
open PT4.PapForm (phi CapSet Open Adj)
open PL.U1 (Points phiL)
variable {n : ℕ}

/-- **Lemma 3.1.** The holes and rims of the five caps, as in Table 3.1. -/
theorem lem_holes (hn : 42 ≤ n) (_h5 : n.Coprime 5) (i j : ZMod n) :
    ({s : Cl n | phi s (capPt .D (i, j)) < 0} = {(i, j), (i + 1, j)} ∧
      {s : Cl n | phi s (capPt .D (i, j)) = 0} = {(i - 1, j), (i + 2, j), (i, j + 1), (i, j - 1), (i + 1, j + 1), (i + 1, j - 1)}) ∧
    ({s : Cl n | phi s (capPt .D' (i, j)) < 0} = {(i, j), (i, j + 1)} ∧
      {s : Cl n | phi s (capPt .D' (i, j)) = 0} = {(i, j - 1), (i, j + 2), (i + 1, j), (i - 1, j), (i + 1, j + 1), (i - 1, j + 1)}) ∧
    ({s : Cl n | phi s (capPt .X (i, j)) < 0} = {(i, j), (i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)} ∧
      {s : Cl n | phi s (capPt .X (i, j)) = 0} = {(i + 2, j), (i - 2, j), (i + 1, j + 1), (i + 1, j - 1), (i - 1, j + 1), (i - 1, j - 1)}) ∧
    ({s : Cl n | phi s (capPt .X' (i, j)) < 0} = {(i, j), (i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)} ∧
      {s : Cl n | phi s (capPt .X' (i, j)) = 0} = {(i, j + 2), (i, j - 2), (i + 1, j + 1), (i + 1, j - 1), (i - 1, j + 1), (i - 1, j - 1)}) ∧
    ({s : Cl n | phi s (capPt .O (i, j)) < 0} = {(i, j)} ∧
      {s : Cl n | phi s (capPt .O (i, j)) = 0} = {(i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)}) :=
  PL.U1.lem_holes hn _h5 i j

end

section
open Module
open PT4.Cap (Cl Kind)
open PT4.Lnk (capPt Allowed)
open PT4.PapForm (phi CapSet Open Adj)
open PL.U1 (Points phiL)
variable {n : ℕ}

/-- **Lemma 3.2.** Two equal or adjacent cells that lie in holes of caps lie in the hole of the same cap. -/
theorem lem_samecap (hn : 42 ≤ n) (_h5 : n.Coprime 5) (S : Finset (Cl n)) (hS : Allowed S) {w w' : Fin 4 → ℝ} (hw : w ∈ CapSet S) (hw' : w' ∈ CapSet S)
    {s s' : Cl n} (hs : s = s' ∨ Adj s s') (h : phi s w < 0) (h' : phi s' w' < 0) : w = w' :=
  PT4.PapForm.lemma_3_2 hn _h5 S hS hw hw' hs h h'

end

section
open Module
open PT4.Cap (Cl Kind)
open PT4.Lnk (capPt Allowed)
open PT4.PapForm (phi CapSet Open Adj)
open PL.U1 (Points phiL)
variable {n : ℕ}

/-- **Theorem 3.4.** `P_{n,T}` has exactly `8n + |T|` vertices and is projectively unique. -/
theorem thm_PnT (hn : 42 ≤ n) (h5 : n.Coprime 5) (S : Finset (Cl n)) (hS : Allowed S) :
    (convexHull ℝ (Points S)).extremePoints ℝ = Points S ∧ (Points S).ncard = 8 * n + S.card ∧
      ∃ p : PT4.Lnk.Vx n S → Fin 4 → ℝ, Set.range p = Points S ∧ PU6.IsPolytope p ∧ PU6.ProjectivelyUnique p :=
  PL.U1.thm_PnT hn h5 S hS

end

section
open Module
open PT4.Cap (Cl Kind)
open PT4.Lnk (capPt Allowed)
open PT4.PapForm (phi CapSet Open Adj)
open PL.U1 (Points phiL)
variable {n : ℕ}

/-- **Lemma 3.5.** The forms of the open cells that vanish at a vertex have as common kernel the line of this vertex. -/
theorem lem_kernel (hn : 42 ≤ n) (h5 : n.Coprime 5) (S : Finset (Cl n)) (hS : Allowed S) {x : Fin 4 → ℝ} (hx : x ∈ Points S) :
    (⨅ s ∈ {s : Cl n | Open S s ∧ phi s x = 0}, LinearMap.ker (phiL s)) = Submodule.span ℝ {((1, x) : ℝ × (Fin 4 → ℝ))} :=
  PL.U1.lem_kernel hn h5 S hS hx

end

section
open Module
open scoped Affine
open PT4.Cap (Cl)
open PT4.Lnk
open PT4.PapForm
open PaperU
variable {n : ℕ} {S : Finset (Cl n)}

/-- **Lemma 3.6.** The facets of the open cells of `P_{n,T}`, and its vertices. -/
theorem lem_facets (hn : 42 ≤ n) (h5 : n.Coprime 5) (hS : Allowed S) :
    (∀ t r, Open S (t, r) → (∀ b, 0 ≤ phi (t, r) (P S b)) ∧ {b | phi (t, r) (P S b) = 0} = FacetNames S t r ∧ PT4.PapForm.IsFacet (P S) (FacetNames S t r)) ∧
    (Function.Injective (P S) ∧ affineSpan ℝ (Set.range (P S)) = ⊤ ∧ (convexHull ℝ (Set.range (P S))).extremePoints ℝ = Set.range (P S) ∧
      Nat.card (PT4.Lnk.Vx n S) = 8 * n + S.card ∧ (Set.range (P S)).ncard = 8 * n + S.card ∧ Set.range (fun c => P S (.inr c)) = CapSet S) :=
  PaperU.lem_facets hn h5 hS

end

section
open Module
open scoped Affine
open PT4.Cap (Cl)
open PT4.Lnk
open PT4.PapForm
open PaperU
variable {n : ℕ} {S : Finset (Cl n)}

/-- **Lemma 4.1.** `dim V = dim U = 3` for every polytope with the face lattice of `P_{n,T}`. -/
theorem lem_planes (hn : 42 ≤ n) (h5 : n.Coprime 5) (hS : Allowed S) {κ : Type} (q : κ → Fin 4 → ℝ) (σ : PT4.Lnk.Vx n S ≃ κ) (hσ : PU6.IsCombIso (P S) q σ) :
    finrank ℝ (VV (S := S) fun b => (1, q (σ b))) = 3 ∧ finrank ℝ (UU (S := S) fun b => (1, q (σ b))) = 3 :=
  PaperU.lem_planes hn h5 hS q σ hσ

end

section
open Module
open scoped Affine
open PT4.Cap (Cl)
open PT4.Lnk
open PT4.PapForm
open PaperU
variable {n : ℕ} {S : Finset (Cl n)}

/-- **Lemma 4.2.** `V ∩ U` is a line, `V + U = ℝ^5`, and the scaled forms restrict to `α_t` on `V` and to `β_r` on `U`. -/
theorem lem_centre (hn : 42 ≤ n) (h5 : n.Coprime 5) (hS : Allowed S) {κ : Type} (q : κ → Fin 4 → ℝ) (σ : PT4.Lnk.Vx n S ≃ κ) (_hσ : PU6.IsCombIso (P S) q σ)
    (ψ : Cl n → Dual ℝ R5) (hψ : CellForms S (fun b => (1, q (σ b))) ψ) :
    ∃ (o : R5) (c : Cl n → ℝ) (α : ZMod n → Dual ℝ (VV (S := S) fun b => (1, q (σ b)))) (β : ZMod n → Dual ℝ (UU (S := S) fun b => (1, q (σ b)))),
      VV (S := S) (fun b => (1, q (σ b))) ⊓ UU (S := S) (fun b => (1, q (σ b))) = Submodule.span ℝ {o} ∧ o ≠ 0 ∧
      VV (S := S) (fun b => (1, q (σ b))) ⊔ UU (S := S) (fun b => (1, q (σ b))) = ⊤ ∧
      (∀ s, 0 < c s) ∧ CellForms S (fun b => (1, q (σ b))) (fun s => c s • ψ s) ∧ Centre42 S (fun b => (1, q (σ b))) (fun s => c s • ψ s) o α β :=
  PaperU.lem_centre hn h5 hS q σ _hσ ψ hψ

end

section
open Module
open scoped Affine
open PT4.Cap (Cl)
open PT4.Lnk
open PT4.PapForm
open PaperU
variable {n : ℕ} {S : Finset (Cl n)}

/-- **Lemma 5.1.** Parallel chords in the two polar polygons. -/
theorem lem_parallel (hn : 42 ≤ n) (h5 : n.Coprime 5) (hS : Allowed S) {κ : Type} (q : κ → Fin 4 → ℝ) (_hq : PU6.IsPolytope q) (σ : Vx n S ≃ κ)
    (_hσ : PU6.IsCombIso (P S) q σ) (ψ : Cl n → Dual ℝ R5) (hψ : CellForms S (fun a => (1, q (σ a))) ψ) (o : R5)
    (α : ZMod n → Dual ℝ (VV (S := S) fun a => (1, q (σ a)))) (β : ZMod n → Dual ℝ (UU (S := S) fun a => (1, q (σ a))))
    (hc : Centre42 S (fun a => (1, q (σ a))) ψ o α β) :
    (∀ i, (α (i - 1) ≠ α (i + 2) ∧ α i ≠ α (i + 1) ∧ line[ℝ, α (i - 1), α (i + 2)] ∥ line[ℝ, α i, α (i + 1)]) ∧
      (α (i - 2) ≠ α (i + 2) ∧ α (i - 1) ≠ α (i + 1) ∧ line[ℝ, α (i - 2), α (i + 2)] ∥ line[ℝ, α (i - 1), α (i + 1)])) ∧
    ∀ i, (β (i - 1) ≠ β (i + 2) ∧ β i ≠ β (i + 1) ∧ line[ℝ, β (i - 1), β (i + 2)] ∥ line[ℝ, β i, β (i + 1)]) ∧
      (β (i - 2) ≠ β (i + 2) ∧ β (i - 1) ≠ β (i + 1) ∧ line[ℝ, β (i - 2), β (i + 2)] ∥ line[ℝ, β (i - 1), β (i + 1)]) :=
  PT4.PapForm.lemma_5_1 hn h5 hS q _hq σ _hσ ψ hψ o α β hc

end

section
open Module
open scoped Affine
open PT4.Cap (Cl)
open PT4.Lnk
open PT4.PapForm
open PaperU
variable {n : ℕ} {S : Finset (Cl n)}

/-- **Lemma 5.2.** The polar polygons are affine images of the regular `n`-gon. -/
theorem lem_regular (hn : 42 ≤ n) (h5 : n.Coprime 5) (hS : Allowed S) {κ : Type} (q : κ → Fin 4 → ℝ) (σ : PT4.Lnk.Vx n S ≃ κ) (hσ : PU6.IsCombIso (P S) q σ)
    (ψ : Cl n → Dual ℝ R5) (hψ : CellForms S (fun b => (1, q (σ b))) ψ) (o : R5) (α : ZMod n → Dual ℝ (VV (S := S) fun b => (1, q (σ b)))) (β : ZMod n → Dual ℝ (UU (S := S) fun b => (1, q (σ b))))
    (hc : Centre42 S (fun b => (1, q (σ b))) ψ o α β) :
    (∃ γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ (VV (S := S) fun b => (1, q (σ b))), Function.Injective γ ∧ Set.range γ = {f | f ⟨o, hc.oV⟩ = 1} ∧ ∀ t, γ (a t 0, a t 1) = α t) ∧
    ∃ γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ (UU (S := S) fun b => (1, q (σ b))), Function.Injective γ ∧ Set.range γ = {f | f ⟨o, hc.oU⟩ = 1} ∧ ∀ r, γ (a r 0, a r 1) = β r :=
  PaperU.lem_regular hn h5 hS q σ hσ ψ hψ o α β hc

end

section
open Module
open PT4.Arith
open PT4.PapForm
open PaperU
variable {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set Ell}

/-- **Lemma 8.1.** The polytope of a grid with a finite set of caps. -/
theorem lem_model (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (fin : CC.Finite) (hc : ∀ w ∈ CC, IsCap w)
    (g2 : G2 n m x z CC) (np : ∀ w ∈ CC, ∀ w' ∈ CC, w ≠ w' → ∀ k : ℝ, w'.vec ≠ k • w.vec)
    (S : Set (Dual ℝ (Fin 5 → ℝ))) (hS : S.Finite) (val : ∀ t r, t < n → r < m → OpenC x z CC t r → ∃ ψ ∈ S, ∀ e, ψ e = fn e (x t) (z r))
    (nonneg : ∀ ψ ∈ S, ∀ y, 0 ≤ ψ (vec8 n m x z CC y)) (ker : ∀ w ∈ CC, ∀ e, (∀ ψ ∈ S, ψ w.vec = 0 → ψ e = 0) → ∃ k : ℝ, e = k • w.vec) :
    ∃ p, IsModel n m x z CC p ∧ Function.Injective p ∧ Nat.card (Nm n m CC) = n + m + CC.ncard :=
  PT4.PapForm.lemma_8_1 hn hm hx hz fin hc g2 np S hS val nonneg ker

end

section
open Module
open PT4.Arith
open PT4.PapForm
open PaperU
variable {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set Ell}

/-- **Proposition 8.2.** The reduction for a polytope with the face lattice of a polytope over a grid, parts (a), (b), (c). -/
theorem prop_reduction (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (hc : ∀ w ∈ CC, IsCap w)
    (g2 : G2 n m x z CC) (g3 : G3 n m x z CC) (g4 : G4 n m x z CC) {p : Nm n m CC → Fin 4 → ℝ} (hp : IsModel n m x z CC p)
    {κ : Type} (q : κ → Fin 4 → ℝ) (hq : PU6.IsPolytope q) (σ : Nm n m CC ≃ κ) (hσ : PU6.IsCombIso p q σ) :
    (finrank ℝ (V8 (Xq q σ)) = 3 ∧ finrank ℝ (U8 (Xq q σ)) = 3 ∧ ∃ o : E5, o ≠ 0 ∧ V8 (Xq q σ) ⊓ U8 (Xq q σ) = Submodule.span ℝ {o}) ∧
    (∃ ψ, CellForms8 x z (Xq q σ) ψ) ∧
    (∀ φ, CellForms8 x z (Xq q σ) φ → ∃ (c : ZMod n → ZMod m → ℝ) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ))),
      (∀ t r, 0 < c t r) ∧ CellForms8 x z (Xq q σ) (fun t r => c t r • φ t r) ∧ Centre8 x z (Xq q σ) (fun t r => c t r • φ t r) o α β) ∧
    ∀ (ψ : ZMod n → ZMod m → Dual ℝ E5) (_ : CellForms8 x z (Xq q σ) ψ) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ))) (C : Centre8 x z (Xq q σ) ψ o α β),
      V8 (Xq q σ) ⊓ U8 (Xq q σ) = Submodule.span ℝ {o} ∧
      (ConvexGon (⟨o, C.oV⟩ : V8 (Xq q σ)) α ∧ ConvexGon (⟨o, C.oU⟩ : U8 (Xq q σ)) β) ∧
      ((∀ w : E5, ∃ (y : V8 (Xq q σ)) (y' : U8 (Xq q σ)), w = y + y') ∧
        ∀ (y : V8 (Xq q σ)) (y' : U8 (Xq q σ)) t r, OpenC x z CC t.val r.val → ψ t r (y + y') = α t y + β r y') ∧
      ∀ (γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ (V8 (Xq q σ))) (_ : Function.Injective γ) (_ : Set.range γ = {a | a ⟨o, C.oV⟩ = 1}) (_ : ∀ t : ZMod n, γ (x t.val, x t.val ^ 2) = α t)
        (γ' : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ (U8 (Xq q σ))) (_ : Function.Injective γ') (_ : Set.range γ' = {b | b ⟨o, C.oU⟩ = 1}) (_ : ∀ r : ZMod m, γ' (z r.val, z r.val ^ 2) = β r),
        ∃ G : E5 ≃ₗ[ℝ] (Fin 5 → ℝ), (∀ y, ∀ t r, OpenC x z CC t.val r.val → fn (G y) (x t.val) (z r.val) = ψ t r y) ∧
          (∀ t : ZMod n, ∃ k : ℝ, 0 < k ∧ G (1, q (σ (.inl t))) = k • vec8 n m x z CC (.inl t)) ∧
          (∀ r : ZMod m, ∃ k : ℝ, 0 < k ∧ G (1, q (σ (.inr (.inl r)))) = k • vec8 n m x z CC (.inr (.inl r))) ∧
          ∀ w : CC, Rigid n m x z w.1 → (∀ t r, t < n → r < m → w.1.F (x t) (z r) = 0 → OpenC x z CC t r) → ∃ k : ℝ, 0 < k ∧ G (1, q (σ (.inr (.inr w)))) = k • vec8 n m x z CC (.inr (.inr w)) :=
  PaperU.prop_reduction hn hm hx hz hc g2 g3 g4 hp q hq σ hσ

end

section
open Module
open PT4.Arith
open PT4.PapForm
open PaperU
variable {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set Ell}

/-- **Proposition 9.1.** Caps that force the integer points. -/
theorem prop_integer (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (hc : ∀ w ∈ CC, IsCap w)
    (g2 : G2 n m x z CC) (g3 : G3 n m x z CC) (g4 : G4 n m x z CC) {p : Nm n m CC → Fin 4 → ℝ} (hp : IsModel n m x z CC p)
    {κ : Type} (q : κ → Fin 4 → ℝ) (hq : PU6.IsPolytope q) (σ : Nm n m CC ≃ κ) (hσ : PU6.IsCombIso p q σ)
    (ψ : ZMod n → ZMod m → Dual ℝ E5) (hψ : CellForms8 x z (Xq q σ) ψ) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ))) (C : Centre8 x z (Xq q σ) ψ o α β)
    {N M : ℤ} (hcol : ∀ k : ℤ, 0 ≤ k → k ≤ N → ∃ t, t < n ∧ x t = k) (hrow : ∀ k : ℤ, 0 ≤ k → k ≤ M → ∃ r, r < m ∧ z r = k)
    (hD : ∀ i : ℤ, 1 ≤ i → i ≤ N - 2 → ∃ j : ℝ, HasCap n m x z CC (fD i j) (cD i j))
    (hX : ∀ i : ℤ, 2 ≤ i → i ≤ N - 2 → ∃ j : ℝ, HasCap n m x z CC (fX i j) (cX i j))
    (hD' : ∀ j : ℤ, 1 ≤ j → j ≤ M - 2 → ∃ i : ℝ, HasCap n m x z CC (fD' i j) (cD' i j))
    (hX' : ∀ j : ℤ, 2 ≤ j → j ≤ M - 2 → ∃ i : ℝ, HasCap n m x z CC (fX' i j) (cX' i j))
    {c d c' e e' : ℤ} (hc4 : 4 ≤ c ∧ c ≤ N - 4) (hd4 : 4 ≤ d ∧ d ≤ N - 4) (hc8 : 8 ≤ c' ∧ c' ≤ M - 8) (he8 : 8 ≤ e ∧ e ≤ N - 8) (he4 : 4 ≤ e' ∧ e' ≤ M - 4)
    (hL1 : HasCap n m x z CC (fL1 c c') (cL1 c c')) (hL2 : HasCap n m x z CC (fL2 d c') (cL2 d c')) (hL3 : HasCap n m x z CC (fL3 e e') (cL3 e e')) :
    (∃ γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ (V8 (Xq q σ)), Function.Injective γ ∧ Set.range γ = {f | f ⟨o, C.oV⟩ = 1} ∧
      ∀ (k : ℤ) (t : ZMod n), 0 ≤ k → k ≤ N → x t.val = k → γ ((k : ℝ), (k : ℝ) ^ 2) = α t) ∧
    ∃ γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ (U8 (Xq q σ)), Function.Injective γ ∧ Set.range γ = {f | f ⟨o, C.oU⟩ = 1} ∧
      ∀ (k : ℤ) (r : ZMod m), 0 ≤ k → k ≤ M → z r.val = k → γ ((k : ℝ), (k : ℝ) ^ 2) = β r :=
  PaperU.prop_integer hn hm hx hz hc g2 g3 g4 hp q hq σ hσ ψ hψ o α β C hcol hrow hD hX hD' hX' hc4 hd4 hc8 he8 he4 hL1 hL2 hL3

end

section
open PT4.PapLay
open PT4.Arith (Ell nn mm col)
variable {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset Ell}

/-- **Theorem 10.2.** The completion of an arithmetic system. -/
theorem thm_completion (hs : System N1 M1 Y C₁) :
    ∃ C₀ C : Finset Ell, (∀ w, w ∈ C ↔ w ∈ C₀ ∨ w ∈ C₁) ∧ (∀ w ∈ C₀, IsCap w ∧ Rigid (nn N1 Y) (mm M1) (col N1 Y) row w) ∧
      G1 (nn N1 Y) (mm M1) (col N1 Y) row C ∧ G2 (nn N1 Y) (mm M1) (col N1 Y) row C ∧ G3 (nn N1 Y) (mm M1) (col N1 Y) row C ∧ G4 (nn N1 Y) (mm M1) (col N1 Y) row C ∧
      (∃ p, IsP (nn N1 Y) (mm M1) (col N1 Y) row C p) ∧
      ∀ p, IsP (nn N1 Y) (mm M1) (col N1 Y) row C p → PU6.ProjectivelyUnique p ∧
        ∀ L : Subfield ℝ, (∃ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ), PU6.IsPolytope w ∧ PU6.CombEquiv p w ∧ ∀ i j, w i j ∈ L) ↔ ∀ y ∈ Y, y ∈ L :=
  PT4.PapLay.completion_printed hs

end

section
open PT4.Arith
open PT4.PapForm
variable {N1 M1 : ℕ} {Y : Finset ℝ} {C1 : Set Ell}

/-- **Lemma 10.3.** The caps in `C_0`: parts (a) and (b). -/
theorem lem_host (hD : Dat N1 M1 Y C1) (hA : A1 N1 M1 C1) :
    ((C0 N1 M1 Y).Finite ∧ ∀ w ∈ C0 N1 M1 Y, IsCap w ∧ Rigid (nn N1 Y) (mm M1) (col N1 Y) row w) ∧
    (∀ w ∈ C0 N1 M1 Y, ∃ t r, t < nn N1 Y ∧ r < mm M1 ∧ w.F (col N1 Y t) (row r) < 0) ∧
    (∀ w ∈ C0 N1 M1 Y, ∀ w' ∈ C0 N1 M1 Y ∪ C1, w ≠ w' → ∀ t r, t < nn N1 Y → r < mm M1 → ¬ (w.F (col N1 Y t) (row r) < 0 ∧ w'.F (col N1 Y t) (row r) < 0)) ∧
    (∀ w ∈ C0 N1 M1 Y, ∀ t r, t < nn N1 Y → r < mm M1 → w.F (col N1 Y t) (row r) = 0 → OpenC (col N1 Y) row (C0 N1 M1 Y ∪ C1) t r) ∧
    (∀ w ∈ C0 N1 M1 Y, ∀ t r, t < nn N1 Y → r < mm M1 → (w.F (col N1 Y t) (row r) < 0 ∨ w.F (col N1 Y t) (row r) = 0) → (N1 : ℝ) ≤ col N1 Y t ∨ (M1 : ℝ) ≤ row r) ∧
    (∀ w ∈ C0 N1 M1 Y, ∀ t r, t < nn N1 Y → r < mm M1 → w.F (col N1 Y t) (row r) < 0 → t ≠ 0 ∧ t ≠ nn N1 Y - 1 ∧ r ≠ 0 ∧ r ≠ mm M1 - 1) ∧
    G2 (nn N1 Y) (mm M1) (col N1 Y) row (C0 N1 M1 Y ∪ C1) ∧ G3 (nn N1 Y) (mm M1) (col N1 Y) row (C0 N1 M1 Y ∪ C1) ∧ G4 (nn N1 Y) (mm M1) (col N1 Y) row (C0 N1 M1 Y ∪ C1) ∧
    (A2 (nn N1 Y) (mm M1) (col N1 Y) row C1 → G1 (nn N1 Y) (mm M1) (col N1 Y) row (C0 N1 M1 Y ∪ C1)) :=
  PT4.PapForm.lemma_10_3 hD hA

end

section
open PT4.PapLay
open PT4.Arith (Ell)
variable {n m : ℕ} {x z : ℕ → ℝ} {C₁ : Finset Ell} {α : ℝ → ℝ × ℝ}

/-- **Lemma 11.1 (a).** A chord cap forces two parallel lines. -/
theorem lem_arith_par (S : Setting n m x z C₁ α) {p q r s d : ℝ} {w : Ell} (hc : ChordFor p q r s d w) (hw : w ∈ C₁)
    (c1 : IsCol n x p) (c2 : IsCol n x q) (c3 : IsCol n x r) (c4 : IsCol n x s)
    (r0 : IsCol m z d) (r1 : IsCol m z (d - 1)) (r2 : IsCol m z (d + 1)) : Par (α p) (α q) (α r) (α s) :=
  PT4.PapLay.lemma_a S hc hw c1 c2 c3 c4 r0 r1 r2

end

section
open PT4.PapLay
open PT4.Arith (Ell)
variable {n m : ℕ} {x z : ℕ → ℝ} {C₁ : Finset Ell} {α : ℝ → ℝ × ℝ}

/-- **Lemma 11.1 (b).** Three chord caps make the columns `s` and `s + 1` good. -/
theorem lem_arith_new (S : Setting n m x z C₁ α) {s : ℝ} (_hs : ∀ k : ℤ, s ≠ k) (c0 : IsCol n x s) (c1 : IsCol n x (s + 1))
    (j : Fin 3 → ℤ) (hj : Function.Injective j) (_js : ∀ i, (j i : ℝ) < s) (w : Fin 3 → Ell) (d : Fin 3 → ℝ)
    (hc : ∀ i, ChordFor (j i - 1) (s + 1) (j i) s (d i) (w i)) (hw : ∀ i, w i ∈ C₁)
    (cj : ∀ i, IsCol n x (j i)) (cj' : ∀ i, IsCol n x (j i - 1))
    (r0 : ∀ i, IsCol m z (d i)) (r1 : ∀ i, IsCol m z (d i - 1)) (r2 : ∀ i, IsCol m z (d i + 1)) :
    ∃ s' : ℝ, Good n x α s s' ∧ Good n x α (s + 1) (s' + 1) :=
  PT4.PapLay.lemma_b S _hs c0 c1 j hj _js w d hc hw cj cj' r0 r1 r2

end

section
open PT4.PapLay
open PT4.Arith (Ell)
variable {n m : ℕ} {x z : ℕ → ℝ} {C₁ : Finset Ell} {α : ℝ → ℝ × ℝ}

/-- **Lemma 11.1 (c).** Two chord caps make a column good. -/
theorem lem_arith_sum (S : Setting n m x z C₁ α) {c y y₁ y₂ e e₁ e₂ : ℝ} {v v₁ v₂ u u₁ u₂ : ℝ} (cx : IsCol n x c)
    (gy : Good n x α y v) (gy₁ : Good n x α y₁ v₁) (gy₂ : Good n x α y₂ v₂)
    (ge : Good n x α e u) (ge₁ : Good n x α e₁ u₁) (ge₂ : Good n x α e₂ u₂) (hne : y ≠ e)
    (_s1 : c + y = y₁ + y₂) (_s2 : c + e = e₁ + e₂) {w w' : Ell} {d d' : ℝ}
    (hc : ChordFor c y y₁ y₂ d w) (hw : w ∈ C₁) (hc' : ChordFor c e e₁ e₂ d' w') (hw' : w' ∈ C₁)
    (r0 : IsCol m z d) (r1 : IsCol m z (d - 1)) (r2 : IsCol m z (d + 1))
    (r0' : IsCol m z d') (r1' : IsCol m z (d' - 1)) (r2' : IsCol m z (d' + 1))
    (ht : v₁ + v₂ - v = u₁ + u₂ - u) : Good n x α c (v₁ + v₂ - v) :=
  PT4.PapLay.lemma_c S cx gy gy₁ gy₂ ge ge₁ ge₂ hne _s1 _s2 hc hw hc' hw' r0 r1 r2 r0' r1' r2' ht

end

section
open PT4.PapLay
open PT4.Arith (Ell)
variable {n m : ℕ} {x z : ℕ → ℝ} {C₁ : Finset Ell} {α : ℝ → ℝ × ℝ}

/-- **Lemma 11.1 (d).** The square cap for `p` forces `r' = p'^2 / 2`. -/
theorem lem_arith_square (S : Setting n m x z C₁ α) {p p' r' d : ℝ} (hp : 2 < p) (cm : IsCol n x (-1)) (gr : Good n x α (p ^ 2 / 2 + 1) (r' + 1))
    (gp : Good n x α (p + 1) (p' + 1)) (gm : Good n x α (1 - p) (1 - p')) (hw : squareCap p d ∈ C₁)
    (hr : ∀ i : ℤ, -7 ≤ i → i ≤ 7 → IsCol m z (d + i)) : r' = p' ^ 2 / 2 :=
  PT4.PapLay.lemma_d S hp cm gr gp gm hw hr

end

section

/-- **Proposition 11.2.** Arithmetic systems for each real number field. -/
theorem prop_system (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] (N0 : ℕ) : ∃ (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset PT4.Arith.Ell),
    N0 ≤ N1 ∧ PT4.PapLay.System N1 M1 Y C₁ ∧ IntermediateField.adjoin ℚ (Y : Set ℝ) = K :=
  PT4.PapSys.field_system_printed K N0

end

section
open PL.U3

/-- **Lemma 12.2.** The six caps and the seven points, parts (a) to (e). -/
theorem lem_gadget :
    (∀ κ x z, Cap κ x z ≤ 0 → -11 < x ∧ x < 6 ∧ -(11 / 2) < z ∧ z < 17 / 2) ∧
    ((∀ κ, ∀ u v : ℤ, Cap κ u v = 0 ↔ (u, v) ∈ Rim κ) ∧
      (∀ κ : Fin 6, (κ : ℕ) < 4 → ∀ F, FF F → (∀ u v : ℤ, Cap κ u v = 0 → F u v = 0) → ∃ k : ℝ, ∀ x z, F x z = k * Cap κ x z) ∧
      ∀ κ κ' : Fin 6, ∀ u v : ℤ, (u, v) ∈ Rim κ ∨ (u, v) = (-3, 1) ∨ (u, v) = (4, 1) → 0 ≤ Cap κ' u v) ∧
    ((∀ κ s, edgeH (Cap κ) (sK s) (sL s) (sT s) = Val κ s) ∧
      (∀ s, ∃ κ₁ κ₂ : Fin 6, κ₁ ≠ κ₂ ∧ ∀ κ, (κ = κ₁ ∨ κ = κ₂ → edgeH (Cap κ) (sK s) (sL s) (sT s) = 0) ∧ (κ ≠ κ₁ → κ ≠ κ₂ → 0 < edgeH (Cap κ) (sK s) (sL s) (sT s))) ∧
      (∀ F, FF F → (∀ s : Fin 7, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 → edgeH F (sK s) (sL s) (sT s) = 0) → ∃ k : ℝ, ∀ x z, F x z = k * Cap 4 x z) ∧
      ∀ F, FF F → (∀ s : Fin 7, s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 5 ∨ s = 6 → edgeH F (sK s) (sL s) (sT s) = 0) → ∃ k : ℝ, ∀ x z, F x z = k * Cap 5 x z) ∧
    (∀ κ κ' : Fin 6, κ ≠ κ' → ∀ (k l : ℤ) (t : ℝ), 0 < t → t < 1 →
      (edgeH (Cap κ) k l t = 0 → edgeH (Cap κ') k l t = 0 → ∃ s, k = sK s ∧ l = sL s ∧ t = sT s) ∧ ¬(edgeV (Cap κ) k l t = 0 ∧ edgeV (Cap κ') k l t = 0)) ∧
    ∀ x z, 0 < Cap 0 x z + Cap 2 x z ∧ 0 < Cap 0 x z + 3 * Cap 3 x z ∧ 0 < 4 * Cap 0 x z + Cap 4 x z ∧ 0 < Cap 1 x z + Cap 2 x z ∧ 0 < Cap 1 x z + Cap 3 x z ∧
      0 < 2 * Cap 1 x z + Cap 4 x z ∧ 0 < Cap 2 x z + Cap 3 x z ∧ 0 < 2 * Cap 2 x z + Cap 5 x z ∧ 0 < 3 * Cap 3 x z + Cap 5 x z ∧ 0 < Cap 0 x z + Cap 1 x z + Cap 5 x z :=
  PL.U3.lem_gadget

end

section
open PL.U3

/-- **Lemma 12.3.** The two equations in three unknowns have one solution with the given signs. -/
theorem lem_acnode (t₁ t₂ t₃ : ℝ) (h1 : 0 < t₁ ∧ t₁ < 1) (_h2 : 0 < t₂ ∧ t₂ < 1) (h3 : 0 < t₃ ∧ t₃ < 1) (w₁ w₂ : ℝ → ℝ → ℝ) (F1 : FF w₁) (F2 : FF w₂)
    (a1 : edgeH w₁ (sK 0) (sL 0) t₁ = 0) (a2 : edgeH w₁ (sK 1) (sL 1) t₂ = 0) (a3 : edgeH w₁ (sK 2) (sL 2) t₃ = 0)
    (a4 : edgeH w₁ (sK 3) (sL 3) (sT 3) = 0) (a5 : edgeH w₁ (sK 4) (sL 4) (sT 4) = 0) (p1 : 0 < w₁ (-3) 1) (p2 : 0 < w₁ 4 1)
    (b1 : edgeH w₂ (sK 0) (sL 0) t₁ = 0) (b2 : edgeH w₂ (sK 1) (sL 1) t₂ = 0) (b3 : edgeH w₂ (sK 2) (sL 2) t₃ = 0)
    (b4 : edgeH w₂ (sK 5) (sL 5) (sT 5) = 0) (b5 : edgeH w₂ (sK 6) (sL 6) (sT 6) = 0) (p3 : 0 < w₂ 4 1) :
    (t₁ = sT 0 ∧ t₂ = sT 1 ∧ t₃ = sT 2) ∧ (∃ k : ℝ, 0 < k ∧ ∀ x z, w₁ x z = k * Cap 4 x z) ∧ ∃ k : ℝ, 0 < k ∧ ∀ x z, w₂ x z = k * Cap 5 x z :=
  PL.U3.lem_acnode t₁ t₂ t₃ h1 _h2 h3 w₁ w₂ F1 F2 a1 a2 a3 a4 a5 p1 p2 b1 b2 b3 b4 b5 p3

end

section
open PT4.Red
open PT4.Arith
open PT4.Acn
open PT4.PapForm
open PL.U3

/-- **Lemma 12.5.** Each of the seven points of each copy gives a facet of `P(a,b)` with exactly five vertices. -/
theorem lem_five (a b : ℕ) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) (i : Fin a) (j : Fin b) (ν : Fin 7) :
    (∀ y, 0 ≤ edgeVal (kC i ν) (tt ν) (lC j ν) (fn (vec8 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) y))) ∧
    IsFacet P {y | edgeVal (kC i ν) (tt ν) (lC j ν) (fn (vec8 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) y)) = 0} ∧
    {y | edgeVal (kC i ν) (tt ν) (lC j ν) (fn (vec8 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) y)) = 0} =
      {.inl ((kC i ν : ℤ) : ZMod _), .inr (.inl ((lC j ν - 1 : ℤ) : ZMod _)), .inr (.inl ((lC j ν : ℤ) : ZMod _)), .inr (.inr (cpy i j (z1 ν))), .inr (.inr (cpy i j (z2 ν)))} ∧
    {y | edgeVal (kC i ν) (tt ν) (lC j ν) (fn (vec8 (nn (17 * a + 1) ∅) (mm (14 * b + 1)) (col (17 * a + 1) ∅) row (CCab a b) y)) = 0}.ncard = 5 :=
  PT4.PapForm.lemma_12_5_P a b hP.isModel i j ν

end

section
open PT4.Red
open PT4.Arith
open PT4.Acn
open PT4.PapForm
open PL.U3

/-- **Proposition 12.6.** The polytopes `P(a,b)` exist, are projectively unique, and are not pyramids. -/
theorem prop_acnunique (a b : ℕ) : (∃ P : NmP a b → Fin 4 → ℝ, IsPab a b P) ∧
    ∀ P : NmP a b → Fin 4 → ℝ, IsPab a b P → PU6.IsPolytope P ∧ PU6.ProjectivelyUnique P ∧ ¬ PT4FlagP.IsPyramid P :=
  ⟨(PL.U3.printed_Pab a b).1, fun P hP => ((PL.U3.printed_Pab a b).2 P hP).1⟩

end

section
open PT4.Red
open PT4.Arith
open PT4.Acn
open PT4.PapForm
open PL.U3

/-- **Proposition 12.7.** The number of vertices of `P(a,b)`, and the bound for `4 (f_0 + f_3) - f_03`. -/
theorem prop_acncount (a b : ℕ) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) :
    (Nat.card (NmP a b) = 6 * a * b + 102 * a + 84 * b + 1201 ∧ Function.Injective P) ∧
    (a * b : ℤ) - 102 * a - 84 * b - 1190 ≤
      4 * ((Nat.card (NmP a b) : ℤ) + Nat.card {Z : Set (NmP a b) // PT4Fin.IsFacet P Z}) - Nat.card {p : {Z : Set (NmP a b) // PT4Fin.IsFacet P Z} × NmP a b // p.2 ∈ p.1.1} :=
  ((PL.U3.printed_Pab a b).2 P hP).2

end

section
open MvPolynomial (eval)
open PL.F2 PL.U3
open PT4FlagP (FacetForms IsPyramid)
open PU6 (IsPolytope ProjectivelyUnique)
open PL.U1 (f0 f3 f03)

/-- **Proposition 12.8, the choice.** The facet forms, the five vertices and the tree of the normalized system exist. -/
theorem prop_cxdim_choice {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ} (hv : IsPolytope v) (hnp : ¬ IsPyramid v) :
    (∃ b a, FacetForms v b a) ∧ ∃ B T, IsNorm v B T :=
  ⟨exists_forms v, exists_norm v hv hnp⟩

end

section
open MvPolynomial (eval)
open PL.F2 PL.U3
open PT4FlagP (FacetForms IsPyramid)
open PU6 (IsPolytope ProjectivelyUnique)
open PL.U1 (f0 f3 f03)

/-- **Proposition 12.8 (a).** Near `p` there is no other real point of the solution set of the normalized system. -/
theorem prop_cxdim_real {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ} (hv : IsPolytope v) (hu : ProjectivelyUnique v)
    {b : PT4Fin.Fct v → ℝ} {a : PT4Fin.Fct v → Fin 4 → ℝ} (hf : FacetForms v b a) {B : Fin 5 → ι} {T : SimpleGraph (ι ⊕ PT4Fin.Fct v)} (hN : IsNorm v B T) :
    ∃ U : Set (Vars v → ℝ), IsOpen U ∧ base v b a ∈ U ∧ ∀ z ∈ U, (∀ k, eval (toC z) (sys v b a B T k) = 0) → z = base v b a :=
  one_real_point hv hu hf hN

end

section
open MvPolynomial (eval)
open PL.F2 PL.U3
open PT4FlagP (FacetForms IsPyramid)
open PU6 (IsPolytope ProjectivelyUnique)
open PL.U1 (f0 f3 f03)

/-- **Proposition 12.8 (b).** The solution set of the normalized system contains `p`, and its dimension at `p` is at least `4 (f_0 + f_3) - f_03 - 24`. -/
theorem prop_cxdim_dim {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ}
    {b : PT4Fin.Fct v → ℝ} {a : PT4Fin.Fct v → Fin 4 → ℝ} (hf : FacetForms v b a) {B : Fin 5 → ι} {T : SimpleGraph (ι ⊕ PT4Fin.Fct v)} (hN : IsNorm v B T) :
    (∀ k, eval (toC (base v b a)) (sys v b a B T k) = 0) ∧
    ∀ n : ℕ, (n : ℤ) ≤ 4 * ((f0 v : ℤ) + f3 v) - f03 v - 24 → (n : WithBot ℕ∞) ≤ LocDim (Ideal.span (Set.range (sys v b a B T))) (toC (base v b a)) :=
  ⟨sys_zero hf, fun n hn => dim_bound hf hN n (by unfold f0 f3 f03 at hn; push_cast at hn ⊢; omega)⟩

end

section
open PT4.Red
open PT4.Arith
open PT4.Acn
open PT4.PapForm
open MvPolynomial (eval)
open PL.F2 PL.U3
open PT4FlagP (FacetForms IsPyramid)
open PU6 (IsPolytope ProjectivelyUnique)
open PL.U1 (f0 f3 f03)

/-- **Proposition 12.8 (c).** For `P(t,t)` the dimension at `p` is at least `t^2 - 186 t - 1214`, and for each `c < 1/6` it is at least `c N` for all large `t`. -/
theorem prop_cxdim_rate :
    (∀ (t : ℕ) (P : NmP t t → Fin 4 → ℝ), IsPab t t P → Nat.card (NmP t t) = 6 * t ^ 2 + 186 * t + 1201 ∧
      ∀ b a, FacetForms P b a → ∀ B T, IsNorm P B T → ∀ n : ℕ, (n : ℤ) ≤ (t : ℤ) ^ 2 - 186 * t - 1214 →
        (n : WithBot ℕ∞) ≤ LocDim (Ideal.span (Set.range (sys P b a B T))) (toC (base P b a))) ∧
    ∀ c : ℝ, c < 1 / 6 → ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ P : NmP t t → Fin 4 → ℝ, IsPab t t P → ∀ b a, FacetForms P b a → ∀ B T, IsNorm P B T →
      ∃ n : ℕ, c * Nat.card (NmP t t) ≤ n ∧ (n : WithBot ℕ∞) ≤ LocDim (Ideal.span (Set.range (sys P b a B T))) (toC (base P b a)) :=
  ⟨fun t P hP => ⟨((gap t).2 P hP).1, fun b a hf B T hN => (((gap t).2 P hP).2.2.2 b a hf B T hN).2.2.1⟩, ratio⟩

end

section
open MvPolynomial (eval)
open PL.F2 PL.U3
open PT4FlagP (FacetForms IsPyramid)
open PU6 (IsPolytope ProjectivelyUnique)
open PL.U1 (f0 f3 f03)

/-- **Proposition 12.9 (a).** If the slack ideal of a projectively unique 4-polytope that is not a pyramid is toric, then the polytope satisfies the flag number inequality. -/
theorem prop_slack_toric {ι : Type} [Fintype ι] {v : ι → Fin 4 → ℝ} (hv : IsPolytope v) (hu : ProjectivelyUnique v)
    (hnp : ¬ IsPyramid v) (hT : IsToric (slackIdeal v)) : 4 * (f0 v + f3 v) ≤ f03 v + 24 :=
  by unfold f0 f3 f03; rw [Nat.card_eq_fintype_card (α := ι)]; exact flag_of_toric v hv hu hnp hT

end

section
open PT4.Red
open PT4.Arith
open PT4.Acn
open PT4.PapForm
open MvPolynomial (eval)
open PL.F2 PL.U3
open PT4FlagP (FacetForms IsPyramid)
open PU6 (IsPolytope ProjectivelyUnique)
open PL.U1 (f0 f3 f03)

/-- **Proposition 12.9 (b).** For `t ≥ 193` the slack ideal of `P(t,t)` is not toric. -/
theorem prop_slack_not (t : ℕ) (ht : 193 ≤ t) (P : NmP t t → Fin 4 → ℝ) (hP : IsPab t t P) : ¬ IsToric (slackIdeal P) :=
  slack_not_toric t ht P hP

end

end UniquePolytopes
