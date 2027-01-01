/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Classes.Planar

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

- (R1) Host. The host: columns = integers 0..N1+100 and a finite set X of further numbers, rows = integers 0..M1+100, caps C0 (rows, columns, three level caps) and caps C1 of the system.
- (R2) System with exactly k solutions, all in one order. alpha = 7/17, beta = 14/19 are the two roots of 323u^2-371u+98. Names t_0..t_(k-2), each in {alpha, beta}; a column P_j-20+(2t_j-t_(j+1)) with 0 < 2t_j-t_(j+1) < 1 is there for each j, and this excludes only (t_j,t_(j+1)) = (beta,alpha). So the solutions are alpha^i beta^(k-1-i), i = 0..k-1: exactly k. Every further column is in the same open unit interval for all k solutions.
- (R3) Codes. A column x has the code xi(x) = 2x at an integer and 2p+1 in the interval (p,p+1). The code of the column number t is the same for all k solutions, and the signs of all caps are read from codes.
- (R4) Equal lattices. Used instead: let two capped sums have the same numbers of columns and rows and the same signs of all caps at all cells, and let no two caps be negative at two cells that are equal or neighbours in one row or column. Then each supporting form of the first has a supporting form of the second with the same zero set. Proof by the pointed cone of the forms, no list of facets.
- (R5) Condition of (R4) for the host: two holes of C0 that are neighbours belong to one cap, except X(i),X(i+1) and D(i),X(i) at integer columns that have no further column between them. All further columns are at places 3 or 7 mod 12.
- (R6) Rigidity. Each realization has planar columns a_t with the integer columns at (k,k^2). The caps of the system give: the column of the name j is (P_j+t,(P_j+t)^2) with 323t^2-371t+98 = 0, its copies are the shifted points, and the columns of (R2) are the points of the numbers of (R2). So a is one of the k solutions, and the realization is projectively equivalent to that model.
- (R7) Two models with different i are not equivalent: a linear isomorphism that carries the vertex vectors to multiples fixes the sides of the integer rows 0..3 and of the integer columns 0..3 up to factors, so it is a multiple of the identity, and then all columns agree.
- (R8) End theorem: k >= 1, N arbitrary, k polytopes on one vertex set, all isomorphic by the identity, pairwise not projectively equivalent by the identity, and every realization is projectively equivalent to one of them.

(H1) Host. Columns: the integers 0..N1+100 and a finite set X of non-integers in (0,N1), in increasing order; rows: the integers 0..M1+100. C0 are the host caps, C1 the caps of the system. `Sys0` is ArithSys without (I4): (I1) C1 > 0 where x >= N1 or z >= M1; (I2hole) each cap of C1 has a hole cell in the box; (I2) a hole cell of one cap is a positive cell of each other cap; (I3) a quadratic form that is 0 on the rim cells of a cap is a multiple of the cap.
(H2) The system. K = k-1. alpha = 7/17 and beta = 14/19 are the roots of 323u^2 - 371u + 98. For s in N: t_j = alpha for j < s, t_j = beta for j >= s. P_j = 27 + 36j. Further columns: P_j + t_j + {0, 4, 12, 28} (j < K) and P_j - 20 + (2t_j - t_(j+1)) (j+1 < K); 2t_j - t_(j+1) is 7/17, 28/323 or 14/19, so it is in (0,1). For each j: one S cap 323u^2 - 371u + 98 + v(v-51) (u = x - P_j, v = z - Q_j, Q_j = 100j + 10) and the chord caps a1, a2, a3 (home), b1, b2 (+12), d1, d2 (+28), and e1, e2 (relation, j+1 < K), each in its own centre row Q_j + 52 + 4i. N1 = 36K + 100 + N, M1 = 100K + 100. A chord cap [x1,x2|x3,x4] (x1 < x3 < x4 < x2, x1 + x2 = x3 + x4, 2(x4 - x3) <= x2 - x1) is (x-x1)(x-x2)/((x3-x1)(x2-x3)) + (z-T)^2: in the row T it is 0 at x1, x2; in the rows T-1, T+1 it is a positive multiple of (x-x3)(x-x4); elsewhere it is > 0. The S cap is (v-2)(v-49), (v-1)(v-50), (v-24)(v-27) at u = 0, 1, 2, v(v-51) at u = t_j, and > 0 at all other columns. So (I1), (I2hole), (I2) hold (hole rows of different caps are two apart), and (I3) holds by four rim cells (sc_I3, ch_I3).
(H3) Codes. xi(x) = 2x at an integer, 2[x]+1 otherwise. vl(2m) = m, vl(2m+1) = m + fr(m) is strictly increasing and xi(vl y) = y. The codes of the columns are {2m : m <= N1+100} and {2p+1 : p a place}; xi(column t) is the increasing enumeration of this set, so it is the same for all s (cd_eq). The signs of C0 at a cell depend only on the code and the row (c0_same); those of C1 are the predicates HhK, RrK of the codes (code).
(H4) Lattice lemma. Let two capped sums have the same numbers of columns and rows, increasing columns and rows, and the same signs of all caps at all cells. In each of them let a hole cell of one cap be a positive cell of each other cap, let no two caps be negative at two cells that are neighbours in one row or one column, and let no hole meet the first or last row or column. A form >= 0 on all vectors is a positive multiple of the evaluation at a point (p,q) of A x B with all caps >= 0 (A, B the polygons of the points (x,x^2), (z,z^2)). By the cone induction it is enough to treat the forms whose zeros span a hyperplane. (a) Two caps are never both negative at one point of A x B: a cap is at least the mean of its values at the four corners of the grid rectangle, so both caps would have hole cells at opposite corners, and the mean is affine in the two coordinates of the rectangle (W00 + W11 = W10 + W01), so one cap is negative only below the diagonal and the other only above it. (b) If p or q is inside its polygon, or both are inside sides, there are two free directions, and by (a) one of them keeps all zeros. (c) So p, q are vertices (a cell), or one is a vertex and the other is inside a side: then one cap changes sign along a grid edge, from a hole cell to a positive cell, and all other caps are > 0 there. So the zero set is read from the signs at the cells, and the other sum has a point with the same zero set.
(H5) Hypotheses of the lattice lemma. Neighbouring columns have codes y < y' <= 2[y/2] + 2, because each integer is a column. A cap of C1 and a cap of C0: the holes of C0 have y > 2N1 or z > M1 (hol_out), and a neighbour of a hole of C1 has y <= 2N1, z <= M1. Two caps of C1: hole rows two apart (far). First and last rows and columns: bord, far.
The faces of Q_s are the zero sets of the linear forms that are >= 0 on the vertex vectors (face_iff: the vector of a vertex is hgt > 0 times (1, vertex) after one linear map). With (H4) and (H5) the identity of the vertex set is an isomorphism of the face lattices of Q_s and Q_s'.
(H7) Realizations. Let w realize the lattice of Q_s. The reduction theorem gives planar columns a, rows b and a linear map with F(t,r) = k T(a_t, b_r) o Phi for the facet forms of the valid cells. Affine maps of the two planes put the integer columns and the rows at (m, m^2) (the completion argument, now with a property R of a in place of one fixed solution). The cap conditions of C1 hold for the new a. If a is the list of the columns of a system s', then the cells and the incidences of s and s' are the same (equal signs), and the second half of projUnique gives a projective equivalence of Q_s' and w with the names.
(H8) Planar rigidity. Write A(y) for the point of the column with the code y. A(2m) = (m, m^2). A chord cap gives a form f(A) + g(row) that is 0 at its four rim cells and not 0 at a further valid cell of its centre row; so f is not constant and A(y2) - A(y1) is parallel to A(y4) - A(y3) (cross). The three home caps give A(2P+1) = (u, u^2) and A(2P+9) = ((u+4), (u+4)^2) (home); the S cap is a non-zero multiple of its equation, so u - P is alpha or beta; the copy caps give the points of u+12, u+28 (copy); the relation caps give A(2(P-20)+1) = pt(P - 20 + 2t_j - t_(j+1)) (relat). If (t_j, t_(j+1)) = (beta, alpha), this is pt(P - 20 + 343/323), and the line through pt(P-20) and this point has pt(P-21) and pt(P-19) on different sides; but the columns 2(P-20), 2(P-20)+1 are neighbours in the polygon, so this line is a side line. So the list t is alpha^s' beta^(K-s') (word), and a is the list of the columns of the system s'.
A projective equivalence with the names gives a linear map Phi of R^5 and factors l > 0 with Phi(vector) = l vector'. The sides of the rows 0..3 are the same vectors u_0..u_3 in both models and u_3 - 3u_2 + 3u_1 - u_0 = 0; so Phi = mu on u_0, u_1, u_2. The columns 0..4 are integers in both models (small_col), so Phi = nu on the sides of the columns 0..3, and mu = nu because of e_0 = (u_2 - 2u_1 + u_0)/2. So Phi = mu on all vectors (p, -q, 1, 0, 0); then each column side is mapped to mu times itself, and by induction from the column 0 all columns agree. For s < s' <= K the column of the name s is P_s + beta in Q_s and P_s + alpha in Q_s'. V = columns + rows + caps; card V > N because there are more than N1 > N columns. Q_i = Q_s for s = i, i < k. Existence of the class j: (H7), (H8). Only one j: two equivalent Q_j, Q_j' would be equivalent with each other (proj_two), against (H9).

K = k - 1. The systems s = 0, .., K have the same places and the same signs, so and the lattice lemma the polytopes Q_s have one face lattice.

Notes on the statements. `PU6.IsPolytope`: the points are the vertices of a full-dimensional convex polytope in R^4, no repetition. `PU6.IsCombIso`: the bijection carries faces to faces in both directions. `PU6.IsProjIso`: an invertible linear map of R x R^4 carries (1, v_i) to a positive multiple of (1, w_(sigma i)) for each i. So "class" means class of realizations with named vertices up to projective transformations that are admissible for the polytope. The set V and the k polytopes depend on k and N only. N < card V for every N gives infinitely many combinatorial types for each k.

=== STATEMENTS
The facts of this file are auxiliary; the Lean statements say what they are.
-/

/-! # Classes

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module PT4.Red PT4.Arith

namespace PT4.Cls

section

variable {ι : Type} {N1 M1 c : ℕ} {X : Finset ℝ} {C : ι → Ell}

theorem okc_iff (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) : okc N1 M1 X.card X C t r ↔ ok N1 M1 X C t r := forall_congr' fun κ => by rw [EE_cap]; exact Iff.rfl

theorem rim_okc (hA : Sys0 N1 M1 X C) (h : X.card = c) (i : ι) (t : ZMod (N1 + c + 100 + 1)) (r : ZMod (mm M1)) (e : (C i).F (col N1 X t.val) (r.val : ℝ) = 0) : okc N1 M1 c X C t r := by
  subst h
  exact (okc_iff t r).2 (rim_ok hA (.inl i) t r e)

theorem row_c (hA : Sys0 N1 M1 X C) (h : X.card = c) (r : ZMod (mm M1)) (a b : ZMod (N1 + c + 100 + 1)) : ∃ t, okc N1 M1 c X C t r ∧ t ≠ a ∧ t ≠ b := by
  subst h
  obtain ⟨t, o, h1, h2⟩ := row_free hA r a b
  exact ⟨t, (okc_iff t r).2 o, h1, h2⟩

end

/-! ## 2. The rigidity in the plane -/
theorem rigid (K N s : ℕ) (a : ZMod (36 * K + 100 + N + (SS K).card + 100 + 1) → ℝ × ℝ) (pa : Poly a) (ha : ∀ t, ∀ k : ℕ, col (36 * K + 100 + N) (XS (SS K) (frs s)) t.val = k → a t = pt (k : ℝ))
    (hc : ∀ i : Ic K, ∃ f g : Fin 3 → ℝ, ∀ t r, okc (36 * K + 100 + N) (100 * K + 100) (SS K).card (XS (SS K) (frs s)) (CC K s) t r → 0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) ∧
      (PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) = 0 ↔ (CC K s i).F (col (36 * K + 100 + N) (XS (SS K) (frs s)) t.val) (r.val : ℝ) = 0)) :
    ∃ s' : ℕ, s' ≤ K ∧ ∀ t, a t = pt (col (36 * K + 100 + N) (XS (SS K) (frs s')) t.val) := by
  have hX : (XS (SS K) (frs s)).card = (SS K).card := card_XS (fr_ok s) _
  have hlt : ∀ p ∈ SS K, p < 36 * K + 100 + N := SS_lt
  have hg := good_XS (fr_ok s) hlt
  have co := code K N s
  have S0 := sys K N s
  have nneq : nn (36 * K + 100 + N) (XS (SS K) (frs s)) = 36 * K + 100 + N + (SS K).card + 100 + 1 := by simp only [nn, hX]
  have cc := fun (t : ZMod (36 * K + 100 + N + (SS K).card + 100 + 1)) => col_code (fr_ok s) hlt (t := t.val) (by rw [nneq]; exact ZMod.val_lt t)
  have tau : ∀ y, Cd (36 * K + 100 + N) (SS K) y → ∃ t : ZMod (36 * K + 100 + N + (SS K).card + 100 + 1), xi (col (36 * K + 100 + N) (XS (SS K) (frs s)) t.val) = y ∧ col (36 * K + 100 + N) (XS (SS K) (frs s)) t.val = vl (frs s) y := by
    intro y hy
    obtain ⟨t, h1, h2, h3⟩ := code_surj (fr_ok s) hlt hy
    rw [nneq] at h1
    have v : ((t : ℕ) : ZMod (36 * K + 100 + N + (SS K).card + 100 + 1)).val = t := ZMod.val_cast_of_lt h1
    exact ⟨(t : ZMod _), by rw [v]; exact ⟨h3, h2⟩⟩
  choose! τ hτ using tau
  have mono : ∀ t t' : ZMod (36 * K + 100 + N + (SS K).card + 100 + 1), t.val < t'.val → xi (col (36 * K + 100 + N) (XS (SS K) (frs s)) t.val) < xi (col (36 * K + 100 + N) (XS (SS K) (frs s)) t'.val) :=
    fun t t' q => code_lt (fr_ok s) hlt q (by rw [nneq]; exact ZMod.val_lt t')
  have inj : ∀ (t : ZMod (36 * K + 100 + N + (SS K).card + 100 + 1)) (y : ℤ), Cd (36 * K + 100 + N) (SS K) y → xi (col (36 * K + 100 + N) (XS (SS K) (frs s)) t.val) = y → t = τ y := by
    intro t y hy e
    apply ZMod.val_injective
    rcases Nat.lt_trichotomy t.val (τ y).val with q | q | q
    · have := mono _ _ q; rw [e, (hτ y hy).1] at this; exact absurd this (lt_irrefl _)
    · exact q
    · have := mono _ _ q; rw [e, (hτ y hy).1] at this; exact absurd this (lt_irrefl _)
  have ne : ∀ y y', Cd (36 * K + 100 + N) (SS K) y → Cd (36 * K + 100 + N) (SS K) y' → y ≠ y' → τ y ≠ τ y' := by
    intro y y' h h' q e
    apply q
    rw [← (hτ y h).1, ← (hτ y' h').1, e]
  have ev : ∀ m : ℕ, m ≤ 36 * K + 100 + N + 100 → a (τ (2 * m)) = pt m := by
    intro m hm
    refine ha _ m ?_
    rw [(hτ (2 * m) (Or.inl ⟨m, hm, rfl⟩)).2, vl_even]; simp
  -- the caps in codes
  have rval : ∀ z : ℕ, z < mm (100 * K + 100) → ((z : ℕ) : ZMod (mm (100 * K + 100))).val = z := fun z hz => ZMod.val_cast_of_lt hz
  have V0 : ∀ (i : Ic K) (f g : Fin 3 → ℝ), (∀ t r, okc (36 * K + 100 + N) (100 * K + 100) (SS K).card (XS (SS K) (frs s)) (CC K s) t r → 0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) ∧
      (PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) = 0 ↔ (CC K s i).F (col (36 * K + 100 + N) (XS (SS K) (frs s)) t.val) (r.val : ℝ) = 0)) →
      ∀ y, Cd (36 * K + 100 + N) (SS K) y → ∀ z : ℕ, z < mm (100 * K + 100) → RrK K i y z → PT4.Arith.aff f (a (τ y)) + PT4.Arith.aff g (pt (z : ℝ)) = 0 := by
    intro i f g hfg y hy z hz hR
    have F0 : (CC K s i).F (col (36 * K + 100 + N) (XS (SS K) (frs s)) (τ y).val) (((z : ℕ) : ZMod (mm (100 * K + 100))).val : ℝ) = 0 := by
      rw [rval z hz, (hτ y hy).2]; exact (co.zero i y hy z).2 hR
    have q := (hfg (τ y) (z : ZMod (mm (100 * K + 100))) (rim_okc S0 hX i _ _ F0)).2.2 F0
    rwa [rval z hz] at q
  have V1 : ∀ (i : Ic K) (f g : Fin 3 → ℝ), (∀ t r, okc (36 * K + 100 + N) (100 * K + 100) (SS K).card (XS (SS K) (frs s)) (CC K s) t r → 0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) ∧
      (PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) = 0 ↔ (CC K s i).F (col (36 * K + 100 + N) (XS (SS K) (frs s)) t.val) (r.val : ℝ) = 0)) →
      ∀ z : ℕ, z < mm (100 * K + 100) → ∀ y1 y2 : ℤ, (∀ y, RrK K i y z → y = y1 ∨ y = y2) → ∃ t, PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (z : ℝ)) ≠ 0 := by
    intro i f g hfg z hz y1 y2 hy
    obtain ⟨t, o, n1, n2⟩ := row_c S0 hX (z : ZMod (mm (100 * K + 100))) (τ y1) (τ y2)
    refine ⟨t, fun e => ?_⟩
    have F0 := (hfg t _ o).2.1 (by rw [rval z hz]; exact e)
    rw [rval z hz, (cc t).1] at F0
    have R := (co.zero i _ (cc t).2 z).1 F0
    rcases hy _ R with q | q
    · exact n1 (inj t y1 (q ▸ (cc t).2) q)
    · exact n2 (inj t y2 (q ▸ (cc t).2) q)
  have up : ∀ (i : Ic K) (o : ℤ), (o = i.1.2.o1 ∨ o = i.1.2.o2 ∨ o = i.1.2.o3 ∨ o = i.1.2.o4) → Cd (36 * K + 100 + N) (SS K) (2 * pj i.1.1 + o) := by
    intro i o ho
    rcases cod N i o ho with ⟨m, h1, h2⟩ | h
    · exact Or.inl ⟨m, by omega, h2⟩
    · exact Or.inr h
  have P : Pcd K N (fun y => a (τ y)) := by
    refine ⟨ev, ?_, ?_, ?_⟩
    · -- chord caps
      intro i hi
      obtain ⟨f, g, hfg⟩ := hc i
      have hj := i.1.1.2
      have n := Kd.nr_bd hi
      obtain ⟨T, hT⟩ : ∃ T : ℕ, (T : ℤ) = tj i.1.1 i.1.2 := ⟨(tj i.1.1 i.1.2).toNat, by unfold tj qj; omega⟩
      have hT' : T + 1 < mm (100 * K + 100) := by unfold tj qj at hT; simp only [mm]; omega
      have R0 : ∀ y : ℤ, (RrK K i y (T : ℕ) ↔ y = 2 * pj i.1.1 + i.1.2.o1 ∨ y = 2 * pj i.1.1 + i.1.2.o2) := by
        intro y; unfold RrK; rw [ite_eq_right hi]; unfold CR; omega
      have R1 : ∀ y : ℤ, (RrK K i y (T + 1 : ℕ) ↔ y = 2 * pj i.1.1 + i.1.2.o3 ∨ y = 2 * pj i.1.1 + i.1.2.o4) := by
        intro y; unfold RrK; rw [ite_eq_right hi]; unfold CR; push_cast; omega
      obtain ⟨t0, h0⟩ := V1 i f g hfg T (by omega) _ _ (fun y h => (R0 y).1 h)
      exact cross (V0 i f g hfg _ (up i _ (Or.inl rfl)) T (by omega) ((R0 _).2 (Or.inl rfl))) (V0 i f g hfg _ (up i _ (Or.inr (Or.inl rfl))) T (by omega) ((R0 _).2 (Or.inr rfl)))
        (V0 i f g hfg _ (up i _ (Or.inr (Or.inr (Or.inl rfl)))) (T + 1) hT' ((R1 _).2 (Or.inl rfl))) (V0 i f g hfg _ (up i _ (Or.inr (Or.inr (Or.inr rfl)))) (T + 1) hT' ((R1 _).2 (Or.inr rfl))) h0
    · -- the S cap
      intro j hj x hx
      obtain ⟨f, g, hfg⟩ := hc ⟨(⟨j, hj⟩, .s), fun q => q.elim⟩
      have Rs : ∀ y z : ℤ, RrK K ⟨(⟨j, hj⟩, .s), fun q => q.elim⟩ y z ↔ SR (pj j) (qj j) y z := by intro y z; unfold RrK; rw [ite_eq_left rfl]
      have val : ∀ m v : ℕ, m ≤ 2 → v ≤ 51 → SR (pj j) (qj j) (2 * ((27 + 36 * j + m : ℕ) : ℤ)) ((10 + 100 * j + v : ℕ) : ℤ) → f 0 + f 1 * ((pj j : ℝ) + m) + f 2 * ((pj j : ℝ) + m) ^ 2 + (g 0 + g 1 * ((qj j : ℝ) + v) + g 2 * ((qj j : ℝ) + v) ^ 2) = 0 := by
        intro m v hm hv q
        have := V0 _ f g hfg (2 * ((27 + 36 * j + m : ℕ) : ℤ)) (Or.inl ⟨_, by omega, rfl⟩) (10 + 100 * j + v) (by simp only [mm]; omega) ((Rs _ _).2 q)
        rw [ev _ (by omega)] at this
        simp only [PT4.Arith.aff, pt] at this
        unfold pj qj; push_cast at this ⊢; linarith
      have L := sc_I3 (P := (pj j : ℝ)) (Q := (qj j : ℝ)) ![f 0 + g 0, f 1, f 2, g 1, g 2]
        (by have := val 0 2 (by omega) (by omega) (by unfold SR pj qj; omega); simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast at this; linarith)
        (by have := val 0 49 (by omega) (by omega) (by unfold SR pj qj; omega); simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast at this; linarith)
        (by have := val 1 1 (by omega) (by omega) (by unfold SR pj qj; omega); simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast at this; linarith)
        (by have := val 2 24 (by omega) (by omega) (by unfold SR pj qj; omega); simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast at this; linarith)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at L
      have g2 : g 2 ≠ 0 := by
        intro e
        obtain ⟨t0, h0⟩ := V1 _ f g hfg (10 + 100 * j + 2) (by simp only [mm]; omega) (2 * pj j) (2 * pj j) (fun y h => by have := (Rs _ _).1 h; unfold SR qj at this; push_cast at this; omega)
        rw [e] at L
        have l0 := L 0 0; have l1 := L 1 0; have l2 := L (-1) 0; have l3 := L 0 1
        apply h0
        simp only [PT4.Arith.aff]
        have e1 : f 1 = 0 := by linarith
        have e2 : f 2 = 0 := by linarith
        have e3 : g 1 = 0 := by linarith
        rw [e1, e2, e3, e]; linarith
      have hP : 2 * pj j + 1 = 2 * ((27 + 36 * j : ℕ) : ℤ) + 1 := by unfold pj; push_cast; ring
      have r0 := V0 _ f g hfg (2 * pj j + 1) (Or.inr ⟨27 + 36 * j, mem_SS.2 ⟨j, hj, by omega⟩, hP⟩) (10 + 100 * j) (by simp only [mm]; omega) ((Rs _ _).2 (by unfold SR qj; push_cast; omega))
      have hx' : a (τ (2 * pj j + 1)) = pt (pj j + x) := hx
      rw [hx'] at r0
      simp only [PT4.Arith.aff, pt] at r0
      have l := L (pj j + x) (qj j)
      rw [scap_F] at l
      have e : g 2 * (323 * x ^ 2 - 371 * x + 98) = 0 := by
        have q : ((10 + 100 * j : ℕ) : ℝ) = (qj j : ℝ) := by unfold qj; push_cast; ring
        rw [q] at r0
        linear_combination r0 - l
      exact (mul_eq_zero.1 e).resolve_left g2
    · -- the order
      intro p hp
      have pl := hlt p hp
      obtain ⟨j, hj, hp'⟩ := mem_SS.1 hp
      have c0 : Cd (36 * K + 100 + N) (SS K) (2 * (p : ℤ)) := Or.inl ⟨p, by omega, rfl⟩
      have c1 : Cd (36 * K + 100 + N) (SS K) (2 * (p : ℤ) + 1) := Or.inr ⟨p, hp, rfl⟩
      have c2 : Cd (36 * K + 100 + N) (SS K) (2 * (p : ℤ) + 2) := Or.inl ⟨p + 1, by omega, by push_cast; ring⟩
      have c3 : Cd (36 * K + 100 + N) (SS K) (2 * (p : ℤ) - 2) := Or.inl ⟨p - 1, by omega, by omega⟩
      have back : ∀ y y', Cd (36 * K + 100 + N) (SS K) y → Cd (36 * K + 100 + N) (SS K) y' → y < y' → (τ y).val < (τ y').val := by
        intro y y' h h' q
        by_contra k
        rcases Nat.lt_or_eq_of_le (not_lt.1 k) with k | k
        · have := mono _ _ k; rw [(hτ y h).1, (hτ y' h').1] at this; omega
        · exact ne y' y h' h (by omega) (ZMod.val_injective _ k)
      have b1 := back _ _ c0 c1 (by omega)
      have b2 := back _ _ c1 c2 (by omega)
      have b3 := ZMod.val_lt (τ (2 * (p : ℤ) + 2))
      have succ : τ (2 * (p : ℤ) + 1) = τ (2 * (p : ℤ)) + 1 := by
        have vs : (τ (2 * (p : ℤ)) + 1).val = (τ (2 * (p : ℤ))).val + 1 := by rw [puValSucc (by omega), ite_eq_left (by omega)]
        apply ZMod.val_injective
        rw [vs]
        by_contra k
        have k' : (τ (2 * (p : ℤ)) + 1).val < (τ (2 * (p : ℤ) + 1)).val := by omega
        have m1 := mono _ _ k'
        have m0 := mono (τ (2 * (p : ℤ))) (τ (2 * (p : ℤ)) + 1) (by omega)
        rw [(hτ _ c1).1] at m1
        rw [(hτ _ c0).1] at m0
        omega
      obtain ⟨u, v, w, h⟩ := pa (τ (2 * (p : ℤ)))
      refine ⟨u, v, w, (h _).2.2 (Or.inl rfl), (h _).2.2 (Or.inr succ), ?_, ?_⟩
      · refine lt_of_le_of_ne (h _).1 (fun q => ?_)
        rcases (h _).2.1 q.symm with q | q
        · exact ne _ _ c3 c0 (by omega) q
        · exact ne _ _ c3 c1 (by omega) (q.trans succ.symm)
      · refine lt_of_le_of_ne (h _).1 (fun q => ?_)
        rcases (h _).2.1 q.symm with q | q
        · exact ne _ _ c2 c0 (by omega) q
        · exact ne _ _ c2 c1 (by omega) (q.trans succ.symm)
  obtain ⟨s', hs', sol⟩ := P.solve
  refine ⟨s', hs', fun t => ?_⟩
  have e := cd_eq (fr_ok s) (fr_ok s') hlt (t := t.val) (ZMod.val_lt t)
  have cc' := (col_code (fr_ok s') hlt (t := t.val) (by simp only [nn, card_XS (fr_ok s')]; exact ZMod.val_lt t)).1
  have tt := inj t _ (cc t).2 rfl
  rw [cc', ← e]
  rcases (cc t).2 with ⟨m, h1, h2⟩ | ⟨p, hp, h2⟩
  · rw [h2] at tt ⊢; rw [tt, vl_even, ev m h1]; simp
  · rw [h2] at tt ⊢; rw [tt]; exact sol p hp

/-- the polytope of the solution s -/
noncomputable def QQ (K N s : ℕ) : VV (Ic K) (36 * K + 100 + N) (100 * K + 100) (SS K).card → Fin 4 → ℝ :=
  Qc (36 * K + 100 + N) (100 * K + 100) (SS K).card (XS (SS K) (frs s)) (CC K s) (card_XS (fr_ok s) _)

theorem same_K (K N s s' : ℕ) : Same (36 * K + 100 + N + (SS K).card + 100 + 1) (mm (100 * K + 100)) (col (36 * K + 100 + N) (XS (SS K) (frs s))) (fun k => (k : ℝ)) (col (36 * K + 100 + N) (XS (SS K) (frs s'))) (fun k => (k : ℝ))
    (EE (36 * K + 100 + N) (100 * K + 100) (SS K).card (XS (SS K) (frs s)) (CC K s)) (EE (36 * K + 100 + N) (100 * K + 100) (SS K).card (XS (SS K) (frs s')) (CC K s')) :=
  same_of (M1 := 100 * K + 100) (fr_ok s) (fr_ok s') (SS_lt (K := K) (N := N)) (code K N s) (code K N s') (card_XS (fr_ok s) _) (card_XS (fr_ok s') _)

theorem grid_K (K N s : ℕ) : Grid (36 * K + 100 + N + (SS K).card + 100 + 1) (mm (100 * K + 100)) (col (36 * K + 100 + N) (XS (SS K) (frs s))) (fun k => (k : ℝ))
    (EE (36 * K + 100 + N) (100 * K + 100) (SS K).card (XS (SS K) (frs s)) (CC K s)) :=
  grid_of (fr_ok s) (SS_lt (K := K) (N := N)) SS_od (sys K N s) (code K N s) (far K N) (card_XS (fr_ok s) _)

theorem QQ_poly (K N s : ℕ) : PU6.IsPolytope (QQ K N s) := poly_c (sys K N s) _

theorem QQ_comb (K N s s' : ℕ) : PU6.IsCombIso (QQ K N s) (QQ K N s') (Equiv.refl _) :=
  comb (sys K N s) (sys K N s') _ _ (grid_K K N s) (grid_K K N s') (same_K K N s s')

theorem QQ_real (K N : ℕ) {s : ℕ} (hs : s ≤ K) {κ : Type} [Fintype κ] (w : κ → Fin 4 → ℝ) (σ : VV (Ic K) (36 * K + 100 + N) (100 * K + 100) (SS K).card ≃ κ) (hσ : PU6.IsCombIso (QQ K N s) w σ) :
    ∃ s' : ℕ, s' ≤ K ∧ PU6.IsProjIso (QQ K N s') w σ := by
  obtain ⟨s', h⟩ := realize (J := Fin (K + 1)) (fun s => XS (SS K) (frs s)) (fun s => CC K s) (fun s => sys K N s) (fun s => card_XS (fr_ok s) _) (fun s s' => same_K K N s s') ⟨s, by omega⟩
    (fun a pa ha hc => by
      obtain ⟨s', h1, h2⟩ := rigid K N s a pa ha hc
      exact ⟨⟨s', by omega⟩, h2⟩) w σ hσ
  exact ⟨s', by omega, h⟩

end PT4.Cls
