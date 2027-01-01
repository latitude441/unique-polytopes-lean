/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NumberFields.Exist
public import Library.NumberFields.Unique
public import Library.FlagCounterexample.Layout

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 12.5 and Lemma 8.1 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization", in the form that the proof of Proposition 12.6 uses. The file treats a general system of caps with special points; the grid has only integer columns.

Objects. The columns are 0, 1, .., n - 1 with n = N1 + 101 and the rows are 0, 1, .., m - 1 with m = M1 + 101, both in cyclic order. The caps are a family C_i, which satisfies the system conditions of the file on the layout (with no additional columns), and the fixed caps C0. A set K of indices i is given: these C_i are known from their rim cells. A cell is open if no cap is negative there. For e in R^5 the value of e at the point (x, x'; z, z') of R^2 x R^2 is e_0 + e_1 x + e_2 x' + e_3 z + e_4 z'; the cell (t, r) is the point (t, t^2; r, r^2).
The vertices are the sides v_i of the column polygon, the sides u_j of the row polygon, and all caps. The vector of v_i has the value (t - i)(t - i - 1) at (t, r) for i < n - 1, and t(n - 1 - t) for i = n - 1. The vectors of the u_j are similar with r. The vector of a cap is the vector of its coefficients. A vertex is incident to the cell (t, r) if it is v_i with t = i or t = i + 1, or u_j with r = j or r = j + 1, or a cap with the rim cell (t, r). The height hgt(e) is the sum of the values of e at all open cells. pol(v) in R^4 consists of the coordinates 1, 2, 3, 4 of vec(v), divided by hgt(vec(v)).
For special points a family of data is given: x_s real, natural numbers k_s, r_s, and two caps c1_s, c2_s of the first kind. The special point is the point with the first coordinate x_s on the side from (k_s, k_s^2) to (k_s + 1, (k_s + 1)^2), together with (r_s, r_s^2). The conditions on the special points are: 1 <= k_s, k_s + 1 < N1, 1 <= r_s < M1, k_s < x_s < k_s + 1; all C_i are >= 0 at the special point, and exactly the caps c1_s and c2_s are 0; if C_j is a multiple of C_i with i in K, then i = j; and for i not in K, a vertex v that is incident to all special points s with i = c1_s or i = c2_s is the vertex of C_i. The vertices incident to s are v_(k_s), u_(r_s - 1), u_(r_s) and the caps c1_s, c2_s.

cap_pos. The coefficients of the squares are > 0 by the system conditions, and for C0 by the formulas.
vec_ne. If c' = k c, then k > 0, as both have a positive coefficient of z^2. For two C_i use the condition on the special points. For a cap of each kind take a hole cell of the cap of C0; both caps are <= 0 there, against the separation of the two kinds. For two caps of C0 use the same fact for C0 alone.
form_val. At an open cell the caps are >= 0 by definition, with the value 0 at the rim. The value of v_i is a product as above, which is >= 0 at integers and is 0 exactly at t = i, i + 1.
known. Let v' be incident to all open cells that are incident to v. If v = v_i: the columns i and i + 1 have open cells. For v' = v_i' one has i in {i', i' + 1} and i + 1 in {i', i' + 1}, so i = i'. For v' = u_j the column i has an open cell outside the rows j, j + 1. For a cap v' the column i has three open cells, and a quadratic polynomial in z that is not 0 would have three zeros. The case v = u_j is the same. If v is a cap, then vec(v') is 0 at all rim cells of v, so by the kernel statement vec(v') is a multiple of vec(v). It is not the vector of a v_i or u_j, because these have a coefficient 0 where a cap has a positive one, and then the factor would be 0. So v' is a cap, and vec_ne gives v = v'.
out. By the open cells in each row and column outside two given columns or rows, and by the fact that each cap has an open cell outside its rim.
vec_pos, h0_pos. All values at open cells are >= 0 by form_val, and one is > 0 by out. The vector (1, 0, 0, 0, 0) has the value 1 at each cell.
psi_inj. If hgt(e) = 0 and e_1 = e_2 = e_3 = e_4 = 0, then e_0 hgt(1, 0, 0, 0, 0) = 0, so e = 0. So psi(e) = (hgt(e), (e_1, .., e_4)) is a linear bijection from R^5 to R x R^4. Let theta be its inverse.
tht_pol. psi(vec(v)) = hgt(vec(v)) (1, pol(v)) by definition.
chart_form. Apply the linear form to tht_pol: b is its value at theta(1, 0), and a_k is its value at theta(0, unit vector k).
spans. A linear form that is 0 at all vectors has the coefficients h_0, .., h_4. The sides v_0, v_1, v_2 give t(t + 1)h_0 - (2t + 1)h_1 + h_2 = 0 for t = 0, 1, 2, so h_0 = h_1 = h_2 = 0. Then u_0, u_1 give h_3 = h_4 = 0.
good0, col0. There are no additional columns, so the columns are 0, .., N1 + 100 and the column with the index t is t.
T_spt. The special point is the mean of the cells (k, r) and (k + 1, r) with the weights k + 1 - x and x - k, and the values are affine functions on the points.
side_col. By col0.
spec_val. For v_i with i < n - 1 the value at the special point is (i - k)(i + k + 1 - 2x), which is 0 for i = k and > 0 for the other i. For i = n - 1 the value is a mean of two positive numbers. For u_j the value is (r - j)(r - j - 1), or r(m - 1 - r) for j = m - 1, with the zeros j = r - 1 and j = r. The C_i are treated in the conditions. A cap of C0 is positive at the cells (k, r) and (k + 1, r), which are in the box, so also at the mean.
sep. If v is not a C_i with i not in K, use known. If it is, use the last condition on the special points.
hpoly. The vectors span R^5 (spans), and hgt is positive on them (vec_pos). For a vertex v take the sum of the values at all open cells and at all special points that are incident to v. It is 0 at v, and it is >= 0 at the other vertices, with a positive term by sep.
poly. A family of vectors as in hpoly, divided by the height and written in the chart theta, is the family of vertices of a polytope that is not contained in a hyperplane.
face_cell, face_spec. By chart_form a linear form on R^5 that is >= 0 on all vectors gives an affine function on R^4 that is >= 0 at all pol(v), with the same zeros, because hgt(vec(v)) > 0. Apply this to the value at an open cell (form_val) and at a special point (spec_val).

The other results of the file.
The host with further caps, some of them without rim cell but known from special facets over grid edges: the polytope `pol` is a 4-polytope, and it is projectively unique if the special facets fix the caps without rim (hypothesis `rig`).
Existence: the form T of a valid cell and the form of a special point are >= 0 at all vertices; for each vertex v the sum of these forms over the cells and special points of v is 0 at v and positive at each other vertex. Uniqueness: let w be a polytope with the same face lattice. The valid cells give the table `Side`, so by PT4.Red.completion the cell forms of w are those of the model up to positive factors and one linear isomorphism. Sides, caps of C0 and caps of the first kind are then known (kernels). The form of a special facet kills the sides u_(r-1), u_r, v_k and is positive at v_(k-1), v_(k+1): so it is a positive multiple of the form of a point of the open grid edge (k,k+1) x {r}. The hypothesis `rig` then gives the caps of the second kind.

Notes on the statements. `PU6.IsPolytope`, `PU6.ProjectivelyUnique` are the definitions (every realization, every isomorphism of the face lattice). No cited theorem, no table.

=== STATEMENTS
* cap_pos : Let the system conditions hold. For each cap w(x, z) = l(x - c)^2 + u(z - d)^2 - q of any of the two kinds, l > 0 and u > 0.
  Reader verdict: FAITHFUL
* vec_ne : Let the system conditions hold, and suppose that for all i, j with i in K and all real k, C_j = k C_i implies i = j. Let c be a cap of C0 or a C_i with i in K, let c' be any cap, and let k be real with vec(c') = k vec(c). Then c = c'.
  Reader verdict: FAITHFUL
* form_val : Let the system conditions hold and let (t, r) be an open cell. For each vertex v the value of vec(v) at (t, r) is >= 0, and it is 0 if and only if v is incident to (t, r).
  Reader verdict: FAITHFUL
* known : Let the system conditions hold, with the assumption of vec_ne on the C_i. Let v be a vertex that is not a cap C_i with i not in K, and let v' be a vertex that is incident to each open cell that is incident to v. Then v = v'.
  Reader verdict: FAITHFUL
* out : Let the system conditions hold. For each vertex v there is an open cell that is not incident to v.
  Reader verdict: FAITHFUL
* vec_pos : Let the system conditions hold. For each vertex v, hgt(vec(v)) > 0.
  Reader verdict: FAITHFUL
* h0_pos : Let the system conditions hold. Then hgt((1, 0, 0, 0, 0)) > 0.
  Reader verdict: FAITHFUL
* psi_inj : Let the system conditions hold. The linear map e -> (hgt(e), (e_1, e_2, e_3, e_4)) from R^5 to R x R^4 is injective.
  Reader verdict: FAITHFUL
* tht_pol : Let the system conditions hold. For each vertex v, vec(v) = hgt(vec(v)) theta(1, pol(v)), where theta is the inverse of the map of psi_inj.
  Reader verdict: FAITHFUL
* chart_form : Let the system conditions hold. For each linear form f on R^5 there are a real b and a in R^4 such that f(vec(v)) = hgt(vec(v)) (b + a . pol(v)) for all vertices v.
  Reader verdict: FAITHFUL
* spans : Let the system conditions hold. The vectors vec(v) of all vertices v span R^5.
  Reader verdict: FAITHFUL
* good0 : For each natural number N1 the empty set satisfies the condition on the set X of additional columns (each member is in (0, N1) and is not an integer).
  Reader verdict: FAITHFUL
* col0 : For t < n = N1 + 101 the column with the index t, for the empty set X, is the number t.
  Reader verdict: FAITHFUL
* T_spt : For each cap w, each real x and natural numbers k, r: the value of vec(w) at the point ((x, (2k + 1)x - k(k + 1)), (r, r^2)) is (k + 1 - x) w(k, r) + (x - k) w(k + 1, r).
  Reader verdict: FAITHFUL
* side_col : The three coefficients of the side with the index i of the column polygon are the same if they are computed from the columns of the empty set X or from the numbers t -> t.
  Reader verdict: FAITHFUL
* spec_val : Let the conditions on the special points hold. For each special point s and each vertex v the value of vec(v) at the special point is >= 0, and it is 0 if and only if v is incident to s, that is, v is v_(k_s), u_(r_s - 1), u_(r_s) or one of the caps c1_s, c2_s.
  Reader verdict: FAITHFUL
* sep : Let the system conditions and the conditions on the special points hold, and let v' and v be different vertices. Then there is an open cell that is incident to v and not to v', or there is a special point that is incident to v and not to v'.
  Reader verdict: FAITHFUL
* hpoly : Let the system conditions and the conditions on finitely many special points hold. Then the family vec(v) spans R^5, there is a linear form that is positive at all vec(v), and for each v there is a linear form that is 0 at vec(v) and positive at vec(v') for all v' different from v.
  Reader verdict: FAITHFUL
* poly : Let the system conditions and the conditions on finitely many special points hold, with a finite family C_i. Then the points pol(v) are the vertices of a polytope in R^4, one for each label: their affine span is R^4, and they are convexly independent.
  Reader verdict: FAITHFUL
* face_cell : Let the system conditions hold and let (t, q) be an open cell. The set of the vertices incident to (t, q) is a face of the family pol: there is an affine function on R^4 that is >= 0 at all pol(v) and is 0 exactly for these v.
  Reader verdict: FAITHFUL
* face_spec : Let the system conditions and the conditions on the special points hold. For each special point s the set of the vertices incident to s is a face of the family pol, in the same sense.
  Reader verdict: FAITHFUL
* spt, SI, Spc : Let C satisfy Sys (with X empty), and let finitely many special points be given, each inside a grid edge from (k,r) to (k+1,r) with exactly two members of C equal to 0 there and all others positive, such that each member outside K is known from the special points on it (Spc). Then the points pol are the vertices of a 4-polytope (poly); each valid cell (t,r) is a face with the vertices: two sides of each polygon and the caps with (t,r) in the rim (face_cell); each special point is a face with the vertices: the side k of the first polygon, two sides of the second one and the two caps (face_spec).
* box0 : In the box the caps C0 are positive
* face_of : a form that is >= 0 at all vertices gives a face
-/

/-! # Flag counterexample: poly

An extract: this file holds only the declarations that the theorems of this repository use. -/

namespace PT4.Acn

export PT4.Arith (Inc Good)

export PT4.Red (T)

end PT4.Acn

open Module PT4.Red PT4.Arith

namespace PT4.Acn

/-! ## 0. The caps C0 alone -/

theorem emptySys (N1 M1 : ℕ) : ArithSys N1 M1 (∅ : Finset ℝ) (fun e : Empty => (e.elim : Ell)) where
  hX := by simp
  ell := fun e => e.elim
  I1 := fun e => e.elim
  I2hole := fun e => e.elim
  I2 := fun e => e.elim
  I3 := fun e => e.elim
  I4 := by intro a _ _ _ x hx; simp at hx

/-- vertices known from the valid cells: all but the caps of the second kind -/
def Kv {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} (K : ι → Prop) : Vtx ι N1 M1 X → Prop
  | .inr (.inr c) => Kc K c
  | _ => True

theorem F_smul {w w' : Ell} {k : ℝ} (h : w'.vec = k • w.vec) (x z : ℝ) : w'.F x z = k * w.F x z := by
  rw [← T_vec, ← T_vec, h]; simp only [T, Pi.smul_apply, smul_eq_mul]; ring

section

variable {ι : Type} {N1 M1 : ℕ} {C : ι → Ell} {K : ι → Prop}

theorem cap_pos (hA : Sys N1 M1 ∅ C K) (c : Kap ι N1 M1 ∅) : 0 < (cap N1 M1 ∅ C c).la ∧ 0 < (cap N1 M1 ∅ C c).mu := by
  rcases c with i | d
  · exact hA.ell i
  · exact PT4.Arith.cap_pos (emptySys N1 M1) (.inr d)

theorem hole0 (d : {c : Ix0 // c.Ok N1 M1 (∅ : Finset ℝ).card}) : ∃ t r : ℕ, t < nn N1 ∅ ∧ (cap0 N1 M1 ∅ d.1).F (col N1 ∅ t) r < 0 :=
  PT4.Arith.hole (emptySys N1 M1) (.inr d)

theorem vec_ne (hA : Sys N1 M1 ∅ C K) (ne : ∀ i j, K i → ∀ k : ℝ, (C j).vec = k • (C i).vec → i = j) {c c' : Kap ι N1 M1 ∅} (hc : Kc K c) {k : ℝ}
    (h : (cap N1 M1 ∅ C c').vec = k • (cap N1 M1 ∅ C c).vec) : c = c' := by
  have hk : 0 < k := by
    have h4 : (cap N1 M1 ∅ C c').mu = k * (cap N1 M1 ∅ C c).mu := congrFun h 4
    have p := (cap_pos hA c).2
    have p' := (cap_pos hA c').2
    rw [h4] at p'; exact (mul_pos_iff_of_pos_right p).1 p'
  have F := F_smul h
  rcases c with i | d <;> rcases c' with j | d'
  · rw [ne i j hc k h]
  · exfalso
    obtain ⟨t, r, ht, hF⟩ := hole0 d'
    have e : (cap0 N1 M1 ∅ d'.1).F (col N1 ∅ t) r = k * (C i).F (col N1 ∅ t) r := F _ _
    have a : (C i).F (col N1 ∅ t) r ≤ 0 := by
      by_contra hh
      have := mul_pos hk (not_le.1 hh)
      linarith
    exact mix hA i d' ht r a hF.le
  · exfalso
    obtain ⟨t, r, ht, hF⟩ := hole0 d
    have e : (C j).F (col N1 ∅ t) r = k * (cap0 N1 M1 ∅ d.1).F (col N1 ∅ t) r := F _ _
    have a : (C j).F (col N1 ∅ t) r ≤ 0 := by rw [e]; exact (mul_neg_of_pos_of_neg hk hF).le
    exact mix hA j d ht r a hF.le
  · have := PT4.Arith.vec_ne (emptySys N1 M1) (c := .inr d) (c' := .inr d') (k := k) h
    exact congrArg Sum.inr (Sum.inr.inj this)

/-! ## 1. Forms, vertices, chart -/

theorem form_val (hA : Sys N1 M1 ∅ C K) {t : ZMod (nn N1 ∅)} {r : ZMod (mm M1)} (h : ok N1 M1 ∅ C t r) (v : Vtx ι N1 M1 ∅) :
    0 ≤ TT N1 M1 ∅ t r (vec N1 M1 ∅ C v) ∧ (TT N1 M1 ∅ t r (vec N1 M1 ∅ C v) = 0 ↔ Inc N1 M1 ∅ C t r v) := by
  rcases v with i | j | c
  · have := side_val (n := nn N1 ∅) (by simp only [nn]; omega) (f := col N1 ∅) (fun a b h h' => col_mono hA.hX h h') i t
    have e : TT N1 M1 ∅ t r (vec N1 M1 ∅ C (.inl i)) = side (nn N1 ∅) (col N1 ∅) i.val 0 + col N1 ∅ t.val * side (nn N1 ∅) (col N1 ∅) i.val 1 +
        col N1 ∅ t.val ^ 2 * side (nn N1 ∅) (col N1 ∅) i.val 2 := by
      simp [TT, PT4.Red.T, vec, pt]
    rw [e]; exact this
  · have := side_val (n := mm M1) (by simp only [mm]; omega) (f := fun k => (k : ℝ)) (fun a b h _ => by exact_mod_cast h) j r
    have e : TT N1 M1 ∅ t r (vec N1 M1 ∅ C (.inr (.inl j))) = side (mm M1) (fun k => (k : ℝ)) j.val 0 + (r.val : ℝ) * side (mm M1) (fun k => (k : ℝ)) j.val 1 +
        (r.val : ℝ) ^ 2 * side (mm M1) (fun k => (k : ℝ)) j.val 2 := by
      simp [TT, PT4.Red.T, vec, pt]
    rw [e]; exact this
  · have e : TT N1 M1 ∅ t r (vec N1 M1 ∅ C (.inr (.inr c))) = PT4.Arith.val N1 M1 ∅ C c t r := by
      simp only [TT, vec, PT4.Arith.val]; exact T_vec _ _ _
    rw [e]; exact ⟨h c, Iff.rfl⟩

theorem known (hA : Sys N1 M1 ∅ C K) (ne : ∀ i j, K i → ∀ k : ℝ, (C j).vec = k • (C i).vec → i = j) (v v' : Vtx ι N1 M1 ∅) (hv : Kv K v) (h : ∀ t r, ok N1 M1 ∅ C t r → Inc N1 M1 ∅ C t r v → Inc N1 M1 ∅ C t r v') : v = v' := by
  have hn : 3 ≤ nn N1 ∅ := by simp only [nn]; omega
  have hm : 3 ≤ mm M1 := by simp only [mm]; omega
  rcases v with i | j | c
  · -- v is a side of A
    rcases v' with i' | j' | c'
    · obtain ⟨r, o, -⟩ := col_free hA i 0 0
      obtain ⟨r', o', -⟩ := col_free hA (i + 1) 0 0
      have a : i = i' ∨ i = i' + 1 := h i r o (Or.inl rfl)
      have b : i + 1 = i' ∨ i + 1 = i' + 1 := h (i + 1) r' o' (Or.inr rfl)
      rcases a with a | a
      · rw [a]
      · rcases b with b | b
        · exfalso; rw [a] at b; exact two_ne hn i' b.symm
        · rw [add_right_cancel b]
    · exfalso
      obtain ⟨r, o, o1, o2⟩ := col_free hA i j' (j' + 1)
      have a : r = j' ∨ r = j' + 1 := h i r o (Or.inl rfl)
      rcases a with a | a
      · exact o1 a
      · exact o2 a
    · exfalso
      obtain ⟨r1, o1, -⟩ := col_free hA i 0 0
      obtain ⟨r2, o2, n2, -⟩ := col_free hA i r1 r1
      obtain ⟨r3, o3, n3, n3'⟩ := col_free hA i r1 r2
      have a1 : rim N1 M1 ∅ C c' i r1 := h i r1 o1 (Or.inl rfl)
      have a2 : rim N1 M1 ∅ C c' i r2 := h i r2 o2 (Or.inl rfl)
      have a3 : rim N1 M1 ∅ C c' i r3 := h i r3 o3 (Or.inl rfl)
      simp only [rim, PT4.Arith.val, Ell.F] at a1 a2 a3
      have ne : ∀ {a b : ZMod (mm M1)}, a ≠ b → ((a.val : ℕ) : ℝ) ≠ ((b.val : ℕ) : ℝ) := fun k => by exact_mod_cast val_inj k
      exact quad3 (m := (cap N1 M1 ∅ C c').mu) (c := (cap N1 M1 ∅ C c').d) (k := (cap N1 M1 ∅ C c').la * (col N1 ∅ i.val - (cap N1 M1 ∅ C c').c) ^ 2 - (cap N1 M1 ∅ C c').rho)
        (cap_pos hA c').2.ne' (by linear_combination a1) (by linear_combination a2) (by linear_combination a3) (ne n2.symm) (ne n3.symm) (ne n3'.symm)
  · -- v is a side of B
    rcases v' with i' | j' | c'
    · exfalso
      obtain ⟨t, o, o1, o2⟩ := row_free hA j i' (i' + 1)
      have a : t = i' ∨ t = i' + 1 := h t j o (Or.inl rfl)
      rcases a with a | a
      · exact o1 a
      · exact o2 a
    · obtain ⟨t, o, -⟩ := row_free hA j 0 0
      obtain ⟨t', o', -⟩ := row_free hA (j + 1) 0 0
      have a : j = j' ∨ j = j' + 1 := h t j o (Or.inl rfl)
      have b : j + 1 = j' ∨ j + 1 = j' + 1 := h t' (j + 1) o' (Or.inr rfl)
      rcases a with a | a
      · rw [a]
      · rcases b with b | b
        · exfalso; rw [a] at b; exact two_ne hm j' b.symm
        · rw [add_right_cancel b]
    · exfalso
      obtain ⟨t1, o1, -⟩ := row_free hA j 0 0
      obtain ⟨t2, o2, n2, -⟩ := row_free hA j t1 t1
      obtain ⟨t3, o3, n3, n3'⟩ := row_free hA j t1 t2
      have a1 : rim N1 M1 ∅ C c' t1 j := h t1 j o1 (Or.inl rfl)
      have a2 : rim N1 M1 ∅ C c' t2 j := h t2 j o2 (Or.inl rfl)
      have a3 : rim N1 M1 ∅ C c' t3 j := h t3 j o3 (Or.inl rfl)
      simp only [rim, PT4.Arith.val, Ell.F] at a1 a2 a3
      have ne : ∀ {a b : ZMod (nn N1 ∅)}, a ≠ b → col N1 ∅ a.val ≠ col N1 ∅ b.val := fun {a b} k e =>
        val_inj k (col_inj hA.hX (ZMod.val_lt a) (ZMod.val_lt b) e)
      exact quad3 (m := (cap N1 M1 ∅ C c').la) (c := (cap N1 M1 ∅ C c').c) (k := (cap N1 M1 ∅ C c').mu * ((j.val : ℝ) - (cap N1 M1 ∅ C c').d) ^ 2 - (cap N1 M1 ∅ C c').rho)
        (cap_pos hA c').1.ne' (by linear_combination a1) (by linear_combination a2) (by linear_combination a3) (ne n2.symm) (ne n3.symm) (ne n3'.symm)
  · -- v is a cap
    have K : ∃ k : ℝ, vec N1 M1 ∅ C v' = k • (cap N1 M1 ∅ C c).vec := by
      refine kernel hA c hv _ (fun t r a => ?_)
      have o := rim_ok hA c t r a
      exact ((form_val hA o v').2).2 (h t r o a)
    obtain ⟨k, hk⟩ := K
    have z2 : ∀ (n : ℕ) (f : ℕ → ℝ) (i : ℕ), side n f i 2 ≠ 0 := by
      intro n f i; unfold side; split_ifs <;> simp
    rcases v' with i' | j' | c'
    · exfalso
      have h4 : (0 : ℝ) = k * (cap N1 M1 ∅ C c).mu := congrFun hk 4
      have h2 : side (nn N1 ∅) (col N1 ∅) i'.val 2 = k * (cap N1 M1 ∅ C c).la := congrFun hk 2
      have : k = 0 := (mul_eq_zero.1 h4.symm).resolve_right (cap_pos hA c).2.ne'
      rw [this, zero_mul] at h2
      exact z2 _ _ _ h2
    · exfalso
      have h4 : (0 : ℝ) = k * (cap N1 M1 ∅ C c).la := congrFun hk 2
      have h2 : side (mm M1) (fun k => (k : ℝ)) j'.val 2 = k * (cap N1 M1 ∅ C c).mu := congrFun hk 4
      have : k = 0 := (mul_eq_zero.1 h4.symm).resolve_right (cap_pos hA c).1.ne'
      rw [this, zero_mul] at h2
      exact z2 _ _ _ h2
    · rw [vec_ne hA ne hv hk]

theorem out (hA : Sys N1 M1 ∅ C K) (v : Vtx ι N1 M1 ∅) : ∃ t r, ok N1 M1 ∅ C t r ∧ ¬ Inc N1 M1 ∅ C t r v := by
  rcases v with i | j | c
  · obtain ⟨t, o, h1, h2⟩ := row_free hA 0 i (i + 1)
    exact ⟨t, 0, o, fun h => h.elim h1 h2⟩
  · obtain ⟨r, o, h1, h2⟩ := col_free hA 0 j (j + 1)
    exact ⟨0, r, o, fun h => h.elim h1 h2⟩
  · exact off hA c

theorem vec_pos (hA : Sys N1 M1 ∅ C K) (v : Vtx ι N1 M1 ∅) : 0 < hgt N1 M1 ∅ C (vec N1 M1 ∅ C v) := by
  obtain ⟨t, r, o, h⟩ := out hA v
  refine hgt_pos (fun t r k => (form_val hA k v).1) ⟨t, r, o, ?_⟩
  have := form_val hA o v
  exact lt_of_le_of_ne this.1 (fun e => h (this.2.1 e.symm))

theorem h0_pos (hA : Sys N1 M1 ∅ C K) : 0 < hgt N1 M1 ∅ C (Pi.single 0 1) := by
  have e : ∀ t r, TT N1 M1 ∅ t r (Pi.single 0 1) = 1 := by intro t r; simp [TT, PT4.Red.T]
  obtain ⟨t, o, -⟩ := row_free hA 0 0 0
  exact hgt_pos (fun t r _ => by rw [e]; exact zero_le_one) ⟨t, 0, o, by rw [e]; exact one_pos⟩

theorem psi_inj (hA : Sys N1 M1 ∅ C K) : Function.Injective (psi N1 M1 ∅ C) := by
  rw [injective_iff_map_eq_zero]
  intro e he
  have h1 : hL N1 M1 ∅ C e = 0 := congrArg Prod.fst he
  have h2 : ∀ k : Fin 4, e k.succ = 0 := fun k => congrFun (congrArg Prod.snd he) k
  have h3 : e = e 0 • Pi.single 0 1 := by
    ext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp
    · rw [h2 k]; simp
  have h4 : e 0 = 0 := by
    rw [h3, map_smul, hL_apply, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_right (h0_pos hA).ne'
  rw [h3, h4, zero_smul]

/-- the chart -/
noncomputable def tht (hA : Sys N1 M1 ∅ C K) : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ) :=
  (LinearEquiv.ofInjectiveOfFinrankEq (psi N1 M1 ∅ C) (psi_inj hA) (by simp [Module.finrank_prod])).symm

theorem tht_pol (hA : Sys N1 M1 ∅ C K) (v : Vtx ι N1 M1 ∅) :
    vec N1 M1 ∅ C v = hgt N1 M1 ∅ C (vec N1 M1 ∅ C v) • tht hA (1, pol N1 M1 ∅ C v) := by
  have p := vec_pos hA v
  rw [← map_smul]
  unfold tht
  rw [LinearEquiv.eq_symm_apply]
  show psi N1 M1 ∅ C (vec N1 M1 ∅ C v) = _
  refine Prod.ext ?_ ?_
  · show hL N1 M1 ∅ C (vec N1 M1 ∅ C v) = hgt N1 M1 ∅ C (vec N1 M1 ∅ C v) * 1
    rw [hL_apply, mul_one]
  · ext k
    show vec N1 M1 ∅ C v k.succ = hgt N1 M1 ∅ C (vec N1 M1 ∅ C v) * (vec N1 M1 ∅ C v k.succ / hgt N1 M1 ∅ C (vec N1 M1 ∅ C v))
    field_simp

theorem chart_form (hA : Sys N1 M1 ∅ C K) (φ : Dual ℝ (Fin 5 → ℝ)) : ∃ (b : ℝ) (a : Fin 4 → ℝ), ∀ v,
    φ (vec N1 M1 ∅ C v) = hgt N1 M1 ∅ C (vec N1 M1 ∅ C v) * (b + ∑ k, a k * pol N1 M1 ∅ C v k) := by
  refine ⟨φ (tht hA (1, 0)), fun k => φ (tht hA (0, Pi.single k 1)), fun v => ?_⟩
  have e : ((1, pol N1 M1 ∅ C v) : ℝ × (Fin 4 → ℝ)) = (1, 0) + ∑ k, pol N1 M1 ∅ C v k • ((0, Pi.single k 1) : ℝ × (Fin 4 → ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · ext j; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [tht_pol hA v, map_smul, e]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  congr 2
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem spans (hA : Sys N1 M1 ∅ C K) : Submodule.span ℝ (Set.range (vec N1 M1 ∅ C)) = ⊤ := by
  by_contra h
  obtain ⟨φ, h1, h2⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
  apply h1
  have z : ∀ v, φ (vec N1 M1 ∅ C v) = 0 := fun v => h2 (Submodule.subset_span ⟨v, rfl⟩)
  have E : ∀ e : Fin 5 → ℝ, φ e = e 0 * φ (Pi.single 0 1) + e 1 * φ (Pi.single 1 1) + e 2 * φ (Pi.single 2 1) + e 3 * φ (Pi.single 3 1) + e 4 * φ (Pi.single 4 1) := by
    intro e
    have h5 : e = ∑ i : Fin 5, e i • (Pi.single i (1 : ℝ) : Fin 5 → ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h5, map_sum]
    simp only [map_smul, smul_eq_mul, Fin.sum_univ_five]
  have A : ∀ t : ℕ, t + 1 < nn N1 ∅ → col N1 ∅ t * col N1 ∅ (t + 1) * φ (Pi.single 0 1) - (col N1 ∅ t + col N1 ∅ (t + 1)) * φ (Pi.single 1 1) + φ (Pi.single 2 1) = 0 := by
    intro t ht
    have := z (.inl (t : ZMod (nn N1 ∅)))
    rw [E] at this
    simp only [vec, vt (by omega : t < nn N1 ∅), side, ht, if_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at this
    linear_combination this
  have B : ∀ t : ℕ, t + 1 < mm M1 → (t : ℝ) * (t + 1) * φ (Pi.single 0 1) - (2 * t + 1) * φ (Pi.single 3 1) + φ (Pi.single 4 1) = 0 := by
    intro t ht
    have := z (.inr (.inl (t : ZMod (mm M1))))
    rw [E] at this
    simp only [vec, vr (by omega : t < mm M1), side, ht, if_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at this
    push_cast at this
    linear_combination this
  have m0 := col_mono hA.hX (by omega : 0 < 1) (by simp only [nn]; omega)
  have m1 := col_mono hA.hX (by omega : 1 < 2) (by simp only [nn]; omega)
  have m2 := col_mono hA.hX (by omega : 2 < 3) (by simp only [nn]; omega)
  have a0 := A 0 (by simp only [nn]; omega)
  have a1 := A 1 (by simp only [nn]; omega)
  have a2 := A 2 (by simp only [nn]; omega)
  have b0 := B 0 (by simp only [mm]; omega)
  have b1 := B 1 (by simp only [mm]; omega)
  simp only [Nat.zero_add, Nat.reduceAdd] at a0 a1 a2
  have c1 : col N1 ∅ 1 * φ (Pi.single 0 1) - φ (Pi.single 1 1) = 0 := by
    have : (col N1 ∅ 2 - col N1 ∅ 0) * (col N1 ∅ 1 * φ (Pi.single 0 1) - φ (Pi.single 1 1)) = 0 := by linear_combination a1 - a0
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  have c2 : col N1 ∅ 2 * φ (Pi.single 0 1) - φ (Pi.single 1 1) = 0 := by
    have : (col N1 ∅ 3 - col N1 ∅ 1) * (col N1 ∅ 2 * φ (Pi.single 0 1) - φ (Pi.single 1 1)) = 0 := by linear_combination a2 - a1
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  have d0 : φ (Pi.single 0 1) = 0 := by
    have : (col N1 ∅ 2 - col N1 ∅ 1) * φ (Pi.single 0 1) = 0 := by linear_combination c2 - c1
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  have d1 : φ (Pi.single 1 1) = 0 := by rw [d0] at c1; linarith
  have d2 : φ (Pi.single 2 1) = 0 := by rw [d0, d1] at a0; linarith
  rw [d0] at b0 b1
  push_cast at b0 b1
  have d3 : φ (Pi.single 3 1) = 0 := by linarith
  have d4 : φ (Pi.single 4 1) = 0 := by linarith
  refine LinearMap.ext fun e => ?_
  rw [E, d0, d1, d2, d3, d4]; simp

/-! ## 2. Special points on grid edges -/

/-- the point with the first coordinate x on the side from (k,k^2) to (k+1,(k+1)^2) -/
def spt (x : ℝ) (k : ℕ) : ℝ × ℝ := (x, (2 * k + 1) * x - k * (k + 1))

/-- the vertices on the facet of the special point s: the sides v_k, u_(r-1), u_r and two caps -/
def SI {σ : Type} (k r : σ → ℕ) (c₁ c₂ : σ → ι) (s : σ) : Vtx ι N1 M1 ∅ → Prop
  | .inl i => i.val = k s
  | .inr (.inl j) => j.val + 1 = r s ∨ j.val = r s
  | .inr (.inr (.inl i)) => i = c₁ s ∨ i = c₂ s
  | .inr (.inr (.inr _)) => False

/-- Data of special points: they are inside the box of C, all caps are >= 0 there, exactly two are 0; and the caps of the second kind are known from their special points. -/
structure Spc {σ : Type} (N1 M1 : ℕ) (C : ι → Ell) (K : ι → Prop) (x : σ → ℝ) (k r : σ → ℕ) (c₁ c₂ : σ → ι) : Prop where
  box : ∀ s, 1 ≤ k s ∧ k s + 1 < N1 ∧ 1 ≤ r s ∧ r s < M1
  xk : ∀ s, (k s : ℝ) < x s ∧ x s < k s + 1
  caps : ∀ s i, 0 ≤ T (spt (x s) (k s)) (pt (r s : ℝ)) (C i).vec ∧ (T (spt (x s) (k s)) (pt (r s : ℝ)) (C i).vec = 0 ↔ i = c₁ s ∨ i = c₂ s)
  ne : ∀ i j, K i → ∀ k : ℝ, (C j).vec = k • (C i).vec → i = j
  known : ∀ i, ¬ K i → ∀ v : Vtx ι N1 M1 ∅, (∀ s, i = c₁ s ∨ i = c₂ s → SI k r c₁ c₂ s v) → v = .inr (.inr (.inl i))

theorem good0 (N1 : ℕ) : Good N1 ∅ := by intro x hx; simp at hx

theorem col0 {t : ℕ} (h : t < nn N1 ∅) : col N1 ∅ t = t := by
  have hg := good0 N1
  have A : ∀ t, t < nn N1 ∅ → ∃ m : ℕ, m ≤ N1 + 100 ∧ col N1 ∅ t = m := by
    intro t h
    rcases col_mem hg h with a | ⟨m, h1, h2⟩
    · simp at a
    · exact ⟨m, h1, h2⟩
  have lo : ∀ t : ℕ, t < nn N1 ∅ → (t : ℝ) ≤ col N1 ∅ t := by
    intro t
    induction t with
    | zero => intro h; obtain ⟨m, -, e⟩ := A 0 h; rw [e]; exact_mod_cast Nat.zero_le m
    | succ t ih =>
      intro h
      have a := ih (by omega)
      have b := col_mono hg (Nat.lt_succ_self t) h
      obtain ⟨m, -, e⟩ := A (t + 1) h
      rw [e] at b ⊢
      have c : (t : ℝ) < m := lt_of_le_of_lt a b
      have : t < m := by exact_mod_cast c
      exact_mod_cast this
  have hi : ∀ j : ℕ, j ≤ N1 + 100 → col N1 ∅ (N1 + 100 - j) ≤ ((N1 + 100 - j : ℕ) : ℝ) := by
    intro j
    induction j with
    | zero => intro _; obtain ⟨m, h1, e⟩ := A (N1 + 100 - 0) (by simp only [nn, Finset.card_empty]; omega); rw [e]; exact_mod_cast h1
    | succ j ih =>
      intro hj
      have a := ih (by omega)
      have b := col_mono hg (by omega : N1 + 100 - (j + 1) < N1 + 100 - j) (by simp only [nn, Finset.card_empty]; omega)
      obtain ⟨m, -, e⟩ := A (N1 + 100 - (j + 1)) (by simp only [nn, Finset.card_empty]; omega)
      rw [e] at b ⊢
      have c : (m : ℝ) < ((N1 + 100 - j : ℕ) : ℝ) := lt_of_lt_of_le b a
      have : m < N1 + 100 - j := by exact_mod_cast c
      have : m ≤ N1 + 100 - (j + 1) := by omega
      exact_mod_cast this
  have h' : t ≤ N1 + 100 := by simp only [nn, Finset.card_empty] at h; omega
  have u := hi (N1 + 100 - t) (by omega)
  rw [show N1 + 100 - (N1 + 100 - t) = t by omega] at u
  exact le_antisymm u (lo t h)

/-- in the box the caps C0 are positive -/
theorem box0 (d : {c : Ix0 // c.Ok N1 M1 (∅ : Finset ℝ).card}) {t r : ℕ} (ht : t < N1) (hr : r < M1) : 0 < (cap0 N1 M1 ∅ d.1).F t r := by
  by_contra h
  have hn : t < nn N1 ∅ := by simp only [nn]; omega
  have h' := not_lt.1 h
  rw [← col0 hn] at h'
  have q := non_out (cell (good0 N1) hn) ((c0_signs (good0 N1) d.2 hn r).2 h')
  have a3 := (lt_iff_xi (col N1 ∅ t) N1).1 (by rw [col0 hn]; exact_mod_cast ht)
  rcases q with q | q <;> omega

/-- the form of a point of a grid edge is a mean of the forms of the two cells -/
theorem T_spt (w : Ell) (x : ℝ) (k r : ℕ) : T (spt x k) (pt (r : ℝ)) w.vec = (k + 1 - x) * w.F k r + (x - k) * w.F ((k + 1 : ℕ) : ℝ) r := by
  simp only [T, spt, pt, Ell.vec, Ell.F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons]
  push_cast; ring

theorem side_spt {n k i : ℕ} {x : ℝ} (hk : 1 ≤ k) (hkn : k + 2 < n) (hi : i < n) (h1 : (k : ℝ) < x) (h2 : x < k + 1) :
    0 ≤ side n (fun t => (t : ℝ)) i 0 + x * side n (fun t => (t : ℝ)) i 1 + ((2 * k + 1) * x - k * (k + 1)) * side n (fun t => (t : ℝ)) i 2 ∧
    (side n (fun t => (t : ℝ)) i 0 + x * side n (fun t => (t : ℝ)) i 1 + ((2 * k + 1) * x - k * (k + 1)) * side n (fun t => (t : ℝ)) i 2 = 0 ↔ i = k) := by
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  by_cases h : i + 1 < n
  · have e : side n (fun t => (t : ℝ)) i 0 + x * side n (fun t => (t : ℝ)) i 1 + ((2 * k + 1) * x - k * (k + 1)) * side n (fun t => (t : ℝ)) i 2 = ((i : ℝ) - k) * (i + k + 1 - 2 * x) := by
      simp only [side, h, if_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; push_cast; ring
    rw [e]
    rcases Nat.lt_trichotomy i k with a | a | a
    · have a' : (i : ℝ) + 1 ≤ k := by exact_mod_cast a
      have p : 0 < ((i : ℝ) - k) * (i + k + 1 - 2 * x) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      exact ⟨p.le, ⟨fun q => absurd q p.ne', fun q => by omega⟩⟩
    · rw [a, sub_self, zero_mul]; exact ⟨le_rfl, ⟨fun _ => rfl, fun _ => rfl⟩⟩
    · have a' : (k : ℝ) + 1 ≤ i := by exact_mod_cast a
      have p : 0 < ((i : ℝ) - k) * (i + k + 1 - 2 * x) := mul_pos (by linarith) (by linarith)
      exact ⟨p.le, ⟨fun q => absurd q p.ne', fun q => by omega⟩⟩
  · have e : side n (fun t => (t : ℝ)) i 0 + x * side n (fun t => (t : ℝ)) i 1 + ((2 * k + 1) * x - k * (k + 1)) * side n (fun t => (t : ℝ)) i 2 =
        (k + 1 - x) * (k * (i - k)) + (x - k) * ((k + 1) * (i - k - 1)) := by
      simp only [side, h, if_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; push_cast; ring
    have a' : (k : ℝ) + 2 ≤ i := by
      have : k + 2 ≤ i := by omega
      exact_mod_cast this
    have p : 0 < (k + 1 - x) * (k * ((i : ℝ) - k)) + (x - k) * ((k + 1) * (i - k - 1)) :=
      add_pos (mul_pos (by linarith) (mul_pos (by linarith) (by linarith))) (mul_pos (by linarith) (mul_pos (by linarith) (by linarith)))
    rw [e]
    exact ⟨p.le, ⟨fun q => absurd q p.ne', fun q => by omega⟩⟩

theorem side_row {m r j : ℕ} (hr : 1 ≤ r) (hrm : r + 1 < m) (hj : j < m) :
    0 ≤ side m (fun t => (t : ℝ)) j 0 + (r : ℝ) * side m (fun t => (t : ℝ)) j 1 + (r : ℝ) ^ 2 * side m (fun t => (t : ℝ)) j 2 ∧
    (side m (fun t => (t : ℝ)) j 0 + (r : ℝ) * side m (fun t => (t : ℝ)) j 1 + (r : ℝ) ^ 2 * side m (fun t => (t : ℝ)) j 2 = 0 ↔ j + 1 = r ∨ j = r) := by
  by_cases h : j + 1 < m
  · have e : side m (fun t => (t : ℝ)) j 0 + (r : ℝ) * side m (fun t => (t : ℝ)) j 1 + (r : ℝ) ^ 2 * side m (fun t => (t : ℝ)) j 2 = ((r : ℝ) - j) * (r - (j + 1)) := by
      simp only [side, h, if_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; push_cast; ring
    rw [e]
    rcases (by omega : r < j ∨ r = j ∨ r = j + 1 ∨ j + 2 ≤ r) with a | a | a | a
    · have a' : (r : ℝ) + 1 ≤ j := by exact_mod_cast a
      have p : 0 < ((r : ℝ) - j) * (r - (j + 1)) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      exact ⟨p.le, ⟨fun q => absurd q p.ne', fun q => by omega⟩⟩
    · rw [a, sub_self, zero_mul]; exact ⟨le_rfl, ⟨fun _ => Or.inr rfl, fun _ => rfl⟩⟩
    · rw [a]; push_cast; rw [sub_self, mul_zero]; exact ⟨le_rfl, ⟨fun _ => Or.inl rfl, fun _ => rfl⟩⟩
    · have a' : (j : ℝ) + 2 ≤ r := by exact_mod_cast a
      have p : 0 < ((r : ℝ) - j) * (r - (j + 1)) := mul_pos (by linarith) (by linarith)
      exact ⟨p.le, ⟨fun q => absurd q p.ne', fun q => by omega⟩⟩
  · have e : side m (fun t => (t : ℝ)) j 0 + (r : ℝ) * side m (fun t => (t : ℝ)) j 1 + (r : ℝ) ^ 2 * side m (fun t => (t : ℝ)) j 2 = (r : ℝ) * (j - r) := by
      simp only [side, h, if_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; push_cast; ring
    have a' : (r : ℝ) + 1 ≤ j := by
      have : r + 1 ≤ j := by omega
      exact_mod_cast this
    have r0 : (1 : ℝ) ≤ r := by exact_mod_cast hr
    have p : 0 < (r : ℝ) * (j - r) := mul_pos (by linarith) (by linarith)
    rw [e]
    exact ⟨p.le, ⟨fun q => absurd q p.ne', fun q => by omega⟩⟩

theorem side_col (i : ZMod (nn N1 ∅)) (a : Fin 3) : side (nn N1 ∅) (col N1 ∅) i.val a = side (nn N1 ∅) (fun t => (t : ℝ)) i.val a := by
  have hi := ZMod.val_lt i
  have h0 : col N1 ∅ 0 = ((0 : ℕ) : ℝ) := col0 (by simp only [nn]; omega)
  unfold side
  by_cases h : i.val + 1 < nn N1 ∅
  · simp only [h, if_true, col0 hi, col0 h]
  · simp only [h, if_false, col0 hi, h0]

section spec

variable {σ : Type} {x : σ → ℝ} {k r : σ → ℕ} {c₁ c₂ : σ → ι}

/-- all vertices at a special point -/
theorem spec_val (hS : Spc N1 M1 C K x k r c₁ c₂) (s : σ) (v : Vtx ι N1 M1 ∅) :
    0 ≤ T (spt (x s) (k s)) (pt (r s : ℝ)) (vec N1 M1 ∅ C v) ∧ (T (spt (x s) (k s)) (pt (r s : ℝ)) (vec N1 M1 ∅ C v) = 0 ↔ SI k r c₁ c₂ s v) := by
  obtain ⟨b1, b2, b3, b4⟩ := hS.box s
  obtain ⟨x1, x2⟩ := hS.xk s
  rcases v with i | j | c | d
  · have := side_spt (n := nn N1 ∅) (i := i.val) b1 (by simp only [nn]; omega) (ZMod.val_lt i) x1 x2
    have e : T (spt (x s) (k s)) (pt (r s : ℝ)) (vec N1 M1 ∅ C (.inl i)) = side (nn N1 ∅) (fun t => (t : ℝ)) i.val 0 + x s * side (nn N1 ∅) (fun t => (t : ℝ)) i.val 1 +
        ((2 * k s + 1) * x s - k s * (k s + 1)) * side (nn N1 ∅) (fun t => (t : ℝ)) i.val 2 := by
      rw [← side_col, ← side_col, ← side_col]; simp [T, vec, pt, spt]
    rw [e]; exact this
  · have := side_row (m := mm M1) (j := j.val) b3 (by simp only [mm]; omega) (ZMod.val_lt j)
    have e : T (spt (x s) (k s)) (pt (r s : ℝ)) (vec N1 M1 ∅ C (.inr (.inl j))) = side (mm M1) (fun t => (t : ℝ)) j.val 0 + (r s : ℝ) * side (mm M1) (fun t => (t : ℝ)) j.val 1 +
        (r s : ℝ) ^ 2 * side (mm M1) (fun t => (t : ℝ)) j.val 2 := by
      simp [T, vec, pt, spt]
    rw [e]; exact this
  · exact hS.caps s c
  · have e : T (spt (x s) (k s)) (pt (r s : ℝ)) (vec N1 M1 ∅ C (.inr (.inr (.inr d)))) =
        (k s + 1 - x s) * (cap0 N1 M1 ∅ d.1).F (k s) (r s) + (x s - k s) * (cap0 N1 M1 ∅ d.1).F ((k s + 1 : ℕ) : ℝ) (r s) := T_spt _ _ _ _
    have p : 0 < T (spt (x s) (k s)) (pt (r s : ℝ)) (vec N1 M1 ∅ C (.inr (.inr (.inr d)))) := by
      rw [e]; exact add_pos (mul_pos (by linarith) (box0 d (by omega) b4)) (mul_pos (by linarith) (box0 d b2 b4))
    exact ⟨p.le, ⟨fun q => absurd q p.ne', fun q => q.elim⟩⟩

/-- two different vertices are separated by a valid cell or by a special point -/
theorem sep (hA : Sys N1 M1 ∅ C K) (hS : Spc N1 M1 C K x k r c₁ c₂) {v v' : Vtx ι N1 M1 ∅} (h : v' ≠ v) :
    (∃ t r, ok N1 M1 ∅ C t r ∧ Inc N1 M1 ∅ C t r v ∧ ¬ Inc N1 M1 ∅ C t r v') ∨ ∃ s, SI k r c₁ c₂ s v ∧ ¬ SI k r c₁ c₂ s v' := by
  by_cases hv : Kv K v
  · left
    by_contra q
    push Not at q
    exact h (known hA hS.ne v v' hv fun t r o i => q t r o i).symm
  · right
    rcases v with i | j | i | d
    · exact absurd trivial hv
    · exact absurd trivial hv
    · by_contra q
      push Not at q
      exact h (hS.known i hv v' fun s hs => q s hs)
    · exact absurd trivial hv

theorem hpoly [Fintype σ] (hA : Sys N1 M1 ∅ C K) (hS : Spc N1 M1 C K x k r c₁ c₂) : PU6.HPoly (vec N1 M1 ∅ C) where
  span := spans hA
  pos := ⟨hL N1 M1 ∅ C, fun v => by rw [hL_apply]; exact vec_pos hA v⟩
  vert := by
    classical
    intro v
    refine ⟨(∑ t : ZMod (nn N1 ∅), ∑ q : ZMod (mm M1), if ok N1 M1 ∅ C t q ∧ Inc N1 M1 ∅ C t q v then TL (pt (col N1 ∅ t.val)) (pt (q.val : ℝ)) else 0) +
      ∑ s : σ, if SI k r c₁ c₂ s v then TL (spt (x s) (k s)) (pt (r s : ℝ)) else 0, ?_, ?_⟩
    · rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
      have z1 : ∀ t ∈ (Finset.univ : Finset (ZMod (nn N1 ∅))), (∑ q : ZMod (mm M1), if ok N1 M1 ∅ C t q ∧ Inc N1 M1 ∅ C t q v then TL (pt (col N1 ∅ t.val)) (pt (q.val : ℝ)) else 0) (vec N1 M1 ∅ C v) = 0 := by
        intro t _
        rw [LinearMap.sum_apply]
        refine Finset.sum_eq_zero fun q _ => ?_
        split_ifs with h
        · exact (form_val hA h.1 v).2.2 h.2
        · rfl
      have z2 : ∀ s ∈ (Finset.univ : Finset σ), (if SI k r c₁ c₂ s v then TL (spt (x s) (k s)) (pt (r s : ℝ)) else 0) (vec N1 M1 ∅ C v) = 0 := by
        intro s _
        split_ifs with h
        · exact (spec_val hS s v).2.2 h
        · rfl
      rw [Finset.sum_eq_zero z1, Finset.sum_eq_zero z2, add_zero]
    · intro v' ne
      have n1 : ∀ t q, 0 ≤ (if ok N1 M1 ∅ C t q ∧ Inc N1 M1 ∅ C t q v then TL (pt (col N1 ∅ t.val)) (pt (q.val : ℝ)) else 0) (vec N1 M1 ∅ C v') := by
        intro t q
        split_ifs with h
        · exact (form_val hA h.1 v').1
        · exact le_rfl
      have n2 : ∀ s : σ, 0 ≤ (if SI k r c₁ c₂ s v then TL (spt (x s) (k s)) (pt (r s : ℝ)) else 0) (vec N1 M1 ∅ C v') := by
        intro s
        split_ifs with h
        · exact (spec_val hS s v').1
        · exact le_rfl
      rw [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.sum_apply]
      simp only [LinearMap.sum_apply]
      rcases sep hA hS ne with ⟨t, q, o, h, h'⟩ | ⟨s, h, h'⟩
      · refine add_pos_of_pos_of_nonneg ?_ (Finset.sum_nonneg fun s _ => n2 s)
        refine Finset.sum_pos' (fun t _ => Finset.sum_nonneg fun q _ => n1 t q) ⟨t, Finset.mem_univ _, ?_⟩
        refine Finset.sum_pos' (fun q _ => n1 t q) ⟨q, Finset.mem_univ _, ?_⟩
        rw [if_pos ⟨o, h⟩]
        have := form_val hA o v'
        exact lt_of_le_of_ne this.1 (fun e => h' (this.2.1 e.symm))
      · refine add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun q _ => n1 t q) ?_
        refine Finset.sum_pos' (fun s _ => n2 s) ⟨s, Finset.mem_univ _, ?_⟩
        rw [if_pos h]
        have := spec_val hS s v'
        exact lt_of_le_of_ne this.1 (fun e => h' (this.2.1 e.symm))

/-- `pol` is a 4-polytope -/
theorem poly [Finite ι] [Fintype σ] (hA : Sys N1 M1 ∅ C K) (hS : Spc N1 M1 C K x k r c₁ c₂) : PU6.IsPolytope (pol N1 M1 ∅ C) := by
  have := Fintype.ofFinite (Vtx ι N1 M1 ∅)
  exact poly_chart (tht hA) (vec N1 M1 ∅ C) (hpoly hA hS) (pol N1 M1 ∅ C) (fun v => hgt N1 M1 ∅ C (vec N1 M1 ∅ C v)) (vec_pos hA) (tht_pol hA)

/-- a form that is >= 0 at all vertices gives a face -/
theorem face_of (hA : Sys N1 M1 ∅ C K) (φ : Dual ℝ (Fin 5 → ℝ)) (I : Vtx ι N1 M1 ∅ → Prop) (h : ∀ v, 0 ≤ φ (vec N1 M1 ∅ C v) ∧ (φ (vec N1 M1 ∅ C v) = 0 ↔ I v)) :
    PU6.IsFace (pol N1 M1 ∅ C) {v | I v} := by
  obtain ⟨b, a, h'⟩ := chart_form hA φ
  refine ⟨b, a, fun v => ?_, ?_⟩
  · have := (h v).1
    rw [h' v] at this
    exact nonneg_of_mul_nonneg_right this (vec_pos hA v)
  · ext v
    show I v ↔ b + ∑ k, a k * pol N1 M1 ∅ C v k = 0
    rw [← (h v).2, h' v, mul_eq_zero]
    exact ⟨fun k => k.resolve_left (vec_pos hA v).ne', Or.inr⟩

theorem face_cell (hA : Sys N1 M1 ∅ C K) {t : ZMod (nn N1 ∅)} {q : ZMod (mm M1)} (o : ok N1 M1 ∅ C t q) : PU6.IsFace (pol N1 M1 ∅ C) {v | Inc N1 M1 ∅ C t q v} :=
  face_of hA (TL (pt (col N1 ∅ t.val)) (pt (q.val : ℝ))) _ (form_val hA o)

theorem face_spec (hA : Sys N1 M1 ∅ C K) (hS : Spc N1 M1 C K x k r c₁ c₂) (s : σ) : PU6.IsFace (pol N1 M1 ∅ C) {v | SI k r c₁ c₂ s v} :=
  face_of hA (TL (spt (x s) (k s)) (pt (r s : ℝ))) _ (spec_val hS s)

end spec

end

end PT4.Acn
