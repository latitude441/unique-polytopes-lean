/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Caps.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. n is a natural number, indices t, r, i, j are residues modulo n, E is a real vector space, V_i and U_j (i, j residues) are vectors of E, F(t,r) is a linear form on E for each cell (t,r), and "ok" is a set of cells, the valid cells. The hypothesis Side says:
(S1) for each valid cell (t,r) and each i: F(t,r)(V_i) >= 0, with equality exactly if t = i or t = i+1;
(S2) for each valid cell (t,r) and each j: F(t,r)(U_j) >= 0, with equality exactly if r = j or r = j+1;
(S3) for each j there are three columns i1, i2, i3, pairwise at cyclic distance at least 3, such that (i1,j), (i2,j), (i3,j) are centres of domino caps. (i,j) is the centre of a domino cap if the six cells (i-1,j), (i+2,j), (i,j+1), (i+1,j+1), (i,j-1), (i+1,j-1) are valid and there is a vector W with F(t,r)(W) >= 0 at every valid cell and with equality exactly at these six cells.
(Side has two more clauses, on a domino in each column and on plus caps; this file does not use them.) The result (planes) is: if n >= 10 and dim E = 5, then all vectors U_k lie in the span of U_(j-1), U_j, U_(j+1), for each j. So the U-polygon spans a space of dimension at most 3.

Residues (nz, nz1, nz2, nz3). A natural number k with 0 < k < 10 <= n is not divisible by n, so it is not 0 modulo n. Hence 1, 2, 3 are not 0 modulo n, and neighbouring indices such as j-2, j-1, j, j+1, j+2 are different where this is needed.

Signs. two: let c P + d R = 0 and c' P' + d' R' = 0 with P, P' > 0, and let c' P + d' R > 0 and c P' + d R' > 0. Put D = R P' - R' P. Multiply the first inequality by P' and use the second equation: d' D > 0. Multiply the second inequality by P and use the first equation: -d D > 0. The product is -(d d') D^2 > 0, so d d' < 0. three: if ab < 0 and ac < 0, then a^2 (bc) = (ab)(ac) > 0, so bc < 0 is impossible.

Reading the table. v0, u0, vp, up are (S1) and (S2) split into the zero case and the positive case. row: (S3) gives in each row r a domino with centre (i,r), and its cell (i-1,r) is valid. row2: one of the cells (i1 - 1, r), (i2 - 1, r) is in neither of the columns i, i+1, because i1 and i2 have distance at least 3.

ind3. Let a U_(r-1) + b U_r + c U_(r+1) = 0. Apply the form of a valid cell in row r: it is 0 at U_(r-1) and U_r and positive at U_(r+1), so c = 0. Apply the form of a valid cell in row r+1: it is 0 at U_r and U_(r+1) and positive at U_(r-1), so a = 0. Apply the form of a valid cell in row r-1: it is positive at U_r, so b = 0.

ind5. Let (i,r) and (i+1,r) be valid and a V_(i-1) + b V_i + c V_(i+1) + d U_(r-1) + e U_r = 0. F(i,r) is 0 at V_(i-1), V_i, U_(r-1), U_r and positive at V_(i+1), so c = 0. F(i+1,r) is 0 at V_i, V_(i+1), U_(r-1), U_r and positive at V_(i-1), so a = 0. By row2 there is a valid cell (t,r) with t different from i and i+1; its form is 0 at U_(r-1), U_r and positive at V_i, so b = 0. Then d = e = 0 by ind3.

comb. Let dim E = 5, let (i,r), (i+1,r) be valid and let W be 0 under both forms. The five vectors of ind5 are independent, so they are a basis, and W = g0 V_(i-1) + g1 V_i + g2 V_(i+1) + g3 U_(r-1) + g4 U_r. F(i,r)(W) = 0 gives g2 = 0 and F(i+1,r)(W) = 0 gives g0 = 0. So W is a combination of V_i, U_(r-1), U_r.

capV. Suppose that U_(j-2), U_(j-1), U_j, U_(j+1) are independent, and let W be the vector of a domino with centre (i,j). By comb for the row j+1, W = a V_i + b U_j + c U_(j+1). By comb for the row j-1, W = a' V_i + b' U_(j-2) + c' U_(j-1). If a = a', the difference is a relation between the four U-vectors, so b = c = 0 and W = a V_i. The form of (i-1,j) is 0 at W and positive at V_i, so a = 0 and W = 0. But there is a valid cell in the row j+2, and it is not one of the six cells, because 1, 2, 3 are not 0 modulo n; so its form is not 0 at W. This is a contradiction. So a is not a', and V_i = (a - a')^(-1) (b' U_(j-2) + c' U_(j-1) - b U_j - c U_(j+1)).

val. If (i,j-1) is valid, then its form has the values 0, 0, positive, positive at U_(j-2), U_(j-1), U_j, U_(j+1), by (S2) and because 1, 2, 3 are not 0 modulo n.

dep. The four vectors U_(j-2), ..., U_(j+1) are not independent. Suppose that they are. Take the three dominoes of (S3) in row j. By capV, V_(i1), V_(i2), V_(i3) are combinations of the four vectors; let d1, d2, d3 be their coefficients of U_(j+1), and c1, c2, c3 their coefficients of U_j. For two of the dominoes, with columns i and i', put P = F(i,j-1)(U_j) > 0, R = F(i,j-1)(U_(j+1)), and P', R' for i'. Since F(i,j-1)(V_i) = 0, val gives c P + d R = 0, and in the same way c' P' + d' R' = 0. Since i and i' are at distance at least 3, F(i,j-1)(V_(i')) > 0 and F(i',j-1)(V_i) > 0, that is, c' P + d' R > 0 and c P' + d R' > 0. So d d' < 0 by two. This holds for all three pairs, against three.

next. By dep there is a relation a U_(j-2) + b U_(j-1) + c U_j + d U_(j+1) = 0 that is not trivial. If d = 0, it is a relation between the three neighbours U_(j-2), U_(j-1), U_j, and ind3 (with r = j-1) makes it trivial. So d is not 0, and U_(j+1) is a combination of the three vectors before it.

planes. Let S be the span of U_(j-1), U_j, U_(j+1). By induction on m, U_(j-1+m), U_(j+m), U_(j+1+m) are in S: the case m = 0 is clear, and next gives the step. Each residue k is j + m for a natural number m, so U_k is in S.

The other results of the file.
In every realization of a capped free sum the vertices of one polygon lie in one plane (as vectors: in one 3-dimensional space, which is spanned by any three neighbours).
Step 1. `Pl.ind3`: U(r-1), U r, U(r+1) are independent: apply to a relation a valid form of row r (it kills U(r-1), U r and is > 0 at U(r+1)), of row r+1 (> 0 at U(r-1)) and of row r-1 (> 0 at U r). `Pl.ind5`: if (i,r), (i+1,r) are valid, then V(i-1), V i, V(i+1), U(r-1), U r are independent: F(i,r) is > 0 only at V(i+1), F(i+1,r) only at V(i-1), a valid form of row r with a column outside {i,i+1} only at the V's (`Pl.row2`: two dominoes of the row at distance >= 3 give one). So they are a basis (dimension 5), and `Pl.comb`: a vector killed by F(i,r) and F(i+1,r) is a combination of V i, U(r-1), U r.
Step 2. Suppose U(j-2), U(j-1), U j, U(j+1) are independent. The vertex W of a domino D(i,j) is a combination of V i, U j, U(j+1) (row j+1) and of V i, U(j-2), U(j-1) (row j-1). If V i has the same coefficient in both, then W is a multiple of V i, and F(i-1,j) gives W = 0, against a valid cell of row j+2. So V i = c1 U(j-2) + c2 U(j-1) + c3 U j + c4 U(j+1) (`Pl.capV`). For three dominoes i_1, i_2, i_3 at distance >= 3 let P_s, R_s > 0 be the values of F(i_s,j-1) at U j, U(j+1). This form gives c3(s) P_s + c4(s) R_s = 0 and c3(s') P_s + c4(s') R_s > 0 for s' /= s. So c4(s') (R_s/P_s - R_s'/P_s') > 0, so c4(s) and c4(s') have opposite signs for each pair: impossible for three numbers (`Pl.three`). So the four vectors are dependent (`Pl.dep`), and by Step 1 U(j+1) is in the span of the three before it. Induction around Z/n gives the statement.

Notes on the statements. It is for every realization (every F, V, U with the zero pattern), not near one. Of `Side` only fv, fu, dom3 are used (not dom1, plus). No cited theorem, no table.

=== STATEMENTS
* nz : For natural numbers n >= 10 and k with 0 < k < 10, the residue of k modulo n is not 0.
  Reader verdict: FAITHFUL
* nz1 : For n >= 10, 1 is not 0 in the ring Z mod n.
  Reader verdict: FAITHFUL
* nz2 : For n >= 10, 2 is not 0 in the ring Z mod n.
  Reader verdict: FAITHFUL
* nz3 : For n >= 10, 3 is not 0 in the ring Z mod n.
  Reader verdict: FAITHFUL
* two : Let c, d, c', d', P, R, P', R' be real numbers with P > 0, P' > 0, c P + d R = 0, c' P' + d' R' = 0, 0 < c' P + d' R and 0 < c P' + d R'. Then d d' < 0.
  Reader verdict: FAITHFUL
* three : There are no real numbers a, b, c with ab < 0, ac < 0 and bc < 0.
  Reader verdict: FAITHFUL
* v0 : Assume Side (the table of the forms F(t,r) at the vectors V_i, U_j, and the caps; see the hand proof). If the cell (t,r) is valid and t = i or t = i+1, then F(t,r)(V_i) = 0. No condition on n or on dim E.
  Reader verdict: FAITHFUL
* u0 : Assume Side. If the cell (t,r) is valid and r = j or r = j+1, then F(t,r)(U_j) = 0. No condition on n or on dim E.
  Reader verdict: FAITHFUL
* vp : Assume Side. If the cell (t,r) is valid, t is not i and t is not i+1, then F(t,r)(V_i) > 0. No condition on n or on dim E.
  Reader verdict: FAITHFUL
* up : Assume Side. If the cell (t,r) is valid, r is not j and r is not j+1, then F(t,r)(U_j) > 0. No condition on n or on dim E.
  Reader verdict: FAITHFUL
* row : Assume Side. For each row r there is a column t such that the cell (t,r) is valid.
  Reader verdict: FAITHFUL
* ind3 : Assume n >= 10 and Side. For each residue r and all real a, b, c: if a U_(r-1) + b U_r + c U_(r+1) = 0, then a = b = c = 0.
  Reader verdict: FAITHFUL
* ind5 : Assume n >= 10 and Side, and let the cells (i,r) and (i+1,r) be valid. For all real a, b, c, d, e: if a V_(i-1) + b V_i + c V_(i+1) + d U_(r-1) + e U_r = 0, then a = b = c = d = e = 0.
  Reader verdict: FAITHFUL
* comb : Assume n >= 10, Side, E of finite dimension 5, and that the cells (i,r) and (i+1,r) are valid. If W in E satisfies F(i,r)(W) = 0 and F(i+1,r)(W) = 0, then there are real a, b, c with W = a V_i + b U_(r-1) + c U_r.
  Reader verdict: FAITHFUL
* capV : Assume n >= 10, Side, E of finite dimension 5, and that a U_(j-2) + b U_(j-1) + c U_j + d U_(j+1) = 0 implies a = b = c = d = 0. If (i,j) is the centre of a domino cap (the six cells (i-1,j), (i+2,j), (i,j+1), (i+1,j+1), (i,j-1), (i+1,j-1) are valid, and some vector has values >= 0 at all valid cells and the value 0 exactly at these six), then V_i = a U_(j-2) + b U_(j-1) + c U_j + d U_(j+1) for some real a, b, c, d.
  Reader verdict: FAITHFUL
* val : Assume n >= 10 and Side, and let the cell (i,j-1) be valid. Then F(i,j-1) is 0 at U_(j-2) and at U_(j-1), and it is positive at U_j and at U_(j+1).
  Reader verdict: FAITHFUL
* dep : Assume n >= 10, Side and E of finite dimension 5. For each j the vectors U_(j-2), U_(j-1), U_j, U_(j+1) are linearly dependent: it is not true that a U_(j-2) + b U_(j-1) + c U_j + d U_(j+1) = 0 implies a = b = c = d = 0 for all real a, b, c, d.
  Reader verdict: FAITHFUL
* next : Assume n >= 10, Side and E of finite dimension 5. For each j there are real a, b, c with U_(j+1) = a U_(j-2) + b U_(j-1) + c U_j.
  Reader verdict: FAITHFUL
* planes : Assume n >= 10 (n is a non-zero natural number), Side and E of finite dimension 5. For all residues j and k there are real a, b, c with U_k = a U_(j-1) + b U_j + c U_(j+1). The statement is for the family U only; it is applied to V with the two families exchanged.
  Reader verdict: FAITHFUL
* row2 : Each row has a valid cell outside the columns i, i+1
-/

/-! # Caps: planes

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module

namespace PT4.Cap

namespace Pl

/-! ## 1. Residues and signs -/

theorem nz {n : ℕ} (hn : 10 ≤ n) (k : ℕ) (h0 : 0 < k) (h1 : k < 10) : ((k : ℕ) : ZMod n) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff (ZMod n) n k] at h
  have := Nat.le_of_dvd h0 h
  omega

theorem nz1 {n : ℕ} (hn : 10 ≤ n) : (1 : ZMod n) ≠ 0 := by simpa using nz hn 1 (by norm_num) (by norm_num)

theorem nz2 {n : ℕ} (hn : 10 ≤ n) : (2 : ZMod n) ≠ 0 := by simpa using nz hn 2 (by norm_num) (by norm_num)

theorem nz3 {n : ℕ} (hn : 10 ≤ n) : (3 : ZMod n) ≠ 0 := by simpa using nz hn 3 (by norm_num) (by norm_num)

/-- the sign argument for one pair of caps -/
theorem two {c d c' d' P R P' R' : ℝ} (hP : 0 < P) (hP' : 0 < P') (e : c * P + d * R = 0) (e' : c' * P' + d' * R' = 0)
    (g : 0 < c' * P + d' * R) (g' : 0 < c * P' + d * R') : d * d' < 0 := by
  have h1 : 0 < d' * (R * P' - R' * P) := by
    have : (c' * P + d' * R) * P' = d' * (R * P' - R' * P) + (c' * P' + d' * R') * P := by ring
    rw [e', zero_mul, add_zero] at this
    rw [← this]; exact mul_pos g hP'
  have h2 : 0 < d * (R' * P - R * P') := by
    have : (c * P' + d * R') * P = d * (R' * P - R * P') + (c * P + d * R) * P' := by ring
    rw [e, zero_mul, add_zero] at this
    rw [← this]; exact mul_pos g' hP
  have h3 : 0 < -(d * d') * (R * P' - R' * P) ^ 2 := by
    have := mul_pos h1 h2
    have e3 : d' * (R * P' - R' * P) * (d * (R' * P - R * P')) = -(d * d') * (R * P' - R' * P) ^ 2 := by ring
    rwa [e3] at this
  by_contra h
  have h4 : 0 ≤ d * d' := not_lt.1 h
  have := mul_nonneg h4 (sq_nonneg (R * P' - R' * P))
  linarith

/-- three numbers do not have pairwise opposite signs -/
theorem three {a b c : ℝ} (h1 : a * b < 0) (h2 : a * c < 0) (h3 : b * c < 0) : False := by
  have h := mul_pos_of_neg_of_neg h1 h2
  have e : a * b * (a * c) = a ^ 2 * (b * c) := by ring
  rw [e] at h
  have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg a) h3.le
  linarith

section

variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {V U : ZMod n → E} {F : ZMod n → ZMod n → Dual ℝ E} {ok : ZMod n → ZMod n → Prop}

/-! ## 2. The table read as zeros and signs -/

theorem v0 (h : Side V U F ok) {t r i : ZMod n} (hok : ok t r) (e : t = i ∨ t = i + 1) : F t r (V i) = 0 := (h.fv t r hok i).2.2 e

theorem u0 (h : Side V U F ok) {t r j : ZMod n} (hok : ok t r) (e : r = j ∨ r = j + 1) : F t r (U j) = 0 := (h.fu t r hok j).2.2 e

theorem vp (h : Side V U F ok) {t r i : ZMod n} (hok : ok t r) (h1 : t ≠ i) (h2 : t ≠ i + 1) : 0 < F t r (V i) :=
  lt_of_le_of_ne (h.fv t r hok i).1 fun e => ((h.fv t r hok i).2.1 e.symm).elim h1 h2

theorem up (h : Side V U F ok) {t r j : ZMod n} (hok : ok t r) (h1 : r ≠ j) (h2 : r ≠ j + 1) : 0 < F t r (U j) :=
  lt_of_le_of_ne (h.fu t r hok j).1 fun e => ((h.fu t r hok j).2.1 e.symm).elim h1 h2

/-- each row has a valid cell -/
theorem row (h : Side V U F ok) (r : ZMod n) : ∃ t, ok t r := by
  obtain ⟨i, _, _, _, _, _, d, _⟩ := h.dom3 r
  exact ⟨i - 1, d.1.1⟩

/-- each row has a valid cell outside the columns i, i+1 -/
theorem row2 (h : Side V U F ok) (r i : ZMod n) : ∃ t, ok t r ∧ t ≠ i ∧ t ≠ i + 1 := by
  obtain ⟨a, b, _, f, _, _, d, d', _⟩ := h.dom3 r
  obtain ⟨f1, f2, _, f4, _⟩ := f
  by_cases h1 : a - 1 = i
  · refine ⟨b - 1, d'.1.1, fun e => f1 ?_, fun e => f4 ?_⟩
    · linear_combination h1 - e
    · linear_combination e - h1
  by_cases h2 : a - 1 = i + 1
  · refine ⟨b - 1, d'.1.1, fun e => f2 ?_, fun e => f1 ?_⟩
    · linear_combination h2 - e
    · linear_combination h2 - e
  exact ⟨a - 1, d.1.1, h1, h2⟩

/-! ## 3. Step 1: independence -/

/-- (1a) three neighbours are independent -/
theorem ind3 (hn : 10 ≤ n) (h : Side V U F ok) (r : ZMod n) {a b c : ℝ} (e : a • U (r - 1) + b • U r + c • U (r + 1) = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have n1 := nz1 hn
  have n2 := nz2 hn
  have hc : c = 0 := by
    obtain ⟨t, ht⟩ := row h r
    have e1 := congrArg (F t r) e
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at e1
    rw [u0 h ht (.inr (by ring)), u0 h ht (.inl rfl)] at e1
    have p1 := up h ht (j := r + 1) (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x))
    have : c * F t r (U (r + 1)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right p1.ne'
  have ha : a = 0 := by
    obtain ⟨t, ht⟩ := row h (r + 1)
    have e1 := congrArg (F t (r + 1)) e
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at e1
    rw [u0 h ht (j := r) (.inr rfl), u0 h ht (j := r + 1) (.inl rfl)] at e1
    have p1 := up h ht (j := r - 1) (fun x => n2 (by linear_combination x)) (fun x => n1 (by linear_combination x))
    have : a * F t (r + 1) (U (r - 1)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right p1.ne'
  refine ⟨ha, ?_, hc⟩
  obtain ⟨t, ht⟩ := row h (r - 1)
  have e1 := congrArg (F t (r - 1)) e
  rw [ha, hc] at e1
  simp only [map_add, map_smul, smul_eq_mul, map_zero, zero_mul, zero_add, add_zero] at e1
  have p1 := up h ht (j := r) (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x))
  exact (mul_eq_zero.1 e1).resolve_right p1.ne'

/-- (1b), (1c) three neighbours of one polygon and an edge of the other one are independent -/
theorem ind5 (hn : 10 ≤ n) (h : Side V U F ok) (i r : ZMod n) (o1 : ok i r) (o2 : ok (i + 1) r) {a b c d e : ℝ}
    (q : a • V (i - 1) + b • V i + c • V (i + 1) + d • U (r - 1) + e • U r = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  have n1 := nz1 hn
  have n2 := nz2 hn
  have hc : c = 0 := by
    have e1 := congrArg (F i r) q
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at e1
    rw [v0 h o1 (i := i - 1) (.inr (by ring)), v0 h o1 (i := i) (.inl rfl), u0 h o1 (j := r - 1) (.inr (by ring)), u0 h o1 (j := r) (.inl rfl)] at e1
    have p1 := vp h o1 (i := i + 1) (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x))
    have : c * F i r (V (i + 1)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right p1.ne'
  have ha : a = 0 := by
    have e1 := congrArg (F (i + 1) r) q
    simp only [map_add, map_smul, smul_eq_mul, map_zero] at e1
    rw [v0 h o2 (i := i) (.inr rfl), v0 h o2 (i := i + 1) (.inl rfl), u0 h o2 (j := r - 1) (.inr (by ring)), u0 h o2 (j := r) (.inl rfl)] at e1
    have p1 := vp h o2 (i := i - 1) (fun x => n2 (by linear_combination x)) (fun x => n1 (by linear_combination x))
    have : a * F (i + 1) r (V (i - 1)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right p1.ne'
  have hb : b = 0 := by
    obtain ⟨t, ht, t1, t2⟩ := row2 h r i
    have e1 := congrArg (F t r) q
    rw [ha, hc] at e1
    simp only [map_add, map_smul, smul_eq_mul, map_zero, zero_mul, zero_add, add_zero] at e1
    rw [u0 h ht (j := r - 1) (.inr (by ring)), u0 h ht (j := r) (.inl rfl)] at e1
    have p1 := vp h ht t1 t2
    have : b * F t r (V i) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right p1.ne'
  rw [ha, hb, hc] at q
  have q' : d • U (r - 1) + e • U r + (0 : ℝ) • U (r + 1) = 0 := by simpa using q
  obtain ⟨hd, he, _⟩ := ind3 hn h r q'
  exact ⟨ha, hb, hc, hd, he⟩

/-- a vector on the cells (i,r), (i+1,r) is a combination of their three common vertices -/
theorem comb [FiniteDimensional ℝ E] (hn : 10 ≤ n) (hd : finrank ℝ E = 5) (h : Side V U F ok) (i r : ZMod n) (o1 : ok i r) (o2 : ok (i + 1) r) (W : E)
    (w1 : F i r W = 0) (w2 : F (i + 1) r W = 0) : ∃ a b c : ℝ, W = a • V i + b • U (r - 1) + c • U r := by
  have n1 := nz1 hn
  have n2 := nz2 hn
  have li : LinearIndependent ℝ ![V (i - 1), V i, V (i + 1), U (r - 1), U r] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_five] at hg
    obtain ⟨a0, a1, a2, a3, a4⟩ := ind5 hn h i r o1 o2 hg
    intro k
    fin_cases k
    · exact a0
    · exact a1
    · exact a2
    · exact a3
    · exact a4
  have sp := li.span_eq_top_of_card_eq_finrank' (by simp [hd])
  have hW : W ∈ Submodule.span ℝ (Set.range ![V (i - 1), V i, V (i + 1), U (r - 1), U r]) := by rw [sp]; trivial
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hW
  rw [Fin.sum_univ_five] at hg
  have q : g 0 • V (i - 1) + g 1 • V i + g 2 • V (i + 1) + g 3 • U (r - 1) + g 4 • U r = W := hg
  have hc : g 2 = 0 := by
    have e1 := congrArg (F i r) q
    simp only [map_add, map_smul, smul_eq_mul] at e1
    rw [w1, v0 h o1 (i := i - 1) (.inr (by ring)), v0 h o1 (i := i) (.inl rfl), u0 h o1 (j := r - 1) (.inr (by ring)), u0 h o1 (j := r) (.inl rfl)] at e1
    have p1 := vp h o1 (i := i + 1) (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x))
    have : g 2 * F i r (V (i + 1)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right p1.ne'
  have ha : g 0 = 0 := by
    have e1 := congrArg (F (i + 1) r) q
    simp only [map_add, map_smul, smul_eq_mul] at e1
    rw [w2, v0 h o2 (i := i) (.inr rfl), v0 h o2 (i := i + 1) (.inl rfl), u0 h o2 (j := r - 1) (.inr (by ring)), u0 h o2 (j := r) (.inl rfl)] at e1
    have p1 := vp h o2 (i := i - 1) (fun x => n2 (by linear_combination x)) (fun x => n1 (by linear_combination x))
    have : g 0 * F (i + 1) r (V (i - 1)) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right p1.ne'
  refine ⟨g 1, g 3, g 4, ?_⟩
  rw [← q, ha, hc]
  simp

/-! ## 4. Step 2: four neighbours are dependent -/

/-- if U(j-2), .., U(j+1) are independent, then V i is in their span for each domino D(i,j) -/
theorem capV [FiniteDimensional ℝ E] (hn : 10 ≤ n) (hd : finrank ℝ E = 5) (h : Side V U F ok) (j : ZMod n)
    (H : ∀ a b c d : ℝ, a • U (j - 2) + b • U (j - 1) + c • U j + d • U (j + 1) = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) (i : ZMod n) (D : Dom F ok i j) :
    ∃ a b c d : ℝ, V i = a • U (j - 2) + b • U (j - 1) + c • U j + d • U (j + 1) := by
  have n1 := nz1 hn
  have n2 := nz2 hn
  have n3 := nz3 hn
  obtain ⟨⟨o1, _, o3, o4, o5, o6⟩, W, hW⟩ := D
  obtain ⟨a, b, c, q⟩ := comb hn hd h i (j + 1) o3 o4 W ((hW _ _ o3).2.2 (.inr ⟨.inl rfl, .inl rfl⟩)) ((hW _ _ o4).2.2 (.inr ⟨.inl rfl, .inr rfl⟩))
  obtain ⟨a', b', c', q'⟩ := comb hn hd h i (j - 1) o5 o6 W ((hW _ _ o5).2.2 (.inr ⟨.inr rfl, .inl rfl⟩)) ((hW _ _ o6).2.2 (.inr ⟨.inr rfl, .inr rfl⟩))
  rw [show j + 1 - 1 = j by ring] at q
  rw [show j - 1 - 1 = j - 2 by ring] at q'
  by_cases haa : a = a'
  · exfalso
    have z : (-b') • U (j - 2) + (-c') • U (j - 1) + b • U j + c • U (j + 1) = 0 := by
      have : a • V i + b • U j + c • U (j + 1) = a • V i + b' • U (j - 2) + c' • U (j - 1) := by rw [← q, q', haa]
      linear_combination (norm := module) this
    obtain ⟨_, _, hb, hc⟩ := H _ _ _ _ z
    have q2 : W = a • V i := by rw [q, hb, hc]; simp
    have e1 := (hW _ _ o1).2.2 (.inl ⟨rfl, .inl rfl⟩)
    rw [q2, map_smul, smul_eq_mul] at e1
    have p1 := vp h o1 (i := i) (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x))
    have ha : a = 0 := (mul_eq_zero.1 e1).resolve_right p1.ne'
    have q3 : W = 0 := by rw [q2, ha, zero_smul]
    obtain ⟨t, ht⟩ := row h (j + 2)
    have e2 : F t (j + 2) W = 0 := by rw [q3, map_zero]
    rcases (hW _ _ ht).2.1 e2 with ⟨x, _⟩ | ⟨x | x, _⟩
    · exact n2 (by linear_combination x)
    · exact n1 (by linear_combination x)
    · exact n3 (by linear_combination x)
  · have hne : a - a' ≠ 0 := sub_ne_zero.2 haa
    have z : (a - a') • V i = b' • U (j - 2) + c' • U (j - 1) + (-b) • U j + (-c) • U (j + 1) := by
      have : a • V i + b • U j + c • U (j + 1) = a' • V i + b' • U (j - 2) + c' • U (j - 1) := by rw [← q, q']
      linear_combination (norm := module) this
    refine ⟨(a - a')⁻¹ * b', (a - a')⁻¹ * c', (a - a')⁻¹ * (-b), (a - a')⁻¹ * (-c), ?_⟩
    calc V i = (a - a')⁻¹ • ((a - a') • V i) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      _ = _ := by rw [z]; simp only [smul_add, smul_smul]

/-- the values of the form of the cell (i,j-1) at the four vertices -/
theorem val (hn : 10 ≤ n) (h : Side V U F ok) (j i : ZMod n) (o : ok i (j - 1)) :
    F i (j - 1) (U (j - 2)) = 0 ∧ F i (j - 1) (U (j - 1)) = 0 ∧ 0 < F i (j - 1) (U j) ∧ 0 < F i (j - 1) (U (j + 1)) := by
  have n1 := nz1 hn
  have n2 := nz2 hn
  have n3 := nz3 hn
  exact ⟨u0 h o (.inr (by ring)), u0 h o (.inl rfl), up h o (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x)),
    up h o (fun x => n2 (by linear_combination -x)) (fun x => n3 (by linear_combination -x))⟩

/-- the claim of Step 2 -/
theorem dep [FiniteDimensional ℝ E] (hn : 10 ≤ n) (hd : finrank ℝ E = 5) (h : Side V U F ok) (j : ZMod n) :
    ¬ ∀ a b c d : ℝ, a • U (j - 2) + b • U (j - 1) + c • U j + d • U (j + 1) = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  intro H
  obtain ⟨i₁, i₂, i₃, f12, f13, f23, D1, D2, D3⟩ := h.dom3 j
  have pair : ∀ i i', Far i i' → Dom F ok i j → Dom F ok i' j → ∀ a b c d a' b' c' d' : ℝ,
      V i = a • U (j - 2) + b • U (j - 1) + c • U j + d • U (j + 1) →
      V i' = a' • U (j - 2) + b' • U (j - 1) + c' • U j + d' • U (j + 1) → d * d' < 0 := by
    intro i i' f D D' a b c d a' b' c' d' q q'
    obtain ⟨f1, f2, _, f4, _⟩ := f
    have o := D.1.2.2.2.2.1
    have o' := D'.1.2.2.2.2.1
    obtain ⟨z1, z2, p1, _⟩ := val hn h j i o
    obtain ⟨z1', z2', p1', _⟩ := val hn h j i' o'
    have e1 := v0 h o (i := i) (.inl rfl)
    have e2 := v0 h o' (i := i') (.inl rfl)
    have g1 := vp h o (i := i') f1 f2
    have g2 := vp h o' (i := i) (fun x => f1 x.symm) f4
    rw [q] at e1 g2
    rw [q'] at e2 g1
    simp only [map_add, map_smul, smul_eq_mul, z1, z2, z1', z2', mul_zero, zero_add] at e1 e2 g1 g2
    exact two p1 p1' e1 e2 g1 g2
  obtain ⟨_, _, _, _, q1⟩ := capV hn hd h j H i₁ D1
  obtain ⟨_, _, _, _, q2⟩ := capV hn hd h j H i₂ D2
  obtain ⟨_, _, _, _, q3⟩ := capV hn hd h j H i₃ D3
  exact three (pair _ _ f12 D1 D2 _ _ _ _ _ _ _ _ q1 q2) (pair _ _ f13 D1 D3 _ _ _ _ _ _ _ _ q1 q3) (pair _ _ f23 D2 D3 _ _ _ _ _ _ _ _ q2 q3)

/-- each vertex is in the span of the three before it -/
theorem next [FiniteDimensional ℝ E] (hn : 10 ≤ n) (hd : finrank ℝ E = 5) (h : Side V U F ok) (j : ZMod n) :
    ∃ a b c : ℝ, U (j + 1) = a • U (j - 2) + b • U (j - 1) + c • U j := by
  have H := dep hn hd h j
  push Not at H
  obtain ⟨a, b, c, d, e, hne⟩ := H
  have hd0 : d ≠ 0 := by
    intro hd0
    have q : a • U (j - 1 - 1) + b • U (j - 1) + c • U (j - 1 + 1) = 0 := by
      rw [show j - 1 - 1 = j - 2 by ring, show j - 1 + 1 = j by ring]
      rw [hd0, zero_smul, add_zero] at e
      exact e
    obtain ⟨ha, hb, hc⟩ := ind3 hn h (j - 1) q
    exact hne ha hb hc hd0
  refine ⟨-(d⁻¹ * a), -(d⁻¹ * b), -(d⁻¹ * c), ?_⟩
  have e' : d • U (j + 1) = -(a • U (j - 2) + b • U (j - 1) + c • U j) := by linear_combination (norm := module) e
  calc U (j + 1) = d⁻¹ • (d • U (j + 1)) := by rw [smul_smul, inv_mul_cancel₀ hd0, one_smul]
    _ = _ := by rw [e']; simp only [smul_neg, smul_add, smul_smul, neg_smul, neg_add]

end

end Pl

section

variable {n : ℕ} [NeZero n]

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {V U : ZMod n → E} {F : ZMod n → ZMod n → Dual ℝ E} {ok : ZMod n → ZMod n → Prop}

theorem planes (hn : 10 ≤ n) (hd : finrank ℝ E = 5) (h : Side V U F ok) (j k : ZMod n) :
    ∃ a b c : ℝ, U k = a • U (j - 1) + b • U j + c • U (j + 1) := by
  let S := Submodule.span ℝ ({U (j - 1), U j, U (j + 1)} : Set E)
  have key : ∀ m : ℕ, U (j - 1 + m) ∈ S ∧ U (j + m) ∈ S ∧ U (j + 1 + m) ∈ S := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.cast_zero, add_zero]
      exact ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp), Submodule.subset_span (by simp)⟩
    | succ m ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      have e1 : j - 1 + ((m + 1 : ℕ) : ZMod n) = j + m := by push_cast; ring
      have e2 : j + ((m + 1 : ℕ) : ZMod n) = j + 1 + m := by push_cast; ring
      have e3 : j + 1 + ((m + 1 : ℕ) : ZMod n) = j + 1 + m + 1 := by push_cast; ring
      rw [e1, e2, e3]
      refine ⟨h2, h3, ?_⟩
      obtain ⟨a, b, c, q⟩ := Pl.next hn hd h (j + 1 + m)
      rw [show j + 1 + (m : ZMod n) - 2 = j - 1 + m by ring, show j + 1 + (m : ZMod n) - 1 = j + m by ring] at q
      rw [q]
      exact S.add_mem (S.add_mem (S.smul_mem _ h1) (S.smul_mem _ h2)) (S.smul_mem _ h3)
  have hk : U k ∈ S := by
    have := (key (k - j).val).2.1
    rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this
  obtain ⟨a, b, c, q⟩ := Submodule.mem_span_triple.1 hk
  exact ⟨a, b, c, q.symm⟩

end

end PT4.Cap
