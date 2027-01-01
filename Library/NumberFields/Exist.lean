/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NumberFields.Layout
public import Library.OneField.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorem 10.2, the parts that the polytope exists, that open cells give faces, and that it has coordinates in each field that contains the numbers of Y, Projectively unique polytopes in every dimension at least four: their number and their fields of realization.

Objects. An arithmetic system (ArithSys) has natural numbers N1, M1, a finite set X of non-integral real numbers in (0, N1), and ellipses C_i with positive coefficients la, mu, rho; its conditions are those of the file with the definitions. The columns col(t), 0 <= t < nn, are the integers 0, ..., N1+100 and the members of X in increasing order. The rows are 0, ..., mm-1 with mm = M1+101. cap(c) are all caps: the C_i and the caps C0 of the completion. A cell (t,r) is valid (ok) if no cap is negative there. TT(t,r)(e) = e_0 + e_1 p + e_2 p^2 + e_3 r + e_4 r^2 with p = col(t). vec(v) is the vector of R^5 of a vertex v: a side of the column polygon, a side of the row polygon, or a cap. Inc(t,r) is the set of the vertices on the cell. hgt is the sum of the forms TT(t,r) of all valid cells, and pol(v) = (vec(v)_1, ..., vec(v)_4)/hgt(vec(v)).

Used from imported files (all for an arithmetic system): the columns are strictly increasing; each row and each column has, for any two excluded places, a valid cell at another place (row_free, col_free); rim cells are valid (rim_ok); each cap has a valid cell outside its rim (off); a vector that is 0 at all rim cells of a cap is a multiple of the vector of the cap (kernel); where one cap is negative every other cap is positive (disj).

Values of the forms. side_val: the side number i of the polygon at f(0) < ... < f(n-1) has at f(t) the value (f(t)-f(i))(f(t)-f(i+1)) if i+1 < n. This is positive outside {i, i+1}, because f has no value between f(i) and f(i+1). For the last side the value is (f(i)-f(t))(f(t)-f(0)), which is positive for 0 < t < i. form_val: for the sides this is side_val, and for a cap the value is the value of the cap at the cell (T_vec), which is >= 0 at a valid cell and 0 exactly on the rim.

cap_pos. The factors la and mu of the caps in C0 are explicit positive numbers; for the domino caps of the columns, la = 1/((x-x')(x''-x)) for neighbours x' < x < x''. hole. Each cap has a cell with a negative value: for C_i this is a condition of the arithmetic system, and for a cap in C0 it is the centre cell, by computation.

A vertex is known from its cells. quad3: m(x-c)^2 + k with m not 0 does not have three different zeros, since two different zeros have the sum 2c. val_inj and two_ne are facts on residues. vec_ne: if vec(c') = k vec(c), then k > 0 by the coefficient mu; at a cell of the hole of c both caps are negative, so c = c' by disj. known: let each valid cell on v be on v'. If v is the column side i, there are valid cells in the columns i and i+1. If v' is a column side, then i and i+1 are in {i', i'+1}, so i = i', because i' is not i'+2. If v' is a row side, a valid cell of the column i outside the rows j', j'+1 is a contradiction. If v' is a cap, three valid cells in the column i are in its rim, against quad3. Row sides are similar. If v is a cap c, then vec(v') is 0 at the rim cells of c, so vec(v') = k vec(c). A side has one of the coordinates number 2 and 4 equal to 0 and the other one not 0, and a cap has la, mu > 0; so v' is a cap, and v' = v by vec_ne.

The chart. hL is hgt as a linear form. hgt_pos: a sum of nonnegative terms with one positive term is positive. out: each vertex has a valid cell that is not on it. So vec_pos: hgt(vec(v)) > 0. h0_pos: each form has the value 1 at (1,0,0,0,0), so hgt is positive there. psi(e) = (hgt(e), e_1, ..., e_4). psi_inj: if e_1 = ... = e_4 = 0, then hgt(e) = e_0 hgt(1,0,0,0,0), so e_0 = 0. As the dimensions are equal, psi has an inverse tht. tht_pol: psi(vec(v)) = hgt(vec(v)) (1, pol(v)). chart_form: with b = phi(tht(1,0)) and a_k = phi(tht(0, e_k)) a linear form phi satisfies phi(vec(v)) = hgt(vec(v)) (b + sum a_k pol(v)_k).

spans. Let the form phi, with the values p_0, ..., p_4 at the unit vectors, be 0 at all vec(v). The sides of neighbouring columns x, x' give x x' p_0 - (x+x') p_1 + p_2 = 0. The differences for the first three pairs of columns give x_1 p_0 = p_1 and x_2 p_0 = p_1, so p_0 = p_1 = 0, and then p_2 = 0. The first two row sides give -p_3 + p_4 = 0 and -3 p_3 + p_4 = 0, so p_3 = p_4 = 0.
hpoly. The vectors span; hgt is positive on them; and for each v the sum of the forms of the valid cells on v is 0 at vec(v) and, by known and form_val, positive at all other vec(v').

Coordinates in a subfield L of R that contains X. side_mem, col_L, TT_L, hgt_L: the columns are in X or natural numbers, so sides, forms and hgt have values in L on vectors over L. cap_L: let q = vec(c)/mu, so q_4 = 1. Take an L-linear map pi from R to L that is the identity on L. The equations of the rim cells have coefficients in L, so pi(q) (coordinate by coordinate) satisfies them too. By kernel pi(q) = k vec(c), and the last coordinate gives k mu = 1. So q = pi(q) has coordinates in L. pol_L: pol(v) does not change when vec(v) is multiplied by a nonzero factor. So we can take a vector over L, and the quotient by hgt is in L.

exist. poly_chart is the general fact that points with a positive multiple of Theta(1, v_i) as vectors of a homogeneous polytope are a polytope. With hpoly and tht_pol, pol is a polytope. For a valid cell apply chart_form to its form: the affine function b + sum a_k y_k is >= 0 at the points pol(v) and 0 exactly for v in Inc(t,r). The last two parts are vec_pos and pol_L.

=== STATEMENTS
* poly_chart : Let I be a finite type, E a real vector space, d a natural number, Theta a linear bijection from R x R^d to E, and x a family of vectors of E that is a homogeneous polytope (the x_i span E, some linear form is positive at all x_i, and for each i some linear form is 0 at x_i and positive at all other x_j). Let v be a family of points of R^d and a_i > 0 real numbers with x_i = a_i Theta(1, v_i) for all i. Then v is a polytope: its points span R^d affinely and are convexly independent.
  Reader verdict: FAITHFUL
* TL_apply : For p, q in R^2 and e in R^5, the linear form TL(p,q) has at e the value T(p,q)(e) = e_0 + p_1 e_1 + p_2 e_2 + q_1 e_3 + q_2 e_4.
  Reader verdict: FAITHFUL
* side_val : Let n >= 2, let f be a function from the natural numbers to R with f(a) < f(b) for all a < b < n, and let i, t be residues modulo n with the representatives in {0, ..., n-1}. The polynomial of the side number i (coefficients side(n,f,i)) has at f(t) a value >= 0, and the value is 0 if and only if t = i or t = i+1 modulo n.
  Reader verdict: FAITHFUL
* form_val : Let ArithSys(N1, M1, X, C) hold, let (t,r) be a valid cell and v a vertex label. Then TT(t,r)(vec(v)) >= 0, and it is 0 if and only if v is in Inc(t,r).
  Reader verdict: FAITHFUL
* cap_pos : Let ArithSys(N1, M1, X, C) hold. For each cap c (in C or in C0) the coefficients la and mu are positive.
  Reader verdict: FAITHFUL
* hole : Let ArithSys(N1, M1, X, C) hold. For each cap c there are natural numbers t < nn and r such that the cap is negative at the point (col(t), r). (The statement gives no upper bound for r.)
  Reader verdict: FAITHFUL
* quad3 : Let m, c, k, x, y, z be real numbers with m not 0, and let x, y, z be different from each other. Then m(x-c)^2 + k, m(y-c)^2 + k and m(z-c)^2 + k are not all 0.
  Reader verdict: FAITHFUL
* val_inj : Let n be a positive integer. Two different residues modulo n have different representatives in {0, ..., n-1}.
  Reader verdict: FAITHFUL
* two_ne : Let n >= 3 and let i be a residue modulo n. Then i is not equal to i+1+1.
  Reader verdict: FAITHFUL
* vec_ne : Let ArithSys(N1, M1, X, C) hold, and let c, c' be caps with vec(c') = k vec(c) for a real number k. Then c = c'.
  Reader verdict: FAITHFUL
* known : Let ArithSys(N1, M1, X, C) hold, and let v, v' be vertex labels such that v' is in Inc(t,r) for each valid cell (t,r) with v in Inc(t,r). Then v = v'.
  Reader verdict: FAITHFUL
* hL_apply : For each e in R^5, the linear form hL has at e the value hgt(e), the sum of TT(t,r)(e) over all valid cells. No hypothesis is needed.
  Reader verdict: FAITHFUL
* hgt_pos : Let e be a vector of R^5 with TT(t,r)(e) >= 0 for all valid cells and TT(t,r)(e) > 0 for at least one valid cell. Then hgt(e) > 0.
  Reader verdict: FAITHFUL
* out : Let ArithSys(N1, M1, X, C) hold. For each vertex label v there is a valid cell (t,r) such that v is not in Inc(t,r).
  Reader verdict: FAITHFUL
* vec_pos : Let ArithSys(N1, M1, X, C) hold. Then hgt(vec(v)) > 0 for each vertex label v.
  Reader verdict: FAITHFUL
* h0_pos : Let ArithSys(N1, M1, X, C) hold. Then hgt(1,0,0,0,0) > 0.
  Reader verdict: FAITHFUL
* psi_inj : Let ArithSys(N1, M1, X, C) hold. Then the linear map psi from R^5 to R x R^4 with psi(e) = (hgt(e), (e_1, e_2, e_3, e_4)) is injective.
  Reader verdict: FAITHFUL
* tht_pol : Let ArithSys(N1, M1, X, C) hold, and let tht be the inverse of the linear bijection psi. Then vec(v) = hgt(vec(v)) tht(1, pol(v)) for each vertex label v.
  Reader verdict: FAITHFUL
* chart_form : Let ArithSys(N1, M1, X, C) hold, and let phi be a linear form on R^5. Then there are a real number b and a vector a of R^4 such that phi(vec(v)) = hgt(vec(v)) (b + sum_k a_k pol(v)_k) for all vertex labels v.
  Reader verdict: FAITHFUL
* spans : Let ArithSys(N1, M1, X, C) hold. Then the vectors vec(v) of all vertex labels span R^5.
  Reader verdict: FAITHFUL
* hpoly : Let ArithSys(N1, M1, X, C) hold. Then the family vec is a homogeneous polytope: the vectors span R^5, some linear form is positive at all of them, and for each v some linear form is 0 at vec(v) and positive at vec(v') for all v' different from v.
  Reader verdict: FAITHFUL
* side_mem : Let L be a subfield of R, n a natural number, f a function from the natural numbers to R with f(t) in L for all t < n, and i < n. Then the three coefficients of side(n,f,i) are in L.
  Reader verdict: FAITHFUL
* col_L : Let ArithSys(N1, M1, X, C) hold, and let L be a subfield of R that contains X. Then col(t) is in L for each t < nn.
  Reader verdict: FAITHFUL
* TT_L : Let ArithSys(N1, M1, X, C) hold, let L be a subfield of R that contains X, and let e be a vector of R^5 with coordinates in L. Then TT(t,r)(e) is in L for each cell (t,r), valid or not.
  Reader verdict: FAITHFUL
* cap_L : Let ArithSys(N1, M1, X, C) hold, and let L be a subfield of R that contains X. For each cap c the five coordinates of vec(c), divided by the coefficient mu of c, are in L.
  Reader verdict: FAITHFUL
* hgt_L : Let ArithSys(N1, M1, X, C) hold, let L be a subfield of R that contains X, and let e be a vector of R^5 with coordinates in L. Then hgt(e) is in L.
  Reader verdict: FAITHFUL
* pol_L : Let ArithSys(N1, M1, X, C) hold, and let L be a subfield of R that contains X. Then all four coordinates of pol(v) are in L for each vertex label v.
  Reader verdict: FAITHFUL
* exist : Let ArithSys(N1, M1, X, C) hold, where the set of the labels of the caps C is finite. Then Exist(N1, M1, X, C) holds: the family pol of points of R^4 is a polytope (affinely spanning and convexly independent); for each valid cell (t,r) the set Inc(t,r) is a face of pol; hgt(vec(v)) > 0 for each vertex label v; and for each subfield L of R that contains X all coordinates of all points pol(v) are in L. (The statement says "face", not "facet".)
  Reader verdict: FAITHFUL
-/

/-! # Number fields: exist

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module PT4.Red

namespace PT4.Arith

/-- points that a linear bijection carries, up to positive factors, to a homogeneous polytope are the vertices of a polytope -/
theorem poly_chart {ι : Type} [Fintype ι] {E : Type} [AddCommGroup E] [Module ℝ E] {d : ℕ} (Θ : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] E) (x : ι → E)
    (hx : PU6.HPoly x) (v : ι → Fin d → ℝ) (a : ι → ℝ) (ha : ∀ i, 0 < a i) (hxv : ∀ i, x i = a i • Θ (1, v i)) : PU6.IsPolytope v := PT4.Irr.poly_of_chart Θ x hx v a ha hxv

section

variable {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → Ell}

/-! ## Values of the forms -/

/-- the form of a cell as a linear map -/
noncomputable def TL (p q : ℝ × ℝ) : Dual ℝ (Fin 5 → ℝ) where
  toFun e := PT4.Red.T p q e
  map_add' x y := by simp only [PT4.Red.T, Pi.add_apply]; ring
  map_smul' k x := by simp only [PT4.Red.T, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

theorem TL_apply (p q : ℝ × ℝ) (e : Fin 5 → ℝ) : TL p q e = PT4.Red.T p q e := rfl

/-- a side of the polygon at the numbers f 0 < f 1 < .. < f (n-1) -/
theorem side_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) {f : ℕ → ℝ} (hf : ∀ a b, a < b → b < n → f a < f b) (i t : ZMod n) :
    0 ≤ side n f i.val 0 + f t.val * side n f i.val 1 + f t.val ^ 2 * side n f i.val 2 ∧
    (side n f i.val 0 + f t.val * side n f i.val 1 + f t.val ^ 2 * side n f i.val 2 = 0 ↔ t = i ∨ t = i + 1) := by
  have hi := ZMod.val_lt i
  have ht := ZMod.val_lt t
  have ei : ((i.val : ℕ) : ZMod n) = i := ZMod.natCast_zmod_val i
  have et : ((t.val : ℕ) : ZMod n) = t := ZMod.natCast_zmod_val t
  have eq1 : t = i ↔ t.val = i.val := ⟨fun h => by rw [h], fun h => by rw [← et, ← ei, h]⟩
  by_cases h : i.val + 1 < n
  · have e : side n f i.val 0 + f t.val * side n f i.val 1 + f t.val ^ 2 * side n f i.val 2 = (f t.val - f i.val) * (f t.val - f (i.val + 1)) := by
      simp only [side, h, if_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
    have eq2 : t = i + 1 ↔ t.val = i.val + 1 := by
      constructor
      · intro k; rw [k, ← ei, succ_cast, ZMod.val_natCast_of_lt h, ZMod.val_natCast_of_lt hi]
      · intro k; rw [← et, k, ← succ_cast, ei]
    rw [e, eq1, eq2]
    have hs := hf i.val (i.val + 1) (by omega) h
    rcases Nat.lt_trichotomy t.val i.val with a | a | a
    · have := hf _ _ a hi
      have p : 0 < (f t.val - f i.val) * (f t.val - f (i.val + 1)) := mul_pos_of_neg_of_neg (by linarith) (by linarith)
      exact ⟨p.le, ⟨fun k => absurd k p.ne', fun k => by omega⟩⟩
    · rw [a, sub_self, zero_mul]; exact ⟨le_rfl, ⟨fun _ => Or.inl rfl, fun _ => rfl⟩⟩
    · rcases Nat.lt_or_eq_of_le (by omega : i.val + 1 ≤ t.val) with b | b
      · have := hf _ _ b ht
        have p : 0 < (f t.val - f i.val) * (f t.val - f (i.val + 1)) := mul_pos (by linarith) (by linarith)
        exact ⟨p.le, ⟨fun k => absurd k p.ne', fun k => by omega⟩⟩
      · rw [← b, sub_self, mul_zero]; exact ⟨le_rfl, ⟨fun _ => Or.inr rfl, fun _ => rfl⟩⟩
  · have e : side n f i.val 0 + f t.val * side n f i.val 1 + f t.val ^ 2 * side n f i.val 2 = (f i.val - f t.val) * (f t.val - f 0) := by
      simp only [side, h, if_false, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
    have hl : i.val + 1 = n := by omega
    have eq2 : t = i + 1 ↔ t.val = 0 := by
      have e0 : i + 1 = 0 := by rw [← ei, succ_cast, hl, ZMod.natCast_self]
      rw [e0]
      exact ⟨fun k => by rw [k, ZMod.val_zero], fun k => by rw [← et, k, Nat.cast_zero]⟩
    rw [e, eq1, eq2]
    rcases Nat.eq_zero_or_pos t.val with a | a
    · rw [a, sub_self, mul_zero]; exact ⟨le_rfl, ⟨fun _ => Or.inr rfl, fun _ => rfl⟩⟩
    · rcases Nat.lt_or_eq_of_le (by omega : t.val ≤ i.val) with b | b
      · have h1 := hf _ _ b hi
        have h2 := hf _ _ a ht
        have p : 0 < (f i.val - f t.val) * (f t.val - f 0) := mul_pos (by linarith) (by linarith)
        exact ⟨p.le, ⟨fun k => absurd k p.ne', fun k => by omega⟩⟩
      · rw [b, sub_self, zero_mul]; exact ⟨le_rfl, ⟨fun _ => Or.inl rfl, fun _ => rfl⟩⟩

/-- all forms of valid cells at all vectors -/
theorem form_val (hA : ArithSys N1 M1 X C) {t : ZMod (nn N1 X)} {r : ZMod (mm M1)} (h : ok N1 M1 X C t r) (v : Vtx ι N1 M1 X) :
    0 ≤ TT N1 M1 X t r (vec N1 M1 X C v) ∧ (TT N1 M1 X t r (vec N1 M1 X C v) = 0 ↔ Inc N1 M1 X C t r v) := by
  rcases v with i | j | c
  · have := side_val (n := nn N1 X) (by simp only [nn]; omega) (f := col N1 X) (fun a b h h' => col_mono hA.hX h h') i t
    have e : TT N1 M1 X t r (vec N1 M1 X C (.inl i)) = side (nn N1 X) (col N1 X) i.val 0 + col N1 X t.val * side (nn N1 X) (col N1 X) i.val 1 +
        col N1 X t.val ^ 2 * side (nn N1 X) (col N1 X) i.val 2 := by
      simp [TT, PT4.Red.T, vec, pt]
    rw [e]; exact this
  · have := side_val (n := mm M1) (by simp only [mm]; omega) (f := fun k => (k : ℝ)) (fun a b h _ => by exact_mod_cast h) j r
    have e : TT N1 M1 X t r (vec N1 M1 X C (.inr (.inl j))) = side (mm M1) (fun k => (k : ℝ)) j.val 0 + (r.val : ℝ) * side (mm M1) (fun k => (k : ℝ)) j.val 1 +
        (r.val : ℝ) ^ 2 * side (mm M1) (fun k => (k : ℝ)) j.val 2 := by
      simp [TT, PT4.Red.T, vec, pt]
    rw [e]; exact this
  · have e : TT N1 M1 X t r (vec N1 M1 X C (.inr (.inr c))) = val N1 M1 X C c t r := by
      simp only [TT, vec, val]; exact T_vec _ _ _
    rw [e]; exact ⟨h c, Iff.rfl⟩

/-! ## Caps: positive coefficients, holes -/

theorem cap_pos (hA : ArithSys N1 M1 X C) (c : Kap ι N1 M1 X) : 0 < (cap N1 M1 X C c).la ∧ 0 < (cap N1 M1 X C c).mu := by
  rcases c with i | ⟨d, hd⟩
  · exact ⟨(hA.ell i).1, (hA.ell i).2.1⟩
  · show 0 < (cap0 N1 M1 X d).la ∧ 0 < (cap0 N1 M1 X d).mu
    cases d with
    | cdom t s =>
      simp only [Ix0.Ok] at hd
      have m1 := col_mono hA.hX (by omega : t - 1 < t) (by simp only [nn]; omega)
      have m2 := col_mono hA.hX (by omega : t < t + 1) (by simp only [nn]; omega)
      simp only [cap0, eC]
      exact ⟨one_div_pos.2 (mul_pos (by linarith) (by linarith)), by norm_num⟩
    | _ => simp only [cap0, eD, eD', eX, eX']; constructor <;> norm_num

theorem hole (hA : ArithSys N1 M1 X C) (c : Kap ι N1 M1 X) : ∃ t r : ℕ, t < nn N1 X ∧ (cap N1 M1 X C c).F (col N1 X t) r < 0 := by
  have hg : Good N1 X := hA.hX
  have I : ∀ (w : Ell) (a r : ℕ), a ≤ N1 + 100 → w.F a r < 0 → ∃ t r : ℕ, t < nn N1 X ∧ w.F (col N1 X t) r < 0 := by
    intro w a r ha hw
    obtain ⟨t, h1, h2⟩ := col_surj hg (Or.inr ⟨a, ha, rfl⟩)
    exact ⟨t, r, h1, by rw [h2]; exact hw⟩
  rcases c with i | ⟨d, hd⟩
  · obtain ⟨x, hx, z, -, h⟩ := hA.I2hole i
    obtain ⟨t, h1, h2⟩ := col_surj hg (x := x) (by rcases hx with a | ⟨k, k1, k2⟩
                                                   · exact Or.inl a
                                                   · exact Or.inr ⟨k, by omega, k2⟩)
    exact ⟨t, z, h1, by rw [h2]; exact h⟩
  · show ∃ t r : ℕ, t < nn N1 X ∧ (cap0 N1 M1 X d).F (col N1 X t) r < 0
    cases d with
    | rdom z s =>
      have hs := s.isLt
      have hP := PR_spec N1 M1 z
      refine I _ (PR N1 M1 z + 1 + 4 * (s : ℕ) + 2 * (z % 2)) z (by omega) ?_
      simp only [cap0, eD, Ell.F]; ring_nf; norm_num
    | rD j =>
      have hP := PR_spec N1 M1 j
      refine I _ (PR N1 M1 j + 15 + 3 * (j % 3)) j (by omega) ?_
      simp only [cap0, eD', Ell.F]; ring_nf; norm_num
    | rX j =>
      have hP := PR_spec N1 M1 j
      refine I _ (PR N1 M1 j + 24 + 3 * (j % 4)) j (by omega) ?_
      simp only [cap0, eX', Ell.F]; ring_nf; norm_num
    | cdom t s =>
      simp only [Ix0.Ok] at hd
      have m1 := col_mono hg (by omega : t - 1 < t) (by simp only [nn]; omega)
      have m2 := col_mono hg (by omega : t < t + 1) (by simp only [nn]; omega)
      refine ⟨t, PC (N1 + X.card) M1 t + 1 + 4 * (s : ℕ) + 2 * (t % 2), by simp only [nn]; omega, ?_⟩
      simp only [cap0]
      rw [eC_F m1 m2]
      have hp : 0 < (col N1 X t - col N1 X (t - 1)) * (col N1 X (t + 1) - col N1 X t) := mul_pos (by linarith) (by linarith)
      have : (col N1 X t - col N1 X (t - 1)) * (col N1 X t - col N1 X (t + 1)) / ((col N1 X t - col N1 X (t - 1)) * (col N1 X (t + 1) - col N1 X t)) = -1 := by
        rw [div_eq_iff hp.ne']; ring
      rw [this, sub_self]; norm_num
    | cD i =>
      simp only [Ix0.Ok] at hd
      refine I _ i (PC N1 M1 i + 15 + 3 * (i % 3)) (by omega) ?_
      simp only [cap0, eD, Ell.F]; ring_nf; norm_num
    | cX i =>
      simp only [Ix0.Ok] at hd
      refine I _ i (PC N1 M1 i + 24 + 3 * (i % 4)) (by omega) ?_
      simp only [cap0, eX, Ell.F]; ring_nf; norm_num
    | L1 => refine I _ (N1 + 40) (M1 + 45) (by omega) ?_; simp only [cap0, Ell.F]; push_cast; ring_nf; norm_num
    | L2 => refine I _ (N1 + 48) (M1 + 45) (by omega) ?_; simp only [cap0, Ell.F]; push_cast; ring_nf; norm_num
    | L3 => refine I _ (N1 + 47) (M1 + 56) (by omega) ?_; simp only [cap0, Ell.F]; push_cast; ring_nf; norm_num

/-! ## (1.1): a vertex is known from its cells -/

/-- a quadratic polynomial with leading coefficient not 0 does not have three zeros -/
theorem quad3 {m c k x y z : ℝ} (hm : m ≠ 0) (hx : m * (x - c) ^ 2 + k = 0) (hy : m * (y - c) ^ 2 + k = 0) (hz : m * (z - c) ^ 2 + k = 0) (h1 : x ≠ y) (h2 : x ≠ z) (h3 : y ≠ z) : False := by
  have a : x + y = 2 * c := by
    have : m * ((x - y) * (x + y - 2 * c)) = 0 := by linear_combination hx - hy
    linarith [(mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hm)).resolve_left (sub_ne_zero.2 h1)]
  have b : x + z = 2 * c := by
    have : m * ((x - z) * (x + z - 2 * c)) = 0 := by linear_combination hx - hz
    linarith [(mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hm)).resolve_left (sub_ne_zero.2 h2)]
  exact h3 (by linarith)

theorem val_inj {n : ℕ} [NeZero n] {a b : ZMod n} (h : a ≠ b) : a.val ≠ b.val := fun e => h (ZMod.val_injective n e)

theorem two_ne {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) : i ≠ i + 1 + 1 := by
  intro h
  have : ((2 : ℕ) : ZMod n) = ((0 : ℕ) : ZMod n) := by push_cast; linear_combination -h
  exact cast_ne (by omega) (by omega) (by norm_num) this

theorem vec_ne (hA : ArithSys N1 M1 X C) {c c' : Kap ι N1 M1 X} {k : ℝ} (h : (cap N1 M1 X C c').vec = k • (cap N1 M1 X C c).vec) : c = c' := by
  have p := (cap_pos hA c).2
  have p' := (cap_pos hA c').2
  have h4 : (cap N1 M1 X C c').mu = k * (cap N1 M1 X C c).mu := congrFun h 4
  have hk : 0 < k := by rw [h4] at p'; exact (mul_pos_iff_of_pos_right p).1 p'
  obtain ⟨t, r, ht, hF⟩ := hole hA c
  refine disj hA c c' ht r hF ?_
  rw [← T_vec, h]
  have := (TL (pt (col N1 X t)) (pt (r : ℝ))).map_smul k (cap N1 M1 X C c).vec
  rw [TL_apply, TL_apply, T_vec] at this
  rw [this, smul_eq_mul]
  exact (mul_neg_of_pos_of_neg hk hF).le

theorem known (hA : ArithSys N1 M1 X C) (v v' : Vtx ι N1 M1 X) (h : ∀ t r, ok N1 M1 X C t r → Inc N1 M1 X C t r v → Inc N1 M1 X C t r v') : v = v' := by
  have hn : 3 ≤ nn N1 X := by simp only [nn]; omega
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
      have a1 : rim N1 M1 X C c' i r1 := h i r1 o1 (Or.inl rfl)
      have a2 : rim N1 M1 X C c' i r2 := h i r2 o2 (Or.inl rfl)
      have a3 : rim N1 M1 X C c' i r3 := h i r3 o3 (Or.inl rfl)
      simp only [rim, val, Ell.F] at a1 a2 a3
      have ne : ∀ {a b : ZMod (mm M1)}, a ≠ b → ((a.val : ℕ) : ℝ) ≠ ((b.val : ℕ) : ℝ) := fun k => by exact_mod_cast val_inj k
      exact quad3 (m := (cap N1 M1 X C c').mu) (c := (cap N1 M1 X C c').d) (k := (cap N1 M1 X C c').la * (col N1 X i.val - (cap N1 M1 X C c').c) ^ 2 - (cap N1 M1 X C c').rho)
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
      have a1 : rim N1 M1 X C c' t1 j := h t1 j o1 (Or.inl rfl)
      have a2 : rim N1 M1 X C c' t2 j := h t2 j o2 (Or.inl rfl)
      have a3 : rim N1 M1 X C c' t3 j := h t3 j o3 (Or.inl rfl)
      simp only [rim, val, Ell.F] at a1 a2 a3
      have ne : ∀ {a b : ZMod (nn N1 X)}, a ≠ b → col N1 X a.val ≠ col N1 X b.val := fun {a b} k e =>
        val_inj k (col_inj hA.hX (ZMod.val_lt a) (ZMod.val_lt b) e)
      exact quad3 (m := (cap N1 M1 X C c').la) (c := (cap N1 M1 X C c').c) (k := (cap N1 M1 X C c').mu * ((j.val : ℝ) - (cap N1 M1 X C c').d) ^ 2 - (cap N1 M1 X C c').rho)
        (cap_pos hA c').1.ne' (by linear_combination a1) (by linear_combination a2) (by linear_combination a3) (ne n2.symm) (ne n3.symm) (ne n3'.symm)
  · -- v is a cap
    have K : ∃ k : ℝ, vec N1 M1 X C v' = k • (cap N1 M1 X C c).vec := by
      refine kernel hA c _ (fun t r a => ?_)
      have o := rim_ok hA c t r a
      exact ((form_val hA o v').2).2 (h t r o a)
    obtain ⟨k, hk⟩ := K
    have z2 : ∀ (n : ℕ) (f : ℕ → ℝ) (i : ℕ), side n f i 2 ≠ 0 := by
      intro n f i; unfold side; split_ifs <;> simp
    rcases v' with i' | j' | c'
    · exfalso
      have h4 : (0 : ℝ) = k * (cap N1 M1 X C c).mu := congrFun hk 4
      have h2 : side (nn N1 X) (col N1 X) i'.val 2 = k * (cap N1 M1 X C c).la := congrFun hk 2
      have : k = 0 := (mul_eq_zero.1 h4.symm).resolve_right (cap_pos hA c).2.ne'
      rw [this, zero_mul] at h2
      exact z2 _ _ _ h2
    · exfalso
      have h4 : (0 : ℝ) = k * (cap N1 M1 X C c).la := congrFun hk 2
      have h2 : side (mm M1) (fun k => (k : ℝ)) j'.val 2 = k * (cap N1 M1 X C c).mu := congrFun hk 4
      have : k = 0 := (mul_eq_zero.1 h4.symm).resolve_right (cap_pos hA c).1.ne'
      rw [this, zero_mul] at h2
      exact z2 _ _ _ h2
    · rw [vec_ne hA hk]

/-! ## The chart -/

open Classical in
/-- `hgt` as a linear map -/
noncomputable def hL (N1 M1 : ℕ) (X : Finset ℝ) (C : ι → Ell) : Dual ℝ (Fin 5 → ℝ) :=
  ∑ t : ZMod (nn N1 X), ∑ r : ZMod (mm M1), if ok N1 M1 X C t r then TL (pt (col N1 X t.val)) (pt (r.val : ℝ)) else 0

theorem hL_apply (e : Fin 5 → ℝ) : hL N1 M1 X C e = hgt N1 M1 X C e := by
  classical
  unfold hL hgt
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs
  · rfl
  · rfl

theorem hgt_pos {e : Fin 5 → ℝ} (h0 : ∀ t r, ok N1 M1 X C t r → 0 ≤ TT N1 M1 X t r e) (h1 : ∃ t r, ok N1 M1 X C t r ∧ 0 < TT N1 M1 X t r e) : 0 < hgt N1 M1 X C e := by
  classical
  obtain ⟨t, r, o, p⟩ := h1
  have nn1 : ∀ t r, 0 ≤ (if ok N1 M1 X C t r then TT N1 M1 X t r e else 0) := by
    intro t r; split_ifs with h
    · exact h0 t r h
    · exact le_rfl
  unfold hgt
  refine Finset.sum_pos' (fun t _ => Finset.sum_nonneg fun r _ => nn1 t r) ⟨t, Finset.mem_univ _, ?_⟩
  refine Finset.sum_pos' (fun r _ => nn1 t r) ⟨r, Finset.mem_univ _, ?_⟩
  rw [if_pos o]; exact p

/-- some valid cell is not a cell of the vertex v -/
theorem out (hA : ArithSys N1 M1 X C) (v : Vtx ι N1 M1 X) : ∃ t r, ok N1 M1 X C t r ∧ ¬ Inc N1 M1 X C t r v := by
  rcases v with i | j | c
  · obtain ⟨t, o, h1, h2⟩ := row_free hA 0 i (i + 1)
    exact ⟨t, 0, o, fun h => h.elim h1 h2⟩
  · obtain ⟨r, o, h1, h2⟩ := col_free hA 0 j (j + 1)
    exact ⟨0, r, o, fun h => h.elim h1 h2⟩
  · exact off hA c

theorem vec_pos (hA : ArithSys N1 M1 X C) (v : Vtx ι N1 M1 X) : 0 < hgt N1 M1 X C (vec N1 M1 X C v) := by
  obtain ⟨t, r, o, h⟩ := out hA v
  refine hgt_pos (fun t r k => (form_val hA k v).1) ⟨t, r, o, ?_⟩
  have := form_val hA o v
  exact lt_of_le_of_ne this.1 (fun e => h (this.2.1 e.symm))

theorem h0_pos (hA : ArithSys N1 M1 X C) : 0 < hgt N1 M1 X C (Pi.single 0 1) := by
  have e : ∀ t r, TT N1 M1 X t r (Pi.single 0 1) = 1 := by intro t r; simp [TT, PT4.Red.T]
  obtain ⟨t, o, -⟩ := row_free hA 0 0 0
  exact hgt_pos (fun t r _ => by rw [e]; exact zero_le_one) ⟨t, 0, o, by rw [e]; exact one_pos⟩

/-- e -> (hgt e, e1, .., e4) -/
noncomputable def psi (N1 M1 : ℕ) (X : Finset ℝ) (C : ι → Ell) : (Fin 5 → ℝ) →ₗ[ℝ] ℝ × (Fin 4 → ℝ) :=
  (hL N1 M1 X C).prod (LinearMap.pi fun k : Fin 4 => LinearMap.proj k.succ)

theorem psi_inj (hA : ArithSys N1 M1 X C) : Function.Injective (psi N1 M1 X C) := by
  rw [injective_iff_map_eq_zero]
  intro e he
  have h1 : hL N1 M1 X C e = 0 := congrArg Prod.fst he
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

noncomputable def tht (hA : ArithSys N1 M1 X C) : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ) :=
  (LinearEquiv.ofInjectiveOfFinrankEq (psi N1 M1 X C) (psi_inj hA) (by simp [Module.finrank_prod])).symm

theorem tht_pol (hA : ArithSys N1 M1 X C) (v : Vtx ι N1 M1 X) :
    vec N1 M1 X C v = hgt N1 M1 X C (vec N1 M1 X C v) • tht hA (1, pol N1 M1 X C v) := by
  have p := vec_pos hA v
  rw [← map_smul]
  unfold tht
  rw [LinearEquiv.eq_symm_apply]
  show psi N1 M1 X C (vec N1 M1 X C v) = _
  refine Prod.ext ?_ ?_
  · show hL N1 M1 X C (vec N1 M1 X C v) = hgt N1 M1 X C (vec N1 M1 X C v) * 1
    rw [hL_apply, mul_one]
  · ext k
    show vec N1 M1 X C v k.succ = hgt N1 M1 X C (vec N1 M1 X C v) * (vec N1 M1 X C v k.succ / hgt N1 M1 X C (vec N1 M1 X C v))
    field_simp

/-- a linear form on R^5 is an affine form on R^4 at the vertices, up to positive factors -/
theorem chart_form (hA : ArithSys N1 M1 X C) (φ : Dual ℝ (Fin 5 → ℝ)) : ∃ (b : ℝ) (a : Fin 4 → ℝ), ∀ v,
    φ (vec N1 M1 X C v) = hgt N1 M1 X C (vec N1 M1 X C v) * (b + ∑ k, a k * pol N1 M1 X C v k) := by
  refine ⟨φ (tht hA (1, 0)), fun k => φ (tht hA (0, Pi.single k 1)), fun v => ?_⟩
  have e : ((1, pol N1 M1 X C v) : ℝ × (Fin 4 → ℝ)) = (1, 0) + ∑ k, pol N1 M1 X C v k • ((0, Pi.single k 1) : ℝ × (Fin 4 → ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · ext j; simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [tht_pol hA v, map_smul, e]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  congr 2
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

/-! ## The vectors span -/

theorem spans (hA : ArithSys N1 M1 X C) : Submodule.span ℝ (Set.range (vec N1 M1 X C)) = ⊤ := by
  by_contra h
  obtain ⟨φ, h1, h2⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
  apply h1
  have z : ∀ v, φ (vec N1 M1 X C v) = 0 := fun v => h2 (Submodule.subset_span ⟨v, rfl⟩)
  have E : ∀ e : Fin 5 → ℝ, φ e = e 0 * φ (Pi.single 0 1) + e 1 * φ (Pi.single 1 1) + e 2 * φ (Pi.single 2 1) + e 3 * φ (Pi.single 3 1) + e 4 * φ (Pi.single 4 1) := by
    intro e
    have h5 : e = ∑ i : Fin 5, e i • (Pi.single i (1 : ℝ) : Fin 5 → ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h5, map_sum]
    simp only [map_smul, smul_eq_mul, Fin.sum_univ_five]
  have A : ∀ t : ℕ, t + 1 < nn N1 X → col N1 X t * col N1 X (t + 1) * φ (Pi.single 0 1) - (col N1 X t + col N1 X (t + 1)) * φ (Pi.single 1 1) + φ (Pi.single 2 1) = 0 := by
    intro t ht
    have := z (.inl (t : ZMod (nn N1 X)))
    rw [E] at this
    simp only [vec, vt (by omega : t < nn N1 X), side, ht, if_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons] at this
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
  have c1 : col N1 X 1 * φ (Pi.single 0 1) - φ (Pi.single 1 1) = 0 := by
    have : (col N1 X 2 - col N1 X 0) * (col N1 X 1 * φ (Pi.single 0 1) - φ (Pi.single 1 1)) = 0 := by linear_combination a1 - a0
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  have c2 : col N1 X 2 * φ (Pi.single 0 1) - φ (Pi.single 1 1) = 0 := by
    have : (col N1 X 3 - col N1 X 1) * (col N1 X 2 * φ (Pi.single 0 1) - φ (Pi.single 1 1)) = 0 := by linear_combination a2 - a1
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  have d0 : φ (Pi.single 0 1) = 0 := by
    have : (col N1 X 2 - col N1 X 1) * φ (Pi.single 0 1) = 0 := by linear_combination c2 - c1
    exact (mul_eq_zero.1 this).resolve_left (by linarith)
  have d1 : φ (Pi.single 1 1) = 0 := by rw [d0] at c1; linarith
  have d2 : φ (Pi.single 2 1) = 0 := by rw [d0, d1] at a0; linarith
  rw [d0] at b0 b1
  push_cast at b0 b1
  have d3 : φ (Pi.single 3 1) = 0 := by linarith
  have d4 : φ (Pi.single 4 1) = 0 := by linarith
  refine LinearMap.ext fun e => ?_
  rw [E, d0, d1, d2, d3, d4]; simp

/-! ## Homogeneous polytope -/

theorem hpoly (hA : ArithSys N1 M1 X C) : PU6.HPoly (vec N1 M1 X C) where
  span := spans hA
  pos := ⟨hL N1 M1 X C, fun v => by rw [hL_apply]; exact vec_pos hA v⟩
  vert := by
    classical
    intro v
    refine ⟨∑ t : ZMod (nn N1 X), ∑ r : ZMod (mm M1), if ok N1 M1 X C t r ∧ Inc N1 M1 X C t r v then TL (pt (col N1 X t.val)) (pt (r.val : ℝ)) else 0, ?_, ?_⟩
    · rw [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      split_ifs with h
      · exact (form_val hA h.1 v).2.2 h.2
      · rfl
    · intro v' ne
      have ex : ∃ t r, (ok N1 M1 X C t r ∧ Inc N1 M1 X C t r v) ∧ ¬ Inc N1 M1 X C t r v' := by
        by_contra k
        push Not at k
        exact ne (known hA v v' fun t r o i => k t r ⟨o, i⟩).symm
      obtain ⟨t, r, h, h'⟩ := ex
      have nn1 : ∀ t r, 0 ≤ (if ok N1 M1 X C t r ∧ Inc N1 M1 X C t r v then TL (pt (col N1 X t.val)) (pt (r.val : ℝ)) else 0) (vec N1 M1 X C v') := by
        intro t r
        split_ifs with k
        · exact (form_val hA k.1 v').1
        · exact le_rfl
      rw [LinearMap.sum_apply]
      simp only [LinearMap.sum_apply]
      refine Finset.sum_pos' (fun t _ => Finset.sum_nonneg fun r _ => nn1 t r) ⟨t, Finset.mem_univ _, ?_⟩
      refine Finset.sum_pos' (fun r _ => nn1 t r) ⟨r, Finset.mem_univ _, ?_⟩
      rw [if_pos h]
      have := form_val hA h.1 v'
      exact lt_of_le_of_ne this.1 (fun e => h' (this.2.1 e.symm))

/-! ## Finitely many vertices -/

instance : Finite {c : Ix0 // c.Ok N1 M1 X.card} := by
  let B := N1 + M1 + X.card + 100
  let g : (Fin 9 × Fin (B + 1) × Fin 3) → Ix0 := fun p => match p.1 with
    | 0 => .rdom p.2.1 p.2.2 | 1 => .rD p.2.1 | 2 => .rX p.2.1 | 3 => .cdom p.2.1 p.2.2 | 4 => .cD p.2.1 | 5 => .cX p.2.1 | 6 => .L1 | 7 => .L2 | 8 => .L3
  have key : Set.Finite {c : Ix0 | c.Ok N1 M1 X.card} := by
    refine Set.Finite.subset (Set.finite_range g) ?_
    intro c hc
    change c.Ok N1 M1 X.card at hc
    cases c <;> simp only [Ix0.Ok] at hc
    case rdom z s => exact ⟨(0, ⟨z, by simp only [B]; omega⟩, s), rfl⟩
    case rD z => exact ⟨(1, ⟨z, by simp only [B]; omega⟩, 0), rfl⟩
    case rX z => exact ⟨(2, ⟨z, by simp only [B]; omega⟩, 0), rfl⟩
    case cdom z s => exact ⟨(3, ⟨z, by simp only [B]; omega⟩, s), rfl⟩
    case cD z => exact ⟨(4, ⟨z, by simp only [B]; omega⟩, 0), rfl⟩
    case cX z => exact ⟨(5, ⟨z, by simp only [B]; omega⟩, 0), rfl⟩
    case L1 => exact ⟨(6, 0, 0), rfl⟩
    case L2 => exact ⟨(7, 0, 0), rfl⟩
    case L3 => exact ⟨(8, 0, 0), rfl⟩
  exact key.to_subtype

/-! ## Coordinates in a subfield -/

theorem side_mem (L : Subfield ℝ) {n : ℕ} {f : ℕ → ℝ} (hf : ∀ t < n, f t ∈ L) {i : ℕ} (hi : i < n) (k : Fin 3) : side n f i k ∈ L := by
  have h0 := hf i hi
  have h1 := hf 0 (by omega)
  unfold side
  split_ifs with h
  · have h2 := hf (i + 1) h
    fin_cases k
    · exact L.mul_mem h0 h2
    · exact L.neg_mem (L.add_mem h0 h2)
    · exact L.one_mem
  · fin_cases k
    · exact L.neg_mem (L.mul_mem h0 h1)
    · exact L.add_mem h0 h1
    · exact L.neg_mem L.one_mem

theorem col_L (hA : ArithSys N1 M1 X C) (L : Subfield ℝ) (hX : ∀ x ∈ X, x ∈ L) {t : ℕ} (ht : t < nn N1 X) : col N1 X t ∈ L := by
  rcases col_mem hA.hX ht with a | ⟨k, -, e⟩
  · exact hX _ a
  · rw [e]; exact natCast_mem L k

theorem TT_L (hA : ArithSys N1 M1 X C) (L : Subfield ℝ) (hX : ∀ x ∈ X, x ∈ L) (t : ZMod (nn N1 X)) (r : ZMod (mm M1)) {e : Fin 5 → ℝ} (he : ∀ j, e j ∈ L) :
    TT N1 M1 X t r e ∈ L := by
  have h1 := col_L hA L hX (ZMod.val_lt t)
  have h2 : ((r.val : ℕ) : ℝ) ∈ L := natCast_mem L _
  simp only [TT, PT4.Red.T, pt]
  exact L.add_mem (L.add_mem (L.add_mem (L.add_mem (he 0) (L.mul_mem h1 (he 1))) (L.mul_mem (L.pow_mem h1 2) (he 2))) (L.mul_mem h2 (he 3))) (L.mul_mem (L.pow_mem h2 2) (he 4))

/-- the vector of a cap, divided by its last coordinate, is over L -/
theorem cap_L (hA : ArithSys N1 M1 X C) (L : Subfield ℝ) (hX : ∀ x ∈ X, x ∈ L) (c : Kap ι N1 M1 X) (j : Fin 5) :
    (cap N1 M1 X C c).vec j / (cap N1 M1 X C c).mu ∈ L := by
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap L ℝ) (LinearMap.ker_eq_bot.2 (algebraMap L ℝ).injective)
  have hπ' : ∀ l : L, π (l : ℝ) = l := fun l => by
    have := LinearMap.congr_fun hπ l
    exact this
  have mu := (cap_pos hA c).2
  let q : Fin 5 → ℝ := fun j => (cap N1 M1 X C c).vec j / (cap N1 M1 X C c).mu
  let q' : Fin 5 → ℝ := fun j => ((π (q j) : L) : ℝ)
  have ml : ∀ (a : ℝ) (_ : a ∈ L) (x : ℝ), ((π (a * x) : L) : ℝ) = a * ((π x : L) : ℝ) := by
    intro a ha x
    have : a * x = (⟨a, ha⟩ : L) • x := by rw [Subfield.smul_def, smul_eq_mul]
    rw [this, map_smul]; rfl
  obtain ⟨k, hk⟩ := kernel hA c q' (fun t r h => by
    have h1 := col_L hA L hX (ZMod.val_lt t)
    have h2 : ((r.val : ℕ) : ℝ) ∈ L := natCast_mem L _
    have e : PT4.Red.T (pt (col N1 X t.val)) (pt (r.val : ℝ)) q = 0 := by
      have e1 : q = (1 / (cap N1 M1 X C c).mu) • (cap N1 M1 X C c).vec := by ext j; simp only [q, Pi.smul_apply, smul_eq_mul]; ring
      have := (TL (pt (col N1 X t.val)) (pt (r.val : ℝ))).map_smul (1 / (cap N1 M1 X C c).mu) (cap N1 M1 X C c).vec
      rw [TL_apply, TL_apply, T_vec] at this
      rw [e1, this]
      have h : (cap N1 M1 X C c).F (col N1 X t.val) (r.val : ℝ) = 0 := h
      rw [h, smul_zero]
    have e2 := congrArg (fun x : ℝ => ((π x : L) : ℝ)) e
    simp only [PT4.Red.T, pt, map_add, map_zero, Subfield.coe_add, ZeroMemClass.coe_zero] at e2
    rw [ml _ h1, ml _ (L.pow_mem h1 2), ml _ h2, ml _ (L.pow_mem h2 2)] at e2
    simp only [TT, PT4.Red.T, pt]
    exact e2)
  have q4 : q 4 = 1 := div_self mu.ne'
  have q4' : q' 4 = 1 := by
    simp only [q', q4]
    have := hπ' 1
    rw [Subfield.coe_one] at this
    rw [this]; rfl
  have hk4 : 1 = k * (cap N1 M1 X C c).mu := by rw [← q4']; exact congrFun hk 4
  have hj : q' j = k * (cap N1 M1 X C c).vec j := congrFun hk j
  have : (cap N1 M1 X C c).vec j / (cap N1 M1 X C c).mu = q' j := by
    rw [hj, div_eq_iff mu.ne']; linear_combination (cap N1 M1 X C c).vec j * hk4
  rw [this]
  exact (π (q j)).2

theorem hgt_L (hA : ArithSys N1 M1 X C) (L : Subfield ℝ) (hX : ∀ x ∈ X, x ∈ L) {e : Fin 5 → ℝ} (he : ∀ j, e j ∈ L) : hgt N1 M1 X C e ∈ L := by
  classical
  unfold hgt
  refine sum_mem fun t _ => sum_mem fun r _ => ?_
  split_ifs
  · exact TT_L hA L hX t r he
  · exact L.zero_mem

theorem pol_L (hA : ArithSys N1 M1 X C) (L : Subfield ℝ) (hX : ∀ x ∈ X, x ∈ L) (v : Vtx ι N1 M1 X) (j : Fin 4) : pol N1 M1 X C v j ∈ L := by
  have fin : ∀ (m : ℝ) (u : Fin 5 → ℝ), m ≠ 0 → vec N1 M1 X C v = m • u → (∀ j, u j ∈ L) → pol N1 M1 X C v j ∈ L := by
    intro m u hm e hu
    unfold pol
    rw [e, ← hL_apply, map_smul, hL_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hm]
    exact L.div_mem (hu _) (hgt_L hA L hX hu)
  have sm := fun (i : ZMod (nn N1 X)) (k : Fin 3) => side_mem L (f := col N1 X) (fun t ht => col_L hA L hX ht) (ZMod.val_lt i) k
  have sm' := fun (i : ZMod (mm M1)) (k : Fin 3) => side_mem L (n := mm M1) (f := fun k => (k : ℝ)) (fun t _ => natCast_mem L t) (ZMod.val_lt i) k
  rcases v with i | r | c
  · refine fin 1 _ one_ne_zero (one_smul _ _).symm (fun k => ?_)
    fin_cases k
    · exact sm i 0
    · exact sm i 1
    · exact sm i 2
    · exact L.zero_mem
    · exact L.zero_mem
  · refine fin 1 _ one_ne_zero (one_smul _ _).symm (fun k => ?_)
    fin_cases k
    · exact sm' r 0
    · exact L.zero_mem
    · exact L.zero_mem
    · exact sm' r 1
    · exact sm' r 2
  · have mu := (cap_pos hA c).2.ne'
    refine fin (cap N1 M1 X C c).mu (fun k => (cap N1 M1 X C c).vec k / (cap N1 M1 X C c).mu) mu ?_ (cap_L hA L hX c)
    ext k
    show (cap N1 M1 X C c).vec k = (cap N1 M1 X C c).mu * ((cap N1 M1 X C c).vec k / (cap N1 M1 X C c).mu)
    field_simp

/-! ## The theorem -/

/-- THE EXISTENCE HALF of the completion theorem -/
theorem exist [Finite ι] (hA : ArithSys N1 M1 X C) : Exist N1 M1 X C where
  poly := by
    have := Fintype.ofFinite (Vtx ι N1 M1 X)
    exact poly_chart (tht hA) (vec N1 M1 X C) (hpoly hA) (pol N1 M1 X C) (fun v => hgt N1 M1 X C (vec N1 M1 X C v)) (vec_pos hA) (tht_pol hA)
  face := by
    intro t r o
    obtain ⟨b, a, h⟩ := chart_form hA (TL (pt (col N1 X t.val)) (pt (r.val : ℝ)))
    have h' : ∀ v, TT N1 M1 X t r (vec N1 M1 X C v) = hgt N1 M1 X C (vec N1 M1 X C v) * (b + ∑ k, a k * pol N1 M1 X C v k) := h
    refine ⟨b, a, fun v => ?_, ?_⟩
    · have := (form_val hA o v).1
      rw [h' v] at this
      exact nonneg_of_mul_nonneg_right this (vec_pos hA v)
    · ext v
      show Inc N1 M1 X C t r v ↔ b + ∑ k, a k * pol N1 M1 X C v k = 0
      rw [← (form_val hA o v).2, h' v, mul_eq_zero]
      exact ⟨fun k => k.resolve_left (vec_pos hA v).ne', Or.inr⟩
  pos := vec_pos hA
  coord := pol_L hA

end

end PT4.Arith
