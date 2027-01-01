/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LinkedCaps.Defs
public import Library.Caps.Planes

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 4.1 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization", for one of the two factors and in an abstract form.

Objects. E is a real vector space of dimension 5 (for the lemmas that need no dimension, E is any real vector space). V_i and U_j are vectors of E, and F_{t,r} are linear forms on E; the indices are residues modulo n. ok(t, r) says which cells are valid. The structure Side has these conditions:
- at each valid cell F_{t,r}(V_i) >= 0, and = 0 if and only if t is i or i+1; the same for U_j with r;
- for each j there is an i such that there are domino caps at (i, j) and at (i+3, j). A domino cap at (i, j) means that the cells (i-1, j), (i+2, j), (i, j+1), (i+1, j+1), (i, j-1), (i+1, j-1) are valid and that some vector W has F_{t,r}(W) >= 0 at all valid cells, with equality exactly at these six cells;
- for each i there is a domino cap at (i, j) for some j, and a cap X at (i, j) for some j (not used here).

nz1, nz2, nz3. For n >= 10 the numbers 1, 2, 3 are not 0 modulo n.
three. The product (ab)(ac)(bc) = (abc)^2 is >= 0, but it is negative if the three factors are negative.
v0, u0, vp, up. These are the zeros and the signs in the definition of Side.
row. The cell (i-1, j) of a domino cap in the row j is valid.

ind3. Let a U_{r-1} + b U_r + c U_{r+1} = 0. A valid form of the row r is 0 at U_{r-1} and U_r and positive at U_{r+1}, so c = 0. A valid form of the row r+1 is 0 at U_r and U_{r+1} and positive at U_{r-1}, so a = 0. A valid form of the row r-1 is positive at U_r, so b = 0.
ind5. Let a V_{i-1} + b V_i + c V_{i+1} + d U_{r-1} + e U_r = 0. The form of (i, r) is 0 at all these vectors except V_{i+1}, so c = 0. The form of (i+1, r) is 0 at all except V_{i-1}, so a = 0. There is a valid cell (t, r) with t != i, i+1 (Side.avoid), so b = 0. Then d = e = 0 by ind3.
comb. The five vectors of ind5 are a basis of E, because the dimension is 5. Write W in this basis. The two forms are 0 at W, and as in ind5 the coefficients of V_{i+1} and V_{i-1} are 0.
ne0. If W = 0, then all forms are 0 at W. But a valid cell of the row j+2 is not one of the six cells, because 1, 2, 3 are not 0 modulo n.

dep. Suppose that U_{j-2}, U_{j-1}, U_j, U_{j+1} are linearly independent. Take i with domino caps at (i, j) and (i+3, j), with the vectors W and W'.
1. By comb for the rows j+1 and j-1, W is a V_i + b U_j + c U_{j+1} and also a' V_i + b' U_{j-2} + c' U_{j-1}. If a = a', then the difference and the independence give b = c = 0, W = a V_i, and the form of (i-1, j) gives a = 0. So W = 0, which is false by ne0. So a != a', and W is a combination of the four vectors U. Its coefficients at U_{j-2} and U_{j+1} are not both 0, because else the forms of (i, j+1) and (i, j-1) give W = 0 (capW). The same holds for W'.
2. The forms in the row j are 0 at U_{j-1} and U_j and positive at U_{j-2} and U_{j+1}. The form of the cell (i+2, j) is 0 at W and at W'. So the pairs of the coefficients at U_{j-2} and U_{j+1} of W and W' are proportional. The form of (i+5, j) is 0 at W', so it is also 0 at W.
3. So the three forms of the cells (i-1, j), (i+2, j), (i+5, j) are 0 at the three independent vectors U_{j-1}, U_j, W. In a space of dimension 5 the forms that vanish on a space of dimension 3 form a space of dimension 2. So the three forms are linearly dependent (three_dep).
4. But three valid forms of one row in columns a, b, c with pairwise distance at least 3 are independent (indF): in a relation x F_a + y F_b + z F_c = 0 apply V_a, V_b, V_c. Each value gives a relation of two coefficients with positive weights, so each two of x, y, z have opposite signs or both are 0. Three numbers cannot have pairwise opposite signs (three). So all are 0. The differences 3, 3, 6 are large enough for n >= 10. This is a contradiction.

next. By dep there is a relation a U_{j-2} + b U_{j-1} + c U_j + d U_{j+1} = 0 that is not trivial. d != 0 by ind3. Solve for U_{j+1}.

planes. Let S be the span of U_{j-1}, U_j, U_{j+1}. By induction on m with the lemma next, U_{j-1+m}, U_{j+m}, U_{j+1+m} are in S. All residues are j + m for some m.

The other results of the file.
The plane lemma with TWO linked dominoes in each row: in every realization the vertices of one polygon lie in one plane (as vectors: in one 3-dimensional space, spanned by any three neighbours).
Step 1. U(r-1), U r, U(r+1) are independent (`ind3`). If (i,r), (i+1,r) are valid, then V(i-1), V i, V(i+1), U(r-1), U r are independent (`ind5`), so a basis of E (dimension 5), and a vector killed by F(i,r), F(i+1,r) is a combination of V i, U(r-1), U r (`comb`; this is (F2) for these two facets). Step 2. Suppose U(j-2), U(j-1), U j, U(j+1) are independent. Let W be the vertex of a domino D(i,j). By `comb` in the rows j+1 and j-1 it is a combination of V i, U j, U(j+1) and of V i, U(j-2), U(j-1). The coefficients of V i differ (`capV`), so V i, and then W, is in the span of the four: W = a U(j-2) + b U(j-1) + c U j + d U(j+1), and a, d are not both 0: else F(i,j+1) gives b = 0, F(i,j-1) gives c = 0, and W = 0, against a valid cell of row j+2 (`capW`). The dominoes D(i,j), D(i+3,j) are linked: F(i+2,j) kills W and the vertex W' of D(i+3,j). The forms F(t,j) kill U(j-1), U j; so F(i+2,j)(W) = 0 = F(i+2,j)(W') gives a'd = a d', and F(i+5,j)(W') = 0 gives F(i+5,j)(W) = 0. So F(i-1,j), F(i+2,j), F(i+5,j) all kill the independent vectors U(j-1), U j, W. The map E -> R^3 given by the three forms has a kernel of dimension >= 3, so an image of dimension <= 5 - 3 = 2, and a linear form on R^3 that kills the image is a relation: the three forms are dependent (`three_dep`).
(F3) for these three facets (`indF`): in a relation x F(a,j) + y F(b,j) + z F(c,j) = 0 the values at V a, V b, V c show that y, z and x, z and x, y have opposite signs or are both 0; three numbers cannot have pairwise opposite signs, so x = y = z = 0. Contradiction (`dep`). Step 3. So the four vectors are dependent, and by Step 1 U(j+1) is in the span of the three before it. Induction around Z/n gives the statement.

Notes on the statements. It holds for every realization of the zero pattern, not only near one. Of `Side` only fv, fu, lnk are used. No cited theorem, no table.

=== STATEMENTS
* nz1 : For n >= 10, 1 is not 0 modulo n.
  Reader verdict: FAITHFUL
* nz2 : For n >= 10, 2 is not 0 modulo n.
  Reader verdict: FAITHFUL
* nz3 : For n >= 10, 3 is not 0 modulo n.
  Reader verdict: FAITHFUL
* three : There are no real numbers a, b, c with ab < 0, ac < 0 and bc < 0.
  Reader verdict: FAITHFUL
* v0 : Assume Side V U F ok. If the cell (t, r) is valid and t = i or t = i + 1, then F_{t,r}(V_i) = 0.
  Reader verdict: FAITHFUL
* u0 : Assume Side V U F ok. If the cell (t, r) is valid and r = j or r = j + 1, then F_{t,r}(U_j) = 0.
  Reader verdict: FAITHFUL
* vp : Assume Side V U F ok. If the cell (t, r) is valid, t != i and t != i + 1, then F_{t,r}(V_i) > 0.
  Reader verdict: FAITHFUL
* up : Assume Side V U F ok. If the cell (t, r) is valid, r != j and r != j + 1, then F_{t,r}(U_j) > 0.
  Reader verdict: FAITHFUL
* row : Assume Side V U F ok. For each r there is t such that the cell (t, r) is valid.
  Reader verdict: FAITHFUL
* ind3 : Let n >= 10 and assume Side V U F ok. If a U_{r-1} + b U_r + c U_{r+1} = 0 with real numbers a, b, c, then a = b = c = 0.
  Reader verdict: FAITHFUL
* ind5 : Let n >= 10, assume Side V U F ok, and let the cells (i, r) and (i+1, r) be valid. If a V_{i-1} + b V_i + c V_{i+1} + d U_{r-1} + e U_r = 0, then a = b = c = d = e = 0.
  Reader verdict: FAITHFUL
* comb : Let n >= 10, let E have dimension 5, assume Side V U F ok, and let the cells (i, r) and (i+1, r) be valid. If W in E has F_{i,r}(W) = 0 and F_{i+1,r}(W) = 0, then W = a V_i + b U_{r-1} + c U_r for some real numbers a, b, c.
  Reader verdict: FAITHFUL
* ne0 : Let n >= 10 and assume Side V U F ok. Let W in E be such that at each valid cell (t, r), F_{t,r}(W) >= 0, with equality if and only if (r = j and t is i-1 or i+2) or (r is j+1 or j-1, and t is i or i+1). Then W != 0.
  Reader verdict: FAITHFUL
* dep : Let n >= 10, let E have dimension 5, and assume Side V U F ok. For each j the four vectors U_{j-2}, U_{j-1}, U_j, U_{j+1} are linearly dependent (it is not true that each relation between them is trivial).
  Reader verdict: FAITHFUL
* next : Let n >= 10, let E have dimension 5, and assume Side V U F ok. For each j there are real numbers a, b, c with U_{j+1} = a U_{j-2} + b U_{j-1} + c U_j.
  Reader verdict: FAITHFUL
* planes : Let n >= 10 (n not 0), let E be a real vector space of dimension 5, and assume Side V U F ok. For all residues j, k there are real numbers a, b, c with U_k = a U_{j-1} + b U_j + c U_{j+1}. So all vectors U_k are in the span of any three neighbours. The statement is for the family U; the same statement for the family V needs the condition Side with the two factors exchanged.
  Reader verdict: FAITHFUL
* three_dep : In every realization, n >= 10, dimension 5, with two linked dominoes in each row: four neighbours U_(j-2), .., U_(j+1) of one polygon are dependent, and each vertex U_k is a linear combination of U_(j-1), U_j, U_(j+1), for each j.
* opp : a relation with positive weights: opposite signs or both 0
* indF : (F3) three valid forms of one row, in columns at distance at least 3, are independent
* capW : If U(j-2), .., U(j+1) are independent, then the vertex W of a domino D(i,j) is in their span, and its outer coefficients are not both 0
-/

/-! # Linked caps: planes

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module

namespace PT4.Lnk

open PT4.Cap

namespace Pl

/-! ## 1. Residues and signs -/

theorem nz1 {n : ℕ} (hn : 10 ≤ n) : (1 : ZMod n) ≠ 0 := PT4.Cap.Pl.nz1 hn

theorem nz2 {n : ℕ} (hn : 10 ≤ n) : (2 : ZMod n) ≠ 0 := PT4.Cap.Pl.nz2 hn

theorem nz3 {n : ℕ} (hn : 10 ≤ n) : (3 : ZMod n) ≠ 0 := PT4.Cap.Pl.nz3 hn

/-- a relation with positive weights: opposite signs or both 0 -/
theorem opp {y z p q : ℝ} (hp : 0 < p) (hq : 0 < q) (e : y * p + z * q = 0) : (y = 0 ∧ z = 0) ∨ y * z < 0 := by
  by_cases hy : y = 0
  · left
    rw [hy, zero_mul, zero_add] at e
    exact ⟨hy, (mul_eq_zero.1 e).resolve_right hq.ne'⟩
  · right
    have h1 : 0 < y ^ 2 := by positivity
    have h2 : y * z * q = -(y ^ 2 * p) := by linear_combination y * e
    by_contra h
    have h3 := mul_nonneg (not_lt.1 h) hq.le
    have h4 := mul_pos h1 hp
    linarith

/-- three numbers do not have pairwise opposite signs -/
theorem three {a b c : ℝ} (h1 : a * b < 0) (h2 : a * c < 0) (h3 : b * c < 0) : False := PT4.Cap.Pl.three h1 h2 h3

/-- three forms that kill three independent vectors of a space of dimension 5 are dependent -/
theorem three_dep {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] (hd : finrank ℝ E = 5) {a b c : E} (li : LinearIndependent ℝ ![a, b, c])
    (f : Fin 3 → Dual ℝ E) (h : ∀ s, f s a = 0 ∧ f s b = 0 ∧ f s c = 0) : ∃ x y z : ℝ, x • f 0 + y • f 1 + z • f 2 = 0 ∧ ¬ (x = 0 ∧ y = 0 ∧ z = 0) := by
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : E →ₗ[ℝ] (Fin 3 → ℝ), ∀ w s, Φ w s = f s w := ⟨LinearMap.pi f, fun w s => rfl⟩
  have k3 : finrank ℝ (Submodule.span ℝ (Set.range ![a, b, c])) = 3 := by rw [finrank_span_eq_card li, Fintype.card_fin]
  have hle : Submodule.span ℝ (Set.range ![a, b, c]) ≤ LinearMap.ker Φ := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine LinearMap.mem_ker.2 (funext fun s => ?_)
    rw [hΦ]
    obtain ⟨h1, h2, h3⟩ := h s
    fin_cases k
    · exact h1
    · exact h2
    · exact h3
  -- the kernel has dimension at least 3, so the image of (f 0, f 1, f 2) has dimension at most 2
  have r1 := Submodule.finrank_mono hle
  have r2 := LinearMap.finrank_range_add_finrank_ker Φ
  have lt : LinearMap.range Φ < ⊤ := by
    refine lt_top_iff_ne_top.2 fun htop => ?_
    rw [htop, finrank_top, Module.finrank_fin_fun, hd] at r2
    omega
  obtain ⟨g, hg, hgk⟩ := Submodule.exists_le_ker_of_lt_top _ lt
  have gx : ∀ y : Fin 3 → ℝ, g y = y 0 * g (Pi.single 0 1) + y 1 * g (Pi.single 1 1) + y 2 * g (Pi.single 2 1) := by
    intro y
    have hy : y = y 0 • (Pi.single 0 1 : Fin 3 → ℝ) + y 1 • (Pi.single 1 1 : Fin 3 → ℝ) + y 2 • (Pi.single 2 1 : Fin 3 → ℝ) := by
      funext k; fin_cases k <;> simp
    conv_lhs => rw [hy]
    simp only [map_add, map_smul, smul_eq_mul]
  refine ⟨g (Pi.single 0 1), g (Pi.single 1 1), g (Pi.single 2 1), LinearMap.ext fun w => ?_, ?_⟩
  · have := LinearMap.mem_ker.1 (hgk ⟨w, rfl⟩)
    rw [gx, hΦ, hΦ, hΦ] at this
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply]
    linarith
  · rintro ⟨h0, h1, h2⟩
    exact hg (LinearMap.ext fun y => by rw [gx, h0, h1, h2]; simp)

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
  obtain ⟨i, d, _⟩ := h.lnk r
  exact ⟨i - 1, d.1.1⟩

/-- (F3) three valid forms of one row, in columns at distance at least 3, are independent -/
theorem indF (h : Side V U F ok) {a b c r : ZMod n} (oa : ok a r) (ob : ok b r) (oc : ok c r) (hab : Far a b) (hac : Far a c) (hbc : Far b c) {x y z : ℝ}
    (e : x • F a r + y • F b r + z • F c r = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have ev : ∀ w : E, x * F a r w + y * F b r w + z * F c r w = 0 := fun w => by simpa using LinearMap.congr_fun e w
  have ea := ev (V a)
  have eb := ev (V b)
  have ec := ev (V c)
  rw [v0 h oa (.inl rfl)] at ea
  rw [v0 h ob (.inl rfl)] at eb
  rw [v0 h oc (.inl rfl)] at ec
  have yz := opp (y := y) (z := z) (vp h ob (i := a) hab.1.symm hab.2.2.2.1) (vp h oc (i := a) hac.1.symm hac.2.2.2.1) (by linarith)
  have xz := opp (y := x) (z := z) (vp h oa (i := b) hab.1 hab.2.1) (vp h oc (i := b) hbc.1.symm hbc.2.2.2.1) (by linarith)
  have xy := opp (y := x) (z := y) (vp h oa (i := c) hac.1 hac.2.1) (vp h ob (i := c) hbc.1 hbc.2.1) (by linarith)
  rcases yz with ⟨y0, z0⟩ | yz
  · rcases xz with ⟨x0, _⟩ | xz
    · exact ⟨x0, y0, z0⟩
    · rw [z0, mul_zero] at xz; exact absurd xz (lt_irrefl _)
  · rcases xz with ⟨x0, z0⟩ | xz
    · rw [z0, mul_zero] at yz; exact absurd yz (lt_irrefl _)
    · rcases xy with ⟨x0, _⟩ | xy
      · rw [x0, zero_mul] at xz; exact absurd xz (lt_irrefl _)
      · exact (three xy xz yz).elim

/-! ## 3. Step 1: independence -/

/-- three neighbours are independent -/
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

/-- three neighbours of one polygon and an edge of the other one are independent -/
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
    obtain ⟨t, ht, t1, t2⟩ := h.avoid hn r i (i + 1)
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

/-- the vertex of a domino is not 0 -/
theorem ne0 (hn : 10 ≤ n) (h : Side V U F ok) {i j : ZMod n} {W : E}
    (hW : ∀ t r, ok t r → 0 ≤ F t r W ∧ (F t r W = 0 ↔ (r = j ∧ (t = i - 1 ∨ t = i + 2)) ∨ ((r = j + 1 ∨ r = j - 1) ∧ (t = i ∨ t = i + 1)))) : W ≠ 0 := by
  have n1 := nz1 hn
  have n2 := nz2 hn
  have n3 := nz3 hn
  intro q3
  obtain ⟨t, ht⟩ := row h (j + 2)
  have e2 : F t (j + 2) W = 0 := by rw [q3, map_zero]
  rcases (hW _ _ ht).2.1 e2 with ⟨x, _⟩ | ⟨x | x, _⟩
  · exact n2 (by linear_combination x)
  · exact n1 (by linear_combination x)
  · exact n3 (by linear_combination x)

/-- if U(j-2), .., U(j+1) are independent, then the vertex W of a domino D(i,j) is in their span, and its outer coefficients are not both 0 -/
theorem capW [FiniteDimensional ℝ E] (hn : 10 ≤ n) (hd : finrank ℝ E = 5) (h : Side V U F ok) (j : ZMod n)
    (H : ∀ a b c d : ℝ, a • U (j - 2) + b • U (j - 1) + c • U j + d • U (j + 1) = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) (i : ZMod n) (D : Dom F ok i j) :
    ∃ (W : E) (a b c d : ℝ), W = a • U (j - 2) + b • U (j - 1) + c • U j + d • U (j + 1) ∧ ¬ (a = 0 ∧ d = 0) ∧ F (i - 1) j W = 0 ∧ F (i + 2) j W = 0 := by
  have n1 := nz1 hn
  have n2 := nz2 hn
  obtain ⟨⟨o1, o2, o3, o4, o5, o6⟩, W, hW⟩ := D
  have w3 := (hW _ _ o3).2.2 (.inr ⟨.inl rfl, .inl rfl⟩)
  have w4 := (hW _ _ o4).2.2 (.inr ⟨.inl rfl, .inr rfl⟩)
  have w5 := (hW _ _ o5).2.2 (.inr ⟨.inr rfl, .inl rfl⟩)
  have w6 := (hW _ _ o6).2.2 (.inr ⟨.inr rfl, .inr rfl⟩)
  have w1 := (hW _ _ o1).2.2 (.inl ⟨rfl, .inl rfl⟩)
  have w2 := (hW _ _ o2).2.2 (.inl ⟨rfl, .inr rfl⟩)
  have W0 := ne0 hn h hW
  obtain ⟨a, b, c, q⟩ := comb hn hd h i (j + 1) o3 o4 W w3 w4
  obtain ⟨a', b', c', q'⟩ := comb hn hd h i (j - 1) o5 o6 W w5 w6
  rw [show j + 1 - 1 = j by ring] at q
  rw [show j - 1 - 1 = j - 2 by ring] at q'
  -- W is in the span of the four
  have span : ∃ x y s t : ℝ, W = x • U (j - 2) + y • U (j - 1) + s • U j + t • U (j + 1) := by
    by_cases haa : a = a'
    · exfalso
      have z : (-b') • U (j - 2) + (-c') • U (j - 1) + b • U j + c • U (j + 1) = 0 := by
        have : a • V i + b • U j + c • U (j + 1) = a • V i + b' • U (j - 2) + c' • U (j - 1) := by rw [← q, q', haa]
        linear_combination (norm := module) this
      obtain ⟨_, _, hb, hc⟩ := H _ _ _ _ z
      have q2 : W = a • V i := by rw [q, hb, hc]; simp
      rw [q2, map_smul, smul_eq_mul] at w1
      have p1 := vp h o1 (i := i) (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x))
      have ha : a = 0 := (mul_eq_zero.1 w1).resolve_right p1.ne'
      exact W0 (by rw [q2, ha, zero_smul])
    · have hne : a - a' ≠ 0 := sub_ne_zero.2 haa
      -- a W' - a' W in the two forms: (a - a') W = a (b' U(j-2) + c' U(j-1)) - a' (b U j + c U(j+1))
      have z : (a - a') • W = (a * b') • U (j - 2) + (a * c') • U (j - 1) + (-(a' * b)) • U j + (-(a' * c)) • U (j + 1) := by
        have : a • W - a' • W = a • (a' • V i + b' • U (j - 2) + c' • U (j - 1)) - a' • (a • V i + b • U j + c • U (j + 1)) := by rw [← q, ← q']
        linear_combination (norm := module) this
      refine ⟨(a - a')⁻¹ * (a * b'), (a - a')⁻¹ * (a * c'), (a - a')⁻¹ * (-(a' * b)), (a - a')⁻¹ * (-(a' * c)), ?_⟩
      calc W = (a - a')⁻¹ • ((a - a') • W) := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
        _ = _ := by rw [z]; simp only [smul_add, smul_smul]
  obtain ⟨x, y, s, t, e⟩ := span
  refine ⟨W, x, y, s, t, e, ?_, w1, w2⟩
  rintro ⟨hx, ht⟩
  rw [hx, ht, zero_smul, zero_smul, zero_add, add_zero] at e
  have hy : y = 0 := by
    have e1 := w3
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, u0 h o3 (j := j) (.inr rfl), mul_zero, add_zero] at e1
    have p1 := up h o3 (j := j - 1) (fun x => n2 (by linear_combination x)) (fun x => n1 (by linear_combination x))
    exact (mul_eq_zero.1 e1).resolve_right p1.ne'
  have hs : s = 0 := by
    have e1 := w5
    rw [e, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, u0 h o5 (j := j - 1) (.inl rfl), mul_zero, zero_add] at e1
    have p1 := up h o5 (j := j) (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x))
    exact (mul_eq_zero.1 e1).resolve_right p1.ne'
  exact W0 (by rw [e, hy, hs]; simp)

/-- the claim of Step 2: this is the place where the two linked dominoes are used -/
theorem dep [FiniteDimensional ℝ E] (hn : 10 ≤ n) (hd : finrank ℝ E = 5) (h : Side V U F ok) (j : ZMod n) :
    ¬ ∀ a b c d : ℝ, a • U (j - 2) + b • U (j - 1) + c • U j + d • U (j + 1) = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  intro H
  have n1 := nz1 hn
  have n2 := nz2 hn
  have n3 := nz3 hn
  have n4 : (4 : ZMod n) ≠ 0 := by simpa using nz hn 4 (by norm_num) (by norm_num)
  have n5 : (5 : ZMod n) ≠ 0 := by simpa using nz hn 5 (by norm_num) (by norm_num)
  have n6 : (6 : ZMod n) ≠ 0 := by simpa using nz hn 6 (by norm_num) (by norm_num)
  have n7 : (7 : ZMod n) ≠ 0 := by simpa using nz hn 7 (by norm_num) (by norm_num)
  have n8 : (8 : ZMod n) ≠ 0 := by simpa using nz hn 8 (by norm_num) (by norm_num)
  obtain ⟨i, D, D'⟩ := h.lnk j
  have oa := D.1.1
  have ob := D.1.2.1
  have oc := D'.1.2.1
  obtain ⟨W, a, b, c, d, q, ne, za, zb⟩ := capW hn hd h j H i D
  obtain ⟨W', a', b', c', d', q', ne', zb', zc'⟩ := capW hn hd h j H (i + 3) D'
  rw [show i + 3 - 1 = i + 2 by ring] at zb'
  rw [show i + 3 + 2 = i + 5 by ring] at zc' oc
  -- a form of row j is 0 at U(j-1), U j and positive at U(j-2), U(j+1)
  have val : ∀ t, ok t j → F t j (U (j - 1)) = 0 ∧ F t j (U j) = 0 ∧ 0 < F t j (U (j - 2)) ∧ 0 < F t j (U (j + 1)) := fun t o =>
    ⟨u0 h o (.inr (by ring)), u0 h o (.inl rfl), up h o (fun x => n2 (by linear_combination x)) (fun x => n1 (by linear_combination x)),
      up h o (fun x => n1 (by linear_combination -x)) (fun x => n2 (by linear_combination -x))⟩
  have lin : ∀ t, ok t j → ∀ x y s r : ℝ, F t j (x • U (j - 2) + y • U (j - 1) + s • U j + r • U (j + 1)) = x * F t j (U (j - 2)) + r * F t j (U (j + 1)) := by
    intro t o x y s r
    simp only [map_add, map_smul, smul_eq_mul, (val t o).1, (val t o).2.1]; ring
  -- the third form kills W too
  have zc : F (i + 5) j W = 0 := by
    obtain ⟨_, _, pb, qb⟩ := val _ ob
    obtain ⟨_, _, pc, qc⟩ := val _ oc
    rw [q, lin _ ob] at zb
    rw [q', lin _ ob] at zb'
    rw [q', lin _ oc] at zc'
    rw [q, lin _ oc]
    have ha' : a' ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_add] at zb'
      exact ne' ⟨h0, (mul_eq_zero.1 zb').resolve_right qb.ne'⟩
    have e1 : a' * d - a * d' = 0 := by
      have : (a' * d - a * d') * F (i + 2) j (U (j + 1)) = 0 := by linear_combination a' * zb - a * zb'
      exact (mul_eq_zero.1 this).resolve_right qb.ne'
    have : a' * (a * F (i + 5) j (U (j - 2)) + d * F (i + 5) j (U (j + 1))) = 0 := by linear_combination a * zc' + F (i + 5) j (U (j + 1)) * e1
    exact (mul_eq_zero.1 this).resolve_left ha'
  -- U(j-1), U j, W are independent
  have li : LinearIndependent ℝ ![U (j - 1), U j, W] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    have hg' : g 0 • U (j - 1) + g 1 • U j + g 2 • W = 0 := hg
    have e1 : (g 2 * a) • U (j - 2) + (g 0 + g 2 * b) • U (j - 1) + (g 1 + g 2 * c) • U j + (g 2 * d) • U (j + 1) = 0 := by
      rw [q] at hg'
      linear_combination (norm := module) hg'
    obtain ⟨k1, k2, k3, k4⟩ := H _ _ _ _ e1
    have g2 : g 2 = 0 := by
      by_contra hne
      exact ne ⟨(mul_eq_zero.1 k1).resolve_left hne, (mul_eq_zero.1 k4).resolve_left hne⟩
    rw [g2, zero_mul, add_zero] at k2 k3
    intro k
    fin_cases k
    · exact k2
    · exact k3
    · exact g2
  -- three forms on a space of dimension 5 that kill three independent vectors
  obtain ⟨x, y, z, e, hne⟩ := three_dep hd li ![F (i - 1) j, F (i + 2) j, F (i + 5) j] (fun s => by
    fin_cases s
    · exact ⟨(val _ oa).1, (val _ oa).2.1, za⟩
    · exact ⟨(val _ ob).1, (val _ ob).2.1, zb⟩
    · exact ⟨(val _ oc).1, (val _ oc).2.1, zc⟩)
  refine hne (indF h oa ob oc ⟨?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_, ?_⟩ ⟨?_, ?_, ?_, ?_, ?_⟩ e)
  · exact fun x => n3 (by linear_combination -x)
  · exact fun x => n4 (by linear_combination -x)
  · exact fun x => n5 (by linear_combination -x)
  · exact fun x => n2 (by linear_combination x)
  · exact fun x => n1 (by linear_combination x)
  · exact fun x => n6 (by linear_combination -x)
  · exact fun x => n7 (by linear_combination -x)
  · exact fun x => n8 (by linear_combination -x)
  · exact fun x => n5 (by linear_combination x)
  · exact fun x => n4 (by linear_combination x)
  · exact fun x => n3 (by linear_combination -x)
  · exact fun x => n4 (by linear_combination -x)
  · exact fun x => n5 (by linear_combination -x)
  · exact fun x => n2 (by linear_combination x)
  · exact fun x => n1 (by linear_combination x)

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

end PT4.Lnk
