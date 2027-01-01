/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.NumberFields.Reduct

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Proposition 8.2 (a) of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization", in the form of an abstract table.

Objects. E is a real vector space (of dimension 5 in the main results). V_i, i modulo n, and U_j, j modulo m, are vectors of E, W_c are vectors with an index c, and F_(t,r) is a linear form of E for each cell (t, r) in (Z/n) x (Z/m). ok marks the open cells and rim c the rim cells of c. The hypothesis Tab says:
(fv) at an open cell F_(t,r) is nonnegative on all V_i and 0 exactly at V_(t-1) and V_t;
(fu) at an open cell F_(t,r) is nonnegative on all U_j and 0 exactly at U_(r-1) and U_r;
(fw) F_(t,r)(W_c) = 0 at the open cells in the rim of c;
(prV) no W_c is a multiple of a V_i;
(row) for each row r and each two columns a, b there is an open cell (t, r) with t not a and not b;
(dom) for each row j other than 0 and -1 there are three columns i_1, i_2, i_3, no two of them equal or neighbours modulo n, and indices c_1, c_2, c_3 such that the four cells (i_k, j - 1), (i_k, j + 1), (i_k + 1, j - 1), (i_k + 1, j + 1) are open and in the rim of c_k.

Tab.v0, Tab.u0, Tab.vp, Tab.up. These are the parts of (fv) and (fu) for one value.

indU: three neighbours U_(r-1), U_r, U_(r+1) are independent (m >= 5). In a relation a U_(r-1) + b U_r + c U_(r+1) = 0 apply the form of an open cell in the row r: only the last term stays, and its value is positive, so c = 0. A cell in the row r + 1 gives a = 0. Then a cell in the row r - 1 gives b = 0.

comb': if the cells (i, r) and (i + 1, r) are open, then the common kernel of the two forms is spanned by V_i, U_(r-1), U_r. The two forms are independent, since the first is positive at V_(i+1) and 0 at V_(i-1), and the second is 0 at V_(i+1) and positive at V_(i-1). So the kernel has the dimension 5 - 2 = 3. The three vectors are in it. They are independent: a form of an open cell (t, r) with t not i and not i + 1 is 0 at U_(r-1), U_r and positive at V_i, and U_(r-1), U_r are independent by indU.

corner. Let U_(j-2), U_(j-1), U_j, U_(j+1) be independent, and let the four cells at (i, i + 1) x (j - 1, j + 1) be open and in the rim of c. By (fw) and comb' in the row j + 1, W_c = a V_i + b U_j + d U_(j+1), and in the row j - 1, W_c = a' V_i + b' U_(j-2) + d' U_(j-1). Subtract: (a - a') V_i = b' U_(j-2) + d' U_(j-1) - b U_j - d U_(j+1). If a = a', then b = d = 0 by independence, so W_c = a V_i, against (prV). So V_i is in the span of the four vectors.

step. Let j be a row other than 0 and -1. Suppose that U_(j-2), ..., U_(j+1) are independent. Take the three columns i_k of (dom). By corner V_(i_k) = z_k U_j + u_k U_(j+1) + (a combination of U_(j-2), U_(j-1)). Let F_k be the form of the open cell (i_k, j - 1). It is 0 at U_(j-2), U_(j-1), V_(i_k) and positive at U_j and U_(j+1), and it is positive at V_(i_l) for l not k, since i_l is not i_k and not i_k - 1. So with p_k = F_k(U_j) > 0 and q_k = F_k(U_(j+1)) > 0 we have z_k p_k + u_k q_k = 0 and z_l p_k + u_l q_k > 0 for l not k. Multiplying out gives u_k u_l < 0 for each pair k, l of different indices. Three real numbers cannot have pairwise negative products. So the four vectors are dependent. In a relation that is not trivial the coefficient of U_(j+1) is not 0, since U_(j-2), U_(j-1), U_j are independent. So U_(j+1) is in the span of the three others.

plane. Start with the span of U_(-1), U_0, U_1. By step, used for j = 1, 2, ..., m - 2, it contains U_2, ..., U_(m-1), so it contains all U_j. By indU it has dimension 3. The span of any three neighbours is contained in it and has dimension 3 too, so it is the same space.

coef. Let y be in the span of the U_j. By plane y = a U_(r-1) + b U_r + c U_(r+1). At an open cell (t, r) the form is 0 at the first two vectors, so F_(t,r)(y) = c F_(t,r)(U_(r+1)), and the second factor is positive. The number c does not depend on t.
all0: if all forms of open cells are 0 at y in the span of the U_j, then c = 0 for each r, so y is in the span of U_(r-1), U_r for each r. Two consecutive rows give that y is a multiple of U_r, and one more step with indU gives y = 0.

centre'. Let the table hold also with the two factors exchanged, and let the open cells be connected (Conn: if a function of t and a function of r with values in {-1, 0, 1} agree at each open cell, then both are one constant). Let A be the span of the V_i and B the span of the U_j; both have dimension 3. For y in A and in B, coef says that the sign of F_(t,r)(y) at an open cell depends on r only, and by the exchanged statement on t only. So by Conn the sign is the same at all open cells. If one of the values is 0, all are 0, and y = 0 by all0. So the value at one fixed open cell is an injective linear map from the intersection of A and B to R, and the intersection has dimension at most 1. Since dim A + dim B = 6 and dim E = 5, it has dimension at least 1. Choose o in it with a positive value at the fixed cell. Then all forms of open cells are positive at o, the intersection is the line of o, and dim(A + B) = 3 + 3 - 1 = 5, so A + B = E.

=== STATEMENTS
* Tab.v0 : Let Tab hold for V, U, W, F, ok, rim, let (t, r) be an open cell and let i = t - 1 or i = t (residues modulo n). Then F_(t,r)(V_i) = 0.
  Reader verdict: FAITHFUL
* Tab.u0 : Let Tab hold, let (t, r) be an open cell and let j = r - 1 or j = r (residues modulo m). Then F_(t,r)(U_j) = 0.
  Reader verdict: FAITHFUL
* Tab.vp : Let Tab hold, let (t, r) be an open cell and let i be a residue modulo n with i not equal to t - 1 and i not equal to t. Then F_(t,r)(V_i) > 0.
  Reader verdict: FAITHFUL
* Tab.up : Let Tab hold, let (t, r) be an open cell and let j be a residue modulo m with j not equal to r - 1 and j not equal to r. Then F_(t,r)(U_j) > 0.
  Reader verdict: FAITHFUL
* corner : Let n, m >= 5, E a real vector space of dimension 5 and let Tab hold. Let j be a residue modulo m such that U_(j-2), U_(j-1), U_j, U_(j+1) are linearly independent. Let i be a residue modulo n and c an index such that for t = i, i + 1 and r = j - 1, j + 1 the cell (t, r) is open and in the rim of c. Then V_i = x U_(j-2) + y U_(j-1) + z U_j + u U_(j+1) for some real numbers x, y, z, u.
  Reader verdict: FAITHFUL
* step : Let n, m >= 5, E a real vector space of dimension 5 and let Tab hold. For each residue j modulo m with j not equal to 0 and j not equal to -1, U_(j+1) is in the span of U_(j-2), U_(j-1), U_j.
  Reader verdict: FAITHFUL
* plane : Let n, m >= 5, E a real vector space of dimension 5 and let Tab hold. Then the span of all U_j has dimension 3, and for each j modulo m the span of U_(j-1), U_j, U_(j+1) is the span of all U_j.
  Reader verdict: FAITHFUL
* coef : Let n, m >= 5, E a real vector space of dimension 5 and let Tab hold. For each residue r modulo m and each y in the span of all U_j there are real numbers a, b, c with y = a U_(r-1) + b U_r + c U_(r+1) such that for every t with (t, r) open, F_(t,r)(U_(r+1)) > 0 and F_(t,r)(y) = c F_(t,r)(U_(r+1)).
  Reader verdict: FAITHFUL
* centre' : Let n, m >= 5, E a real vector space of dimension 5, let Tab hold, let Tab hold also with the factors exchanged (V and U, n and m, t and r), and let the open cells be connected in the sense of Conn (any two functions a on Z/n and b on Z/m with values in {-1, 0, 1} and a(t) = b(r) at every open cell (t, r) are equal to one common constant). Then there is a vector o in the span of the V_i and in the span of the U_j such that F_(t,r)(o) > 0 at every open cell, the intersection of the two spans is the line spanned by o, and the sum of the two spans is E.
  Reader verdict: FAITHFUL
-/

open Module PT4.Red

namespace PT4.PapForm

section
variable {n m : ℕ} {E κ : Type} [AddCommGroup E] [Module ℝ E]

/-- the table of a realization, with the domino caps of the rows other than the first and the last -/
structure Tab (V : ZMod n → E) (U : ZMod m → E) (W : κ → E) (F : ZMod n → ZMod m → Dual ℝ E) (ok : ZMod n → ZMod m → Prop) (rim : κ → ZMod n → ZMod m → Prop) : Prop where
  fv : ∀ t r, ok t r → ∀ i, 0 ≤ F t r (V i) ∧ (F t r (V i) = 0 ↔ i = t - 1 ∨ i = t)
  fu : ∀ t r, ok t r → ∀ j, 0 ≤ F t r (U j) ∧ (F t r (U j) = 0 ↔ j = r - 1 ∨ j = r)
  fw : ∀ t r, ok t r → ∀ c, rim c t r → F t r (W c) = 0
  prV : ∀ c i (a : ℝ), W c ≠ a • V i
  row : ∀ r a b, ∃ t, ok t r ∧ t ≠ a ∧ t ≠ b
  dom : ∀ j : ZMod m, j ≠ 0 → j ≠ -1 → ∃ (i : Fin 3 → ZMod n) (c : Fin 3 → κ), (∀ k l, k ≠ l → Apart (i k) (i l)) ∧
    ∀ k, ∀ t, (t = i k ∨ t = i k + 1) → ∀ r, (r = j - 1 ∨ r = j + 1) → ok t r ∧ rim (c k) t r

variable {V : ZMod n → E} {U : ZMod m → E} {W : κ → E} {F : ZMod n → ZMod m → Dual ℝ E} {ok : ZMod n → ZMod m → Prop} {rim : κ → ZMod n → ZMod m → Prop}

theorem Tab.v0 (h : Tab V U W F ok rim) {t r i} (o : ok t r) (e : i = t - 1 ∨ i = t) : F t r (V i) = 0 := (h.fv t r o i).2.2 e
theorem Tab.u0 (h : Tab V U W F ok rim) {t r j} (o : ok t r) (e : j = r - 1 ∨ j = r) : F t r (U j) = 0 := (h.fu t r o j).2.2 e
theorem Tab.vp (h : Tab V U W F ok rim) {t r i} (o : ok t r) (h1 : i ≠ t - 1) (h2 : i ≠ t) : 0 < F t r (V i) := lt_of_le_of_ne (h.fv t r o i).1 fun e => ((h.fv t r o i).2.1 e.symm).elim h1 h2
theorem Tab.up (h : Tab V U W F ok rim) {t r j} (o : ok t r) (h1 : j ≠ r - 1) (h2 : j ≠ r) : 0 < F t r (U j) := lt_of_le_of_ne (h.fu t r o j).1 fun e => ((h.fu t r o j).2.1 e.symm).elim h1 h2

/-- the four differences used below -/
theorem dif4 {m : ℕ} (hm : 5 ≤ m) (r : ZMod m) : r + 1 ≠ r - 1 ∧ r + 1 ≠ r ∧ r - 1 ≠ r + 1 ∧ r ≠ r + 1 ∧ r ≠ r - 1 ∧ r ≠ r - 2 ∧ r + 1 ≠ r - 2 ∧ r - 1 ≠ r - 2 ∧ r - 1 ≠ r ∧ r - 2 ≠ r - 1 ∧ r - 2 ≠ r ∧ r - 2 ≠ r + 1 := by
  have n1 := nz1 (n := m) (by omega)
  have n2 := nz2 (n := m) (by omega)
  have n3 := nz3 (n := m) (by omega)
  refine ⟨fun e => n2 (by linear_combination e), fun e => n1 (by linear_combination e), fun e => n2 (by linear_combination -e), fun e => n1 (by linear_combination -e), fun e => n1 (by linear_combination e), fun e => n2 (by linear_combination e),
    fun e => n3 (by linear_combination e), fun e => n1 (by linear_combination e), fun e => n1 (by linear_combination -e), fun e => n1 (by linear_combination -e), fun e => n2 (by linear_combination -e), fun e => n3 (by linear_combination -e)⟩

/-- three neighbours are independent -/
theorem indU (hm : 5 ≤ m) (h : Tab V U W F ok rim) (r : ZMod m) {a b c : ℝ} (e : a • U (r - 1) + b • U r + c • U (r + 1) = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12⟩ := dif4 hm r
  have E : ∀ (f : Dual ℝ E), a * f (U (r - 1)) + b * f (U r) + c * f (U (r + 1)) = 0 := fun f => by have := congrArg f e; simpa only [map_add, map_smul, smul_eq_mul, map_zero] using this
  obtain ⟨t, o, -⟩ := h.row r 0 0
  obtain ⟨t', o', -⟩ := h.row (r + 1) 0 0
  obtain ⟨t'', o'', -⟩ := h.row (r - 1) 0 0
  have c0 : c = 0 := by
    have := E (F t r); rw [h.u0 o (.inl rfl), h.u0 o (.inr rfl), mul_zero, mul_zero, zero_add, zero_add] at this
    exact (mul_eq_zero.1 this).resolve_right (h.up o d1 d2).ne'
  have a0 : a = 0 := by
    have := E (F t' (r + 1)); rw [h.u0 o' (j := r) (.inl (by ring)), h.u0 o' (j := r + 1) (.inr rfl), mul_zero, mul_zero, add_zero, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_right (h.up o' (by rw [add_sub_cancel_right]; exact d9) d3).ne'
  have := E (F t'' (r - 1)); rw [a0, c0, zero_mul, zero_mul, zero_add, add_zero] at this
  exact ⟨a0, (mul_eq_zero.1 this).resolve_right (h.up o'' (by rw [sub_sub, one_add_one_eq_two]; exact d6) d5).ne', c0⟩

/-- the common kernel of the forms of (i,r) and (i+1,r) -/
theorem comb' [FiniteDimensional ℝ E] (hn : 5 ≤ n) (hm : 5 ≤ m) (hd : finrank ℝ E = 5) (h : Tab V U W F ok rim) {i : ZMod n} {r : ZMod m} (o1 : ok i r) (o2 : ok (i + 1) r) {w : E}
    (w1 : F i r w = 0) (w2 : F (i + 1) r w = 0) : ∃ a b c : ℝ, w = a • V i + (b • U (r - 1) + c • U r) := by
  obtain ⟨d1, d2, d3, -, -, -, -, -, d9, -⟩ := dif4 hn i
  let Φ : E →ₗ[ℝ] ℝ × ℝ := (F i r).prod (F (i + 1) r)
  have p1 : 0 < F i r (V (i + 1)) := h.vp o1 d1 d2
  have p2 : 0 < F (i + 1) r (V (i - 1)) := h.vp o2 (by rw [add_sub_cancel_right]; exact d9) d3
  have q1 : F (i + 1) r (V (i + 1)) = 0 := h.v0 o2 (.inr rfl)
  have q2 : F i r (V (i - 1)) = 0 := h.v0 o1 (.inl rfl)
  have sur : Function.Surjective Φ := by
    rintro ⟨a, b⟩
    refine ⟨(a / F i r (V (i + 1))) • V (i + 1) + (b / F (i + 1) r (V (i - 1))) • V (i - 1), Prod.ext ?_ ?_⟩
    · show F i r _ = a
      rw [map_add, map_smul, map_smul, q2, smul_eq_mul, smul_eq_mul, mul_zero, add_zero, div_mul_cancel₀ _ p1.ne']
    · show F (i + 1) r _ = b
      rw [map_add, map_smul, map_smul, q1, smul_eq_mul, smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ p2.ne']
  have fk := LinearMap.finrank_range_add_finrank_ker Φ
  rw [LinearMap.range_eq_top.2 sur, finrank_top, finrank_prod, finrank_self, hd] at fk
  have li : LinearIndependent ℝ ![V i, U (r - 1), U r] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    have hg : g 0 • V i + g 1 • U (r - 1) + g 2 • U r = 0 := hg
    obtain ⟨t, o, t1, t2⟩ := h.row r i (i + 1)
    have g0 : g 0 = 0 := by
      have := congrArg (F t r) hg
      rw [map_add, map_add, map_smul, map_smul, map_smul, h.u0 o (.inl rfl), h.u0 o (.inr rfl), smul_zero, smul_zero, add_zero, add_zero, map_zero, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_right (h.vp o (fun e => t2 (by rw [e]; ring)) t1.symm).ne'
    rw [g0, zero_smul, zero_add] at hg
    obtain ⟨g1, g2, -⟩ := indU hm h r (a := g 1) (b := g 2) (c := 0) (by rw [zero_smul, add_zero]; exact hg)
    intro k
    fin_cases k
    exacts [g0, g1, g2]
  have le : Submodule.span ℝ (Set.range ![V i, U (r - 1), U r]) ≤ LinearMap.ker Φ := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    · exact Prod.ext (h.v0 o1 (.inr rfl)) (h.v0 o2 (.inl (by ring)))
    · exact Prod.ext (h.u0 o1 (.inl rfl)) (h.u0 o2 (.inl rfl))
    · exact Prod.ext (h.u0 o1 (.inr rfl)) (h.u0 o2 (.inr rfl))
  have eq := Submodule.eq_of_le_of_finrank_eq le (by rw [finrank_span_eq_card li, Fintype.card_fin]; omega)
  have hw : w ∈ Submodule.span ℝ (Set.range ![V i, U (r - 1), U r]) := by rw [eq]; exact Prod.ext w1 w2
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hw
  rw [Fin.sum_univ_three] at hg
  exact ⟨g 0, g 1, g 2, by rw [← add_assoc]; exact hg.symm⟩

/-- the printed step w = a v_i + y = a' v_i + y' -/
theorem corner [FiniteDimensional ℝ E] (hn : 5 ≤ n) (hm : 5 ≤ m) (hd : finrank ℝ E = 5) (h : Tab V U W F ok rim) (j : ZMod m)
    (H : ∀ a b c d : ℝ, a • U (j - 2) + b • U (j - 1) + c • U j + d • U (j + 1) = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0) (i : ZMod n) (c : κ)
    (D : ∀ t, (t = i ∨ t = i + 1) → ∀ r, (r = j - 1 ∨ r = j + 1) → ok t r ∧ rim c t r) : ∃ x y z u : ℝ, V i = x • U (j - 2) + y • U (j - 1) + z • U j + u • U (j + 1) := by
  obtain ⟨o1, r1⟩ := D i (.inl rfl) (j + 1) (.inr rfl)
  obtain ⟨o2, r2⟩ := D (i + 1) (.inr rfl) (j + 1) (.inr rfl)
  obtain ⟨o3, r3⟩ := D i (.inl rfl) (j - 1) (.inl rfl)
  obtain ⟨o4, r4⟩ := D (i + 1) (.inr rfl) (j - 1) (.inl rfl)
  obtain ⟨a, b, d, e⟩ := comb' hn hm hd h o1 o2 (h.fw _ _ o1 c r1) (h.fw _ _ o2 c r2)
  obtain ⟨a', b', d', e'⟩ := comb' hn hm hd h o3 o4 (h.fw _ _ o3 c r3) (h.fw _ _ o4 c r4)
  rw [add_sub_cancel_right] at e
  rw [sub_sub, one_add_one_eq_two] at e'
  have q : (a - a') • V i = b' • U (j - 2) + d' • U (j - 1) + (-b) • U j + (-d) • U (j + 1) := by
    have := e.symm.trans e'
    linear_combination (norm := module) this
  have ne : a - a' ≠ 0 := by
    intro k
    rw [k, zero_smul] at q
    obtain ⟨-, -, h3, h4⟩ := H _ _ _ _ q.symm
    rw [neg_eq_zero.1 h3, neg_eq_zero.1 h4, zero_smul, zero_smul, add_zero, add_zero] at e
    exact h.prV c i a e
  refine ⟨(a - a')⁻¹ * b', (a - a')⁻¹ * d', (a - a')⁻¹ * -b, (a - a')⁻¹ * -d, ?_⟩
  have := congrArg ((a - a')⁻¹ • ·) q
  simp only [smul_smul, inv_mul_cancel₀ ne, one_smul, smul_add] at this
  exact this

/-- the next vertex is in the span of the three before it -/
theorem step [FiniteDimensional ℝ E] (hn : 5 ≤ n) (hm : 5 ≤ m) (hd : finrank ℝ E = 5) (h : Tab V U W F ok rim) (j : ZMod m) (j0 : j ≠ 0) (j1 : j ≠ -1) :
    U (j + 1) ∈ Submodule.span ℝ {U (j - 2), U (j - 1), U j} := by
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12⟩ := dif4 hm j
  by_cases H : ∀ a b c d : ℝ, a • U (j - 2) + b • U (j - 1) + c • U j + d • U (j + 1) = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0
  · exfalso
    obtain ⟨i, c, ap, D⟩ := h.dom j j0 j1
    have o : ∀ k, ok (i k) (j - 1) := fun k => (D k _ (.inl rfl) _ (.inl rfl)).1
    have C := fun k => corner hn hm hd h j H (i k) (c k) (D k)
    choose x y z u e using C
    have val : ∀ k l, F (i k) (j - 1) (V (i l)) = z l * F (i k) (j - 1) (U j) + u l * F (i k) (j - 1) (U (j + 1)) := by
      intro k l
      rw [e l, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h.u0 (o k) (j := j - 2) (.inl (by ring)), h.u0 (o k) (j := j - 1) (.inr rfl)]
      simp only [smul_eq_mul]; ring
    have pp : ∀ k, 0 < F (i k) (j - 1) (U j) := fun k => h.up (o k) (by rw [sub_sub, one_add_one_eq_two]; exact d6) d5
    have s : ∀ k l, k ≠ l → u k * u l < 0 := by
      intro k l kl
      have a1 := (val k k).symm.trans (h.v0 (o k) (.inr rfl))
      have a2 := (val l l).symm.trans (h.v0 (o l) (.inr rfl))
      obtain ⟨q1, q2, q3⟩ := ap k l kl
      have b1 : 0 < z l * F (i k) (j - 1) (U j) + u l * F (i k) (j - 1) (U (j + 1)) := by
        rw [← val]; exact h.vp (o k) (fun e => q2 (by rw [e]; ring)) q1.symm
      have b2 : 0 < z k * F (i l) (j - 1) (U j) + u k * F (i l) (j - 1) (U (j + 1)) := by
        rw [← val]; exact h.vp (o l) (fun e => q3 (by rw [e]; ring)) q1
      exact two (pp k) (pp l) a1 a2 b1 b2
    exact three (s 0 1 (by decide)) (s 0 2 (by decide)) (s 1 2 (by decide))
  · push Not at H
    obtain ⟨a, b, c, d, e, hne⟩ := H
    have d0 : d ≠ 0 := by
      intro d0
      rw [d0, zero_smul, add_zero] at e
      obtain ⟨a0, b0, c0⟩ := indU hm h (j - 1) (a := a) (b := b) (c := c) (by rw [sub_sub, one_add_one_eq_two, sub_add_cancel]; exact e)
      exact hne a0 b0 c0 d0
    have q : U (j + 1) = (-(d⁻¹ * a)) • U (j - 2) + (-(d⁻¹ * b)) • U (j - 1) + (-(d⁻¹ * c)) • U j := by
      have := congrArg (d⁻¹ • ·) e
      simp only [smul_add, smul_smul, inv_mul_cancel₀ d0, one_smul, smul_zero] at this
      linear_combination (norm := module) this
    rw [q]
    exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

theorem span3_dim (hm : 5 ≤ m) (h : Tab V U W F ok rim) (j : ZMod m) : finrank ℝ (Submodule.span ℝ (Set.range ![U (j - 1), U j, U (j + 1)])) = 3 := by
  have li : LinearIndependent ℝ ![U (j - 1), U j, U (j + 1)] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    obtain ⟨g0, g1, g2⟩ := indU hm h j hg
    intro k
    fin_cases k
    exacts [g0, g1, g2]
  rw [finrank_span_eq_card li, Fintype.card_fin]

/-- dim U = 3, and three neighbours span U -/
theorem plane [FiniteDimensional ℝ E] [NeZero m] (hn : 5 ≤ n) (hm : 5 ≤ m) (hd : finrank ℝ E = 5) (h : Tab V U W F ok rim) :
    finrank ℝ (Submodule.span ℝ (Set.range U)) = 3 ∧ ∀ j, Submodule.span ℝ (Set.range ![U (j - 1), U j, U (j + 1)]) = Submodule.span ℝ (Set.range U) := by
  have le : ∀ j, Submodule.span ℝ (Set.range ![U (j - 1), U j, U (j + 1)]) ≤ Submodule.span ℝ (Set.range U) := by
    intro j
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    exacts [Submodule.subset_span ⟨_, rfl⟩, Submodule.subset_span ⟨_, rfl⟩, Submodule.subset_span ⟨_, rfl⟩]
  have all : ∀ k : ℕ, k < m → U (k : ZMod m) ∈ Submodule.span ℝ (Set.range ![U (0 - 1), U 0, U (0 + 1)]) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases (by omega : k = 0 ∨ k = 1 ∨ 2 ≤ k) with rfl | rfl | h2
      · exact Submodule.subset_span ⟨1, by simp⟩
      · exact Submodule.subset_span ⟨2, by simp⟩
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        have a0 : (j : ZMod m) ≠ 0 := nz j (by omega) (by omega)
        have a1 : (j : ZMod m) ≠ -1 := fun e => nz (n := m) (j + 1) (by omega) hk (by push_cast; rw [e]; ring)
        have s := step hn hm hd h (j : ZMod m) a0 a1
        rw [Nat.cast_succ]
        refine (Submodule.span_le.2 ?_) s
        rintro _ (rfl | rfl | rfl)
        · rcases (by omega : j = 1 ∨ 2 ≤ j) with rfl | hj
          · refine Submodule.subset_span ⟨0, ?_⟩
            show U (0 - 1) = _
            congr 1; push_cast; ring
          · have := ih (j - 2) (by omega) (by omega)
            rw [Nat.cast_sub hj] at this; exact_mod_cast this
        · have := ih (j - 1) (by omega) (by omega)
          rw [Nat.cast_sub (by omega)] at this; exact_mod_cast this
        · exact ih j (by omega) (by omega)
  have e0 : Submodule.span ℝ (Set.range ![U (0 - 1), U 0, U (0 + 1)]) = Submodule.span ℝ (Set.range U) := by
    refine le_antisymm (le 0) (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    have := all k.val (ZMod.val_lt k)
    rwa [ZMod.natCast_zmod_val] at this
  have f3 : finrank ℝ (Submodule.span ℝ (Set.range U)) = 3 := by rw [← e0]; exact span3_dim hm h 0
  exact ⟨f3, fun j => Submodule.eq_of_le_of_finrank_eq (le j) (by rw [span3_dim hm h j, f3])⟩

/-- on span U the form of (t,r) is c times its value at U (r+1), and c does not depend on t; if c = 0, the vector is in span(U (r-1), U r) -/
theorem coef [FiniteDimensional ℝ E] [NeZero m] (hn : 5 ≤ n) (hm : 5 ≤ m) (hd : finrank ℝ E = 5) (h : Tab V U W F ok rim) (r : ZMod m) {y : E} (hy : y ∈ Submodule.span ℝ (Set.range U)) :
    ∃ a b c : ℝ, y = a • U (r - 1) + b • U r + c • U (r + 1) ∧ ∀ t, ok t r → 0 < F t r (U (r + 1)) ∧ F t r y = c * F t r (U (r + 1)) := by
  obtain ⟨d1, d2, -⟩ := dif4 hm r
  rw [← (plane hn hm hd h).2 r] at hy
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy
  rw [Fin.sum_univ_three] at hg
  have hg : g 0 • U (r - 1) + g 1 • U r + g 2 • U (r + 1) = y := hg
  refine ⟨g 0, g 1, g 2, hg.symm, fun t o => ⟨h.up o d1 d2, ?_⟩⟩
  rw [← hg, map_add, map_add, map_smul, map_smul, map_smul, h.u0 o (.inl rfl), h.u0 o (.inr rfl), smul_zero, smul_zero, zero_add, zero_add, smul_eq_mul]

/-- a vector of span U where all forms are 0 is 0 -/
theorem all0 [FiniteDimensional ℝ E] [NeZero m] (hn : 5 ≤ n) (hm : 5 ≤ m) (hd : finrank ℝ E = 5) (h : Tab V U W F ok rim) {y : E} (hy : y ∈ Submodule.span ℝ (Set.range U))
    (z : ∀ t r, ok t r → F t r y = 0) : y = 0 := by
  have two' : ∀ r : ZMod m, ∃ a b : ℝ, y = a • U (r - 1) + b • U r := by
    intro r
    obtain ⟨a, b, c, e, hc⟩ := coef hn hm hd h r hy
    obtain ⟨t, o, -⟩ := h.row r 0 0
    obtain ⟨p, q⟩ := hc t o
    rw [z t r o] at q
    have c0 := (mul_eq_zero.1 q.symm).resolve_right p.ne'
    exact ⟨a, b, by rw [e, c0, zero_smul, add_zero]⟩
  have one : ∀ r : ZMod m, ∃ b : ℝ, y = b • U r := by
    intro r
    obtain ⟨a, b, e⟩ := two' r
    obtain ⟨a', b', e'⟩ := two' (r + 1)
    rw [add_sub_cancel_right] at e'
    obtain ⟨a0, -, -⟩ := indU hm h r (a := a) (b := b - a') (c := -b') (by
      have := e.symm.trans e'
      linear_combination (norm := module) this)
    exact ⟨b, by rw [e, a0, zero_smul, zero_add]⟩
  obtain ⟨b, e⟩ := one 0
  obtain ⟨b', e'⟩ := one (0 + 1)
  obtain ⟨-, b0, -⟩ := indU hm h 0 (a := 0) (b := b) (c := -b') (by
    have := e.symm.trans e'
    linear_combination (norm := module) this)
  rw [e, b0, zero_smul]

/-- the centre: span V meet span U is the line of a vector o where all forms are positive, and span V + span U is the space -/
theorem centre' [FiniteDimensional ℝ E] [NeZero n] [NeZero m] (hn : 5 ≤ n) (hm : 5 ≤ m) (hd : finrank ℝ E = 5) (h : Tab V U W F ok rim)
    (h' : Tab U V W (fun r t => F t r) (fun r t => ok t r) (fun c r t => rim c t r)) (hc : Conn ok) :
    ∃ o, o ∈ Submodule.span ℝ (Set.range V) ∧ o ∈ Submodule.span ℝ (Set.range U) ∧ (∀ t r, ok t r → 0 < F t r o) ∧
      Submodule.span ℝ (Set.range V) ⊓ Submodule.span ℝ (Set.range U) = Submodule.span ℝ {o} ∧ Submodule.span ℝ (Set.range V) ⊔ Submodule.span ℝ (Set.range U) = ⊤ := by
  set A := Submodule.span ℝ (Set.range V) with hA
  set B := Submodule.span ℝ (Set.range U) with hB
  have fA : finrank ℝ A = 3 := (plane hm hn hd h').1
  have fB : finrank ℝ B = 3 := (plane hn hm hd h).1
  -- all signs are equal on the intersection
  have sg : ∀ y, y ∈ A → y ∈ B → ∃ s : SignType, ∀ t r, ok t r → SignType.sign (F t r y) = s := by
    intro y yA yB
    have ca := fun t => coef hm hn hd h' t yA
    have cb := fun r => coef hn hm hd h r yB
    choose a1 a2 a3 _ ha using ca
    choose b1 b2 b3 _ hb using cb
    have sa : ∀ t r, ok t r → SignType.sign (F t r y) = SignType.sign (a3 t) := fun t r o => by
      obtain ⟨p, q⟩ := ha t r o
      rw [q, sign_mul, sign_pos p, mul_one]
    have sb : ∀ t r, ok t r → SignType.sign (F t r y) = SignType.sign (b3 r) := fun t r o => by
      obtain ⟨p, q⟩ := hb r t o
      rw [q, sign_mul, sign_pos p, mul_one]
    obtain ⟨s, s1, -⟩ := hc (fun t => SignType.sign (a3 t)) (fun r => SignType.sign (b3 r)) fun t r o => (sa t r o).symm.trans (sb t r o)
    exact ⟨s, fun t r o => (sa t r o).trans (s1 t)⟩
  obtain ⟨t0, o0, -⟩ := h.row 0 0 0
  have zero : ∀ y, y ∈ A → y ∈ B → F t0 0 y = 0 → y = 0 := by
    intro y yA yB e
    obtain ⟨s, hs⟩ := sg y yA yB
    have := hs t0 0 o0
    rw [e, sign_zero] at this
    exact all0 hn hm hd h yB fun t r o => sign_eq_zero_iff.1 ((hs t r o).trans this.symm)
  have dims := Submodule.finrank_sup_add_finrank_inf_eq A B
  have le5 : finrank ℝ (A ⊔ B : Submodule ℝ E) ≤ 5 := by rw [← hd]; exact Submodule.finrank_le _
  have ne : A ⊓ B ≠ ⊥ := by
    intro k; rw [k, finrank_bot] at dims; omega
  obtain ⟨y, hy, y0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have yv : F t0 0 y ≠ 0 := fun e => y0 (zero y hy.1 hy.2 e)
  obtain ⟨o, oA, oB, pos0⟩ : ∃ o, o ∈ A ∧ o ∈ B ∧ 0 < F t0 0 o := by
    rcases lt_or_gt_of_ne yv with k | k
    · exact ⟨-y, A.neg_mem hy.1, B.neg_mem hy.2, by rw [map_neg]; linarith⟩
    · exact ⟨y, hy.1, hy.2, k⟩
  have eq : A ⊓ B = Submodule.span ℝ {o} := by
    apply le_antisymm
    · intro w hw
      rw [Submodule.mem_span_singleton]
      refine ⟨F t0 0 w / F t0 0 o, ?_⟩
      have := zero (w - (F t0 0 w / F t0 0 o) • o) (A.sub_mem hw.1 (A.smul_mem _ oA)) (B.sub_mem hw.2 (B.smul_mem _ oB)) (by rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ pos0.ne', sub_self])
      exact (sub_eq_zero.1 this).symm
    · rw [Submodule.span_singleton_le_iff_mem]; exact ⟨oA, oB⟩
  refine ⟨o, oA, oB, fun t r ok' => ?_, eq, ?_⟩
  · obtain ⟨s, hs⟩ := sg o oA oB
    have a := hs t0 0 o0
    rw [sign_pos pos0] at a
    exact sign_eq_one_iff.1 ((hs t r ok').trans a.symm)
  · apply Submodule.eq_top_of_finrank_eq
    have : o ≠ 0 := by rintro rfl; rw [map_zero] at pos0; exact lt_irrefl _ pos0
    rw [eq, finrank_span_singleton this] at dims
    omega

end

end PT4.PapForm

#print axioms PT4.PapForm.plane
#print axioms PT4.PapForm.centre'
