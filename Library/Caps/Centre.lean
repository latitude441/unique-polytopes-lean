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

Objects. Let n >= 10. E is a real vector space with vectors V_i and U_j (indices in Z/n) and linear forms F_(t,r) for the cells (t,r). The predicate ok(t,r) says that the cell is valid. The structure Side V U F ok says for valid cells: F_(t,r) >= 0 at every V_i and U_j; F_(t,r)(V_i) = 0 exactly when t = i or t = i+1; F_(t,r)(U_j) = 0 exactly when r = j or r = j+1; each row j has three domino caps with centres (i1,j), (i2,j), (i3,j) in columns at pairwise distance at least 3; each column i has a domino cap (i,j) and a plus cap (i,j) for some j. A domino cap with centre (i,j) (Dom) has the six valid cells (i-1,j), (i+2,j), (i,j+1), (i+1,j+1), (i,j-1), (i+1,j-1), and there is a vector W at which all valid forms are >= 0 and are 0 exactly at these six cells.

small, one_ne, two_ne. A natural number a with 0 < a < 10 <= n is not divisible by n, so it is not 0 in Z/n.

colok. The column t has a domino cap (t,j), and the cell (t,j+1) of it is valid.

vals. At a valid cell (t,r) the zeros of F_(t,r) among the V_i are V_t and V_(t-1). The form is > 0 at V_(t+1) and V_(t-2), because 1 and 2 are not 0 in Z/n.

coef. Let all valid forms be 0 at a V_(i-1) + b V_i + c V_(i+1). A valid form in the column i is 0 at V_(i-1), V_i and > 0 at V_(i+1): so c = 0. A valid form in the column i+1 is 0 at V_i, V_(i+1) and > 0 at V_(i-1): so a = 0. A valid form in the column i+2 is > 0 at V_i: so b = 0.

indep3. If a V_(i-1) + b V_i + c V_(i+1) = 0, all forms are 0 at it, so a = b = c = 0 by coef.

off. The row j has domino caps in the columns i1 and i2 with i1, i2 far apart. The cells (i1-1,j) and (i2-1,j) are valid. If i1-1 is i or i+1, then i2-1 is neither, because i1 and i2 do not differ by 0 or +-1.

indep5. Let (i,j) be the centre of a domino cap and a V_(i-1) + b V_i + c V_(i+1) + x U_j + y U_(j+1) = 0. The valid forms of the row j+1 are 0 at U_j and U_(j+1). The form of (i,j+1) gives c = 0, and the form of (i+1,j+1) gives a = 0. By off there is a valid cell (t,j+1) with t not i and not i+1; its form is not 0 at V_i, so b = 0. Then x U_j + y U_(j+1) = 0, and indep3 for the other factor gives x = y = 0.

gen. If dim E = 5, the five independent vectors of indep5 are a basis, so they span E.

three. If each V_k is a combination of V_(i-1), V_i, V_(i+1), then so is each vector of the span of all V.

sgn. Let y be in the span of V. In the column t write y = a V_(t-1) + b V_t + c V_(t+1). For a valid cell (t,r), F_(t,r)(y) = c F_(t,r)(V_(t+1)) with F_(t,r)(V_(t+1)) > 0. So the sign of F_(t,r)(y) is the sign of c for every valid r.

zero. If y is in the span of V and all valid forms are 0 at y, write y by V_(-1), V_0, V_1; the coefficients are 0 by coef.

const. A function f on Z/n with f(r+1) = f(r) for all r is constant, by induction from 0.

one_sign. Let o be in both spans. By sgn for the two factors, the sign of F_(t,r)(o) at a valid cell is s(t) and also s'(r). For each r the other factor has a domino cap that gives a column t with (t,r) and (t,r+1) both valid. So s'(r+1) = s(t) = s'(r), and s' is constant by const.

centre. Let dim E = 5, and let both factors satisfy Side and the three-term condition. Take a domino cap (0,j). By gen each vector is a combination of V_(-1), V_0, V_1, U_j, U_(j+1), so E = span V + span U. Apply this to U_(j-1): the V-part o of the result equals U_(j-1) - x U_j - y U_(j+1), so it lies in both spans, and it is not 0, because U_(j-1), U_j, U_(j+1) are independent. By one_sign all valid forms have one sign s at o. The sign 0 is impossible by zero. If s = +1 take o, and if s = -1 take -o.

=== STATEMENTS
* small : For natural numbers n >= 10 and a with 0 < a < 10, the class of a in Z/n is not 0.
  Reader verdict: FAITHFUL
* one_ne : For n >= 10, 1 is not 0 in Z/n.
  Reader verdict: FAITHFUL
* two_ne : For n >= 10, 2 is not 0 in Z/n.
  Reader verdict: FAITHFUL
* colok : If V, U, F, ok satisfy the conditions Side (one factor), then for each column t in Z/n there is a row r such that the cell (t,r) is valid.
  Reader verdict: FAITHFUL
* vals : Let n >= 10 and let V, U, F, ok satisfy Side. For each valid cell (t,r): F_(t,r)(V_(t-1)) = 0, F_(t,r)(V_t) = 0, F_(t,r)(V_(t+1)) > 0 and F_(t,r)(V_(t-2)) > 0.
  Reader verdict: FAITHFUL
* coef : Let n >= 10 and Side hold. Let i be in Z/n and a, b, c real. If F_(t,r)(a V_(i-1) + b V_i + c V_(i+1)) = 0 for every valid cell (t,r), then a = b = c = 0.
  Reader verdict: FAITHFUL
* indep3 : Let n >= 10 and Side hold. For i in Z/n and real a, b, c with a V_(i-1) + b V_i + c V_(i+1) = 0: a = b = c = 0.
  Reader verdict: FAITHFUL
* off : Let n be a positive natural number and let Side hold (no other bound on n is used). For all i, j in Z/n there is a t with (t,j) valid, t not equal to i and t not equal to i+1.
  Reader verdict: FAITHFUL
* indep5 : Let n >= 10, let Side hold for (V, U, F, ok) and for the exchanged data (U, V, transposed F, transposed ok), and let (i,j) be the centre of a domino cap. For real a, b, c, x, y with a V_(i-1) + b V_i + c V_(i+1) + x U_j + y U_(j+1) = 0, all five coefficients are 0.
  Reader verdict: FAITHFUL
* gen : Let n >= 10, let E be a real vector space of dimension 5, let Side hold for both factors, and let (i,j) be the centre of a domino cap. Then each v in E is a V_(i-1) + b V_i + c V_(i+1) + x U_j + y U_(j+1) for some real a, b, c, x, y.
  Reader verdict: FAITHFUL
* three : Let n be a positive natural number, let i be in Z/n and let each V_k be a real combination of V_(i-1), V_i, V_(i+1). Then each vector y of the linear span of all V_k is a real combination of V_(i-1), V_i, V_(i+1).
  Reader verdict: FAITHFUL
* sgn : Let n >= 10, let Side hold, and let every V_k be a combination of V_(i-1), V_i, V_(i+1) for every i. For y in the span of V and each column t there is one sign s in {-1, 0, 1} such that the sign of F_(t,r)(y) is s for every r with (t,r) valid.
  Reader verdict: FAITHFUL
* zero : Let n >= 10, let Side hold, and let every V_k be a combination of V_(i-1), V_i, V_(i+1) for every i. If y lies in the span of V and F_(t,r)(y) = 0 for every valid cell (t,r), then y = 0.
  Reader verdict: FAITHFUL
* const : Let n be a nonzero natural number and f a function from Z/n to any type with f(r+1) = f(r) for all r. Then f(r) = f(0) for all r.
  Reader verdict: FAITHFUL
* one_sign : Let n >= 10, let Side hold for both factors, and let the three-term condition hold for both (each U_k is a combination of U_(j-1), U_j, U_(j+1) for every j, and the same for V). If o lies in the span of V and in the span of U, there is one sign s in {-1, 0, 1} such that the sign of F_(t,r)(o) is s for every valid cell (t,r).
  Reader verdict: FAITHFUL
* centre : Let n >= 10, let E be a real vector space of dimension 5, let Side hold for both factors (V, U, F, ok) and (U, V, transposed F, transposed ok), and let the three-term condition hold for U and for V. Then there is a vector o in the span of V and in the span of U with F_(t,r)(o) > 0 for every valid cell (t,r), and each x in E is y + w with y in the span of V and w in the span of U. (The statement does not say that the two spans meet in a line.)
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4.Cap

section Modules

variable {n : ℕ} [NeZero n] {κ : Type}

namespace Centre

omit [NeZero n] in
/-- small numbers are not 0 in Z/n -/
theorem small (hn : 10 ≤ n) (a : ℕ) (h0 : 0 < a) (h1 : a < 10) : ((a : ℕ) : ZMod n) ≠ 0 := by
  intro e
  have := Nat.le_of_dvd h0 ((CharP.cast_eq_zero_iff (ZMod n) n a).1 e)
  omega

omit [NeZero n] in
theorem one_ne (hn : 10 ≤ n) : (1 : ZMod n) ≠ 0 := by simpa using small hn 1 (by norm_num) (by norm_num)

omit [NeZero n] in
theorem two_ne (hn : 10 ≤ n) : (2 : ZMod n) ≠ 0 := by simpa using small hn 2 (by norm_num) (by norm_num)

section

variable {E : Type} [AddCommGroup E] [Module ℝ E] {V U : ZMod n → E} {F : ZMod n → ZMod n → Dual ℝ E} {ok : ZMod n → ZMod n → Prop}

omit [NeZero n] in
/-- each column has a valid cell -/
theorem colok (h : Side V U F ok) (t : ZMod n) : ∃ r, ok t r := by
  obtain ⟨j, d, _⟩ := h.dom1 t
  exact ⟨_, d.2.2.1⟩

omit [NeZero n] in
/-- the values of a valid form at V_(t-1), V_t, V_(t+1), V_(t-2) -/
theorem vals (hn : 10 ≤ n) (h : Side V U F ok) {t r : ZMod n} (hs : ok t r) :
    F t r (V (t - 1)) = 0 ∧ F t r (V t) = 0 ∧ 0 < F t r (V (t + 1)) ∧ 0 < F t r (V (t - 2)) := by
  have o1 := one_ne hn
  have o2 := two_ne hn
  refine ⟨(h.fv t r hs _).2.2 (Or.inr (by ring)), (h.fv t r hs _).2.2 (Or.inl rfl), ?_, ?_⟩
  · refine lt_of_le_of_ne (h.fv t r hs _).1 fun e => ?_
    rcases (h.fv t r hs _).2.1 e.symm with e | e
    · exact o1 (by linear_combination -e)
    · exact o2 (by linear_combination -e)
  · refine lt_of_le_of_ne (h.fv t r hs _).1 fun e => ?_
    rcases (h.fv t r hs _).2.1 e.symm with e | e
    · exact o2 (by linear_combination e)
    · exact o1 (by linear_combination e)

omit [NeZero n] in
/-- if the valid forms are 0 at a combination of V_(i-1), V_i, V_(i+1), then its coefficients are 0 -/
theorem coef (hn : 10 ≤ n) (h : Side V U F ok) (i : ZMod n) {a b c : ℝ} (e : ∀ t r, ok t r → F t r (a • V (i - 1) + b • V i + c • V (i + 1)) = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  obtain ⟨r0, k0⟩ := colok h i
  obtain ⟨r1, k1⟩ := colok h (i + 1)
  obtain ⟨r2, k2⟩ := colok h (i + 2)
  have v0 := vals hn h k0
  have v1 := vals hn h k1
  have v2 := vals hn h k2
  have hc : c = 0 := by
    have := e i r0 k0
    simp only [map_add, map_smul, smul_eq_mul, v0.1, v0.2.1] at this
    have h2 : c * F i r0 (V (i + 1)) = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_right v0.2.2.1.ne'
  have ha : a = 0 := by
    have := e (i + 1) r1 k1
    rw [show i + 1 - 1 = i by ring, show i + 1 - 2 = i - 1 by ring] at v1
    simp only [map_add, map_smul, smul_eq_mul, v1.1, v1.2.1] at this
    have h2 : a * F (i + 1) r1 (V (i - 1)) = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_right v1.2.2.2.ne'
  have hb : b = 0 := by
    have := e (i + 2) r2 k2
    rw [show i + 2 - 2 = i by ring] at v2
    simp only [map_add, map_smul, smul_eq_mul, ha, hc] at this
    have h2 : b * F (i + 2) r2 (V i) = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_right v2.2.2.2.ne'
  exact ⟨ha, hb, hc⟩

omit [NeZero n] in
/-- (1a) three consecutive vectors are independent -/
theorem indep3 (hn : 10 ≤ n) (h : Side V U F ok) (i : ZMod n) {a b c : ℝ} (e : a • V (i - 1) + b • V i + c • V (i + 1) = 0) : a = 0 ∧ b = 0 ∧ c = 0 :=
  coef hn h i fun t r _ => by rw [e, map_zero]

omit [NeZero n] in
/-- row j has a valid cell in a column that is not i and not i + 1 -/
theorem off (h : Side V U F ok) (i j : ZMod n) : ∃ t, ok t j ∧ t ≠ i ∧ t ≠ i + 1 := by
  obtain ⟨i₁, i₂, _, f, _, _, d1, d2, _⟩ := h.dom3 j
  obtain ⟨f1, f2, _, f3, _⟩ := f
  by_cases c : i₁ - 1 ≠ i ∧ i₁ - 1 ≠ i + 1
  · exact ⟨_, d1.1.1, c⟩
  refine ⟨_, d2.1.1, fun e => c ⟨fun e' => ?_, fun e' => ?_⟩, fun e => c ⟨fun e' => ?_, fun e' => ?_⟩⟩
  · exact f1 (by linear_combination e' - e)
  · exact f2 (by linear_combination e' - e)
  · exact f3 (by linear_combination e - e')
  · exact f1 (by linear_combination e' - e)

omit [NeZero n] in
/-- (1c) the five vectors of a domino cap are independent -/
theorem indep5 (hn : 10 ≤ n) (h : Side V U F ok) (h' : Side U V (fun r t => F t r) (fun r t => ok t r)) (i j : ZMod n) (d : Dom F ok i j) {a b c x y : ℝ}
    (e : a • V (i - 1) + b • V i + c • V (i + 1) + x • U j + y • U (j + 1) = 0) : a = 0 ∧ b = 0 ∧ c = 0 ∧ x = 0 ∧ y = 0 := by
  obtain ⟨⟨_, _, k0, k1, _, _⟩, _⟩ := d
  have v0 := vals hn h k0
  have v1 := vals hn h k1
  -- a form of row j + 1 is 0 at U_j and U_(j+1)
  have u : ∀ t, ok t (j + 1) → F t (j + 1) (U j) = 0 ∧ F t (j + 1) (U (j + 1)) = 0 := fun t k =>
    ⟨(h.fu t (j + 1) k j).2.2 (Or.inr rfl), (h.fu t (j + 1) k (j + 1)).2.2 (Or.inl rfl)⟩
  have hc : c = 0 := by
    have := congrArg (F i (j + 1)) e
    simp only [map_add, map_smul, smul_eq_mul, v0.1, v0.2.1, (u i k0).1, (u i k0).2, map_zero] at this
    have h2 : c * F i (j + 1) (V (i + 1)) = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_right v0.2.2.1.ne'
  have ha : a = 0 := by
    have := congrArg (F (i + 1) (j + 1)) e
    rw [show i + 1 - 1 = i by ring, show i + 1 - 2 = i - 1 by ring] at v1
    simp only [map_add, map_smul, smul_eq_mul, v1.1, v1.2.1, (u _ k1).1, (u _ k1).2, map_zero] at this
    have h2 : a * F (i + 1) (j + 1) (V (i - 1)) = 0 := by linarith
    exact (mul_eq_zero.1 h2).resolve_right v1.2.2.2.ne'
  obtain ⟨t, k, t0, t1⟩ := off h i (j + 1)
  have hb : b = 0 := by
    have := congrArg (F t (j + 1)) e
    simp only [map_add, map_smul, smul_eq_mul, ha, hc, (u _ k).1, (u _ k).2, map_zero] at this
    have h2 : b * F t (j + 1) (V i) = 0 := by linarith
    refine (mul_eq_zero.1 h2).resolve_right fun e0 => ?_
    rcases (h.fv t (j + 1) k i).2.1 e0 with e1 | e1
    · exact t0 e1
    · exact t1 e1
  have g := indep3 hn h' j (a := 0) (b := x) (c := y) (by rw [← e, ha, hb, hc]; module)
  exact ⟨ha, hb, hc, g.2.1, g.2.2⟩

omit [NeZero n] in
/-- the five vectors of a domino cap span E -/
theorem gen (hn : 10 ≤ n) [FiniteDimensional ℝ E] (hd : finrank ℝ E = 5) (h : Side V U F ok) (h' : Side U V (fun r t => F t r) (fun r t => ok t r))
    (i j : ZMod n) (d : Dom F ok i j) (v : E) : ∃ a b c x y : ℝ, a • V (i - 1) + b • V i + c • V (i + 1) + x • U j + y • U (j + 1) = v := by
  have li : LinearIndependent ℝ ![V (i - 1), V i, V (i + 1), U j, U (j + 1)] := by
    rw [Fintype.linearIndependent_iff]
    intro g e
    simp only [Fin.sum_univ_five] at e
    obtain ⟨e0, e1, e2, e3, e4⟩ := indep5 hn h h' i j d (a := g 0) (b := g 1) (c := g 2) (x := g 3) (y := g 4) (by simpa using e)
    intro k
    fin_cases k
    · exact e0
    · exact e1
    · exact e2
    · exact e3
    · exact e4
  have top := li.span_eq_top_of_card_eq_finrank (by simp [hd])
  have hv : v ∈ Submodule.span ℝ (Set.range ![V (i - 1), V i, V (i + 1), U j, U (j + 1)]) := by rw [top]; trivial
  obtain ⟨g, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  simp only [Fin.sum_univ_five] at e
  exact ⟨g 0, g 1, g 2, g 3, g 4, by simpa using e⟩

omit [NeZero n] in
/-- a vector of the span is a combination of three consecutive ones -/
theorem three (i : ZMod n) (pV : ∀ k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1)) {y : E} (hy : y ∈ Submodule.span ℝ (Set.range V)) :
    ∃ a b c : ℝ, y = a • V (i - 1) + b • V i + c • V (i + 1) := by
  have le : Submodule.span ℝ (Set.range V) ≤ Submodule.span ℝ {V (i - 1), V i, V (i + 1)} := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    obtain ⟨a, b, c, e⟩ := pV k
    exact Submodule.mem_span_triple.2 ⟨a, b, c, e.symm⟩
  obtain ⟨a, b, c, e⟩ := Submodule.mem_span_triple.1 (le hy)
  exact ⟨a, b, c, e.symm⟩

omit [NeZero n] in
/-- the sign of the valid forms at a vector of span V depends on the column only -/
theorem sgn (hn : 10 ≤ n) (h : Side V U F ok) (pV : ∀ i k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1)) {y : E}
    (hy : y ∈ Submodule.span ℝ (Set.range V)) (t : ZMod n) : ∃ s : SignType, ∀ r, ok t r → SignType.sign (F t r y) = s := by
  obtain ⟨a, b, c, e⟩ := three t (pV t) hy
  refine ⟨SignType.sign c, fun r k => ?_⟩
  have v := vals hn h k
  have : F t r y = c * F t r (V (t + 1)) := by rw [e]; simp [v.1, v.2.1]
  rw [this, sign_mul, sign_pos v.2.2.1, mul_one]

omit [NeZero n] in
/-- if all valid forms are 0 at a vector of span V, the vector is 0 -/
theorem zero (hn : 10 ≤ n) (h : Side V U F ok) (pV : ∀ i k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1)) {y : E}
    (hy : y ∈ Submodule.span ℝ (Set.range V)) (e : ∀ t r, ok t r → F t r y = 0) : y = 0 := by
  obtain ⟨a, b, c, e1⟩ := three 0 (pV 0) hy
  obtain ⟨ha, hb, hc⟩ := coef hn h 0 (a := a) (b := b) (c := c) (fun t r k => by rw [← e1]; exact e t r k)
  rw [e1, ha, hb, hc]; module

end

/-- a function on Z/n that does not change from r to r + 1 is constant -/
theorem const {α : Type} (f : ZMod n → α) (h : ∀ r, f (r + 1) = f r) (r : ZMod n) : f r = f 0 := by
  have : ∀ m : ℕ, f (m : ZMod n) = f 0 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.cast_succ, h, ih]
  rw [← ZMod.natCast_zmod_val r]; exact this _

/-- the valid forms have one sign at a vector of the meet of the two spans -/
theorem one_sign {E : Type} [AddCommGroup E] [Module ℝ E] {V U : ZMod n → E} {F : ZMod n → ZMod n → Dual ℝ E} {ok : ZMod n → ZMod n → Prop} (hn : 10 ≤ n)
    (h : Side V U F ok) (h' : Side U V (fun r t => F t r) (fun r t => ok t r))
    (pU : ∀ j k : ZMod n, ∃ a b c : ℝ, U k = a • U (j - 1) + b • U j + c • U (j + 1))
    (pV : ∀ i k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1)) {o : E}
    (o1 : o ∈ Submodule.span ℝ (Set.range V)) (o2 : o ∈ Submodule.span ℝ (Set.range U)) : ∃ s : SignType, ∀ t r, ok t r → SignType.sign (F t r o) = s := by
  choose s hs using fun t => sgn hn h pV o1 t
  choose s' hs' using fun r => sgn hn h' pU o2 r
  have step : ∀ r, s' (r + 1) = s' r := by
    intro r
    obtain ⟨i, d, _⟩ := h'.dom1 r
    have k0 : ok (i + 1) r := d.2.2.1
    have k1 : ok (i + 1) (r + 1) := d.2.2.2.1
    exact ((hs' (r + 1) _ k1).symm.trans (hs _ _ k1)).trans ((hs _ _ k0).symm.trans (hs' r _ k0))
  exact ⟨s' 0, fun t r k => (hs' r t k).trans (const s' step r)⟩

end Centre

section

variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {V U : ZMod n → E} {F : ZMod n → ZMod n → Dual ℝ E} {ok : ZMod n → ZMod n → Prop}

/-! ### MODULE Centre (PROOF Step 3) -/
theorem centre (hn : 10 ≤ n) (hd : finrank ℝ E = 5) (h : Side V U F ok) (h' : Side U V (fun r t => F t r) (fun r t => ok t r))
    (pU : ∀ j k : ZMod n, ∃ a b c : ℝ, U k = a • U (j - 1) + b • U j + c • U (j + 1))
    (pV : ∀ i k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1)) :
    ∃ o : E, o ∈ Submodule.span ℝ (Set.range V) ∧ o ∈ Submodule.span ℝ (Set.range U) ∧ (∀ t r, ok t r → 0 < F t r o) ∧
      ∀ x : E, ∃ y ∈ Submodule.span ℝ (Set.range V), ∃ w ∈ Submodule.span ℝ (Set.range U), x = y + w := by
  have mV : ∀ i, V i ∈ Submodule.span ℝ (Set.range V) := fun i => Submodule.subset_span ⟨i, rfl⟩
  have mU : ∀ i, U i ∈ Submodule.span ℝ (Set.range U) := fun i => Submodule.subset_span ⟨i, rfl⟩
  obtain ⟨j, d⟩ := h.dom1 0
  -- VV + UU = E
  have sum : ∀ x : E, ∃ y ∈ Submodule.span ℝ (Set.range V), ∃ w ∈ Submodule.span ℝ (Set.range U), x = y + w := by
    intro v
    obtain ⟨a, b, c, x, y, e⟩ := Centre.gen hn hd h h' 0 j d v
    refine ⟨a • V (0 - 1) + b • V 0 + c • V (0 + 1), ?_, x • U j + y • U (j + 1), ?_, by rw [← e]; module⟩
    · exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (mV _)) (Submodule.smul_mem _ _ (mV _))) (Submodule.smul_mem _ _ (mV _))
    · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (mU _)) (Submodule.smul_mem _ _ (mU _))
  -- a vector of the meet that is not 0
  obtain ⟨o, o1, o2, o0⟩ : ∃ o : E, o ∈ Submodule.span ℝ (Set.range V) ∧ o ∈ Submodule.span ℝ (Set.range U) ∧ o ≠ 0 := by
    obtain ⟨a, b, c, x, y, e⟩ := Centre.gen hn hd h h' 0 j d (U (j - 1))
    have e' : a • V (0 - 1) + b • V 0 + c • V (0 + 1) = (1 : ℝ) • U (j - 1) + (-x) • U j + (-y) • U (j + 1) := by rw [← e]; module
    refine ⟨a • V (0 - 1) + b • V 0 + c • V (0 + 1), ?_, ?_, fun e0 => ?_⟩
    · exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (mV _)) (Submodule.smul_mem _ _ (mV _))) (Submodule.smul_mem _ _ (mV _))
    · rw [e']
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (mU _)) (Submodule.smul_mem _ _ (mU _))) (Submodule.smul_mem _ _ (mU _))
    · rw [e'] at e0
      exact one_ne_zero (Centre.indep3 hn h' j e0).1
  -- one sign at all valid cells
  obtain ⟨s, all⟩ := Centre.one_sign hn h h' pU pV o1 o2
  rcases SignType.trichotomy s with c | c | c
  · refine ⟨-o, Submodule.neg_mem _ o1, Submodule.neg_mem _ o2, fun t r k => ?_, sum⟩
    have := sign_eq_neg_one_iff.1 ((all t r k).trans c)
    rw [map_neg]; linarith
  · exact absurd (Centre.zero hn h pV o1 fun t r k => sign_eq_zero_iff.1 ((all t r k).trans c)) o0
  · exact ⟨o, o1, o2, fun t r k => sign_eq_one_iff.1 ((all t r k).trans c), sum⟩

end

end Modules

end PT4.Cap
