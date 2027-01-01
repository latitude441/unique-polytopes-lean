/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LinkedCaps.Defs
public import Library.Caps.Centre

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. n >= 10, and all indices are residues modulo n. E is a real vector space with vectors V_i and U_j, and F_{t,r} is a linear form on E for each cell (t, r) (column t, row r). Some cells are valid (ok). The condition Side(V, U, F, ok) has these parts:
(fv) at a valid cell F_{t,r}(V_i) >= 0, and it is 0 exactly for t = i and t = i+1;
(fu) at a valid cell F_{t,r}(U_j) >= 0, and it is 0 exactly for r = j and r = j+1;
(lnk) for each row j there is a column i with domino caps at (i, j) and (i+3, j);
(dom1) for each column i there is a row j with a domino cap at (i, j);
(plus) for each column i there is a row j with a plus cap at (i, j).
A domino cap at (i, j) (Dom) means: the six cells (i-1, j), (i+2, j), (i, j+1), (i+1, j+1), (i, j-1), (i+1, j-1) are valid, and some vector W has all valid forms >= 0, with the value 0 exactly at these six cells. A plus cap (Plus) is the same with the cells (i-2, j), (i+2, j), (i-1, j+1), (i+1, j+1), (i-1, j-1), (i+1, j-1).
In the later statements the condition holds also with the roles of columns and rows exchanged: Side(U, V, F', ok') with F'_{r,t} = F_{t,r}.
(pV) for all i, k the vector V_k is a linear combination of V_{i-1}, V_i, V_{i+1}. (pU) the same for the U.

colok. By (dom1) there is a domino cap at (t, j) for some j, and the cell (t, j+1) is valid.
vals. At a valid cell (t, r) the form is 0 at V_{t-1} and V_t. It is positive at V_{t+1} and V_{t-2}, because t is not equal to t+1, t+2, t-2 or t-1 modulo n.
coef. Let all valid forms be 0 at y = a*V_{i-1} + b*V_i + c*V_{i+1}. A valid form of the column i is 0 at V_{i-1}, V_i and positive at V_{i+1}, so c = 0. A valid form of the column i+1 is 0 at V_i, V_{i+1} and positive at V_{i-1}, so a = 0. A valid form of the column i+2 is positive at V_i, so b = 0. Such cells exist by colok.
indep3. If the combination is the vector 0, all forms are 0 at it, and coef applies.
indep5. Let a*V_{i-1} + b*V_i + c*V_{i+1} + x*U_j + y*U_{j+1} = 0, and let there be a domino cap at (i, j). All valid forms of the row j+1 are 0 at U_j and U_{j+1}. The cells (i, j+1) and (i+1, j+1) are valid, so they give c = 0 and a = 0. The row j+1 has a valid cell outside the columns i and i+1 (Side.avoid, from (lnk)); its form is not 0 at V_i, so b = 0. Then x*U_j + y*U_{j+1} = 0, and indep3 for the exchanged roles gives x = y = 0.
gen. If dim E = 5, the five independent vectors of indep5 are a basis.
sgn. By (pV), y in the span of all V is a*V_{t-1} + b*V_t + c*V_{t+1}. For a valid cell in the column t, F_{t,r}(y) = c*F_{t,r}(V_{t+1}), and the last factor is positive. So the sign is the sign of c and does not depend on r.
zero. If all valid forms are 0 at y in the span of the V, write y = a*V_{-1} + b*V_0 + c*V_1; coef gives y = 0.
one_sign. Let o be in both spans. By sgn the sign of F_{t,r}(o) at valid cells is a function of t alone and also a function of r alone, say s(t) = s'(r). For each r there is a column with valid cells in the rows r and r+1 (a domino cap for the exchanged roles). So s'(r+1) = s'(r), and s' is constant. So all signs are equal.

centre. Take a domino cap at (0, j). By gen each vector of E is a combination of V_{-1}, V_0, V_1, U_j, U_{j+1}, so it is a sum of a vector of the span of the V and a vector of the span of the U. In particular U_{j-1} = y + x*U_j + y'*U_{j+1} with y in the span of the V. Then o = y = U_{j-1} - x*U_j - y'*U_{j+1} is in both spans, and it is not 0 by indep3 for the U. By one_sign all valid forms have one sign at o. This sign is not 0, since zero would give o = 0. If it is positive we take o, and if it is negative we take -o.

=== STATEMENTS
* colok : Let n be a natural number and let Side(V, U, F, ok) hold in a real vector space E. Then for each column t there is a row r such that the cell (t, r) is valid.
  Reader verdict: FAITHFUL
* vals : Let n >= 10, let Side(V, U, F, ok) hold in a real vector space E, and let (t, r) be a valid cell. Then F_{t,r}(V_{t-1}) = 0, F_{t,r}(V_t) = 0, F_{t,r}(V_{t+1}) > 0 and F_{t,r}(V_{t-2}) > 0 (indices modulo n).
  Reader verdict: FAITHFUL
* coef : Let n >= 10, let Side(V, U, F, ok) hold in a real vector space E, let i be a residue and a, b, c real numbers. If F_{t,r}(a*V_{i-1} + b*V_i + c*V_{i+1}) = 0 for all valid cells (t, r), then a = b = c = 0.
  Reader verdict: FAITHFUL
* indep3 : Let n >= 10, let Side(V, U, F, ok) hold in a real vector space E, let i be a residue and a, b, c real numbers. If a*V_{i-1} + b*V_i + c*V_{i+1} = 0, then a = b = c = 0.
  Reader verdict: FAITHFUL
* indep5 : Let n >= 10, let Side(V, U, F, ok) and the same condition with columns and rows exchanged hold in a real vector space E, let there be a domino cap at (i, j), and let a, b, c, x, y be real. If a*V_{i-1} + b*V_i + c*V_{i+1} + x*U_j + y*U_{j+1} = 0, then a = b = c = x = y = 0.
  Reader verdict: FAITHFUL
* gen : Let n >= 10, let E be a real vector space of dimension 5 in which Side(V, U, F, ok) and the same condition with columns and rows exchanged hold, and let there be a domino cap at (i, j). Then each v in E is a*V_{i-1} + b*V_i + c*V_{i+1} + x*U_j + y*U_{j+1} for some real a, b, c, x, y.
  Reader verdict: FAITHFUL
* sgn : Let n >= 10, let Side(V, U, F, ok) hold in a real vector space E, let each V_k be a linear combination of V_{i-1}, V_i, V_{i+1} for every i, and let y be in the span of all V_k. Then for each column t there is a sign s in {-1, 0, 1} with sign F_{t,r}(y) = s for all r for which (t, r) is valid.
  Reader verdict: FAITHFUL
* zero : Let n >= 10, let Side(V, U, F, ok) hold in a real vector space E, let each V_k be a linear combination of V_{i-1}, V_i, V_{i+1} for every i, and let y be in the span of all V_k. If F_{t,r}(y) = 0 for all valid cells (t, r), then y = 0.
  Reader verdict: FAITHFUL
* one_sign : Let n >= 10 (n not 0), let Side(V, U, F, ok) and the same condition with columns and rows exchanged hold in a real vector space E, let each U_k be a linear combination of U_{j-1}, U_j, U_{j+1} for every j and each V_k one of V_{i-1}, V_i, V_{i+1} for every i, and let o be in the span of the V and in the span of the U. Then there is one sign s in {-1, 0, 1} with sign F_{t,r}(o) = s for all valid cells (t, r).
  Reader verdict: FAITHFUL
* centre : Let n >= 10, let E be a real vector space of dimension 5 in which Side(V, U, F, ok) and the same condition with columns and rows exchanged hold, and let each U_k be a linear combination of U_{j-1}, U_j, U_{j+1} for every j and each V_k one of V_{i-1}, V_i, V_{i+1} for every i. Then there is a vector o in the span of the V and in the span of the U with F_{t,r}(o) > 0 for all valid cells (t, r), and each x in E is a sum of a vector of the span of the V and a vector of the span of the U. (The statement does not say that the intersection of the two spans has dimension 1.)
  Reader verdict: FAITHFUL
-/

/-! # Linked caps: centre

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module

namespace PT4.Lnk

open PT4.Cap

open PT4.Cap.Centre (one_ne two_ne three const)

section Modules

variable {n : ℕ} [NeZero n] 

namespace Centre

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
  obtain ⟨t, k, t0, t1⟩ := h.avoid hn (j + 1) i (i + 1)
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

end PT4.Lnk
