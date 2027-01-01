/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.Defs
public import Library.CapsFour.Few

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. n is a prime. ze = e^(2 pi i/n) and chi(e) = ze^e for a residue e modulo n. th = 2 pi/n. For a residue t the linear form d(t) on R^2 is d(t)(y) = cos(t th)*y_1 + sin(t th)*y_2. A cell is a tuple t = (t_1, ..., t_k) of residues. TT_t(y,h) = h - sum over l of d(t_l)(y_l) is the form of the cell in even dimension. In odd dimension there is one more real coordinate a and a sign; the form TO is TT_t for the sign false and TT_t + a for the sign true. The aim is this: if a vector w is determined up to a factor by D cells on it, then all coordinates of all cells on w (in a region where all d(t_l)(w_l) are positive) lie in one small set of residues. The constant is Cst(g,k) = (5*((g+2k)!)^2)^k.

1. Relations. Let R be a finite set of rows and columns, A an integer matrix and X a matrix of residues over R. For a permutation s put Ex(s) = sum over c of X(s(c), c). Since chi of a sum is the product of the values (chi_sum), the Leibniz formula gives (det_terms)
 det(A_(ij)*chi(X_(ij))) = sum over s of K(s)*chi(Ex(s)), with K(s) = sign(s)*product over c of A(s(c), c), an integer.
rel. Suppose that |R|! < n and that this determinant is 0. Collect the terms: the sum over e of C_e*ze^e is 0, where C_e is the sum of K(s) over the s with Ex(s) = e. As n is prime, all C_e are equal (root_sum in Library.CapsFour.Few). There are fewer than n permutations, so some residue is not a value of Ex, and its coefficient is 0. So all C_e are 0. If P is a set of permutations that is a union of classes of equal Ex, then the sum of K(s)*chi(Ex(s)) over P is the sum of C_e*chi(e) over the classes in P, so it is 0.

2. Cofactors. cof: let M be a complex square matrix, r0 a row, and v a non-zero vector such that every common zero of the rows other than r0 is a multiple of v. The vector of the cofactors of the row r0 is a common zero of the other rows, so it is mu*v. Hence det(M with the row r0 replaced by p) = mu*(sum of p_c*v_c) for every row p. The number mu is not 0: if mu = 0, take v_j not 0 and replace the row by the unit row of j. This matrix has the determinant 0, so a non-zero x is a zero of all its rows. Then x is a multiple nu*v with x_j = 0, so nu = 0 and x = 0, a contradiction.

3. Complex form of the rows. There are g constant columns and the columns (l,false), (l,true) for l = 1, ..., k. For integers a_j and a cell t put Lr(a,t)(z,y) = sum of a_j*z_j - sum over l of d(t_l)(y_l). The complex row of (a,t) has the entries a_j, chi(t_l), chi(-t_l). The complex coordinates cw(z,y) are z_j, -(y_(l,1) - i*y_(l,2))/2, -(y_(l,1) + i*y_(l,2))/2. Their product is Lr(a,t)(z,y) (pair_cw, row_cw). Every complex vector is cw(real vector) + i*cw(real vector) (cw_split). So, if the real common zeros of the given rows are the real multiples of (z,y), the complex common zeros are the complex multiples of cw(z,y) (ker_c).

4. The linking argument. Let given rows (a_i, t_i) stand at all indices i except r0, with the real common zeros R*(z,y). Let E1(s) be the sum of the exponents of the permutation s without the entry of the row r0. For a finite set D of residues, step(D) consists of D and of all residues +-(+-x + E1(s') - E1(s)) with x in D, all choices of the two signs, and permutations s, s'. step_card: |step(D)| <= 5*((g+2k)!)^2*|D|.
key. Let (a0,t0) be one more row with Lr(a0,t0)(z,y) = 0 and d(t0_l)(y_l) > 0 for all l. Let D contain 0, and suppose that each coordinate t0_l in step(D) is in D. Then all t0_l are in D. Proof: suppose that t0_m is not in D. Then y_m is not 0, so cw(z,y) is not 0, and cof applies to the given rows with v = cw(z,y). Put the complex row of (a0,t0) at r0. The determinant is mu*Lr(a0,t0)(z,y) = 0. For a permutation s let c(s) be the column of the row r0. The exponent is Ex(s) = E1(s) + X0(c(s)), where X0 is 0, t0_l or -t0_l (Ex_split). Let J be the set of the columns (l,.) with t0_l not in D. If Ex(s) = Ex(s') with c(s) = (l,.) in J and c(s') not in J, then X0(c(s')) = +-x with x in D (Xi_mem; here 0 in D is used), and t0_l = +-(+-x + E1(s') - E1(s)) is in step(D), so in D, a contradiction. So the condition "c(s) in J" is a union of classes of equal Ex. By rel the part of the determinant over these permutations is 0. This part is the determinant in which the row r0 keeps only its entries in the columns of J. By cof it is mu*(sum over the columns c in J of row_c*cw_c) = -mu*(sum over the l with t0_l not in D of d(t0_l)(y_l)). As mu is not 0, this sum is 0. But all its terms are positive, and the term m occurs. This is a contradiction.
few_gen. Put D_0 = {0} and D_(i+1) = step(D_i). Then |D_i| <= (5*((g+2k)!)^2)^i. For a cell t0 as in key: if not all t0_l are in D_i, then by key some t0_l is in D_(i+1) and not in D_i. So D_i contains all t0_l or at least i of them (at least i indices l). For i = k all t0_l are in D_k. The set D = D_k does not depend on (a0,t0).

few_even. Take g = 1 and all a = 1. Then Lr is TT. There are 1 + 2k columns, and the 2k given cells take the places of all rows but one. few_gen gives the set.
few_odd. Take g = 2 and a = (1, 0) for the sign false, a = (1, 1) for the sign true. Then Lr is TO. There are 2 + 2k columns, and the 2k+1 given cells take all rows but one. few_gen gives the set.

=== STATEMENTS
* chi_sum : Let n be prime. For every finite set s of indices and every function f with values in Z/n, chi(sum over i in s of f(i)) = product over i in s of chi(f(i)), where chi(e) = e^(2 pi i/n) to the power e (the representative 0 <= e < n).
  Reader verdict: FAITHFUL
* rel : Let n be prime and let R be a finite set with |R|! < n. Let A be an integer matrix and X a matrix over Z/n, both with rows and columns in R, such that the complex matrix with the entries A_(ij)*chi(X_(ij)) has the determinant 0. For a permutation s of R let Ex(s) = sum over c in R of X(s(c), c). Let P be a property of permutations such that Ex(s) = Ex(s') and P(s) imply P(s'). Then the sum over all permutations s with P(s) of sign(s)*(product over c of A(s(c), c))*chi(Ex(s)) is 0.
  Reader verdict: FAITHFUL
* key : Let n be prime, and let g, k be natural numbers with (g+2k)! < n. The column set has g constant columns and two columns for each l in {1, ..., k}; the rows use the same index set. Let z in R^g and y in (R^2)^k, let r0 be an index, and let a_i in Z^g and cells t_i in (Z/n)^k be given for all indices i. Suppose: whenever Lr(a_i,t_i)(z',y') = 0 for all i different from r0, then (z',y') = r*(z,y) for some real r, where Lr(a,t)(z,y) = sum of a_j*z_j - sum over l of (cos(2 pi t_l/n)*y_(l,1) + sin(2 pi t_l/n)*y_(l,2)). Let a0 in Z^g and a cell t0 satisfy Lr(a0,t0)(z,y) = 0 and cos(2 pi t0_l/n)*y_(l,1) + sin(2 pi t0_l/n)*y_(l,2) > 0 for all l. Let D be a finite set of residues that contains 0, such that for each l, if t0_l is in step(D), then t0_l is in D. Here step(D) is the union of D and the set of all e*(e'*x + E1(s') - E1(s)) with x in D, signs e, e' in {1,-1}, and permutations s, s' of the index set, and E1(s) is the sum over the columns c with s(c) not r0 of the exponent of the row t_(s(c)) in the column c (0 for a constant column, t_l and -t_l for the two columns of l). Then t0_m is in D for every m.
  Reader verdict: FAITHFUL
* few_even : Let n be prime and k a natural number with (2k+1)! < n. Let w = (y,h) in (R^2)^k x R, and let B be a property of cells t in (Z/n)^k such that B(t) implies cos(2 pi t_i/n)*y_(i,1) + sin(2 pi t_i/n)*y_(i,2) > 0 for all i. Let p_1, ..., p_(2k) be cells with TT_(p_a)(w) = 0 for all a, such that every x with TT_(p_a)(x) = 0 for all a is a real multiple of w. Then there is a set D of residues with at most (5*((1+2k)!)^2)^k elements such that for every cell t with B(t) and TT_t(w) = 0 all coordinates t_i are in D. The set D is the same for all t.
  Reader verdict: FAITHFUL
* few_odd : Let n be prime and k a natural number with (2k+2)! < n. Let w = ((y,h),a) in ((R^2)^k x R) x R, and let B be a property of cells t in (Z/n)^k such that B(t) implies cos(2 pi t_i/n)*y_(i,1) + sin(2 pi t_i/n)*y_(i,2) > 0 for all i. Let p_1, ..., p_(2k+1) be pairs (cell, sign) with TO_(p_b)(w) = 0 for all b, such that every x with TO_(p_b)(x) = 0 for all b is a real multiple of w. Here TO_(t,false)(((y,h),a)) = TT_t(y,h) and TO_(t,true)(((y,h),a)) = TT_t(y,h) + a. Then there is a set D of residues with at most (5*((2+2k)!)^2)^k elements such that for every pair (t, sign) with B(t) and TO_(t,sign)(w) = 0 all coordinates t_i are in D.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.Dim
open PT4.Cap

namespace FewG
open PT4.Cap.Few (chi chi_zero chi_add chi_eq chi_neg_eq)

/-! ## 1. Relations: parts of a determinant of monomials in one root of unity -/

/-- the exponent of the term σ: the row σ c stands in the column c -/
def Ex {n : ℕ} {R : Type} [Fintype R] (X : R → R → ZMod n) (σ : Equiv.Perm R) : ZMod n := ∑ c, X (σ c) c

section
variable {n : ℕ} [Fact n.Prime] {R : Type} [Fintype R] [DecidableEq R]

theorem chi_sum {ι : Type} (s : Finset ι) (f : ι → ZMod n) : chi (∑ i ∈ s, f i) = ∏ i ∈ s, chi (f i) := by
  classical
  have : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  induction s using Finset.induction_on with
  | empty => simp [chi_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, chi_add, ih]

theorem det_terms (A : R → R → ℤ) (X : R → R → ZMod n) :
    (Matrix.of fun i j => (A i j : ℂ) * chi (X i j)).det = ∑ σ : Equiv.Perm R, (((Equiv.Perm.sign σ : ℤ) * ∏ c, A (σ c) c : ℤ) : ℂ) * chi (Ex X σ) := by
  rw [Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.of_apply, Finset.prod_mul_distrib, Ex, chi_sum]
  push_cast
  ring

/-- (5.2): in a vanishing determinant every union of classes of equal exponent has the sum 0 -/
theorem rel (hn : (Fintype.card R).factorial < n) (A : R → R → ℤ) (X : R → R → ZMod n)
    (hdet : (Matrix.of fun i j => (A i j : ℂ) * chi (X i j)).det = 0) (P : Equiv.Perm R → Prop) [DecidablePred P]
    (hP : ∀ σ τ, Ex X σ = Ex X τ → P σ → P τ) :
    ∑ σ : Equiv.Perm R, (if P σ then (((Equiv.Perm.sign σ : ℤ) * ∏ c, A (σ c) c : ℤ) : ℂ) * chi (Ex X σ) else 0) = 0 := by
  have : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  rw [det_terms] at hdet
  generalize hK : (fun σ : Equiv.Perm R => (Equiv.Perm.sign σ : ℤ) * ∏ c, A (σ c) c) = K at hdet ⊢
  have hK' : ∀ σ : Equiv.Perm R, (Equiv.Perm.sign σ : ℤ) * ∏ c, A (σ c) c = K σ := fun σ => congrFun hK σ
  simp only [hK'] at hdet ⊢
  let c : ZMod n → ℤ := fun e => ∑ σ : Equiv.Perm R, if Ex X σ = e then K σ else 0
  have hsum : ∑ e : ZMod n, (c e : ℂ) * Complex.exp (2 * Real.pi * Complex.I / n) ^ e.val = 0 := by
    rw [← hdet]
    simp only [c, Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single (Ex X σ)]
    · simp [chi]
    · intro b _ hb
      rw [ite_eq_right (Ne.symm hb)]
      simp
    · simp
  have hfree : ∃ e : ZMod n, ∀ σ, Ex X σ ≠ e := by
    by_contra hcon
    push Not at hcon
    have h2 := Fintype.card_le_of_surjective (Ex X) hcon
    rw [ZMod.card, Fintype.card_perm] at h2
    omega
  obtain ⟨e0, he0⟩ := hfree
  have hc : ∀ e, c e = 0 := fun e => (root_sum c hsum e e0).trans (Finset.sum_eq_zero fun σ _ => ite_eq_right (he0 σ))
  have hg : ∑ σ, (if P σ then (K σ : ℂ) * chi (Ex X σ) else 0)
      = ∑ e : ZMod n, ((∑ σ, if Ex X σ = e then (if P σ then K σ else 0) else 0 : ℤ) : ℂ) * chi e := by
    simp only [Int.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_eq_single (Ex X σ)]
    · by_cases h : P σ <;> simp [h]
    · intro b _ hb
      rw [ite_eq_right (Ne.symm hb)]
      simp
    · simp
  rw [hg]
  refine Finset.sum_eq_zero fun e _ => ?_
  have h3 : (∑ σ, if Ex X σ = e then (if P σ then K σ else 0) else 0) = 0 := by
    by_cases h : ∃ τ, Ex X τ = e ∧ P τ
    · obtain ⟨τ, hτ, hPτ⟩ := h
      refine (Finset.sum_congr rfl fun σ _ => ?_).trans (hc e)
      by_cases h1 : Ex X σ = e
      · rw [ite_eq_left (hP τ σ (hτ.trans h1.symm) hPτ)]
      · rw [ite_eq_right h1, ite_eq_right h1]
    · refine Finset.sum_eq_zero fun σ _ => ?_
      by_cases h1 : Ex X σ = e
      · have h2 : ¬ P σ := fun h2 => h ⟨σ, h1, h2⟩
        rw [ite_eq_left h1, ite_eq_right h2]
      · rw [ite_eq_right h1]
  rw [h3]
  simp

end

/-! ## 2. The cofactors of the last row -/

theorem cof {R : Type} [Fintype R] [DecidableEq R] (M : Matrix R R ℂ) (r0 : R) (v : R → ℂ) (hv : ∃ j, v j ≠ 0)
    (hk : ∀ x : R → ℂ, (∀ i, i ≠ r0 → ∑ c, M i c * x c = 0) → ∃ μ : ℂ, ∀ c, x c = μ * v c) :
    ∃ μ : ℂ, μ ≠ 0 ∧ ∀ ρ : R → ℂ, (M.updateRow r0 ρ).det = μ * ∑ c, ρ c * v c := by
  have exp : ∀ ρ : R → ℂ, (M.updateRow r0 ρ).det = ∑ c, ρ c * (M.updateRow r0 (Pi.single c 1)).det := by
    intro ρ
    rw [Matrix.det_eq_sum_mul_adjugate_row _ r0]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.adjugate_apply, Matrix.updateRow_idem, Matrix.updateRow_self]
  obtain ⟨μ, hμ⟩ := hk (fun c => (M.updateRow r0 (Pi.single c 1)).det) (fun i hi => by
    rw [← exp (M i)]
    refine Matrix.det_zero_of_row_eq hi ?_
    rw [Matrix.updateRow_self, Matrix.updateRow_ne hi])
  refine ⟨μ, ?_, fun ρ => ?_⟩
  · rintro rfl
    obtain ⟨j, hj⟩ := hv
    have h1 : (M.updateRow r0 (Pi.single j 1)).det = 0 := by rw [hμ j, zero_mul]
    obtain ⟨x, hx0, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h1
    obtain ⟨ν, hν⟩ := hk x (fun i hi => by
      have h2 := congrFun hx i
      simpa [Matrix.mulVec, dotProduct, Matrix.updateRow_ne hi] using h2)
    have h3 := congrFun hx r0
    have h4 : x j = 0 := by simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h3
    have h5 : ν = 0 := by
      rw [hν j] at h4
      exact (mul_eq_zero.mp h4).resolve_right hj
    exact hx0 (funext fun c => by rw [hν c, h5, zero_mul]; rfl)
  · rw [exp ρ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [hμ c]
    ring

/-! ## 3. Rows and columns -/

/-- columns: g constant columns and two columns for each place -/
abbrev Col (g k : ℕ) : Type := Fin g ⊕ (Fin k × Bool)

section
variable {g k n : ℕ}

/-- the integer factor of an entry -/
def Ai (a : Fin g → ℤ) : Col g k → ℤ
  | .inl j => a j
  | .inr _ => 1
/-- the exponent of an entry -/
def Xi (t : Ce k n) : Col g k → ZMod n
  | .inl _ => 0
  | .inr (m, false) => t m
  | .inr (m, true) => -t m
/-- the complex row of a cell -/
noncomputable def rowc (a : Fin g → ℤ) (t : Ce k n) (c : Col g k) : ℂ := (Ai a c : ℂ) * chi (Xi t c)
/-- the value of the form of a cell -/
noncomputable def Lr (a : Fin g → ℤ) (t : Ce k n) (z : Fin g → ℝ) (y : Fin k → Fin 2 → ℝ) : ℝ := ∑ j, (a j : ℝ) * z j - ∑ l, dt (t l) (y l)
/-- the complex coordinates of a vector -/
noncomputable def cw (z : Fin g → ℝ) (y : Fin k → Fin 2 → ℝ) : Col g k → ℂ
  | .inl j => (z j : ℂ)
  | .inr (m, false) => -((y m 0 : ℂ) - y m 1 * Complex.I) / 2
  | .inr (m, true) => -((y m 0 : ℂ) + y m 1 * Complex.I) / 2

theorem pair_cw [NeZero n] (r : ZMod n) (y : Fin 2 → ℝ) :
    chi (-r) * (-((y 0 : ℂ) + y 1 * Complex.I) / 2) + chi r * (-((y 0 : ℂ) - y 1 * Complex.I) / 2) = -((dt r y : ℝ) : ℂ) := by
  rw [dt_apply, chi_neg_eq, chi_eq]
  push_cast
  linear_combination ((y 1 : ℂ) * Complex.sin (ang r)) * Complex.I_sq

theorem row_cw [NeZero n] (a : Fin g → ℤ) (t : Ce k n) (z : Fin g → ℝ) (y : Fin k → Fin 2 → ℝ) : ∑ c, rowc a t c * cw z y c = (Lr a t z y : ℂ) := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, rowc, Ai, Xi, cw, chi_zero, Int.cast_one, one_mul, mul_one, Lr, pair_cw]
  push_cast
  rw [Finset.sum_neg_distrib, sub_eq_add_neg]

theorem cw_smul (r : ℝ) (z : Fin g → ℝ) (y : Fin k → Fin 2 → ℝ) (c : Col g k) : cw (r • z) (r • y) c = (r : ℂ) * cw z y c := by
  rcases c with j | ⟨m, _ | _⟩
  · simp [cw]
  · simp only [cw, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  · simp only [cw, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring

/-- each complex vector is x_1 + i x_2 with real x_1, x_2 -/
theorem cw_split (x : Col g k → ℂ) : ∃ (z1 : Fin g → ℝ) (y1 : Fin k → Fin 2 → ℝ) (z2 : Fin g → ℝ) (y2 : Fin k → Fin 2 → ℝ),
    ∀ c, x c = cw z1 y1 c + Complex.I * cw z2 y2 c := by
  let u : Fin k → ℂ := fun m => -(x (.inr (m, false)) + x (.inr (m, true)))
  let v : Fin k → ℂ := fun m => -Complex.I * (x (.inr (m, false)) - x (.inr (m, true)))
  refine ⟨fun j => (x (.inl j)).re, fun m => ![(u m).re, (v m).re], fun j => (x (.inl j)).im, fun m => ![(u m).im, (v m).im], fun c => ?_⟩
  have hu : ∀ m, ((u m).re : ℂ) + (u m).im * Complex.I = -(x (.inr (m, false)) + x (.inr (m, true))) := fun m => Complex.re_add_im (u m)
  have hv : ∀ m, ((v m).re : ℂ) + (v m).im * Complex.I = -Complex.I * (x (.inr (m, false)) - x (.inr (m, true))) := fun m => Complex.re_add_im (v m)
  rcases c with j | ⟨m, _ | _⟩
  · simp only [cw]
    rw [mul_comm]
    exact (Complex.re_add_im _).symm
  · simp only [cw, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (1 / 2) * hu m - (Complex.I / 2) * hv m + ((x (.inr (m, false)) - x (.inr (m, true))) / 2) * Complex.I_sq
  · simp only [cw, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (1 / 2) * hu m + (Complex.I / 2) * hv m - ((x (.inr (m, false)) - x (.inr (m, true))) / 2) * Complex.I_sq

/-- the complex kernel of the given rows is a line, because the real kernel is one -/
theorem ker_c [NeZero n] (z : Fin g → ℝ) (y : Fin k → Fin 2 → ℝ) (r0 : Col g k) (a : Col g k → Fin g → ℤ) (t : Col g k → Ce k n)
    (hi : ∀ (z' : Fin g → ℝ) (y' : Fin k → Fin 2 → ℝ), (∀ i, i ≠ r0 → Lr (a i) (t i) z' y' = 0) → ∃ r : ℝ, z' = r • z ∧ y' = r • y)
    (x : Col g k → ℂ) (hx : ∀ i, i ≠ r0 → ∑ c, rowc (a i) (t i) c * x c = 0) : ∃ μ : ℂ, ∀ c, x c = μ * cw z y c := by
  obtain ⟨z1, y1, z2, y2, h⟩ := cw_split x
  have h1 : ∀ i, i ≠ r0 → Lr (a i) (t i) z1 y1 = 0 ∧ Lr (a i) (t i) z2 y2 = 0 := by
    intro i hir
    have h2 := hx i hir
    have h3 : ∑ c, rowc (a i) (t i) c * x c = (Lr (a i) (t i) z1 y1 : ℂ) + Lr (a i) (t i) z2 y2 * Complex.I := by
      rw [← row_cw, ← row_cw, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [h c]
      ring
    rw [h3] at h2
    have hre := congrArg Complex.re h2
    have him := congrArg Complex.im h2
    simp at hre him
    exact ⟨hre, him⟩
  obtain ⟨r, rfl, rfl⟩ := hi z1 y1 fun i hir => (h1 i hir).1
  obtain ⟨s, rfl, rfl⟩ := hi z2 y2 fun i hir => (h1 i hir).2
  refine ⟨(r : ℂ) + s * Complex.I, fun c => ?_⟩
  rw [h c, cw_smul, cw_smul]
  ring

end

/-! ## 4. The linking argument -/

section
variable {n : ℕ} {R : Type} [Fintype R] [DecidableEq R]

/-- one step: D and all +-(+-x + E'(ta) - E'(si)), x in D -/
def step (E : Equiv.Perm R → ZMod n) (D : Finset (ZMod n)) : Finset (ZMod n) :=
  D ∪ (D ×ˢ (Finset.univ : Finset ((Equiv.Perm R × Equiv.Perm R) × (Bool × Bool)))).image fun u =>
    (if u.2.2.1 then -1 else 1) * ((if u.2.2.2 then -1 else 1) * u.1 + E u.2.1.1 - E u.2.1.2)

theorem step_card (E : Equiv.Perm R → ZMod n) (D : Finset (ZMod n)) : (step E D).card ≤ 5 * (Fintype.card R).factorial ^ 2 * D.card := by
  have h1 : 1 ≤ (Fintype.card R).factorial ^ 2 := Nat.one_le_pow _ _ (Nat.factorial_pos _)
  calc (step E D).card ≤ D.card + D.card * ((Fintype.card R).factorial * (Fintype.card R).factorial * (2 * 2)) := by
        refine (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_image_le.trans ?_) _)
        rw [Finset.card_product, Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_perm, Fintype.card_bool]
    _ = 1 * D.card + 4 * (Fintype.card R).factorial ^ 2 * D.card := by ring
    _ ≤ (Fintype.card R).factorial ^ 2 * D.card + 4 * (Fintype.card R).factorial ^ 2 * D.card := Nat.add_le_add_right (Nat.mul_le_mul_right _ h1) _
    _ = 5 * (Fintype.card R).factorial ^ 2 * D.card := by ring

theorem step_sub (E : Equiv.Perm R → ZMod n) (D : Finset (ZMod n)) : D ⊆ step E D := Finset.subset_union_left

theorem mem_step (E : Equiv.Perm R → ZMod n) (D : Finset (ZMod n)) (x : ZMod n) (hx : x ∈ D) (b b' : Bool) (σ τ : Equiv.Perm R) :
    (if b then -1 else 1) * ((if b' then -1 else 1) * x + E τ - E σ) ∈ step E D :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(x, ((τ, σ), (b, b'))), Finset.mem_product.mpr ⟨hx, Finset.mem_univ _⟩, rfl⟩)

end

section
variable {g k n : ℕ}

/-- the exponents without the last row; they depend only on the given cells -/
def E1 (r0 : Col g k) (t : Col g k → Ce k n) : Equiv.Perm (Col g k) → ZMod n := Ex fun i c => if i = r0 then 0 else Xi (t i) c

theorem Ex_split (r0 : Col g k) (t : Col g k → Ce k n) (t0 : Ce k n) (σ : Equiv.Perm (Col g k)) :
    Ex (fun i c => Xi (Function.update t r0 t0 i) c) σ = E1 r0 t σ + Xi t0 (σ.symm r0) := by
  have h : ∀ c, Xi (Function.update t r0 t0 (σ c)) c = (if σ c = r0 then 0 else Xi (t (σ c)) c) + (if c = σ.symm r0 then Xi t0 c else 0) := by
    intro c
    by_cases hc : σ c = r0
    · have h1 : c = σ.symm r0 := by rw [← hc, Equiv.symm_apply_apply]
      rw [ite_eq_left hc, ite_eq_left h1, hc, Function.update_self, zero_add]
    · have h1 : c ≠ σ.symm r0 := fun h2 => hc (by rw [h2, Equiv.apply_symm_apply])
      rw [ite_eq_right hc, ite_eq_right h1, Function.update_of_ne hc, add_zero]
  simp only [Ex, E1, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- the column belongs to a place whose residue is not in D -/
def JJ (D : Finset (ZMod n)) (t0 : Ce k n) : Col g k → Prop
  | .inl _ => False
  | .inr (m, _) => t0 m ∉ D

theorem Xi_mem (D : Finset (ZMod n)) (hD : (0 : ZMod n) ∈ D) (t0 : Ce k n) (c : Col g k) (hc : ¬ JJ D t0 c) :
    ∃ x ∈ D, ∃ b : Bool, Xi t0 c = (if b then -1 else 1) * x := by
  rcases c with j | ⟨m, _ | _⟩
  · exact ⟨0, hD, false, by simp [Xi]⟩
  · exact ⟨t0 m, not_not.mp hc, false, by simp [Xi]⟩
  · exact ⟨t0 m, not_not.mp hc, true, by simp [Xi]⟩

theorem key [Fact n.Prime] (hn : (g + 2 * k).factorial < n) (z : Fin g → ℝ) (y : Fin k → Fin 2 → ℝ) (r0 : Col g k)
    (a : Col g k → Fin g → ℤ) (t : Col g k → Ce k n)
    (hi : ∀ (z' : Fin g → ℝ) (y' : Fin k → Fin 2 → ℝ), (∀ i, i ≠ r0 → Lr (a i) (t i) z' y' = 0) → ∃ r : ℝ, z' = r • z ∧ y' = r • y)
    (a0 : Fin g → ℤ) (t0 : Ce k n) (h0 : Lr a0 t0 z y = 0) (hpos : ∀ m, 0 < dt (t0 m) (y m))
    (D : Finset (ZMod n)) (hD : (0 : ZMod n) ∈ D) (hcl : ∀ m, t0 m ∈ step (E1 r0 t) D → t0 m ∈ D) (m : Fin k) : t0 m ∈ D := by
  classical
  have : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  by_contra hm
  -- the cofactors
  have hv : ∃ j, cw (g := g) z y j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := hcon (.inr (m, false))
    have h2 := hcon (.inr (m, true))
    simp only [cw] at h1 h2
    have h3 : (y m 0 : ℂ) = 0 := by linear_combination -h1 - h2
    have h4 : (y m 1 : ℂ) * Complex.I = 0 := by linear_combination h1 - h2
    have h5 : y m 0 = 0 := by exact_mod_cast h3
    have h6 : y m 1 = 0 := by exact_mod_cast (mul_eq_zero.mp h4).resolve_right Complex.I_ne_zero
    have h7 := hpos m
    rw [dt_apply, h5, h6] at h7
    simp at h7
  let M : Matrix (Col g k) (Col g k) ℂ := Matrix.of fun i c => rowc (a i) (t i) c
  obtain ⟨μ, hμ, hdet⟩ := cof M r0 (cw z y) hv fun x hx => ker_c z y r0 a t hi x hx
  -- the determinant with the row of the new cell
  let A : Col g k → Col g k → ℤ := fun i c => Ai (Function.update a r0 a0 i) c
  let X : Col g k → Col g k → ZMod n := fun i c => Xi (Function.update t r0 t0 i) c
  have hM : (Matrix.of fun i j => (A i j : ℂ) * chi (X i j)) = M.updateRow r0 (rowc a0 t0) := by
    ext i c
    by_cases hir : i = r0
    · subst hir
      rw [Matrix.updateRow_self]
      simp only [Matrix.of_apply, A, X, Function.update_self]
      rfl
    · rw [Matrix.updateRow_ne hir]
      simp only [Matrix.of_apply, A, X, Function.update_of_ne hir]
      rfl
  have hz : (Matrix.of fun i j => (A i j : ℂ) * chi (X i j)).det = 0 := by
    rw [hM, hdet, row_cw, h0]
    simp
  have hcard : (Fintype.card (Col g k)).factorial < n := by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, mul_comm k 2]
    exact hn
  -- classes of equal exponent do not mix the columns of J with the others
  have hP : ∀ σ τ : Equiv.Perm (Col g k), Ex X σ = Ex X τ → JJ D t0 (σ.symm r0) → JJ D t0 (τ.symm r0) := by
    intro σ τ hE hσ
    by_contra hτ
    obtain ⟨x, hx, b', hb'⟩ := Xi_mem D hD t0 _ hτ
    rw [Ex_split, Ex_split, hb'] at hE
    generalize σ.symm r0 = c at hE hσ
    rcases c with j | ⟨l, b⟩
    · exact hσ
    · have h1 : t0 l = (if b then -1 else 1) * ((if b' then -1 else 1) * x + E1 r0 t τ - E1 r0 t σ) := by
        cases b
        · simp only [Xi] at hE
          simp only [Bool.false_eq_true, ite_false, one_mul]
          linear_combination hE
        · simp only [Xi] at hE
          simp only [ite_true]
          linear_combination -hE
      exact hσ (hcl l (h1 ▸ mem_step (E1 r0 t) D x hx b b' σ τ))
  have hrel := rel hcard A X hz (fun σ => JJ D t0 (σ.symm r0)) hP
  -- the part of the determinant with the last row in the columns of J
  have hpart : (M.updateRow r0 fun c => if JJ D t0 c then rowc a0 t0 c else 0).det = 0 := by
    rw [Matrix.det_apply']
    refine (Finset.sum_congr rfl fun σ _ => ?_).trans hrel
    by_cases hσ : JJ D t0 (σ.symm r0)
    · rw [ite_eq_left hσ]
      have h1 : ∀ c, (M.updateRow r0 fun c => if JJ D t0 c then rowc a0 t0 c else 0) (σ c) c = (A (σ c) c : ℂ) * chi (X (σ c) c) := by
        intro c
        have h2 : (A (σ c) c : ℂ) * chi (X (σ c) c) = M.updateRow r0 (rowc a0 t0) (σ c) c := congrFun (congrFun hM (σ c)) c
        rw [h2]
        by_cases hc : σ c = r0
        · have h3 : c = σ.symm r0 := by rw [← hc, Equiv.symm_apply_apply]
          rw [hc, Matrix.updateRow_self, Matrix.updateRow_self, h3, ite_eq_left hσ]
        · rw [Matrix.updateRow_ne hc, Matrix.updateRow_ne hc]
      rw [Finset.prod_congr rfl fun c _ => h1 c, Finset.prod_mul_distrib, Ex, chi_sum]
      push_cast
      ring
    · rw [ite_eq_right hσ]
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ (σ.symm r0)) ?_)
      rw [Equiv.apply_symm_apply, Matrix.updateRow_self, ite_eq_right hσ]
  rw [hdet] at hpart
  have hsum : ∑ c : Col g k, (if JJ D t0 c then rowc a0 t0 c else 0) * cw z y c = ((-∑ l, if t0 l ∉ D then dt (t0 l) (y l) else 0 : ℝ) : ℂ) := by
    have hl1 : ∑ j : Fin g, (if JJ D t0 (Sum.inl j : Col g k) then rowc a0 t0 (Sum.inl j) else 0) * cw z y (Sum.inl j) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [ite_eq_right (fun h : JJ D t0 (Sum.inl j : Col g k) => h), zero_mul]
    rw [Fintype.sum_sum_type, hl1, zero_add, Fintype.sum_prod_type, Complex.ofReal_neg, Complex.ofReal_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Fintype.sum_bool]
    by_cases hl : t0 l ∉ D
    · have hj : ∀ b, JJ D t0 (Sum.inr (l, b) : Col g k) := fun _ => hl
      rw [ite_eq_left (hj true), ite_eq_left (hj false), ite_eq_left hl, ← pair_cw]
      simp only [rowc, Ai, Xi, cw, Int.cast_one, one_mul]
    · have hj : ∀ b, ¬ JJ D t0 (Sum.inr (l, b) : Col g k) := fun _ => hl
      rw [ite_eq_right (hj true), ite_eq_right (hj false), ite_eq_right hl]
      simp
  rw [hsum] at hpart
  have h8 := (mul_eq_zero.mp hpart).resolve_left hμ
  have h9 : ∑ l, (if t0 l ∉ D then dt (t0 l) (y l) else 0) = 0 := by
    have h10 : (-∑ l, if t0 l ∉ D then dt (t0 l) (y l) else 0 : ℝ) = 0 := by exact_mod_cast h8
    linarith
  have h11 : 0 < ∑ l, (if t0 l ∉ D then dt (t0 l) (y l) else 0) := by
    refine Finset.sum_pos' (fun l _ => ?_) ⟨m, Finset.mem_univ _, ?_⟩
    · by_cases hl : t0 l ∉ D
      · rw [ite_eq_left hl]
        exact (hpos l).le
      · rw [ite_eq_right hl]
    · rw [ite_eq_left hm]
      exact hpos m
  exact absurd h9 h11.ne'

/-- (5.1): one set for all cells on the ray -/
theorem few_gen [Fact n.Prime] (hn : (g + 2 * k).factorial < n) (z : Fin g → ℝ) (y : Fin k → Fin 2 → ℝ) (r0 : Col g k)
    (a : Col g k → Fin g → ℤ) (t : Col g k → Ce k n)
    (hi : ∀ (z' : Fin g → ℝ) (y' : Fin k → Fin 2 → ℝ), (∀ i, i ≠ r0 → Lr (a i) (t i) z' y' = 0) → ∃ r : ℝ, z' = r • z ∧ y' = r • y) :
    ∃ D : Finset (ZMod n), D.card ≤ Cst g k ∧ ∀ (a0 : Fin g → ℤ) (t0 : Ce k n), Lr a0 t0 z y = 0 → (∀ m, 0 < dt (t0 m) (y m)) → ∀ m, t0 m ∈ D := by
  classical
  let D : ℕ → Finset (ZMod n) := fun i => (step (E1 r0 t))^[i] {0}
  have hs : ∀ i, D (i + 1) = step (E1 r0 t) (D i) := fun i => Function.iterate_succ_apply' _ _ _
  have h00 : ∀ i, (0 : ZMod n) ∈ D i := by
    intro i
    induction i with
    | zero => exact Finset.mem_singleton_self _
    | succ i ih => rw [hs]; exact step_sub _ _ ih
  have hcd : ∀ i, (D i).card ≤ (5 * (g + 2 * k).factorial ^ 2) ^ i := by
    intro i
    induction i with
    | zero => simp [D]
    | succ i ih =>
      have hc : Fintype.card (Col g k) = g + 2 * k := by
        rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, mul_comm k 2]
      have h1 := step_card (E1 r0 t) (D i)
      rw [hc] at h1
      rw [hs, pow_succ']
      exact h1.trans (Nat.mul_le_mul_left _ ih)
  refine ⟨D k, hcd k, fun a0 t0 h0 hpos => ?_⟩
  -- while not all residues are in D i, one more is in D (i+1)
  have grow : ∀ i, (∀ m, t0 m ∈ D i) ∨ i ≤ (Finset.univ.filter fun m => t0 m ∈ D i).card := by
    intro i
    induction i with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ i ih =>
      by_cases hall : ∀ m, t0 m ∈ D i
      · exact Or.inl fun m => by rw [hs]; exact step_sub _ _ (hall m)
      · right
        have h1 := ih.resolve_left hall
        have h2 : ∃ m, t0 m ∈ D (i + 1) ∧ t0 m ∉ D i := by
          by_contra hcon
          push Not at hcon
          exact hall (key hn z y r0 a t hi a0 t0 h0 hpos (D i) (h00 i) fun m hm => hcon m (by rw [hs]; exact hm))
        obtain ⟨m, hm1, hm2⟩ := h2
        refine Nat.succ_le_of_lt (h1.trans_lt (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨m, ?_, ?_⟩)))
        · intro l hl
          rw [Finset.mem_filter] at hl ⊢
          exact ⟨hl.1, by rw [hs]; exact step_sub _ _ hl.2⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm1⟩
        · exact fun h3 => hm2 (Finset.mem_filter.mp h3).2
  rcases grow k with h | h
  · exact h
  · have h1 : (Finset.univ.filter fun m => t0 m ∈ D k) = Finset.univ := by
      refine Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) ?_)
      rw [Fintype.card_fin]
      exact h
    intro m
    have h2 : m ∈ Finset.univ.filter fun m => t0 m ∈ D k := by rw [h1]; exact Finset.mem_univ m
    exact (Finset.mem_filter.mp h2).2

/-- the places of the given cells: all columns but one -/
theorem places (r0 : Col g k) (d : ℕ) (hd : d + 1 = g + 2 * k) : Nonempty ({c : Col g k // c ≠ r0} ≃ Fin d) := by
  classical
  refine ⟨Fintype.equivFinOfCardEq ?_⟩
  have h1 : Fintype.card {c : Col g k // c ≠ r0} = Fintype.card (Col g k) - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [h1, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
  omega

end

end FewG

open FewG

variable {k n : ℕ}

/-- (C2) module PT4DimFew. Text, Lemma 6, (5.1): all coordinates of all cells of the box that lie on w are in one small set; even d. -/
theorem few_even [Fact n.Prime] (hn : (2 * k + 1).factorial < n) (w : Sp k) (B : Ce k n → Prop) (hB : ∀ t, B t → ∀ i, 0 < dt (t i) (w.1 i))
    (p : Fin (2 * k) → Ce k n) (hp : ∀ a, TT (p a) w = 0) (hi : ∀ x : Sp k, (∀ a, TT (p a) x = 0) → ∃ r : ℝ, x = r • w) :
    ∃ D : Finset (ZMod n), D.card ≤ Cst 1 k ∧ ∀ t, B t → TT t w = 0 → ∀ i, t i ∈ D := by
  classical
  have _ := hp
  obtain ⟨ε⟩ := places (g := 1) (k := k) (.inl 0) (2 * k) (by ring)
  have hL : ∀ (t : Ce k n) (z : Fin 1 → ℝ) (y : Fin k → Fin 2 → ℝ), Lr (fun _ => 1) t z y = TT t (y, z 0) := by
    intro t z y
    rw [TT_apply, Lr]
    simp
  obtain ⟨D, hD, h⟩ := few_gen (g := 1) (k := k) (n := n) (by rw [add_comm]; exact hn) (fun _ => w.2) w.1 (.inl 0) (fun _ _ => 1)
    (fun c => if hc : c ≠ .inl 0 then p (ε ⟨c, hc⟩) else 0) (fun z' y' hz => by
      obtain ⟨r, hr⟩ := hi (y', z' 0) fun a => by
        have h1 := hz (ε.symm a).1 (ε.symm a).2
        rw [dite_eq_left (ε.symm a).2, hL] at h1
        simpa using h1
      refine ⟨r, ?_, congrArg Prod.fst hr⟩
      funext j
      rw [Subsingleton.elim j 0]
      exact congrArg Prod.snd hr)
  exact ⟨D, hD, fun t ht hw => h (fun _ => 1) t (by rw [hL]; exact hw) (hB t ht)⟩

/-- (C2') module PT4DimFew, odd d. -/
theorem few_odd [Fact n.Prime] (hn : (2 * k + 2).factorial < n) (w : Sp k × ℝ) (B : Ce k n → Prop) (hB : ∀ t, B t → ∀ i, 0 < dt (t i) (w.1.1 i))
    (p : Fin (2 * k + 1) → Ce k n × Bool) (hp : ∀ a, TO (p a) w = 0) (hi : ∀ x : Sp k × ℝ, (∀ a, TO (p a) x = 0) → ∃ r : ℝ, x = r • w) :
    ∃ D : Finset (ZMod n), D.card ≤ Cst 2 k ∧ ∀ s : Ce k n × Bool, B s.1 → TO s w = 0 → ∀ i, s.1 i ∈ D := by
  classical
  have _ := hp
  obtain ⟨ε⟩ := places (g := 2) (k := k) (.inl 0) (2 * k + 1) (by ring)
  have hL : ∀ (s : Ce k n × Bool) (z : Fin 2 → ℝ) (y : Fin k → Fin 2 → ℝ), Lr ![1, if s.2 then 1 else 0] s.1 z y = TO s ((y, z 0), z 1) := by
    rintro ⟨t, _ | _⟩ z y
    · rw [TO_false, TT_apply, Lr, Fin.sum_univ_two]
      simp
    · rw [TO_true, TT_apply, Lr, Fin.sum_univ_two]
      simp
      ring
  let s : Col 2 k → Ce k n × Bool := fun c => if hc : c ≠ .inl 0 then p (ε ⟨c, hc⟩) else (0, false)
  obtain ⟨D, hD, h⟩ := few_gen (g := 2) (k := k) (n := n) (by rw [add_comm]; exact hn) ![w.1.2, w.2] w.1.1 (.inl 0) (fun c => ![1, if (s c).2 then 1 else 0])
    (fun c => (s c).1) (fun z' y' hz => by
      obtain ⟨r, hr⟩ := hi ((y', z' 0), z' 1) fun a => by
        have h1 := hz (ε.symm a).1 (ε.symm a).2
        have h2 : s (ε.symm a).1 = p a := by
          simp only [s]
          rw [dite_eq_left (ε.symm a).2]
          simp
        rw [hL, h2] at h1
        exact h1
      refine ⟨r, ?_, congrArg (fun x => x.1.1) hr⟩
      funext j
      fin_cases j
      · exact congrArg (fun x => x.1.2) hr
      · exact congrArg Prod.snd hr)
  exact ⟨D, hD, fun s hs hw => h ![1, if s.2 then 1 else 0] s.1 (by rw [hL]; exact hw) (hB s.1 hs)⟩

end PT4.Dim

#print axioms PT4.Dim.few_even
#print axioms PT4.Dim.few_odd
