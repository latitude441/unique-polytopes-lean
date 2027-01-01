/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Hub.Forms

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. T and D are real numbers. The sequence c_k in R^2 (ck) has c_0 = (1, 0) and c_{k+1} = (-D*c_k2, c_k1 + T*c_k2), where c_k = (c_k1, c_k2). So c_1 = (0, 1) and c_{k+2} = T*c_{k+1} - D*c_k. The sequence s_k in R^2 (sg) has s_0 = (0, 0) and s_{k+1} = (1 - D*s_k2, s_k1 + T*s_k2). For u, v in R^2 let [u, v] = u_1*v_2 - u_2*v_1 (br). The chain points in R^5 are A_k = (1, s_k, s_k) (PA) and Z_k = (1, s_{k+1}, s_k) (PZ). Put B(k, j) = [c_k, s_j - s_k] (Bv) and S_k = c_k2*s_k1 - c_k1*s_k2 (Sk). The chain forms are the vectors L_k = (S_{k+1}, -c_{k+1,2}, c_{k+1,1}, 0, 0) (Lf) and M_k = (S_k, 0, 0, -c_k2, c_k1) (Mf), which act by the scalar product of R^5. "The growth condition" means D > 0 and T - D - 1 >= 0.

sg_ck. s_{k+1} = s_k + c_k. Induction on k from the two recursions; so s_k = c_0 + ... + c_{k-1}.
br_ck. [c_k, c_{k+m}] = D^k * c_m2. Induction on k: the step c -> (-D*c_2, c_1 + T*c_2) is linear with the determinant D.
grow. Let f(j+2) = T*f(j+1) - D*f(j) + y with a constant y, let the growth condition hold, and at the index j0 let f(j0+1) > 0, f(j0) <= f(j0+1) and (T-D-1)*f(j0+1) + y >= 0. By induction f(j0+i) <= f(j0+1+i) and f(j0+1) <= f(j0+1+i). In the step, with p = f(j0+i) and q = f(j0+1+i), the next value is T*q - D*p + y >= (T-D)*q + y = q + (T-D-1)*q + y >= q + (T-D-1)*f(j0+1) + y >= q. So all values from j0+1 on are at least f(j0+1) > 0.
growD. Let f(k+2) = T*f(k+1) - D*f(k) + y*D^(k+1). The induction has three parts at m = k0+1+i: f(m) > 0, D*f(m-1) <= f(m), and (T-D-1)*f(m) + y*D^m >= 0. In the step f(m+1) = T*f(m) - D*f(m-1) + y*D^m >= (T-1)*f(m) + y*D^m = D*f(m) + ((T-D-1)*f(m) + y*D^m) >= D*f(m) > 0. Then (T-D-1)*f(m+1) + y*D^(m+1) >= D*((T-D-1)*f(m) + y*D^m) >= 0.
ck2_pos. c_m2 > 0 for m >= 1 under the growth condition, by grow with y = 0 and the values 0, 1 at m = 0, 1.
Bv_nonneg. By sg_ck, B(k, j+1) = B(k, j) + [c_k, c_j]. So B(k, k) = 0 and B(k, k+1) = [c_k, c_k] = 0. For j >= k+2, B(k, j) = sum_{i=k+1..j-1} [c_k, c_i] = sum D^k*c_{i-k,2} > 0 (Bv_right). For j < k, B(k, j) = -sum_{i=j..k-1} [c_k, c_i] = sum_{i=j..k-1} D^i*c_{k-i,2} > 0 (Bv_left).
Lf_A, Lf_Z, Mf_A, Mf_Z. These are the definitions written out. For example L_k.A_j = S_{k+1} - c_{k+1,2}*s_j1 + c_{k+1,1}*s_j2 = [c_{k+1}, s_j - s_{k+1}]. The coordinates 1, 2 of Z_j are s_{j+1}, and the coordinates 3, 4 are s_j; this explains the shift in Lf_Z.
Sk_rec, Lf_rec, Mf_rec. Since s_{k+1} = s_k + c_k, a calculation with br_ck for m = 1 gives S_{k+2} = T*S_{k+1} - D*S_k + D^(k+1). The other coordinates of L_k and M_k satisfy the recursion of c_k without the last term. So for a fixed v in R^5 the values L_k.v and M_k.v satisfy the recursion with the extra terms D*v_0*D^(k+1) and v_0*D^(k+1); here v_0 is the first coordinate, and for L the index of S is larger by one.
PA_rec, PZ_rec. From the definition s_{j+2} = T*s_{j+1} - D*s_j + (1-T, 1). So A_{j+2} = T*A_{j+1} - D*A_j + K and Z_{j+2} = T*Z_{j+1} - D*Z_j + K with K = (1-T+D, 1-T, 1, 1-T, 1) (Kv). The scalar product with u gives the statements.
ck_comb. The sequence f(k) = a*c_k1 + b*c_k2 has f(0) = a, f(1) = b and the recursion f(k+2) = T*f(k+1) - D*f(k). With 0 < a <= b grow gives f(k) > 0 for k >= 1, and f(0) = a > 0.

=== STATEMENTS
* sg_ck : For all real T, D and every natural number k: s_{k+1} = s_k + c_k (both coordinates), where s_0 = (0,0), s_{k+1} = (1 - D*s_k2, s_k1 + T*s_k2), c_0 = (1,0), c_{k+1} = (-D*c_k2, c_k1 + T*c_k2).
  Reader verdict: FAITHFUL
* grow : Let T, D, y be real with D > 0 and T - D - 1 >= 0, and let f: N -> R satisfy f(j+2) = T*f(j+1) - D*f(j) + y for all natural j. Let j0 be a natural number with f(j0+1) > 0, f(j0) <= f(j0+1) and (T-D-1)*f(j0+1) + y >= 0. Then f(j) > 0 for all j >= j0+1.
  Reader verdict: FAITHFUL
* growD : Let T, D, y be real with D > 0 and T - D - 1 >= 0, and let f: N -> R satisfy f(k+2) = T*f(k+1) - D*f(k) + y*D^(k+1) for all natural k. Let k0 be a natural number with f(k0+1) > 0, D*f(k0) <= f(k0+1) and (T-D-1)*f(k0+1) + y*D^(k0+1) >= 0. Then f(k) > 0 for all k >= k0+1.
  Reader verdict: FAITHFUL
* Bv_nonneg : Let D > 0 and T - D - 1 >= 0. For all natural numbers k, j the number B(k,j) = c_k1*(s_j2 - s_k2) - c_k2*(s_j1 - s_k1) is >= 0, and it is 0 if and only if j = k or j = k+1.
  Reader verdict: FAITHFUL
* Lf_A : For all real T, D and all natural k, j: L_k . A_j = B(k+1, j), with L_k = (S_{k+1}, -c_{k+1,2}, c_{k+1,1}, 0, 0), S_k = c_k2*s_k1 - c_k1*s_k2, A_j = (1, s_j1, s_j2, s_j1, s_j2) and the standard scalar product of R^5.
  Reader verdict: FAITHFUL
* Lf_Z : For all real T, D and all natural k, j: L_k . Z_j = B(k+1, j+1), with Z_j = (1, s_{j+1,1}, s_{j+1,2}, s_j1, s_j2).
  Reader verdict: FAITHFUL
* Mf_A : For all real T, D and all natural k, j: M_k . A_j = B(k, j), with M_k = (S_k, 0, 0, -c_k2, c_k1).
  Reader verdict: FAITHFUL
* Mf_Z : For all real T, D and all natural k, j: M_k . Z_j = B(k, j).
  Reader verdict: FAITHFUL
* Lf_rec : For all real T, D, every v in R^5 (first coordinate v_0) and every natural k: L_{k+2}.v = T*(L_{k+1}.v) - D*(L_k.v) + (D*v_0)*D^(k+1).
  Reader verdict: FAITHFUL
* Mf_rec : For all real T, D, every v in R^5 (first coordinate v_0) and every natural k: M_{k+2}.v = T*(M_{k+1}.v) - D*(M_k.v) + v_0*D^(k+1).
  Reader verdict: FAITHFUL
* PA_rec : For all real T, D, every u in R^5 and every natural j: u.A_{j+2} = T*(u.A_{j+1}) - D*(u.A_j) + u.K with K = (1-T+D, 1-T, 1, 1-T, 1).
  Reader verdict: FAITHFUL
* PZ_rec : For all real T, D, every u in R^5 and every natural j: u.Z_{j+2} = T*(u.Z_{j+1}) - D*(u.Z_j) + u.K with K = (1-T+D, 1-T, 1, 1-T, 1).
  Reader verdict: FAITHFUL
* ck_comb : Let T, D, a, b be real with D > 0, T - D - 1 >= 0, a > 0 and a <= b. Then a*c_k1 + b*c_k2 > 0 for every natural number k.
  Reader verdict: FAITHFUL
-/

namespace PT4
namespace HubN

/-- c_k -/
def ck (T D : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 0)
  | k + 1 => (-D * (ck T D k).2, (ck T D k).1 + T * (ck T D k).2)

theorem sg_ck (T D : ℝ) (k : ℕ) : (sg T D (k + 1)).1 = (sg T D k).1 + (ck T D k).1 ∧ (sg T D (k + 1)).2 = (sg T D k).2 + (ck T D k).2 := by
  induction k with
  | zero => simp [sg, ck]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have a1 : (sg T D (k + 1 + 1)).1 = 1 - D * (sg T D (k + 1)).2 := rfl
    have a2 : (sg T D (k + 1 + 1)).2 = (sg T D (k + 1)).1 + T * (sg T D (k + 1)).2 := rfl
    have b1 : (sg T D (k + 1)).1 = 1 - D * (sg T D k).2 := rfl
    have b2 : (sg T D (k + 1)).2 = (sg T D k).1 + T * (sg T D k).2 := rfl
    have c1 : (ck T D (k + 1)).1 = -D * (ck T D k).2 := rfl
    have c2 : (ck T D (k + 1)).2 = (ck T D k).1 + T * (ck T D k).2 := rfl
    rw [a1, a2, c1, c2]
    constructor
    · linear_combination -D * h2 - b1
    · linear_combination h1 + T * h2 - b2

/-- 2x2 determinant -/
def br (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

theorem br_ck (T D : ℝ) (k m : ℕ) : br (ck T D k) (ck T D (k + m)) = D ^ k * (ck T D m).2 := by
  induction k with
  | zero => simp [br, ck]
  | succ k ih =>
    rw [show k + 1 + m = (k + m) + 1 by ring, pow_succ]
    simp only [br, ck] at ih ⊢
    linear_combination D * ih

section
variable {T D : ℝ}

/-- growth with a constant term -/
theorem grow {f : ℕ → ℝ} {y : ℝ} (hD : 0 < D) (hw : 0 ≤ T - D - 1) (r : ∀ j, f (j + 2) = T * f (j + 1) - D * f j + y) (j0 : ℕ) (p : 0 < f (j0 + 1))
    (q : f j0 ≤ f (j0 + 1)) (s : 0 ≤ (T - D - 1) * f (j0 + 1) + y) : ∀ j, j0 + 1 ≤ j → 0 < f j := by
  have key : ∀ i, f (j0 + 1) ≤ f (j0 + 1 + i) ∧ f (j0 + i) ≤ f (j0 + 1 + i) := by
    intro i
    induction i with
    | zero => exact ⟨le_refl _, q⟩
    | succ i ih =>
      have e := r (j0 + i)
      rw [show j0 + i + 2 = j0 + 1 + (i + 1) by ring, show j0 + i + 1 = j0 + 1 + i by ring] at e
      have h1 : (T - D - 1) * f (j0 + 1) ≤ (T - D - 1) * f (j0 + 1 + i) := mul_le_mul_of_nonneg_left ih.1 hw
      have h2 : D * f (j0 + i) ≤ D * f (j0 + 1 + i) := mul_le_mul_of_nonneg_left ih.2 hD.le
      have h3 : f (j0 + 1 + i) ≤ f (j0 + 1 + (i + 1)) := by rw [e]; nlinarith
      exact ⟨ih.1.trans h3, by rw [show j0 + (i + 1) = j0 + 1 + i by ring]; exact h3⟩
  intro j hj
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact p.trans_le (key i).1

/-- growth with the term y D^(k+1) -/
theorem growD {f : ℕ → ℝ} {y : ℝ} (hD : 0 < D) (hw : 0 ≤ T - D - 1) (r : ∀ k, f (k + 2) = T * f (k + 1) - D * f k + y * D ^ (k + 1)) (k0 : ℕ)
    (p : 0 < f (k0 + 1)) (q : D * f k0 ≤ f (k0 + 1)) (s : 0 ≤ (T - D - 1) * f (k0 + 1) + y * D ^ (k0 + 1)) : ∀ k, k0 + 1 ≤ k → 0 < f k := by
  have key : ∀ i, 0 < f (k0 + 1 + i) ∧ D * f (k0 + i) ≤ f (k0 + 1 + i) ∧ 0 ≤ (T - D - 1) * f (k0 + 1 + i) + y * D ^ (k0 + 1 + i) := by
    intro i
    induction i with
    | zero => exact ⟨p, q, s⟩
    | succ i ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      have e := r (k0 + i)
      rw [show k0 + i + 2 = k0 + 1 + (i + 1) by ring, show k0 + i + 1 = k0 + 1 + i by ring] at e
      have h3 : D * f (k0 + 1 + i) ≤ f (k0 + 1 + (i + 1)) := by rw [e]; nlinarith
      refine ⟨(mul_pos hD i1).trans_le h3, by rw [show k0 + (i + 1) = k0 + 1 + i by ring]; exact h3, ?_⟩
      have h4 : (T - D - 1) * (D * f (k0 + 1 + i)) ≤ (T - D - 1) * f (k0 + 1 + (i + 1)) := mul_le_mul_of_nonneg_left h3 hw
      have h5 := mul_nonneg hD.le i3
      rw [show k0 + 1 + (i + 1) = (k0 + 1 + i) + 1 by ring, pow_succ]
      rw [show k0 + 1 + (i + 1) = (k0 + 1 + i) + 1 by ring] at h4
      nlinarith
  intro j hj
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact (key i).1

theorem ck2_pos (hD : 0 < D) (hw : 0 ≤ T - D - 1) (m : ℕ) : 0 < (ck T D (m + 1)).2 := by
  refine grow (f := fun m => (ck T D m).2) (y := 0) hD hw (fun j => ?_) 0 ?_ ?_ ?_ (m + 1) (by omega)
  · simp only [ck]; ring
  · simp [ck]
  · simp [ck]
  · simp [ck]; linarith

/-- the value [c_k, sigma_j - sigma_k] -/
def Bv (T D : ℝ) (k j : ℕ) : ℝ := (ck T D k).1 * ((sg T D j).2 - (sg T D k).2) - (ck T D k).2 * ((sg T D j).1 - (sg T D k).1)

theorem Bv_self (k : ℕ) : Bv T D k k = 0 := by simp [Bv]
theorem Bv_succ (k j : ℕ) : Bv T D k (j + 1) = Bv T D k j + br (ck T D k) (ck T D j) := by
  obtain ⟨h1, h2⟩ := sg_ck T D j
  rw [Bv, Bv, h1, h2, br]; ring
theorem Bv_next (k : ℕ) : Bv T D k (k + 1) = 0 := by rw [Bv_succ, Bv_self, br]; ring
theorem Bv_right (hD : 0 < D) (hw : 0 ≤ T - D - 1) (k i : ℕ) : 0 < Bv T D k (k + 2 + i) := by
  induction i with
  | zero =>
    show 0 < Bv T D k (k + 1 + 1)
    rw [Bv_succ, Bv_next, br_ck, zero_add]
    exact mul_pos (pow_pos hD k) (ck2_pos hD hw 0)
  | succ i ih =>
    rw [show k + 2 + (i + 1) = k + 2 + i + 1 by ring, Bv_succ, show k + 2 + i = k + (i + 1 + 1) by ring, br_ck]
    rw [show k + 2 + i = k + (i + 1 + 1) by ring] at ih
    exact add_pos ih (mul_pos (pow_pos hD k) (ck2_pos hD hw _))
theorem Bv_left (hD : 0 < D) (hw : 0 ≤ T - D - 1) (i : ℕ) : ∀ j, 0 < Bv T D (j + 1 + i) j := by
  have one : ∀ k j, Bv T D (j + (k + 1)) j = Bv T D (j + (k + 1)) (j + 1) + D ^ j * (ck T D (k + 1)).2 := by
    intro k j
    have h := br_ck T D j (k + 1)
    rw [Bv_succ, ← h, br, br]; ring
  induction i with
  | zero =>
    intro j
    show 0 < Bv T D (j + (0 + 1)) j
    rw [one, show j + (0 + 1) = j + 1 by ring, Bv_self, zero_add]
    exact mul_pos (pow_pos hD j) (ck2_pos hD hw 0)
  | succ i ih =>
    intro j
    rw [show j + 1 + (i + 1) = j + ((i + 1) + 1) by ring, one, show j + ((i + 1) + 1) = (j + 1) + 1 + i by ring]
    exact add_pos (ih (j + 1)) (mul_pos (pow_pos hD j) (ck2_pos hD hw _))
theorem Bv_nonneg (hD : 0 < D) (hw : 0 ≤ T - D - 1) (k j : ℕ) : 0 ≤ Bv T D k j ∧ (Bv T D k j = 0 ↔ j = k ∨ j = k + 1) := by
  rcases lt_trichotomy j k with h | h | h
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt h
    have p := Bv_left hD hw i j
    rw [show j + i + 1 = j + 1 + i by ring]
    exact ⟨p.le, ⟨fun e => absurd e p.ne', fun e => by omega⟩⟩
  · subst h; rw [Bv_self]; exact ⟨le_refl _, ⟨fun _ => Or.inl rfl, fun _ => rfl⟩⟩
  · rcases Nat.lt_or_ge (k + 1) j with h' | h'
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt h'
      have p := Bv_right hD hw k i
      rw [show k + 1 + i + 1 = k + 2 + i by ring]
      exact ⟨p.le, ⟨fun e => absurd e p.ne', fun e => by omega⟩⟩
    · have : j = k + 1 := by omega
      subst this; rw [Bv_next]; exact ⟨le_refl _, ⟨fun _ => Or.inr rfl, fun _ => rfl⟩⟩
end

/-- the constant part of the chain forms -/
def Sk (T D : ℝ) (k : ℕ) : ℝ := (ck T D k).2 * (sg T D k).1 - (ck T D k).1 * (sg T D k).2
def Lf (T D : ℝ) (k : ℕ) : E5 := ![Sk T D (k + 1), -(ck T D (k + 1)).2, (ck T D (k + 1)).1, 0, 0]
def Mf (T D : ℝ) (k : ℕ) : E5 := ![Sk T D k, 0, 0, -(ck T D k).2, (ck T D k).1]

theorem Lf_A (T D : ℝ) (k j : ℕ) : Lf T D k ⬝ᵥ PA T D j = Bv T D (k + 1) j := by rw [Lf, PA, dotv, Bv, Sk]; ring
theorem Lf_Z (T D : ℝ) (k j : ℕ) : Lf T D k ⬝ᵥ PZ T D j = Bv T D (k + 1) (j + 1) := by rw [Lf, PZ, dotv, Bv, Sk]; ring
theorem Mf_A (T D : ℝ) (k j : ℕ) : Mf T D k ⬝ᵥ PA T D j = Bv T D k j := by rw [Mf, PA, dotv, Bv, Sk]; ring
theorem Mf_Z (T D : ℝ) (k j : ℕ) : Mf T D k ⬝ᵥ PZ T D j = Bv T D k j := by rw [Mf, PZ, dotv, Bv, Sk]; ring

theorem Sk_rec (T D : ℝ) (k : ℕ) : Sk T D (k + 2) = T * Sk T D (k + 1) - D * Sk T D k + D ^ (k + 1) := by
  have h := br_ck T D k 1
  obtain ⟨a1, a2⟩ := sg_ck T D k
  obtain ⟨b1, b2⟩ := sg_ck T D (k + 1)
  have c1 : ∀ m, (ck T D (m + 1)).1 = -D * (ck T D m).2 := fun _ => rfl
  have c2 : ∀ m, (ck T D (m + 1)).2 = (ck T D m).1 + T * (ck T D m).2 := fun _ => rfl
  have h1 : (ck T D 1).2 = 1 := by simp [ck]
  rw [h1, mul_one] at h
  simp only [Sk]
  rw [show k + 2 = k + 1 + 1 by ring, b1, b2, a1, a2, pow_succ, ← h, br]
  simp only [c1, c2]; ring

/-- recursion of the chain forms at a fixed point -/
theorem Lf_rec (T D : ℝ) (v : E5) (k : ℕ) : Lf T D (k + 2) ⬝ᵥ v = T * (Lf T D (k + 1) ⬝ᵥ v) - D * (Lf T D k ⬝ᵥ v) + (D * v 0) * D ^ (k + 1) := by
  simp only [Lf, dot5c]
  rw [Sk_rec T D (k + 1)]
  simp only [ck]; ring
theorem Mf_rec (T D : ℝ) (v : E5) (k : ℕ) : Mf T D (k + 2) ⬝ᵥ v = T * (Mf T D (k + 1) ⬝ᵥ v) - D * (Mf T D k ⬝ᵥ v) + v 0 * D ^ (k + 1) := by
  simp only [Mf, dot5c]
  rw [Sk_rec T D k]
  simp only [ck]; ring

/-- the constant of the recursion of the chain points -/
def Kv (T D : ℝ) : E5 := ![1 - T + D, 1 - T, 1, 1 - T, 1]
theorem PA_rec (T D : ℝ) (u : E5) (j : ℕ) : u ⬝ᵥ PA T D (j + 2) = T * (u ⬝ᵥ PA T D (j + 1)) - D * (u ⬝ᵥ PA T D j) + u ⬝ᵥ Kv T D := by
  simp only [PA, Kv, dot5c', sg]; ring
theorem PZ_rec (T D : ℝ) (u : E5) (j : ℕ) : u ⬝ᵥ PZ T D (j + 2) = T * (u ⬝ᵥ PZ T D (j + 1)) - D * (u ⬝ᵥ PZ T D j) + u ⬝ᵥ Kv T D := by
  simp only [PZ, Kv, dot5c', sg]; ring

/-- a combination of the coordinates of c_k is > 0 for all k if this holds for k = 0 and does not fall to k = 1 -/
theorem ck_comb {T D : ℝ} (hD : 0 < D) (hw : 0 ≤ T - D - 1) (a b : ℝ) (ha : 0 < a) (hb : a ≤ b) (k : ℕ) : 0 < a * (ck T D k).1 + b * (ck T D k).2 := by
  rcases Nat.eq_zero_or_pos k with rfl | h
  · simpa [ck] using ha
  · refine grow (f := fun k => a * (ck T D k).1 + b * (ck T D k).2) (y := 0) hD hw (fun j => ?_) 0 ?_ ?_ ?_ k h
    · simp only [ck]; ring
    · simp [ck]; linarith
    · simpa [ck] using hb
    · simp [ck]; exact mul_nonneg hw (ha.le.trans hb)

#print axioms Bv_nonneg
end HubN
end PT4
