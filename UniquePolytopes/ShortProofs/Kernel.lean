/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

## Hand proof

This is the short proof of Lemma 3.5.

Write a vector of R^5 as (s, y, z) with y, z in R^2. The form of the cell (t, r) is s - a_t . y - a_r . z, where a_0, a_1, ... are different points of the unit circle. Let C be the set of open cells whose form is 0 at x. The vector (1, x) lies in the common kernel K of the forms of C. We show that K is the line through (1, x).

1. Three columns. Three forms whose cells have different columns project to a basis on the first three coordinates (s, y), because three points of the circle are not on a line. In other words: if a_i . y = s for three different i, then y = 0 and s = 0.

2. Four cells are sufficient. Suppose that C contains three cells (i, r), (j, b), (k, c) in different columns and a fourth cell (l, w) with w different from r, such that the fourth cell is in the column of the first one (l = i), or the first three cells are in one row (b = c = r). Then the four forms are linearly independent:
 - If l = i, the difference of the first and the fourth form is a_r . z - a_w . z up to the sign. It is not 0, and its projection to (s, y) is 0. The first three forms are independent by 1.
 - If the first three cells are in the row r, each vector (s, y, z) on which their forms are 0 has y = 0 and s = a_r . z by 1. The fourth form then gives a_r . z = a_w . z, which is not true for all z.
 So the four forms have a common kernel of dimension 1. In coordinates: for (1, x) and for each vector (s, y, z) of K the last two coordinates satisfy the same equation a_r . z = a_w . z, so their pairs z are proportional. A combination of the two vectors with last pair 0 has first three coordinates 0 by 1. Hence (s, y, z) = s (1, x).

3. The points u_r. By (P2) the row r has three open cells, and the row r + 1 has an open cell. The forms of these cells are 0 at u_r. The first three cells are in one row, and the fourth one is in another row. So 2 applies.

4. The points v_t. Exchange the two factors in 3.

5. The caps. By (P1) all rim cells of a cap in C are open, so all of them can be used. For each type the rim of Table 3.1 contains three cells in different columns and a fourth cell in the column of the first one:
 - D(i, j): (i, j+1), (i-1, j), (i+1, j+1) and (i, j-1);
 - D'(i, j): (i+1, j), (i-1, j), (i, j-1) and (i+1, j+1);
 - X(i, j): (i+1, j+1), (i-1, j+1), (i+2, j) and (i+1, j-1);
 - X'(i, j): (i+1, j+1), (i-1, j+1), (i, j+2) and (i+1, j-1);
 - O(i, j): (i, j+1), (i-1, j), (i+1, j) and (i, j-1).
 So 2 applies.

## Fidelity statement

The printed statement (Lemma 3.5):

Let $x$ be one of the points $v_t$, $u_r$, $w\in\mathcal C$. The forms $\varphi_{t,r}$ of all open cells $(t,r)$ with $\varphi_{t,r}(x)=0$ have the common kernel $\langle x\rangle$ in $\mathbb R^5$.

The Lean statement and all differences:

- `lem_kernel_short` has the statement of `UniquePolytopes.lem_kernel`, word for word. The last line of this file checks this.
- `n` is at least 42 and prime to 5, and `Allowed S` is the condition on the set T of the paper (here `S`), as in Section 3.
- `Points S` is the set of the points v_t, u_r and of the caps in the set C of the paper. The vector of a point x in R^5 is `(1, x)`.
- `phiL s` is the linear form of the cell s, and `Open S s` says that the cell s is in no hole.
- The common kernel is the intersection of the kernels, and it is equal to the line of `(1, x)`.
- AI reader verdict: SAME.

## Results used

Facts from other parts of the library: the rims and holes of Table 3.1 (Lemma 3.1), the properties (P1) and (P2) of the open cells, and the fact that three points of the circle are not on a line.
-/

namespace ShortProofs.Kernel

open Module
open PT4.Cap (Cl Kind ang)
open PT4.Lnk (a v pr capPt Allowed)
open PT4.PapForm (phi CapSet Open Adj)
open PL.U1 (Points phiL)

variable {n : ℕ}

private noncomputable def ev (i : ZMod n) (p q : ℝ) : ℝ :=
  p * Real.cos (ang i) + q * Real.sin (ang i)

private def Sol (C : Set (Cl n)) (s p q u v : ℝ) : Prop :=
  ∀ i r, (i, r) ∈ C → ev i p q + ev r u v = s

private def Four (C : Set (Cl n)) : Prop :=
  ∃ i j k l r b c w : ZMod n,
    i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ r ≠ w ∧ (l = i ∨ (b = r ∧ c = r)) ∧
    (i, r) ∈ C ∧ (j, b) ∈ C ∧ (k, c) ∈ C ∧ (l, w) ∈ C

private theorem projected [NeZero n] {i j k : ZMod n} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) {p q m : ℝ}
    (hi : ev i p q = m) (hj : ev j p q = m) (hk : ev k p q = m) :
    p = 0 ∧ q = 0 ∧ m = 0 := by
  obtain ⟨hp, hq⟩ := PT4.Cap.Ker.circle3 i j k hij hik hjk 0 p q m
    (by simpa only [add_zero, ev] using hi)
    (by simpa only [add_zero, ev] using hj)
    (by simpa only [add_zero, ev] using hk)
  exact ⟨hp, hq, by simpa [ev, hp, hq] using hi.symm⟩

-- The difference of two distinct rows cuts out a line in the last plane.
private theorem row_det [NeZero n] {r w : ZMod n} (hr : r ≠ w)
    {u v U V : ℝ} (hx : ev r u v = ev w u v) (hy : ev r U V = ev w U V) :
    u * V = v * U := by
  unfold ev at hx hy
  by_contra h
  have hd : u * V - v * U ≠ 0 := fun e => h (sub_eq_zero.mp e)
  have hc : Real.cos (ang r) = Real.cos (ang w) := by
    apply sub_eq_zero.mp
    have e : (Real.cos (ang r) - Real.cos (ang w)) * (u * V - v * U) = 0 := by
      linear_combination V * hx - v * hy
    exact (mul_eq_zero.mp e).resolve_right hd
  have hs : Real.sin (ang r) = Real.sin (ang w) := by
    apply sub_eq_zero.mp
    have e : (Real.sin (ang r) - Real.sin (ang w)) * (u * V - v * U) = 0 := by
      linear_combination u * hy - U * hx
    exact (mul_eq_zero.mp e).resolve_right hd
  have e : Real.cos (ang r - ang w) = 1 := by
    rw [Real.cos_sub, hc, hs]
    linear_combination Real.sin_sq_add_cos_sq (ang w)
  have h₂ := Real.cos_two_mul ((ang r - ang w) / 2)
  rw [show 2 * ((ang r - ang w) / 2) = ang r - ang w by ring, e] at h₂
  have hz : Real.sin ((ang r - ang w) / 2) * Real.sin ((ang r - ang w) / 2) = 0 := by
    linear_combination Real.sin_sq_add_cos_sq ((ang r - ang w) / 2) + (1 / 2) * h₂
  have hn := PT4.Cap.Ker.sin_half_ne r w hr
  exact hn ((mul_eq_zero.mp hz).resolve_left hn)

private theorem four_line [NeZero n] {C : Set (Cl n)} (hf : Four C)
    {p q u v s P Q U V : ℝ} (hx : Sol C 1 p q u v) (hy : Sol C s P Q U V) :
    P = s * p ∧ Q = s * q ∧ U = s * u ∧ V = s * v := by
  obtain ⟨i, j, k, l, r, b, c, w, hij, hik, hjk, hr, shape, hi, hj, hk, hl⟩ := hf
  have row : ∀ {t y z a₁ a₂ : ℝ}, Sol C t y z a₁ a₂ → ev r a₁ a₂ = ev w a₁ a₂ := by
    intro t y z a₁ a₂ h
    have ei := h i r hi
    have el := h l w hl
    rcases shape with e | ⟨eb, ec⟩
    · rw [e] at el
      linarith only [ei, el]
    · have ej := h j b hj
      have ek := h k c hk
      rw [eb] at ej
      rw [ec] at ek
      have h0 := projected hij hik hjk (p := y) (q := z) (m := t - ev r a₁ a₂)
        (by linarith only [ei]) (by linarith only [ej]) (by linarith only [ek])
      rw [h0.1, h0.2.1] at ei el
      simp only [ev, zero_mul, add_zero, zero_add] at ei el ⊢
      exact ei.trans el.symm
  have det := row_det hr (row hx) (row hy)
  -- A combination with zero last pair has zero projected coordinates.
  have lift : ∀ d e : ℝ, d * U = e * u → d * V = e * v →
      d * P = e * p ∧ d * Q = e * q ∧ d * s = e := by
    intro d e hu hv
    have eqn : ∀ t a₀, (t, a₀) ∈ C →
        ev t (d * P - e * p) (d * Q - e * q) = d * s - e := by
      intro t a₀ ht
      have ex := hx t a₀ ht
      have ey := hy t a₀ ht
      unfold ev at ex ey ⊢
      linear_combination d * ey - e * ex - Real.cos (ang a₀) * hu - Real.sin (ang a₀) * hv
    obtain ⟨hp, hq, ht⟩ := projected hij hik hjk (eqn i r hi) (eqn j b hj) (eqn k c hk)
    exact ⟨sub_eq_zero.mp hp, sub_eq_zero.mp hq, sub_eq_zero.mp ht⟩
  have hu : U = s * u := by
    have h := (lift u U (mul_comm u U) (det.trans (mul_comm v U))).2.2
    exact h.symm.trans (mul_comm u s)
  have hv : V = s * v := by
    have h := (lift v V (det.symm.trans (mul_comm u V)) (mul_comm v V)).2.2
    exact h.symm.trans (mul_comm v s)
  obtain ⟨hp, hq, -⟩ := lift 1 s (by rw [one_mul, hu]) (by rw [one_mul, hv])
  exact ⟨by simpa only [one_mul] using hp, by simpa only [one_mul] using hq, hu, hv⟩

private theorem rim_four (hn : 42 ≤ n) (h5 : n.Coprime 5) (k : Kind) (s : Cl n) :
    Four {t : Cl n | phi t (capPt k s) = 0} := by
  obtain ⟨i, j⟩ := s
  have n1 : (1 : ZMod n) ≠ 0 := by
    simpa using PT4.Lnk.nz (n := n) (by omega) 1 (by norm_num) (by norm_num)
  have n2 : (2 : ZMod n) ≠ 0 := by
    simpa using PT4.Lnk.nz (n := n) (by omega) 2 (by norm_num) (by norm_num)
  have n3 : (3 : ZMod n) ≠ 0 := by
    simpa using PT4.Lnk.nz (n := n) (by omega) 3 (by norm_num) (by norm_num)
  have hm : i - 1 ≠ i := fun e => n1 (by linear_combination -e)
  have hp : i ≠ i + 1 := fun e => n1 (by linear_combination -e)
  have hmp : i - 1 ≠ i + 1 := fun e => n2 (by linear_combination -e)
  have hr : j + 1 ≠ j - 1 := fun e => n2 (by linear_combination e)
  obtain ⟨⟨-, hd⟩, ⟨-, hd'⟩, ⟨-, hx⟩, ⟨-, hx'⟩, -, ho⟩ := PL.U1.lem_holes hn h5 i j
  cases k with
  | D =>
    rw [hd]
    refine ⟨i, i - 1, i + 1, i, j + 1, j, j + 1, j - 1,
      hm.symm, hp, hmp, hr, Or.inl rfl, ?_, ?_, ?_, ?_⟩ <;> simp
  | D' =>
    rw [hd']
    have hj : j ≠ j + 1 := fun e => n1 (by linear_combination -e)
    refine ⟨i + 1, i - 1, i, i + 1, j, j, j - 1, j + 1,
      hmp.symm, hp.symm, hm, hj, Or.inl rfl, ?_, ?_, ?_, ?_⟩ <;> simp
  | X =>
    rw [hx]
    have h12 : i + 1 ≠ i + 2 := fun e => n1 (by linear_combination -e)
    have h32 : i - 1 ≠ i + 2 := fun e => n3 (by linear_combination -e)
    refine ⟨i + 1, i - 1, i + 2, i + 1, j + 1, j + 1, j, j - 1,
      hmp.symm, h12, h32, hr, Or.inl rfl, ?_, ?_, ?_, ?_⟩ <;> simp
  | X' =>
    rw [hx']
    refine ⟨i + 1, i - 1, i, i + 1, j + 1, j + 1, j + 2, j - 1,
      hmp.symm, hp.symm, hm, hr, Or.inl rfl, ?_, ?_, ?_, ?_⟩ <;> simp
  | O =>
    rw [ho]
    refine ⟨i, i - 1, i + 1, i, j + 1, j, j, j - 1,
      hm.symm, hp, hmp, hr, Or.inl rfl, ?_, ?_, ?_, ?_⟩ <;> simp

private def transposeCells (C : Set (Cl n)) : Set (Cl n) :=
  {s | (s.2, s.1) ∈ C}

private theorem select_four [NeZero n] (hn : 42 ≤ n) (h5 : n.Coprime 5)
    (S : Finset (Cl n)) (hS : Allowed S) {x : Fin 4 → ℝ} (hx : x ∈ Points S) :
    Four {s : Cl n | Open S s ∧ phi s x = 0} ∨
    Four (transposeCells {s : Cl n | Open S s ∧ phi s x = 0}) := by
  have h7 : 7 ≤ n := by omega
  have hg := PT4.Lnk.good_of_allowed hS
  have op : ∀ s : Cl n, PT4.Lnk.Valid (fun t : S => (t : Cl n)) s → Open S s :=
    fun s => (PT4.PapForm.open_iff h7 s).2
  have next_ne : ∀ t : ZMod n, t ≠ t + 1 := by
    have h1 : (1 : ZMod n) ≠ 0 := by
      simpa using PT4.Lnk.nz (n := n) (by omega) 1 (by norm_num) (by norm_num)
    exact fun t e => h1 (by linear_combination -e)
  rcases hx with (⟨t, rfl⟩ | ⟨r, rfl⟩ | hcap)
  · right
    have col := PT4.Lnk.Ker.col3 hn (PT4.Lnk.unit5 h5) _ hg
    obtain ⟨i, j, k, hij, hik, hjk, hi, hj, hk⟩ := col t
    obtain ⟨l, _, _, _, _, _, hl, _, _⟩ := col (t + 1)
    have hit : ∀ b d : ZMod n, a b ⬝ᵥ v t = 1 → phi (b, d) (pr (v t) 0) = 0 := by
      intro b d hb
      simp only [dotProduct, Fin.sum_univ_two] at hb
      simp [phi, pr, dotProduct, Fin.sum_univ_two, hb]
    obtain ⟨h, h'⟩ := PT4.Lnk.v_spec h7 t
    exact ⟨i, j, k, l, t, t, t, t + 1, hij, hik, hjk, next_ne t, Or.inr ⟨rfl, rfl⟩,
      ⟨op _ hi, hit t i h⟩, ⟨op _ hj, hit t j h⟩, ⟨op _ hk, hit t k h⟩,
      ⟨op _ hl, hit (t + 1) l h'⟩⟩
  · left
    have row := PT4.Lnk.Ker.row3 hn _ hg
    obtain ⟨i, j, k, hij, hik, hjk, hi, hj, hk⟩ := row r
    obtain ⟨l, _, _, _, _, _, hl, _, _⟩ := row (r + 1)
    have hit : ∀ b d : ZMod n, a d ⬝ᵥ v r = 1 → phi (b, d) (pr 0 (v r)) = 0 := by
      intro b d hd
      simp only [dotProduct, Fin.sum_univ_two] at hd
      simp [phi, pr, dotProduct, Fin.sum_univ_two, hd]
    obtain ⟨h, h'⟩ := PT4.Lnk.v_spec h7 r
    exact ⟨i, j, k, l, r, r, r, r + 1, hij, hik, hjk, next_ne r, Or.inr ⟨rfl, rfl⟩,
      ⟨op _ hi, hit i r h⟩, ⟨op _ hj, hit j r h⟩, ⟨op _ hk, hit k r h⟩,
      ⟨op _ hl, hit l (r + 1) h'⟩⟩
  · left
    obtain ⟨d, rfl⟩ := (PT4.PapForm.capSet_iff S x).mp hcap
    let z := fun t : S => (t : Cl n)
    let k := PT4.Lnk.kd d
    let c := PT4.Lnk.ce z d
    change Four {s : Cl n | Open S s ∧ phi s (capPt k c) = 0}
    have rim : ∀ s : Cl n, phi s (capPt k c) = 0 → Open S s ∧ phi s (capPt k c) = 0 := by
      intro s hs
      exact ⟨op s (PT4.Lnk.bd_valid hn z hg d s ((PL.U1.phi_zero_iff' h7 k c s).mp hs)), hs⟩
    obtain ⟨i, j, m, l, r, b, f, w, hij, him, hjm, hr, shape, hi, hj, hm, hl⟩ :=
      rim_four hn h5 k c
    exact ⟨i, j, m, l, r, b, f, w, hij, him, hjm, hr, shape,
      rim _ hi, rim _ hj, rim _ hm, rim _ hl⟩

private theorem sol_of_zero {C : Set (Cl n)} {s : ℝ} {x : Fin 4 → ℝ}
    (h : ∀ t ∈ C, phiL t (s, x) = 0) : Sol C s (x 0) (x 1) (x 2) (x 3) := by
  intro i r ht
  have e := h (i, r) ht
  rw [PL.U1.phiL_apply] at e
  simp only [a, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at e
  unfold ev
  linear_combination -e

private theorem sol_swap {C : Set (Cl n)} {s p q u v : ℝ} (h : Sol C s p q u v) :
    Sol (transposeCells C) s u v p q := by
  intro i r hi
  rw [add_comm]
  exact h r i hi

theorem lem_kernel_short (hn : 42 ≤ n) (h5 : n.Coprime 5) (S : Finset (Cl n)) (hS : Allowed S) {x : Fin 4 → ℝ} (hx : x ∈ Points S) :
    (⨅ s ∈ {s : Cl n | Open S s ∧ phi s x = 0}, LinearMap.ker (phiL s)) = Submodule.span ℝ {((1, x) : ℝ × (Fin 4 → ℝ))} := by
  let : NeZero n := ⟨by omega⟩
  let C := {s : Cl n | Open S s ∧ phi s x = 0}
  have hzero : ∀ t ∈ C, phiL t (1, x) = 0 := by
    intro t ht
    rw [PL.U1.phiL_point]
    exact ht.2
  have hsol := sol_of_zero hzero
  apply le_antisymm
  · rintro ⟨s, y⟩ hy
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Set.mem_ofPred_eq] at hy
    have hsol' := sol_of_zero (C := C) (s := s) (x := y) hy
    have coord : y 0 = s * x 0 ∧ y 1 = s * x 1 ∧ y 2 = s * x 2 ∧ y 3 = s * x 3 := by
      rcases select_four hn h5 S hS hx with hf | hf
      · exact four_line hf hsol hsol'
      · obtain ⟨h₂, h₃, h₀, h₁⟩ := four_line hf (sol_swap hsol) (sol_swap hsol')
        exact ⟨h₀, h₁, h₂, h₃⟩
    apply Submodule.mem_span_singleton.mpr
    refine ⟨s, Prod.ext ?_ ?_⟩
    · change s * 1 = s
      exact mul_one s
    · change s • x = y
      funext i
      rw [Pi.smul_apply, smul_eq_mul]
      fin_cases i
      · exact coord.1.symm
      · exact coord.2.1.symm
      · exact coord.2.2.1.symm
      · exact coord.2.2.2.symm
  · rw [Submodule.span_singleton_le_iff_mem]
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Set.mem_ofPred_eq]
    exact hzero

end ShortProofs.Kernel

/-! Lean checks here that this is the statement of the theorem of `Statements.lean`, word for word. -/

example : type_of% @UniquePolytopes.lem_kernel := @ShortProofs.Kernel.lem_kernel_short
