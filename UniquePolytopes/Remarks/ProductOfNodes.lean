/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.FirstOrderFlexCount
public import UniquePolytopes.Remarks.HolomorphicNormalization

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# A product of ab plane nodes in the complex solutions near P(a,b)

HAND PROOF. Write the vertices as functions `F(x,z) = e_0 + e_1 x + e_2 x^2 + e_3 z + e_4 z^2` (Section 8). For each copy take a pair `(x,y)` of complex numbers near 0, and let `h` be the number with `10(9-4x) h = 10xy - 3x - 9y`. Move the parameters of the points `s_1, s_2, s_3` of
the copy by `x, h, y`. Let `w_1` be the function with coefficient 120 at `x^2` that is zero at the moved points `s_1, s_2, s_3` and at `s_4`, and `w_2` the function with coefficient 40 that is zero at the moved points and at `s_6`; Cramer gives them as rational functions of `x, y` (`w1c`, `w2c`),
and for `x = y = 0` they are `W_1`, `W_2`. A calculation gives `w_1(s_5) = 0`, and `w_2(s_7) = -40 cubic(x,y) / (3 (4x-9)(5y+14))`, where `cubic(x,y) = (28-20y)x^2 - 36xy + (135-150x)y^2`. Replace `W_1, W_2` of each copy by `w_1, w_2` and keep all other vertices.
The facet at a point `s` gets the form `F -> F[s*]` at the moved point. It is zero at the vertices `v_k, u_(l-1), u_l`, because they are zero at both ends of the grid edge, and at the two caps if `cubic = 0`. The facets without a `W_1`, `W_2` keep their forms. Each other facet has four vertices with independent
vectors, so there is a holomorphic form that is zero at them (`Nrm.four_form`). Normalize along the tree and with the five fixed vertices (`Nrm.normalize`). This is `Psi`.
For the facet `F` at `s_1` or `s_3`, for `v_(k-1)`, `v_(k+1)` and for a facet `G` of an open cell without these two vertices, the number `F(v_(k-1)) G(v_(k+1)) / (F(v_(k+1)) G(v_(k-1)))` does not change if vectors and forms get factors or a linear change of coordinates. It is
`q t/(1-t)` for the parameter `t` of the moved point, with a constant `q != 0`. So `t` is a rational function of the system near the realization, and this gives `Lam` with `Lam(Psi(t)) = t`.

FIDELITY. Proposition 12.8 (e), first statement, in words: "Let P = P(a,b), and let the five vertices and the tree be chosen in any way. There are an open neighbourhood U of 0 in C^2, an open neighbourhood V of p in the space of the unknowns and holomorphic maps
Psi: U^(ab) -> V, Lam: V -> (C^2)^(ab) with Psi(0) = p, with Lam(Psi(t)) = t, and with Psi(t) in Z for all t in (D cap U)^(ab)", where `D` is the set of the zeros of `cubic`. Lean (`nodes`): the same for germs: `Psi` is analytic at 0, `Lam` is analytic at `p`,
`Psi 0 = p`, and the two other conditions hold for all `t` in a neighbourhood of 0. An analytic germ has a representative on a neighbourhood, and a neighbourhood of 0 in the product contains a product `U^(ab)`; so this is the statement in words up to the choice of small sets. `D` is given by (12.5) of the paper. `sys` is the normalized system, `IsNorm P B Tr` says
that `B` is any choice of five independent vertices and `Tr` any spanning tree of the graph of the non-incident pairs. Consequences for dimensions are not part of this theorem. Reader, who saw the Lean statement without its comments and without the paper: SAME, for this statement.
-/

namespace UniquePolytopes.Strength

open Module Matrix Filter Topology

noncomputable section

section general

open PL.F2 PT4Fin PT4FlagC PT4FlagP MvPolynomial

/-- a real vector as a complex vector -/
def cst {n : ℕ} (u : Fin n → ℝ) : Fin n → ℂ := fun k => (u k : ℂ)

theorem cst_dot {n : ℕ} (u w : Fin n → ℝ) : cst u ⬝ᵥ cst w = ((u ⬝ᵥ w : ℝ) : ℂ) := by simp [cst, dotProduct]

theorem cst_mulVec {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) : M.map (algebraMap ℝ ℂ) *ᵥ cst u = cst (M *ᵥ u) := by
  funext k; simp [cst, mulVec, dotProduct]

theorem cst_vecMul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) : cst u ᵥ* M.map (algebraMap ℝ ℂ) = cst (u ᵥ* M) := by
  funext k; simp [cst, vecMul, dotProduct]

/-- a normalized pair of vectors and forms with the incidences solves the normalized system -/
theorem sys_norm {ι : Type} {d : ℕ} {v : ι → Fin d → ℝ} {b : Fct v → ℝ} {a : Fct v → Fin d → ℝ} {B : Fin (d + 1) → ι} {T : SimpleGraph (ι ⊕ Fct v)}
    (x' : ι → Fin (d + 1) → ℂ) (a' : Fct v → Fin (d + 1) → ℂ) (h1 : ∀ F i, i ∈ F.1 → a' F ⬝ᵥ x' i = 0) (h2 : ∀ j, x' (B j) = cx v (B j))
    (h3 : ∀ i F, T.Adj (.inl i) (.inr F) → a' F ⬝ᵥ x' i = cf (b F) (a F) ⬝ᵥ cx v i) (k) :
    eval (PT4FlagC.pt x' a') (sys v b a B T k) = 0 := by
  rcases k with p | q | e
  · simp only [sys, Sum.elim_inl, eval_val]
    exact h1 _ _ p.2
  · simp only [sys, Sum.elim_inr, Sum.elim_inl, map_sub, eval_X, eval_C]
    exact sub_eq_zero.2 (congrFun (h2 q.1) q.2)
  · have hadj : T.Adj (Quot.out e.1).1 (Quot.out e.1).2 := by
      have h4 : e.1 = s((Quot.out e.1).1, (Quot.out e.1).2) := (Quot.out_eq e.1).symm
      have := e.2; rw [h4] at this; exact this
    simp only [sys, Sum.elim_inr]
    generalize (Quot.out e.1).1 = u at hadj ⊢
    generalize (Quot.out e.1).2 = w at hadj ⊢
    rcases u with i | F <;> rcases w with i' | F'
    · exact map_zero _
    · simp only [edgePoly, map_sub, eval_val, eval_C]
      exact sub_eq_zero.2 (h3 _ _ hadj)
    · simp only [edgePoly, map_sub, eval_val, eval_C]
      exact sub_eq_zero.2 (h3 _ _ hadj.symm)
    · exact map_zero _

/-- `ℝ × ℝ^4` and `ℝ^5` -/
def cE : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ) where
  toFun u := Fin.cons u.1 u.2
  invFun w := (w 0, fun k => w k.succ)
  left_inv u := rfl
  right_inv w := by funext k; refine Fin.cases rfl (fun k => rfl) k
  map_add' u w := by funext k; refine Fin.cases rfl (fun k => rfl) k
  map_smul' c u := by funext k; refine Fin.cases rfl (fun k => rfl) k

/-- a facet with at most four vertices has four vertices with independent vectors -/
theorem facet_li {ι : Type} [Finite ι] {v : ι → Fin 4 → ℝ} (F : Fct v) (h : F.1.ncard ≤ 4) : ∃ g : Fin 4 ≃ F.1, LinearIndependent ℝ fun j => xv v (g j) := by
  classical
  have : Fintype F.1 := Fintype.ofFinite _
  let w : F.1 → ℝ × (Fin 4 → ℝ) := fun i => (1, v i)
  have hr : Set.range w = (fun i => ((1, v i) : ℝ × (Fin 4 → ℝ))) '' F.1 := by rw [Set.image_eq_range]
  have r4 : finrank ℝ (Submodule.span ℝ (Set.range w)) = 4 := by rw [hr]; exact F.2.2
  have li : LinearIndependent ℝ w := by
    rw [linearIndependent_iff_card_le_finrank_span]
    show _ ≤ finrank ℝ (Submodule.span ℝ _)
    rw [r4, ← Nat.card_eq_fintype_card]; exact h
  have c4 : Fintype.card F.1 = 4 := (finrank_span_eq_card li).symm.trans r4
  let g : Fin 4 ≃ F.1 := (Fintype.equivFinOfCardEq c4).symm
  exact ⟨g, (li.comp g g.injective).map' cE.toLinearMap cE.ker⟩

/-- five independent vertices give an invertible complex matrix -/
theorem det_basis {ι : Type} {v : ι → Fin 4 → ℝ} {B : Fin 5 → ι} (h : LinearIndependent ℝ (hom v ∘ B)) : (Matrix.of fun k j => cx v (B j) k : Matrix (Fin 5) (Fin 5) ℂ).det ≠ 0 := by
  let M0 : Matrix (Fin 5) (Fin 5) ℝ := Matrix.of fun j => xv v (B j)
  have li : LinearIndependent ℝ M0.row := h.map' cE.toLinearMap cE.ker
  have d0 : M0.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_row_iff_isUnit.1 li)).ne_zero
  have e : (Matrix.of fun k j => cx v (B j) k : Matrix (Fin 5) (Fin 5) ℂ) = (M0.map (algebraMap ℝ ℂ))ᵀ := by
    ext k j
    show cx v (B j) k = ((xv v (B j) k : ℝ) : ℂ)
    refine Fin.cases ?_ (fun k => ?_) k <;> simp [cx, xv]
  rw [e, Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  exact (map_ne_zero _).2 d0

/-- the parameter of a point from the cross ratio -/
theorem scal {Q T T' : ℂ} (hQ : Q ≠ 0) (h0 : T ≠ 0) (h1 : 1 - T ≠ 0) (h2 : 1 - T' ≠ 0) :
    T / (1 - T) * (Q * (T' / (1 - T')) / (Q * (T / (1 - T)))) / (1 + T / (1 - T) * (Q * (T' / (1 - T')) / (Q * (T / (1 - T))))) = T' := by
  have h3 : T / (1 - T) ≠ 0 := div_ne_zero h0 h1
  have e : T / (1 - T) * (Q * (T' / (1 - T')) / (Q * (T / (1 - T)))) = T' / (1 - T') := by
    rw [mul_div_mul_left _ _ hQ, mul_div_cancel₀ _ h3]
  have e2 : 1 + T' / (1 - T') = 1 / (1 - T') := by
    rw [eq_div_iff h2, add_mul, div_mul_cancel₀ _ h2]; ring
  rw [e, e2, div_div_div_cancel_right₀ h2, div_one]

end general

section local_functions

/-- the value of a complex function -/
def fc (e : Fin 5 → ℂ) (x z : ℂ) : ℂ := e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2

/-- the form of the point `(k + τ, l)` -/
def ev (k τ l : ℂ) : Fin 5 → ℂ := ![1, k + τ, (1 - τ) * k ^ 2 + τ * (k + 1) ^ 2, l, l ^ 2]

theorem ev_dot (k τ l : ℂ) (e : Fin 5 → ℂ) : ev k τ l ⬝ᵥ e = (1 - τ) * fc e k l + τ * fc e (k + 1) l := by
  simp only [ev, fc, dotProduct, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- a function moved by `(x0, z0)` -/
def shc (g : Fin 5 → ℂ) (x0 z0 : ℂ) : Fin 5 → ℂ :=
  ![g 0 - g 1 * x0 + g 2 * x0 ^ 2 - g 3 * z0 + g 4 * z0 ^ 2, g 1 - 2 * g 2 * x0, g 2, g 3 - 2 * g 4 * z0, g 4]

theorem fc_shc (g : Fin 5 → ℂ) (x0 z0 x z : ℂ) : fc (shc g x0 z0) x z = fc g (x - x0) (z - z0) := by
  simp only [fc, shc, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

theorem an_shc {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : E → Fin 5 → ℂ} {t0 : E} (h : ∀ k, AnalyticAt ℂ (fun t => g t k) t0) (x0 z0 : ℂ) (k : Fin 5) :
    AnalyticAt ℂ (fun t => shc (g t) x0 z0 k) t0 := by
  have c : ∀ z : ℂ, AnalyticAt ℂ (fun _ : E => z) t0 := fun z => analyticAt_const
  fin_cases k
  · exact ((((h 0).sub ((h 1).mul (c x0))).add ((h 2).mul (c (x0 ^ 2)))).sub ((h 3).mul (c z0))).add ((h 4).mul (c (z0 ^ 2)))
  · exact (h 1).sub (((c 2).mul (h 2)).mul (c x0))
  · exact h 2
  · exact (h 3).sub (((c 2).mul (h 4)).mul (c z0))
  · exact h 4

/-- the plane curve with a node at 0 -/
def cubic (x y : ℂ) : ℂ := (28 - 20 * y) * x ^ 2 - 36 * x * y + (135 - 150 * x) * y ^ 2

/-- the changes of the parameters of the seven points -/
def sft (x y : ℂ) : Fin 7 → ℂ := ![x, (10 * x * y - 3 * x - 9 * y) / (10 * (9 - 4 * x)), y, 0, 0, 0, 0]

/-- the functions `w_1`, `w_2` of a copy without their denominators -/
def w1p (x y : ℂ) : Fin 5 → ℂ := ![-108 * (10 * x + 1), -120 * (5 * x - 18), 120 * (5 * x - 9), 100 * x * y - 2770 * x - 90 * y + 10269, -(100 * x * y - 730 * x - 90 * y + 2601)]
def w2p (x y : ℂ) : Fin 5 → ℂ := ![8 * (10 * x + 1) * (5 * y - 7) * (3 * (4 * x - 9)), -600 * y * (3 * (4 * x - 9)), 40 * (3 * (4 * x - 9)) * (5 * y + 14),
  -2 * (1400 * x ^ 2 * y - 1960 * x ^ 2 + 2400 * x * y ^ 2 + 7470 * x * y + 12222 * x - 2160 * y ^ 2 - 20979 * y - 19845),
  2 * (200 * x ^ 2 * y - 280 * x ^ 2 + 600 * x * y ^ 2 + 1710 * x * y + 2142 * x - 540 * y ^ 2 - 4131 * y - 3969)]

/-- the functions `w_1`, `w_2` of a copy -/
def w1c (x y : ℂ) : Fin 5 → ℂ := (5 * x - 9)⁻¹ • w1p x y
def w2c (x y : ℂ) : Fin 5 → ℂ := (3 * (4 * x - 9) * (5 * y + 14))⁻¹ • w2p x y

theorem an_w1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ} {t0 : E} (hf : AnalyticAt ℂ f t0) (hg : AnalyticAt ℂ g t0) (f0 : f t0 = 0) (g0 : g t0 = 0) (k : Fin 5) :
    AnalyticAt ℂ (fun t => w1c (f t) (g t) k) t0 := by
  fin_cases k <;> simp only [w1c, w1p, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop (disch := simp [f0, g0])

theorem an_w2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ} {t0 : E} (hf : AnalyticAt ℂ f t0) (hg : AnalyticAt ℂ g t0) (f0 : f t0 = 0) (g0 : g t0 = 0) (k : Fin 5) :
    AnalyticAt ℂ (fun t => w2c (f t) (g t) k) t0 := by
  fin_cases k <;> simp only [w2c, w2p, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop (disch := simp [f0, g0])

theorem an_sft {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℂ} {t0 : E} (hf : AnalyticAt ℂ f t0) (hg : AnalyticAt ℂ g t0) (f0 : f t0 = 0) (_ : g t0 = 0) (k : Fin 7) :
    AnalyticAt ℂ (fun t => sft (f t) (g t) k) t0 := by
  fin_cases k <;> simp only [sft, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop (disch := simp [f0])

open PT4.Acn PT4.PapForm

/-- the coefficients of the six caps of a copy -/
def coc (κ : Fin 6) : Fin 5 → ℂ := ![co κ 4, co κ 2, co κ 0, co κ 3, co κ 1]

theorem w1_zero : w1c 0 0 = coc 4 := by funext k; fin_cases k <;> simp [w1c, w1p, coc, co] <;> norm_num
theorem w2_zero : w2c 0 0 = coc 5 := by funext k; fin_cases k <;> simp [w2c, w2p, coc, co] <;> norm_num

/-- the caps of a copy after the change -/
def gc (x y : ℂ) (κ : Fin 6) : Fin 5 → ℂ := if κ = 4 then w1c x y else if κ = 5 then w2c x y else coc κ

/-- the calculation for the caps -/
theorem cap_c (x y : ℂ) (h1 : 9 - 4 * x ≠ 0) (hc : cubic x y = 0) (ν : Fin 7) (κ : Fin 6) (hκ : κ = z1 ν ∨ κ = z2 ν) :
    ev (kk ν) (tt ν + sft x y ν) (ll ν) ⬝ᵥ gc x y κ = 0 := by
  have hr : 10 * (9 - 4 * x) * ((10 * x * y - 3 * x - 9 * y) / (10 * (9 - 4 * x))) - (10 * x * y - 3 * x - 9 * y) = 0 := by
    rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) h1), sub_self]
  unfold cubic at hc
  have one : ∀ ν : Fin 7, (ν : ℕ) < 5 → ev (kk ν) (tt ν + sft x y ν) (ll ν) ⬝ᵥ w1p x y = 0 := by
    intro ν hν
    fin_cases ν
    all_goals simp [ev, sft, kk, ll, tt, nt, w1p, dotProduct, Fin.sum_univ_five] at hν ⊢
    · ring
    · linear_combination 60 * hr
    · ring
    · ring
    · ring
  have two : ∀ ν : Fin 7, ν ≠ 3 → ν ≠ 4 → ev (kk ν) (tt ν + sft x y ν) (ll ν) ⬝ᵥ w2p x y = 0 := by
    intro ν h3 h4
    fin_cases ν
    all_goals simp [ev, sft, kk, ll, tt, nt, w2p, dotProduct, Fin.sum_univ_five] at h3 h4 ⊢
    · ring
    · linear_combination (360 * y + 504) * hr
    · ring
    · ring
    · linear_combination (-40) * hc
  have g4 : gc x y 4 = (5 * x - 9)⁻¹ • w1p x y := rfl
  have g5 : gc x y 5 = (3 * (4 * x - 9) * (5 * y + 14))⁻¹ • w2p x y := rfl
  have e1 : ∀ ν : Fin 7, (ν : ℕ) < 5 → ev (kk ν) (tt ν + sft x y ν) (ll ν) ⬝ᵥ gc x y 4 = 0 := fun ν h => by rw [g4, dotProduct_smul, one ν h, smul_zero]
  have e2 : ∀ ν : Fin 7, ν ≠ 3 → ν ≠ 4 → ev (kk ν) (tt ν + sft x y ν) (ll ν) ⬝ᵥ gc x y 5 = 0 := fun ν h h' => by rw [g5, dotProduct_smul, two ν h h', smul_zero]
  have e3 : ∀ (ν : Fin 7) (κ : Fin 6), κ = z1 ν ∨ κ = z2 ν → (κ : ℕ) < 4 → ev (kk ν) (tt ν + sft x y ν) (ll ν) ⬝ᵥ gc x y κ = 0 := by
    intro ν κ h h'
    have k4 : κ ≠ 4 := by rintro rfl; exact absurd h' (by decide)
    have k5 : κ ≠ 5 := by rintro rfl; exact absurd h' (by decide)
    simp only [gc, k4, k5, ite_false]
    fin_cases ν <;> rcases h with rfl | rfl
    all_goals first
      | exact absurd h' (by decide)
      | (simp [ev, sft, kk, ll, tt, nt, z1, z2, coc, co, dotProduct, Fin.sum_univ_five]; try norm_num)
  have tab : ∀ (ν : Fin 7) (κ : Fin 6), κ = z1 ν ∨ κ = z2 ν → (κ : ℕ) < 4 ∨ (κ = 4 ∧ (ν : ℕ) < 5) ∨ (κ = 5 ∧ ν ≠ 3 ∧ ν ≠ 4) := by decide +kernel
  rcases tab ν κ hκ with h | ⟨rfl, h⟩ | ⟨rfl, h, h'⟩
  · exact e3 ν κ hκ h
  · exact e1 ν h
  · exact e2 ν h h'

end local_functions

section special

open PT4.Red PT4.Arith PT4.Acn PT4.PapForm PL.U3
open PL.F2 (sys toC base IsNorm Vars)
open PT4FlagP (FacetForms cx cf cf_cx)

variable {a b : ℕ}

/-- the functions of the vertices after the change -/
def Ec (t : Fin a × Fin b → ℂ × ℂ) : Nms a b → Fin 5 → ℂ
  | .inr (.inr (.inl (i, j, κ))) => shc (gc (t (i, j)).1 (t (i, j)).2 κ) (12 + 17 * (i : ℕ)) (6 + 14 * (j : ℕ))
  | w => cst (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) w)

theorem cst_gad (i : Fin a) (j : Fin b) (κ : Fin 6) : cst (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) (.inr (.inr (.inl (i, j, κ))))) = shc (coc κ) (12 + 17 * (i : ℕ)) (6 + 14 * (j : ℕ)) := by
  show cst (mk κ (12 + 17 * (i : ℕ)) (6 + 14 * (j : ℕ))).vec = _
  rw [mk_vec]
  funext k
  fin_cases k <;> simp [cst, shc, coc]

theorem Ec_zero (w : Nms a b) : Ec 0 w = cst (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) w) := by
  rcases w with t | t | ⟨i, j, κ⟩ | c
  · rfl
  · rfl
  · rw [cst_gad]
    show shc (gc 0 0 κ) _ _ = _
    congr 1
    unfold gc
    split_ifs with h1 h2
    · rw [h1, w1_zero]
    · rw [h2, w2_zero]
    · rfl
  · rfl

theorem Ec_off (t : Fin a × Fin b → ℂ × ℂ) {w : Nms a b} (h : w ∉ Wset a b) : Ec t w = cst (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) w) := by
  rcases w with s | s | ⟨i, j, κ⟩ | c
  · rfl
  · rfl
  · have k : ¬ 4 ≤ (κ : ℕ) := fun k => h ⟨⟨(i, j, κ), k⟩, rfl⟩
    have k1 : κ ≠ 4 := by rintro rfl; exact k (by decide)
    have k2 : κ ≠ 5 := by rintro rfl; exact k (by decide)
    rw [cst_gad]
    show shc (gc _ _ κ) _ _ = _
    simp only [gc, k1, k2, ite_false]
  · rfl

theorem an_fst (c : Fin a × Fin b) : AnalyticAt ℂ (fun t : Fin a × Fin b → ℂ × ℂ => (t c).1) 0 :=
  ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin a × Fin b => ℂ × ℂ) c)).analyticAt 0

theorem an_snd (c : Fin a × Fin b) : AnalyticAt ℂ (fun t : Fin a × Fin b → ℂ × ℂ => (t c).2) 0 :=
  ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin a × Fin b => ℂ × ℂ) c)).analyticAt 0

theorem an_Ec (w : Nms a b) (k : Fin 5) : AnalyticAt ℂ (fun t : Fin a × Fin b → ℂ × ℂ => Ec t w k) 0 := by
  rcases w with s | s | ⟨i, j, κ⟩ | c
  · exact analyticAt_const
  · exact analyticAt_const
  · refine an_shc (g := fun t : Fin a × Fin b → ℂ × ℂ => gc (t (i, j)).1 (t (i, j)).2 κ) (fun m => ?_) _ _ k
    unfold gc
    split_ifs
    · exact an_w1 (an_fst (i, j)) (an_snd (i, j)) rfl rfl m
    · exact an_w2 (an_fst (i, j)) (an_snd (i, j)) rfl rfl m
    · exact analyticAt_const
  · exact analyticAt_const

/-- the incidences on the facets at the seven points -/
theorem edge_c (t : Fin a × Fin b → ℂ × ℂ) (i : Fin a) (j : Fin b) (ν : Fin 7) (h1 : 9 - 4 * (t (i, j)).1 ≠ 0)
    (hc : cubic (t (i, j)).1 (t (i, j)).2 = 0) (w : Nms a b) (hw : w ∈ five i j ν) :
    ev (kC i ν) (tt ν + sft (t (i, j)).1 (t (i, j)).2 ν) (lC j ν) ⬝ᵥ Ec t w = 0 := by
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := tab_num ν
  obtain ⟨-, -, b1, b2⟩ := tabB (num ν)
  have hi := i.isLt
  have hj := j.isLt
  set s : Gs a b := (i, j, num ν) with hs
  have ek : kC i ν = (pk s : ℕ) := by simp only [kC, pk, hs, n1]; push_cast; ring
  have el : lC j ν = (pr s : ℕ) := by simp only [lC, pr, hs, n3]; push_cast; ring
  have r1 : 1 ≤ pr s := by simp only [pr]; omega
  have bk : pk s + 2 < 17 * a + 1 := by simp only [pk, hs]; omega
  have bl : pr s + 1 < 14 * b + 1 := by simp only [pr, hs]; omega
  have nA : nn (17 * a + 1) ∅ = 17 * a + 102 := by simp only [nn, Finset.card_empty]
  have mB : mm (14 * b + 1) = 14 * b + 102 := rfl
  have cap : ∀ κ, κ = z1 ν ∨ κ = z2 ν → ev (kC i ν) (tt ν + sft (t (i, j)).1 (t (i, j)).2 ν) (lC j ν) ⬝ᵥ Ec t (.inr (.inr (.inl (i, j, κ)))) = 0 := by
    intro κ hκ
    rw [← cap_c _ _ h1 hc ν κ hκ, ev_dot, ev_dot]
    show (1 - _) * fc (shc _ _ _) _ _ + _ * fc (shc _ _ _) _ _ = _
    simp only [fc_shc, kC, lC]; push_cast
    congr 3 <;> ring
  have both : ∀ e : Fin 5 → ℝ, fn e (pk s) (pr s) = 0 → fn e (pk s + 1) (pr s) = 0 → ev (kC i ν) (tt ν + sft (t (i, j)).1 (t (i, j)).2 ν) (lC j ν) ⬝ᵥ cst e = 0 := by
    intro e e1 e2
    have k : ∀ x z : ℝ, fc (cst e) x z = ((fn e x z : ℝ) : ℂ) := fun x z => by simp only [fc, fn, cst]; push_cast; ring
    have k1 := k (pk s) (pr s)
    have k2 := k (pk s + 1) (pr s)
    rw [e1] at k1; rw [e2] at k2
    push_cast at k1 k2
    rw [ev_dot, ek, el, Int.cast_natCast, Int.cast_natCast, k1, k2]; ring
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · refine both (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) _) ?_ ?_ <;>
      rw [ek, Int.cast_natCast, vecV (by omega)] <;> simp only [fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
  · have e : ((lC j ν - 1 : ℤ) : ZMod (mm (14 * b + 1))) = ((pr s - 1 : ℕ) : ZMod (mm (14 * b + 1))) := by
      rw [el, Nat.cast_sub r1]; push_cast; ring
    refine both (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) _) ?_ ?_ <;>
      rw [e, vecU (by omega), Nat.cast_sub r1] <;> simp only [fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> push_cast <;> ring
  · refine both (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) _) ?_ ?_ <;>
      rw [el, Int.cast_natCast, vecU (by omega)] <;> simp only [fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring
  · exact cap _ (Or.inl rfl)
  · exact cap _ (Or.inr rfl)

theorem an_ev {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {τ : E → ℂ} {t0 : E} (h : AnalyticAt ℂ τ t0) (k l : ℂ) (m : Fin 5) : AnalyticAt ℂ (fun t => ev k (τ t) l m) t0 := by
  fin_cases m <;> simp only [ev, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> fun_prop

theorem sft_zero (ν : Fin 7) : sft 0 0 ν = 0 := by fin_cases ν <;> simp [sft]

/-- the value of the form `F` at the vertex `y` in the space of the unknowns -/
def pz {P : NmP a b → Fin 4 → ℝ} (z : Vars P → ℂ) (F : PT4Fin.Fct P) (y : NmP a b) : ℂ := ∑ k, z (.inr F, k) * z (.inl y, k)

theorem an_pz {P : NmP a b → Fin 4 → ℝ} [Fintype (Vars P)] (F : PT4Fin.Fct P) (y : NmP a b) (p : Vars P → ℂ) : AnalyticAt ℂ (fun z : Vars P → ℂ => pz z F y) p := by
  have h : ∀ s : Vars P, AnalyticAt ℂ (fun z : Vars P → ℂ => z s) p := fun s => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Vars P => ℂ) s).analyticAt p
  exact Finset.analyticAt_fun_sum _ fun k _ => (h _).mul (h _)

/-- **A product of `ab` plane nodes in the complex solutions near `P(a,b)`**, for each choice of the five fixed vertices and of the tree. -/
theorem nodes (a b : ℕ) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) {β : PT4Fin.Fct P → ℝ} {α : PT4Fin.Fct P → Fin 4 → ℝ} (hf : FacetForms P β α)
    {B : Fin (4 + 1) → NmP a b} {Tr : SimpleGraph (NmP a b ⊕ PT4Fin.Fct P)} (hN : IsNorm P B Tr) [Fintype (Vars P)] :
    ∃ (Ψ : (Fin a × Fin b → ℂ × ℂ) → Vars P → ℂ) (Λ : (Vars P → ℂ) → Fin a × Fin b → ℂ × ℂ),
      AnalyticAt ℂ Ψ 0 ∧ AnalyticAt ℂ Λ (toC (base P β α)) ∧ Ψ 0 = toC (base P β α) ∧ (∀ᶠ t in 𝓝 0, Λ (Ψ t) = t) ∧
        ∀ᶠ t in 𝓝 0, (∀ c, cubic (t c).1 (t c).2 = 0) → ∀ k, MvPolynomial.eval (Ψ t) (sys P β α B Tr k) = 0 := by
  classical
  have hf' : Challenge.AreFacetForms P β α := hf
  have hPv := ((prop_acnunique a b).2 P hP).1
  have iso := proj_combIso (model_proj hP.isModel)
  have : Finite (NmP a b) := Finite.of_equiv _ (ren a b)
  let : Fintype (NmP a b) := Fintype.ofFinite _
  have : Finite (PT4Fin.Fct P) := Subtype.finite
  let σ := ren a b
  let e : {Z : Set (Nms a b) // PT4Fin.IsFacet (acn a b) Z} ≃ PT4Fin.Fct P := (facetEquiv iso).trans (Equiv.subtypeEquivRight (PT4Fin.isFacet_iff P hPv))
  have mem : ∀ F i, σ i ∈ (e F).1 ↔ i ∈ F.1 := fun F i => σ.injective.mem_set_image
  have crd : ∀ F, (e F).1.ncard = F.1.ncard := fun F => Set.ncard_image_of_injective _ σ.injective
  obtain ⟨-, ⟨Θ, l, hΘ⟩, -⟩ := hP.isModel
  let V : Nms a b → Fin 5 → ℝ := vec (17 * a + 1) (14 * b + 1) ∅ (gad a b)
  have hV : ∀ w, Θ (V w) = l (σ w) • ((1, P (σ w)) : ℝ × (Fin 4 → ℝ)) := fun w => by
    have h := (hΘ (σ w)).2
    rwa [ren_vec] at h
  have l0 : ∀ y, (l y : ℂ) ≠ 0 := fun y => by exact_mod_cast (hΘ y).1.ne'
  -- the change of coordinates as matrices
  let J : (Fin 5 → ℝ) ≃ₗ[ℝ] (Fin 5 → ℝ) := Θ.trans cE
  have hJ : ∀ w, J (V w) = l (σ w) • xv P (σ w) := fun w => by
    show cE (Θ (V w)) = _
    rw [hV, map_smul]; rfl
  let R := LinearMap.toMatrix' J.toLinearMap
  let S := LinearMap.toMatrix' J.symm.toLinearMap
  have hR : ∀ u, R *ᵥ u = J u := fun u => LinearMap.toMatrix'_mulVec _ _
  have SR : S * R = 1 := by
    rw [← LinearMap.toMatrix'_comp, show J.symm.toLinearMap ∘ₗ J.toLinearMap = LinearMap.id from LinearMap.ext fun u => J.symm_apply_apply u, LinearMap.toMatrix'_id]
  let Rc := R.map (algebraMap ℝ ℂ)
  let Sc := S.map (algebraMap ℝ ℂ)
  have SRc : Sc * Rc = 1 := by
    show S.map (algebraMap ℝ ℂ) * R.map (algebraMap ℝ ℂ) = 1
    rw [← Matrix.map_mul, SR, Matrix.map_one _ (map_zero _) (map_one _)]
  have RSc : Rc * Sc = 1 := mul_eq_one_comm.1 SRc
  -- the vertices
  let X : (Fin a × Fin b → ℂ × ℂ) → NmP a b → Fin 5 → ℂ := fun t y => (l y : ℂ)⁻¹ • (Rc *ᵥ Ec t (σ.symm y))
  have Xs : ∀ t w, X t (σ w) = (l (σ w) : ℂ)⁻¹ • (Rc *ᵥ Ec t w) := fun t w => by simp only [X, σ.symm_apply_apply]
  have cxs : ∀ y, cst (xv P y) = cx P y := fun y => by
    funext k; refine Fin.cases ?_ (fun k => ?_) k <;> simp [cst, xv, cx]
  have base1 : ∀ w, (l (σ w) : ℂ)⁻¹ • (Rc *ᵥ cst (V w)) = cx P (σ w) := fun w => by
    rw [cst_mulVec, hR, hJ, ← cxs]
    funext k
    show (l (σ w) : ℂ)⁻¹ * ((l (σ w) * xv P (σ w) k : ℝ) : ℂ) = (xv P (σ w) k : ℂ)
    push_cast
    rw [inv_mul_cancel_left₀ (l0 _)]
  have Xoff : ∀ t w, w ∉ Wset a b → X t (σ w) = cx P (σ w) := fun t w h => by rw [Xs, Ec_off t h]; exact base1 w
  have X0 : X 0 = cx P := by
    funext y
    obtain ⟨w, rfl⟩ := σ.surjective y
    rw [Xs, Ec_zero]; exact base1 w
  have aX : ∀ y k, AnalyticAt ℂ (fun t => X t y k) 0 := fun y k =>
    analyticAt_const.mul (Nrm.an_dot (u := fun _ j => Rc k j) (fun _ => analyticAt_const) (an_Ec (σ.symm y)))
  have pair : ∀ (u : Fin 5 → ℂ) t w, (u ᵥ* Sc) ⬝ᵥ X t (σ w) = (l (σ w) : ℂ)⁻¹ * (u ⬝ᵥ Ec t w) := fun u t w => by
    rw [Xs, dotProduct_smul, ← dotProduct_mulVec, mulVec_mulVec, SRc, one_mulVec, smul_eq_mul]
  -- the forms at the realization
  let af : PT4Fin.Fct P → Fin 5 → ℂ := fun F => cf (β F) (α F)
  have cav : ∀ F, cst (av P β α F) = af F := fun F => by
    funext k; refine Fin.cases ?_ (fun k => ?_) k <;> simp [cst, av, af, cf]
  have nz : ∀ F y, af F ⬝ᵥ cx P y = 0 ↔ y ∈ F.1 := fun F y => by
    show cf (β F) (α F) ⬝ᵥ cx P y = 0 ↔ _
    rw [cf_cx, Complex.ofReal_eq_zero]; exact (hf F y).2
  have edge : ∀ (i : Fin a) (j : Fin b) (ν : Fin 7) (F : {Z : Set (Nms a b) // PT4Fin.IsFacet (acn a b) Z}), F.1 = mset (i, j, num ν) →
      ∃ c : ℂ, c ≠ 0 ∧ af (e F) = (c • ev (kC i ν) (tt ν) (lC j ν)) ᵥ* Sc := by
    intro i j ν F hs
    let E := (edL (kC i ν) (tt ν) (lC j ν)).comp Θ.symm.toLinearMap
    have E1 : ∀ w, l (σ w) * E (1, P (σ w)) = edL (kC i ν) (tt ν) (lC j ν) (V w) := fun w => by
      show l (σ w) * edL _ _ _ (Θ.symm (1, P (σ w))) = _
      rw [← smul_eq_mul, ← map_smul, ← map_smul, ← hV, LinearEquiv.symm_apply_apply]
    have hE : ∀ w, E (1, P (σ w)) = 0 ↔ w ∈ F.1 := fun w => by
      rw [hs, mset_zero]
      show _ ↔ edL _ _ _ (V w) = 0
      rw [← E1, mul_eq_zero]
      exact ⟨Or.inr, fun h => h.resolve_left (hΘ (σ w)).1.ne'⟩
    obtain ⟨t, ht⟩ := facet_avoid F.2
    obtain ⟨c, hc⟩ := form_unique (e F) E (ph β α (e F)) (fun y hy => by
        obtain ⟨w, rfl⟩ := σ.surjective y
        exact (hE w).2 ((mem F w).1 hy)) (fun y hy => (ph_zero hf' _ _).2 hy) (fun h => ht ((hE _).1 (by rw [h]; rfl)))
    have c0 : c ≠ 0 := by
      rintro rfl
      refine ht ((mem F _).1 ((ph_zero hf' (e F) (σ (.inl t))).1 ?_))
      have : ph β α (e F) (1, P (σ (.inl t))) = 0 := by rw [hc, zero_smul]; rfl
      exact this
    let er : Fin 5 → ℝ := ![1, kC i ν + tt ν, (1 - tt ν) * (kC i ν : ℝ) ^ 2 + tt ν * ((kC i ν : ℝ) + 1) ^ 2, lC j ν, (lC j ν : ℝ) ^ 2]
    have h1 : av P β α (e F) ᵥ* R = c • er := by
      apply dotProduct_eq
      intro u
      rw [← dotProduct_mulVec, hR, smul_dotProduct, smul_eq_mul]
      have h2 : av P β α (e F) ⬝ᵥ J u = ph β α (e F) (Θ u) := rfl
      rw [h2, hc]
      show c * edL _ _ _ (Θ.symm (Θ u)) = _
      rw [LinearEquiv.symm_apply_apply]
      congr 1
      show edgeVal _ _ _ (fn u) = _
      simp only [er, edgeVal, fn, dotProduct, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
    refine ⟨c, by exact_mod_cast c0, ?_⟩
    have h3 : (c : ℂ) • ev (kC i ν) (tt ν) (lC j ν) = af (e F) ᵥ* Rc := by
      rw [show af (e F) = cst (av P β α (e F)) from (cav (e F)).symm, cst_vecMul, h1]
      funext k
      fin_cases k <;> simp [cst, ev, er]
    rw [h3, vecMul_vecMul, RSc, vecMul_one]
  -- the forms near the realization
  have key : ∀ F : {Z : Set (Nms a b) // PT4Fin.IsFacet (acn a b) Z}, ∃ A : (Fin a × Fin b → ℂ × ℂ) → Fin 5 → ℂ, (∀ k, AnalyticAt ℂ (fun t => A t k) 0) ∧ A 0 = af (e F) ∧
      (∀ᶠ t in 𝓝 0, (∀ c, cubic (t c).1 (t c).2 = 0) → ∀ y ∈ (e F).1, A t ⬝ᵥ X t y = 0) ∧ ((∀ w ∈ F.1, w ∉ Wset a b) → ∀ t, A t = af (e F)) ∧
      ∀ i j ν, F.1 = mset (i, j, num ν) → ∃ c : ℂ, c ≠ 0 ∧ ∀ t, A t = (c • ev (kC i ν) (tt ν + sft (t (i, j)).1 (t (i, j)).2 ν) (lC j ν)) ᵥ* Sc := by
    intro F
    by_cases rg : ∀ w ∈ F.1, w ∉ Wset a b
    · refine ⟨fun _ => af (e F), fun k => analyticAt_const, rfl, Eventually.of_forall fun t _ y hy => ?_, fun _ _ => rfl, fun i j ν h => ?_⟩
      · obtain ⟨w, rfl⟩ := σ.surjective y
        rw [Xoff t w (rg w ((mem F w).1 hy))]; exact (nz _ _).2 hy
      · obtain ⟨w, h1, h2⟩ := mset_W (i, j, num ν)
        exact absurd h2 (rg w (by rw [h]; exact h1))
    rcases facet_card F.2 rg with h4 | ⟨⟨i, j, m⟩, hs⟩
    · obtain ⟨g, li⟩ := facet_li (e F) (by rw [crd]; exact h4)
      obtain ⟨A, h1, h2, h3⟩ := Nrm.four_form (fun t j => X t (g j)) (fun j k => aX _ k) (fun j => xv P (g j)) (fun j k => by
          show X 0 (g j) k = _
          rw [X0, ← cxs]; rfl) li (af (e F)) (fun j => by
          show af (e F) ⬝ᵥ X 0 (g j) = 0
          rw [X0]; exact (nz _ _).2 (g j).2)
      refine ⟨A, h1, h2, ?_, fun h => absurd h rg, fun i j ν h => ?_⟩
      · filter_upwards [h3] with t ht _ y hy
        have := ht (g.symm ⟨y, hy⟩)
        simpa using this
      · have := mset_ncard (i, j, num ν)
        rw [← h] at this; omega
    · obtain ⟨ν, rfl⟩ : ∃ ν, num ν = m := ⟨num m, num_num m⟩
      obtain ⟨c, c0, hc⟩ := edge i j ν F hs
      refine ⟨fun t => (c • ev (kC i ν) (tt ν + sft (t (i, j)).1 (t (i, j)).2 ν) (lC j ν)) ᵥ* Sc, fun k => ?_, ?_, ?_, fun h => absurd h rg, fun i' j' ν' h => ?_⟩
      · exact Nrm.an_dot (w := fun _ m => Sc m k) (fun m => analyticAt_const.mul (an_ev (analyticAt_const.add (an_sft (an_fst (i, j)) (an_snd (i, j)) rfl rfl ν)) _ _ m)) fun _ => analyticAt_const
      · show (c • ev _ (tt ν + sft 0 0 ν) _) ᵥ* Sc = _
        rw [sft_zero, add_zero, hc]
      · have h9 : ∀ᶠ t : Fin a × Fin b → ℂ × ℂ in 𝓝 0, 9 - 4 * (t (i, j)).1 ≠ 0 :=
          ((analyticAt_const (v := (9 : ℂ))).sub ((analyticAt_const (v := (4 : ℂ))).mul (an_fst (i, j)))).continuousAt.eventually_ne (by
            show (9 : ℂ) - 4 * 0 ≠ 0
            norm_num)
        filter_upwards [h9] with t ht hq y hy
        obtain ⟨w, rfl⟩ := σ.surjective y
        have hw : w ∈ five i j ν := by rw [← mset_five, ← hs]; exact (mem F w).1 hy
        rw [pair, smul_dotProduct, edge_c t i j ν ht (hq _) w hw, smul_zero, mul_zero]
      · rw [hs] at h
        have h := mset_inj h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, h'⟩ := h
        have h' : ν = ν' := by rw [← num_num ν, h', num_num]
        subst h'
        exact ⟨c, c0, fun _ => rfl⟩
  choose Af k1 k2 k3 k4 k5 using key
  -- the normalization
  obtain ⟨X', A', c, d, aX', aA', X0', A0', nrm⟩ := Nrm.normalize (cx P) af X (fun t F => Af (e.symm F) t) aX (fun F k => k1 _ k) X0
    (funext fun F => by show Af (e.symm F) 0 = _; rw [k2, e.apply_symm_apply]) B (det_basis hN.indep) hN.tree
    (fun u w h => by
      obtain ⟨i, F, h1 | h1, -⟩ := hN.edge u w h
      exacts [Or.inl ⟨i, F, h1⟩, Or.inr ⟨i, F, h1⟩])
    (fun i F h => by
      obtain ⟨i', F', h1 | h1, h2⟩ := hN.edge _ _ h
      · rw [Sum.inl.injEq, Sum.inr.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        exact fun h0 => h2 ((nz _ _).1 h0)
      · exact absurd h1.1 (by simp))
  let Ψ : (Fin a × Fin b → ℂ × ℂ) → Vars P → ℂ := fun t => PT4FlagC.pt (X' t) (A' t)
  have Ψ0 : Ψ 0 = toC (base P β α) := by
    rw [PL.F2.toC_base]
    show PT4FlagC.pt (X' 0) (A' 0) = _
    rw [X0', A0']
  -- the cross ratios
  let κ := Fin a × Fin b × Bool
  let μ : Bool → Fin 7 := fun c => cond c 0 2
  let pk' : κ → ℕ := fun k => pk (k.1, k.2.1, num (μ k.2.2))
  let y1 : κ → Nms a b := fun k => .inl ((pk' k - 1 : ℕ) : ZMod _)
  let y2 : κ → Nms a b := fun k => .inl ((pk' k + 1 : ℕ) : ZMod _)
  have hk : ∀ k, 1 ≤ pk' k ∧ pk' k + 2 < nn (17 * a + 1) ∅ := fun k => by
    obtain ⟨-, -, b1, -⟩ := tabB (num (μ k.2.2))
    have := k.1.isLt
    rw [nA_eq]; simp only [pk', pk]; omega
  have nW : ∀ t, (.inl t : Nms a b) ∉ Wset a b := by rintro t ⟨g, h⟩; cases h
  choose x o c1 c2 using fun k : κ => avoid_pair (a := a) (b := b) ((pk' k - 1 : ℕ) : ZMod _) ((pk' k + 1 : ℕ) : ZMod _)
  let F : κ → PT4Fin.Fct P := fun k => e ⟨mset (k.1, k.2.1, num (μ k.2.2)), mset_facet _⟩
  let G : κ → PT4Fin.Fct P := fun k => e ⟨cset (x k), cset_facet (x k) (o k)⟩
  let g1 : κ → ℂ := fun k => af (G k) ⬝ᵥ cx P (σ (y1 k))
  let g2 : κ → ℂ := fun k => af (G k) ⬝ᵥ cx P (σ (y2 k))
  have g10 : ∀ k, g1 k ≠ 0 := fun k h => c1 k ((mem _ _).1 ((nz _ _).1 h))
  have g20 : ∀ k, g2 k ≠ 0 := fun k h => c2 k ((mem _ _).1 ((nz _ _).1 h))
  let rat : κ → (Vars P → ℂ) → ℂ := fun k z => pz z (F k) (σ (y1 k)) * pz z (G k) (σ (y2 k)) / (pz z (F k) (σ (y2 k)) * pz z (G k) (σ (y1 k)))
  let Q : κ → ℂ := fun k => ((l (σ (y1 k)) : ℂ)⁻¹ * g2 k) / ((l (σ (y2 k)) : ℂ)⁻¹ * g1 k)
  have Q0 : ∀ k, Q k ≠ 0 := fun k => div_ne_zero (mul_ne_zero (inv_ne_zero (l0 _)) (g20 k)) (mul_ne_zero (inv_ne_zero (l0 _)) (g10 k))
  let T' : κ → (Fin a × Fin b → ℂ × ℂ) → ℂ := fun k t => tt (μ k.2.2) + sft (t (k.1, k.2.1)).1 (t (k.1, k.2.1)).2 (μ k.2.2)
  have T0 : ∀ k, T' k 0 = tt (μ k.2.2) := fun k => by show (tt _ : ℂ) + sft 0 0 _ = _; rw [sft_zero, add_zero]
  have num1 : ∀ c, (tt (μ c) : ℂ) ≠ 0 ∧ (1 : ℂ) - tt (μ c) ≠ 0 := by
    intro c
    cases c
    · have h1 : tt (μ false) = 2 / 5 := by simp [μ, tt, nt]; norm_num
      rw [h1]; constructor <;> norm_num
    · have h1 : tt (μ true) = 1 / 10 := by simp [μ, tt, nt]; norm_num
      rw [h1]; constructor <;> norm_num
  have aT : ∀ k, AnalyticAt ℂ (T' k) 0 := fun k => analyticAt_const.add (an_sft (an_fst _) (an_snd _) rfl rfl _)
  have e0 : ∀ᶠ t in 𝓝 0, ∀ k, T' k t ≠ 0 ∧ 1 - T' k t ≠ 0 := eventually_all.2 fun k =>
    ((aT k).continuousAt.eventually_ne (by rw [T0]; exact (num1 _).1)).and
      ((analyticAt_const.sub (aT k)).continuousAt.eventually_ne (by show 1 - T' k 0 ≠ 0; rw [T0]; exact (num1 _).2))
  have fcc : ∀ (e : Fin 5 → ℝ) (x z : ℝ), fc (cst e) x z = ((fn e x z : ℝ) : ℂ) := fun e x z => by simp only [fc, fn, cst]; push_cast; ring
  have two : ∀ k, ∃ c0 : ℂ, c0 ≠ 0 ∧ ∀ t, Af (e.symm (F k)) t ⬝ᵥ X t (σ (y1 k)) = (l (σ (y1 k)) : ℂ)⁻¹ * (c0 * (2 * T' k t)) ∧
      Af (e.symm (F k)) t ⬝ᵥ X t (σ (y2 k)) = (l (σ (y2 k)) : ℂ)⁻¹ * (c0 * (2 * (1 - T' k t))) := by
    intro k
    obtain ⟨c0, h0, h1⟩ := k5 ⟨mset (k.1, k.2.1, num (μ k.2.2)), mset_facet _⟩ k.1 k.2.1 (μ k.2.2) rfl
    have hk1 := hk k
    have ek : ((kC k.1 (μ k.2.2) : ℤ) : ℂ) = ((pk' k : ℕ) : ℝ) := by
      obtain ⟨n1, -⟩ := tab_num (μ k.2.2)
      have : kC k.1 (μ k.2.2) = (pk' k : ℕ) := by simp only [kC, pk', pk, n1]; push_cast; ring
      rw [this]; push_cast; rfl
    have w1 : V (y1 k) = ![((pk' k - 1 : ℕ) : ℝ) * (((pk' k - 1 : ℕ) : ℝ) + 1), -(2 * ((pk' k - 1 : ℕ) : ℝ) + 1), 1, 0, 0] := vecV (by omega)
    have w2 : V (y2 k) = ![((pk' k + 1 : ℕ) : ℝ) * (((pk' k + 1 : ℕ) : ℝ) + 1), -(2 * ((pk' k + 1 : ℕ) : ℝ) + 1), 1, 0, 0] := vecV (by omega)
    have el : ((lC k.2.1 (μ k.2.2) : ℤ) : ℂ) = ((lC k.2.1 (μ k.2.2) : ℝ) : ℂ) := by push_cast; rfl
    have ek1 : (((pk' k : ℕ) : ℝ) : ℂ) + 1 = (((pk' k : ℕ) : ℝ) + 1 : ℝ) := by push_cast; rfl
    refine ⟨c0, h0, fun t => ?_⟩
    have ha : Af (e.symm (F k)) t = (c0 • ev (kC k.1 (μ k.2.2)) (T' k t) (lC k.2.1 (μ k.2.2))) ᵥ* Sc := by rw [show e.symm (F k) = _ from e.symm_apply_apply _]; exact h1 t
    rw [ha, pair, pair, Ec_off t (nW _), Ec_off t (nW _), smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul, ev_dot, ev_dot, ek, el, ek1, fcc, fcc, fcc, fcc]
    have v1 : fn (V (y1 k)) ((pk' k : ℕ) : ℝ) (lC k.2.1 (μ k.2.2)) = 0 := by
      rw [w1, Nat.cast_sub hk1.1]; simp only [fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
    have v2 : fn (V (y1 k)) (((pk' k : ℕ) : ℝ) + 1) (lC k.2.1 (μ k.2.2)) = 2 := by
      rw [w1, Nat.cast_sub hk1.1]; simp only [fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
    have v3 : fn (V (y2 k)) ((pk' k : ℕ) : ℝ) (lC k.2.1 (μ k.2.2)) = 2 := by
      rw [w2]; simp only [fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
    have v4 : fn (V (y2 k)) (((pk' k : ℕ) : ℝ) + 1) (lC k.2.1 (μ k.2.2)) = 0 := by
      rw [w2]; simp only [fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring
    constructor
    · rw [show fn (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) (y1 k)) _ _ = _ from v1, show fn (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) (y1 k)) _ _ = _ from v2]
      push_cast; ring
    · rw [show fn (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) (y2 k)) _ _ = _ from v3, show fn (vec (17 * a + 1) (14 * b + 1) ∅ (gad a b) (y2 k)) _ _ = _ from v4]
      push_cast; ring
  have R1 : ∀ᶠ t in 𝓝 0, ∀ k, rat k (Ψ t) = Q k * (T' k t / (1 - T' k t)) ∧ 1 - T' k t ≠ 0 := by
    filter_upwards [nrm, e0] with t ⟨h1, h2, h3, _, _⟩ h4 k
    refine ⟨?_, (h4 k).2⟩
    obtain ⟨c0, c00, hc⟩ := two k
    have p1 : pz (Ψ t) (F k) (σ (y1 k)) = d (F k) t * c (σ (y1 k)) t * ((l (σ (y1 k)) : ℂ)⁻¹ * (c0 * (2 * T' k t))) := (h3 _ _).trans (by rw [(hc t).1])
    have p2 : pz (Ψ t) (F k) (σ (y2 k)) = d (F k) t * c (σ (y2 k)) t * ((l (σ (y2 k)) : ℂ)⁻¹ * (c0 * (2 * (1 - T' k t)))) := (h3 _ _).trans (by rw [(hc t).2])
    have gg : Af (e.symm (G k)) t = af (G k) := by
      rw [show e.symm (G k) = _ from e.symm_apply_apply _]
      exact k4 ⟨cset (x k), cset_facet (x k) (o k)⟩ (cset_rig (x k)) t
    have p3 : pz (Ψ t) (G k) (σ (y1 k)) = d (G k) t * c (σ (y1 k)) t * g1 k := (h3 _ _).trans (by rw [gg, Xoff t _ (nW _)])
    have p4 : pz (Ψ t) (G k) (σ (y2 k)) = d (G k) t * c (σ (y2 k)) t * g2 k := (h3 _ _).trans (by rw [gg, Xoff t _ (nW _)])
    have q1 := h1 (σ (y1 k)); have q2 := h1 (σ (y2 k)); have q3 := h2 (F k); have q4 := h2 (G k)
    have q5 := l0 (σ (y1 k)); have q6 := l0 (σ (y2 k)); have q7 := (h4 k).2; have q8 := g10 k
    show pz (Ψ t) (F k) (σ (y1 k)) * pz (Ψ t) (G k) (σ (y2 k)) / (pz (Ψ t) (F k) (σ (y2 k)) * pz (Ψ t) (G k) (σ (y1 k))) = ((l (σ (y1 k)) : ℂ)⁻¹ * g2 k) / ((l (σ (y2 k)) : ℂ)⁻¹ * g1 k) * _
    rw [p1, p2, p3, p4]
    generalize 1 - T' k t = D at q7 ⊢
    field_simp
  have R0 : ∀ k, rat k (toC (base P β α)) = Q k * ((tt (μ k.2.2) : ℂ) / (1 - tt (μ k.2.2))) := fun k => by
    have := (R1.self_of_nhds k).1
    rwa [Ψ0, T0] at this
  let L1 : κ → (Vars P → ℂ) → ℂ := fun k z => (tt (μ k.2.2) : ℂ) / (1 - tt (μ k.2.2)) * (rat k z / rat k (toC (base P β α))) /
    (1 + (tt (μ k.2.2) : ℂ) / (1 - tt (μ k.2.2)) * (rat k z / rat k (toC (base P β α)))) - tt (μ k.2.2)
  have R2 : ∀ᶠ t in 𝓝 0, ∀ k, L1 k (Ψ t) = sft (t (k.1, k.2.1)).1 (t (k.1, k.2.1)).2 (μ k.2.2) := by
    filter_upwards [R1] with t h k
    show _ / _ * (rat k (Ψ t) / _) / _ - _ = _
    rw [(h k).1, R0, scal (Q0 k) (num1 _).1 (num1 _).2 (h k).2]
    show (tt (μ k.2.2) : ℂ) + _ - _ = _
    ring
  have pb : ∀ F y, pz (toC (base P β α)) F y = af F ⬝ᵥ cx P y := fun F y => by rw [PL.F2.toC_base]; rfl
  have n1 : ∀ k, y2 k ∉ mset (k.1, k.2.1, num (μ k.2.2)) := fun k h => by
    have h : ((pk' k + 1 : ℕ) : ZMod (nn (17 * a + 1) ∅)).val = pk' k := h
    have := hk k
    rw [ZMod.val_natCast_of_lt (by omega)] at h; omega
  have aL : ∀ k, AnalyticAt ℂ (L1 k) (toC (base P β α)) := by
    intro k
    have ar : AnalyticAt ℂ (rat k) (toC (base P β α)) := ((an_pz _ _ _).mul (an_pz _ _ _)).div ((an_pz _ _ _).mul (an_pz _ _ _)) (by
      show pz _ _ _ * pz _ _ _ ≠ 0
      rw [pb, pb]; exact mul_ne_zero (fun h => n1 k ((mem _ _).1 ((nz _ _).1 h))) (g10 k))
    have r0 : rat k (toC (base P β α)) ≠ 0 := by rw [R0]; exact mul_ne_zero (Q0 k) (div_ne_zero (num1 _).1 (num1 _).2)
    have as : AnalyticAt ℂ (fun z => (tt (μ k.2.2) : ℂ) / (1 - tt (μ k.2.2)) * (rat k z / rat k (toC (base P β α)))) (toC (base P β α)) :=
      analyticAt_const.mul (ar.div analyticAt_const r0)
    refine (as.div (analyticAt_const.add as) ?_).sub analyticAt_const
    show (1 : ℂ) + (tt (μ k.2.2) : ℂ) / (1 - tt (μ k.2.2)) * (rat k (toC (base P β α)) / rat k (toC (base P β α))) ≠ 0
    rw [div_self r0, mul_one]
    intro h
    have h1 := (num1 k.2.2).2
    have : (1 - (tt (μ k.2.2) : ℂ)) + tt (μ k.2.2) = 0 := by
      have := congrArg (· * (1 - (tt (μ k.2.2) : ℂ))) h
      simp only [add_mul, zero_mul, div_mul_cancel₀ _ h1, one_mul] at this
      exact this
    exact one_ne_zero (α := ℂ) (by linear_combination this)
  refine ⟨Ψ, fun z c => (L1 (c.1, c.2, true) z, L1 (c.1, c.2, false) z), ?_, ?_, Ψ0, ?_, ?_⟩
  · refine analyticAt_pi_iff.2 ?_
    rintro ⟨i | F, k⟩
    · exact aX' i k
    · exact aA' F k
  · exact analyticAt_pi_iff.2 fun c => (aL _).prod (aL _)
  · filter_upwards [R2] with t h
    funext c
    exact Prod.ext (h (c.1, c.2, true)) (h (c.1, c.2, false))
  · filter_upwards [nrm, eventually_all.2 k3] with t ⟨h1, h2, h3, h4, h5⟩ h6 hq
    refine sys_norm (X' t) (A' t) (fun F y hy => ?_) h4 h5
    rw [h3]
    have := h6 (e.symm F) hq y (by rw [e.apply_symm_apply]; exact hy)
    show _ * (Af (e.symm F) t ⬝ᵥ X t y) = 0
    rw [this, mul_zero]

end special

end

end UniquePolytopes.Strength

#print axioms UniquePolytopes.Strength.nodes
