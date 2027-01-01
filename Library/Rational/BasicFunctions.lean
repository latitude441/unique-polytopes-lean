/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Rational.Coordinates

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Rational.BasicFunctions

The basic functions: an admissible set gives the dual data for the selected forms alone, and their number is `m + n + 10 + |O|`.

CREDIT. The integer grid, the quadratic functions with a centre, the five special functions and the main steps of the reconstruction are due to A. S. Ziegler,
*Infinitely many projectively unique polytopes in every dimension at least four*, preprint, version 1, 27 December 2026, doi:10.5281/zenodo.25697872, Sections 2 and 3.
There the points of the grid are the vertices. Here, as in Section 14 of the paper, the functions are the vertices and the points of the grid are linear forms.
-/

namespace RatPU

theorem yS (y : Fin 5 → ℝ) (s : ℤ × ℤ) :
    y ⬝ᵥ toR (site s) = y 0 + y 1 * s.1 + y 2 * (s.1 : ℝ) ^ 2 + y 3 * s.2 + y 4 * (s.2 : ℝ) ^ 2 := by
  simp [dotProduct, Fin.sum_univ_five, site, toR]
theorem yUm (y : Fin 5 → ℝ) : y ⬝ᵥ toR Um = -y 1 + y 2 := by simp [dotProduct, Fin.sum_univ_five, Um, toR]
theorem yUp (m : ℤ) (y : Fin 5 → ℝ) : y ⬝ᵥ toR (Up m) = y 1 + y 2 * (2 * m + 1) := by
  simp [dotProduct, Fin.sum_univ_five, Up, toR]
theorem yVm (y : Fin 5 → ℝ) : y ⬝ᵥ toR Vm = -y 3 + y 4 := by simp [dotProduct, Fin.sum_univ_five, Vm, toR]
theorem yVp (n : ℤ) (y : Fin 5 → ℝ) : y ⬝ᵥ toR (Vp n) = y 3 + y 4 * (2 * n + 1) := by
  simp [dotProduct, Fin.sum_univ_five, Vp, toR]

theorem ht_site (s : ℤ × ℤ) : ht ⬝ᵥ site s = 1 := by simp [dotProduct, Fin.sum_univ_five, ht, site]
theorem ht_Um : ht ⬝ᵥ Um = 0 := by decide
theorem ht_Vm : ht ⬝ᵥ Vm = 0 := by decide
theorem ht_Up (m : ℤ) : ht ⬝ᵥ Up m = 0 := by simp [dotProduct, Fin.sum_univ_five, ht, Up]
theorem ht_Vp (n : ℤ) : ht ⬝ᵥ Vp n = 0 := by simp [dotProduct, Fin.sum_univ_five, ht, Vp]

/-! ### Membership in the point set -/
theorem mS {m n : ℤ} {S : Set (ℤ × ℤ)} {s : ℤ × ℤ} (h : s ∈ S) : site s ∈ pts m n S := Or.inl ⟨s, h, rfl⟩
theorem mUm {m n : ℤ} {S : Set (ℤ × ℤ)} : Um ∈ pts m n S := Or.inr (by simp)
theorem mUp {m n : ℤ} {S : Set (ℤ × ℤ)} : Up m ∈ pts m n S := Or.inr (by simp)
theorem mVm {m n : ℤ} {S : Set (ℤ × ℤ)} : Vm ∈ pts m n S := Or.inr (by simp)
theorem mVp {m n : ℤ} {S : Set (ℤ × ℤ)} : Vp n ∈ pts m n S := Or.inr (by simp)

theorem pts_all {m n : ℤ} {S : Set (ℤ × ℤ)} {P : Z5 → Prop} (h : ∀ s ∈ S, P (site s)) (h1 : P Um) (h2 : P (Up m)) (h3 : P Vm)
    (h4 : P (Vp n)) : ∀ x ∈ pts m n S, P x := by
  rintro x (⟨s, hs, rfl⟩ | hx)
  · exact h s hs
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption

/-! ### Rank four -/

/-- a form in the coordinates `X = 2x - a`, `Z = 2z - b` -/
theorem cen (y : Fin 5 → ℝ) (a b : ℤ) (s : ℤ × ℤ) (h : y ⬝ᵥ toR (site s) = 0) (X Z : ℤ) (hX : 2 * s.1 - a = X) (hZ : 2 * s.2 - b = Z) :
    y 2 * (X : ℝ) ^ 2 + 2 * (y 1 + a * y 2) * X + y 4 * (Z : ℝ) ^ 2 + 2 * (y 3 + b * y 4) * Z +
      (4 * y 0 + 2 * a * y 1 + a ^ 2 * y 2 + 2 * b * y 3 + b ^ 2 * y 4) = 0 := by
  subst hX hZ
  rw [yS] at h
  push_cast
  linear_combination 4 * h

theorem mixed_of (y : Fin 5 → ℝ) (a b A B L : ℤ) (hA : A ≠ 0) (h1 : y 1 + a * y 2 = 0) (h2 : y 3 + b * y 4 = 0)
    (h3 : B * y 2 = A * y 4) (h4 : (4 * y 0 + 2 * a * y 1 + a ^ 2 * y 2 + 2 * b * y 3 + b ^ 2 * y 4) * A = -L * y 2) :
    ∃ c : ℝ, y = c • toR (mixed a b A B L) := by
  have hA' : (A : ℝ) ≠ 0 := by exact_mod_cast hA
  refine ⟨y 2 / (4 * A), ?_⟩
  funext i
  fin_cases i <;> simp [toR, mixed] <;> field_simp
  · linear_combination h4 - 2 * a * A * h1 - 2 * b * A * h2 - b ^ 2 * h3
  · linear_combination h1
  · linear_combination A * h2 + b * h3
  · linear_combination -h3

theorem three_cen {S : Set (ℤ × ℤ)} {a b u v : ℤ} (h : Three S a b u v) (hu : u ≠ 0) (hv : v ≠ 0) (p q β δ E : ℝ)
    (hz : ∀ σ τ : ℤ, (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) → ((a + σ * u) / 2, (b + τ * v) / 2) ∈ S →
      p * (u : ℝ) ^ 2 + β * (σ * u) + q * (v : ℝ) ^ 2 + δ * (τ * v) + E = 0) :
    β = 0 ∧ δ = 0 ∧ p * (u : ℝ) ^ 2 + q * (v : ℝ) ^ 2 + E = 0 := by
  have hu' : (u : ℝ) ≠ 0 := by exact_mod_cast hu
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  suffices β * u = 0 ∧ δ * v = 0 ∧ p * (u : ℝ) ^ 2 + q * (v : ℝ) ^ 2 + E = 0 from
    ⟨(mul_eq_zero.1 this.1).resolve_right hu', (mul_eq_zero.1 this.2.1).resolve_right hv', this.2.2⟩
  obtain ⟨σ, τ, hσ, hτ, H⟩ := h
  have P : ∀ σ' τ' : ℤ, (σ' = 1 ∨ σ' = -1) → (τ' = 1 ∨ τ' = -1) → (σ', τ') ≠ (σ, τ) → _ :=
    fun σ' τ' h1 h2 h3 => hz σ' τ' h1 h2 (H σ' τ' h1 h2 h3)
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
  · have e1 := P 1 (-1) (by decide) (by decide) (by decide)
    have e2 := P (-1) 1 (by decide) (by decide) (by decide)
    have e3 := P (-1) (-1) (by decide) (by decide) (by decide)
    push_cast at e1 e2 e3
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · have e1 := P 1 1 (by decide) (by decide) (by decide)
    have e2 := P (-1) 1 (by decide) (by decide) (by decide)
    have e3 := P (-1) (-1) (by decide) (by decide) (by decide)
    push_cast at e1 e2 e3
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · have e1 := P 1 1 (by decide) (by decide) (by decide)
    have e2 := P 1 (-1) (by decide) (by decide) (by decide)
    have e3 := P (-1) (-1) (by decide) (by decide) (by decide)
    push_cast at e1 e2 e3
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · have e1 := P 1 1 (by decide) (by decide) (by decide)
    have e2 := P 1 (-1) (by decide) (by decide) (by decide)
    have e3 := P (-1) 1 (by decide) (by decide) (by decide)
    push_cast at e1 e2 e3
    refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem rank_ord {m n : ℤ} {O : Finset (ℤ × ℤ)} {S : Set (ℤ × ℤ)} (h : Adm m n O S) {c : ℤ × ℤ} (hc : c ∈ O) (y : Fin 5 → ℝ)
    (hy : ∀ x ∈ pts m n S, ord c ⬝ᵥ x = 0 → y ⬝ᵥ toR x = 0) : ∃ t : ℝ, y = t • toR (ord c) := by
  have r1 : 0 < rr c.1 := by unfold rr; omega
  have r2 : 0 < rr c.2 := by unfold rr; omega
  obtain ⟨b1, d1, e1⟩ := three_cen (h.rect1 c hc) (by omega) (by omega) (y 2) (y 4) (2 * (y 1 + c.1 * y 2)) (2 * (y 3 + c.2 * y 4))
    (4 * y 0 + 2 * c.1 * y 1 + c.1 ^ 2 * y 2 + 2 * c.2 * y 3 + c.2 ^ 2 * y 4) (fun σ τ hσ hτ hs => by
      have k1 := half c.1 σ 0 hσ (Or.inl rfl)
      rw [add_zero] at k1
      have := cen y c.1 c.2 _ (hy _ (mS hs) (ord_zero1 c σ τ hσ hτ)) _ _ k1 (half c.2 τ 2 hτ (Or.inr rfl))
      have q1 : (σ : ℝ) ^ 2 = 1 := by exact_mod_cast sq_sign hσ
      have q2 : (τ : ℝ) ^ 2 = 1 := by exact_mod_cast sq_sign hτ
      push_cast at this ⊢
      linear_combination this - y 2 * (rr c.1 : ℝ) ^ 2 * q1 - y 4 * ((rr c.2 : ℝ) + 2) ^ 2 * q2)
  obtain ⟨-, -, e2⟩ := three_cen (h.rect2 c hc) (by omega) (by omega) (y 2) (y 4) (2 * (y 1 + c.1 * y 2)) (2 * (y 3 + c.2 * y 4))
    (4 * y 0 + 2 * c.1 * y 1 + c.1 ^ 2 * y 2 + 2 * c.2 * y 3 + c.2 ^ 2 * y 4) (fun σ τ hσ hτ hs => by
      have k1 := half c.2 τ 0 hτ (Or.inl rfl)
      rw [add_zero] at k1
      have := cen y c.1 c.2 _ (hy _ (mS hs) (ord_zero2 c σ τ hσ hτ)) _ _ (half c.1 σ 2 hσ (Or.inr rfl)) k1
      have q1 : (σ : ℝ) ^ 2 = 1 := by exact_mod_cast sq_sign hσ
      have q2 : (τ : ℝ) ^ 2 = 1 := by exact_mod_cast sq_sign hτ
      push_cast at this ⊢
      linear_combination this - y 2 * ((rr c.1 : ℝ) + 2) ^ 2 * q1 - y 4 * (rr c.2 : ℝ) ^ 2 * q2)
  push_cast at e1 e2
  have e3 : (dl c.1 : ℝ) * y 2 = dl c.2 * y 4 := by unfold dl; push_cast; linear_combination e2 - e1
  refine mixed_of y _ _ _ _ _ (dl_pos _).ne' (by linarith) (by linarith) e3 ?_
  have hd : (dl c.2 : ℝ) = ((rr c.2 : ℝ) + 2) ^ 2 - (rr c.2 : ℝ) ^ 2 := by unfold dl; push_cast; ring
  push_cast
  linear_combination (dl c.2 : ℝ) * e1 + ((rr c.2 : ℝ) + 2) ^ 2 * e3 + (dl c.1 : ℝ) * y 2 * hd

/-- the core of the rank of `H_s` and `K_s`: a quadratic `y0 + y1 x + y2 x²` -/
theorem quad_rank {m s : ℤ} (hm : 11 ≤ m) (h1 : -1 ≤ s) (h2 : s ≤ m) (y0 y1 y2 : ℝ)
    (hs : ∀ x, 0 ≤ x → x ≤ m → (x = s ∨ x = s + 1) → y0 + y1 * x + y2 * (x : ℝ) ^ 2 = 0)
    (hl : s = -1 → -y1 + y2 = 0) (hr : s = m → y1 + y2 * (2 * m + 1) = 0) : y1 = -(2 * s + 1) * y2 ∧ y0 = s * (s + 1) * y2 := by
  rcases eq_or_lt_of_le h1 with h1 | h1
  · subst h1
    have a := hs 0 (by omega) (by omega) (by omega)
    have b := hl rfl
    push_cast at a ⊢
    constructor <;> linarith
  · have a := hs s (by omega) h2 (Or.inl rfl)
    have b : y1 = -(2 * s + 1) * y2 := by
      rcases eq_or_lt_of_le h2 with rfl | h2
      · linarith [hr rfl]
      · have b := hs (s + 1) (by omega) (by omega) (Or.inr rfl)
        push_cast at b
        linear_combination b - a
    exact ⟨b, by rw [b] at a; linear_combination a⟩

theorem rank_Hf {m n : ℤ} {O : Finset (ℤ × ℤ)} {S : Set (ℤ × ℤ)} (h : Adm m n O S) {s : ℤ} (h1 : -1 ≤ s) (h2 : s ≤ m) (y : Fin 5 → ℝ)
    (hy : ∀ x ∈ pts m n S, Hf s ⬝ᵥ x = 0 → y ⬝ᵥ toR x = 0) : ∃ t : ℝ, y = t • toR (Hf s) := by
  have a := hy _ mVm (Hf_Vm s)
  have b := hy _ mVp (Hf_Vp n s)
  rw [yVm] at a; rw [yVp] at b
  have hn : (11 : ℝ) ≤ n := by exact_mod_cast h.hn
  have y4 : y 4 = 0 := by
    have : y 4 * (2 * n + 2) = 0 := by linear_combination a + b
    exact (mul_eq_zero.1 this).resolve_right (by positivity)
  have y3 : y 3 = 0 := by linarith
  obtain ⟨e1, e0⟩ := quad_rank h.hm h1 h2 (y 0) (y 1) (y 2) (fun x u v w => by
      obtain ⟨z, hz⟩ := h.col x u v
      have := hy _ (mS hz) (by rw [Hf_site]; rcases w with rfl | rfl <;> simp)
      rw [yS, y3, y4] at this; linarith)
    (fun e => by have := hy _ mUm (by rw [Hf_Um]; omega); rwa [yUm] at this)
    (fun e => by have := hy _ mUp (by rw [Hf_Up]; omega); rwa [yUp] at this)
  refine ⟨y 2, ?_⟩
  funext i
  fin_cases i <;> simp [toR, Hf]
  · linarith
  · linarith
  · exact y3
  · exact y4

theorem rank_Kf {m n : ℤ} {O : Finset (ℤ × ℤ)} {S : Set (ℤ × ℤ)} (h : Adm m n O S) {s : ℤ} (h1 : -1 ≤ s) (h2 : s ≤ n) (y : Fin 5 → ℝ)
    (hy : ∀ x ∈ pts m n S, Kf s ⬝ᵥ x = 0 → y ⬝ᵥ toR x = 0) : ∃ t : ℝ, y = t • toR (Kf s) := by
  have a := hy _ mUm (Kf_Um s)
  have b := hy _ mUp (Kf_Up m s)
  rw [yUm] at a; rw [yUp] at b
  have hn : (11 : ℝ) ≤ m := by exact_mod_cast h.hm
  have y4 : y 2 = 0 := by
    have : y 2 * (2 * m + 2) = 0 := by linear_combination a + b
    exact (mul_eq_zero.1 this).resolve_right (by positivity)
  have y3 : y 1 = 0 := by linarith
  obtain ⟨e1, e0⟩ := quad_rank h.hn h1 h2 (y 0) (y 3) (y 4) (fun x u v w => by
      obtain ⟨z, hz⟩ := h.row x u v
      have := hy _ (mS hz) (by rw [Kf_site]; rcases w with rfl | rfl <;> simp)
      rw [yS, y3, y4] at this; linarith)
    (fun e => by have := hy _ mVm (by rw [Kf_Vm]; omega); rwa [yVm] at this)
    (fun e => by have := hy _ mVp (by rw [Kf_Vp]; omega); rwa [yVp] at this)
  refine ⟨y 4, ?_⟩
  funext i
  fin_cases i <;> simp [toR, Kf]
  · linarith
  · exact y3
  · exact y4
  · linarith

theorem rank_ht {m n : ℤ} {O : Finset (ℤ × ℤ)} {S : Set (ℤ × ℤ)} (h : Adm m n O S) (y : Fin 5 → ℝ)
    (hy : ∀ x ∈ pts m n S, ht ⬝ᵥ x = 0 → y ⬝ᵥ toR x = 0) : ∃ t : ℝ, y = t • toR ht := by
  have a := hy _ mUm ht_Um
  have b := hy _ mUp (ht_Up m)
  have c := hy _ mVm ht_Vm
  have d := hy _ mVp (ht_Vp n)
  rw [yUm] at a; rw [yUp] at b; rw [yVm] at c; rw [yVp] at d
  have hm : (11 : ℝ) ≤ m := by exact_mod_cast h.hm
  have hn : (11 : ℝ) ≤ n := by exact_mod_cast h.hn
  have y2 : y 2 = 0 := by
    have : y 2 * (2 * m + 2) = 0 := by linear_combination a + b
    exact (mul_eq_zero.1 this).resolve_right (by positivity)
  have y4 : y 4 = 0 := by
    have : y 4 * (2 * n + 2) = 0 := by linear_combination c + d
    exact (mul_eq_zero.1 this).resolve_right (by positivity)
  refine ⟨y 0, ?_⟩
  funext i
  fin_cases i <;> simp [toR, ht] <;> linarith

theorem rank_spec {m n : ℤ} {O : Finset (ℤ × ℤ)} {S : Set (ℤ × ℤ)} (h : Adm m n O S) {f : Z5} (hf : f ∈ spec m n) (y : Fin 5 → ℝ)
    (hy : ∀ x ∈ pts m n S, f ⬝ᵥ x = 0 → y ⬝ᵥ toR x = 0) : ∃ t : ℝ, y = t • toR f := by
  have rq : ∀ s ∈ req m n, s ∈ S := h.sp
  simp only [req, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at rq
  obtain ⟨x0, x1, x2, x3, w0, w1, w2, w3, y0, y1, y2, y3, v0, v1, v2, v3, z0, z1, z2, z3⟩ := rq
  simp only [spec, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · have e0 := cen y 1 (-1) _ (hy _ (mS x0) (by unfold X1; rw [ev_mixed]; norm_num)) (-1) 11 (by norm_num) (by norm_num)
    have e1 := cen y 1 (-1) _ (hy _ (mS x1) (by unfold X1; rw [ev_mixed]; norm_num)) 1 11 (by norm_num) (by norm_num)
    have e2 := cen y 1 (-1) _ (hy _ (mS x2) (by unfold X1; rw [ev_mixed]; norm_num)) 3 9 (by norm_num) (by norm_num)
    have e3 := cen y 1 (-1) _ (hy _ (mS x3) (by unfold X1; rw [ev_mixed]; norm_num)) 5 1 (by norm_num) (by norm_num)
    push_cast at e0 e1 e2 e3
    refine mixed_of y _ _ _ _ _ (by norm_num) ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
  · have e0 := cen y (2 * m - 2) (-1) _ (hy _ (mS w0) (by unfold X2; rw [ev_mixed]; ring)) 2 11 (by ring) (by norm_num)
    have e1 := cen y (2 * m - 2) (-1) _ (hy _ (mS w1) (by unfold X2; rw [ev_mixed]; ring)) (-2) 11 (by ring) (by norm_num)
    have e2 := cen y (2 * m - 2) (-1) _ (hy _ (mS w2) (by unfold X2; rw [ev_mixed]; ring)) (-6) 9 (by ring) (by norm_num)
    have e3 := cen y (2 * m - 2) (-1) _ (hy _ (mS w3) (by unfold X2; rw [ev_mixed]; ring)) (-10) 1 (by ring) (by norm_num)
    generalize hE : (4 * y 0 + 2 * ((2 * m - 2 : ℤ) : ℝ) * y 1 + ((2 * m - 2 : ℤ) : ℝ) ^ 2 * y 2 + 2 * ((-1 : ℤ) : ℝ) * y 3 +
      ((-1 : ℤ) : ℝ) ^ 2 * y 4) = E at e0 e1 e2 e3
    generalize hb : y 1 + ((2 * m - 2 : ℤ) : ℝ) * y 2 = β at e0 e1 e2 e3
    norm_num at e0 e1 e2 e3
    refine mixed_of y _ _ _ _ _ (by norm_num) ?_ ?_ ?_ ?_
    · rw [hb]; linarith
    · push_cast; linarith
    · push_cast; linarith
    · rw [hE]; push_cast; linarith
  · have e0 := cen y (-1) 17 _ (hy _ (mS y0) (by unfold Y1; rw [ev_mixed]; norm_num)) 11 (-1) (by norm_num) (by norm_num)
    have e1 := cen y (-1) 17 _ (hy _ (mS y1) (by unfold Y1; rw [ev_mixed]; norm_num)) 11 1 (by norm_num) (by norm_num)
    have e2 := cen y (-1) 17 _ (hy _ (mS y2) (by unfold Y1; rw [ev_mixed]; norm_num)) 9 3 (by norm_num) (by norm_num)
    have e3 := cen y (-1) 17 _ (hy _ (mS y3) (by unfold Y1; rw [ev_mixed]; norm_num)) 1 5 (by norm_num) (by norm_num)
    push_cast at e0 e1 e2 e3
    refine mixed_of y _ _ _ _ _ (by norm_num) ?_ ?_ ?_ ?_ <;> push_cast <;> linarith
  · have e0 := cen y (-1) (2 * n - 2) _ (hy _ (mS v0) (by unfold Y2; rw [ev_mixed]; ring)) 11 2 (by norm_num) (by ring)
    have e1 := cen y (-1) (2 * n - 2) _ (hy _ (mS v1) (by unfold Y2; rw [ev_mixed]; ring)) 11 (-2) (by norm_num) (by ring)
    have e2 := cen y (-1) (2 * n - 2) _ (hy _ (mS v2) (by unfold Y2; rw [ev_mixed]; ring)) 9 (-6) (by norm_num) (by ring)
    have e3 := cen y (-1) (2 * n - 2) _ (hy _ (mS v3) (by unfold Y2; rw [ev_mixed]; ring)) 1 (-10) (by norm_num) (by ring)
    generalize hE : (4 * y 0 + 2 * ((-1 : ℤ) : ℝ) * y 1 + ((-1 : ℤ) : ℝ) ^ 2 * y 2 + 2 * ((2 * n - 2 : ℤ) : ℝ) * y 3 +
      ((2 * n - 2 : ℤ) : ℝ) ^ 2 * y 4) = E at e0 e1 e2 e3
    generalize hb : y 3 + ((2 * n - 2 : ℤ) : ℝ) * y 4 = β at e0 e1 e2 e3
    norm_num at e0 e1 e2 e3
    refine mixed_of y _ _ _ _ _ (by norm_num) ?_ ?_ ?_ ?_
    · push_cast; linarith
    · rw [hb]; linarith
    · push_cast; linarith
    · rw [hE]; push_cast; linarith
  · have e0 := cen y (2 * m + 1) (2 * n + 1) _ (hy _ (mS z0) (by unfold Zf; rw [ev_mixed]; ring)) (-3) (-11) (by ring) (by ring)
    have e1 := cen y (2 * m + 1) (2 * n + 1) _ (hy _ (mS z1) (by unfold Zf; rw [ev_mixed]; ring)) (-7) (-9) (by ring) (by ring)
    have e2 := cen y (2 * m + 1) (2 * n + 1) _ (hy _ (mS z2) (by unfold Zf; rw [ev_mixed]; ring)) (-9) (-7) (by ring) (by ring)
    have e3 := cen y (2 * m + 1) (2 * n + 1) _ (hy _ (mS z3) (by unfold Zf; rw [ev_mixed]; ring)) (-11) (-3) (by ring) (by ring)
    generalize hE : (4 * y 0 + 2 * ((2 * m + 1 : ℤ) : ℝ) * y 1 + ((2 * m + 1 : ℤ) : ℝ) ^ 2 * y 2 + 2 * ((2 * n + 1 : ℤ) : ℝ) * y 3 +
      ((2 * n + 1 : ℤ) : ℝ) ^ 2 * y 4) = E at e0 e1 e2 e3
    generalize hb : y 1 + ((2 * m + 1 : ℤ) : ℝ) * y 2 = β at e0 e1 e2 e3
    generalize hd : y 3 + ((2 * n + 1 : ℤ) : ℝ) * y 4 = δ at e0 e1 e2 e3
    norm_num at e0 e1 e2 e3
    refine mixed_of y _ _ _ _ _ (by norm_num) ?_ ?_ ?_ ?_
    · rw [hb]; linarith
    · rw [hd]; linarith
    · push_cast; linarith
    · rw [hE]; push_cast; linarith

/-! ### Two forms are not proportional -/

/-- the four kinds of selected forms; `(a, b)` is the centre of a mixed form -/
theorem kinds {m n : ℤ} {O : Finset (ℤ × ℤ)} {f : Z5} (hf : f ∈ sel m n O) :
    f = ht ∨ (∃ s, -1 ≤ s ∧ s ≤ m ∧ f = Hf s) ∨ (∃ s, -1 ≤ s ∧ s ≤ n ∧ f = Kf s) ∨ (∃ c ∈ O, f = ord c) ∨ f ∈ spec m n := by
  rcases hf with (((hf | ⟨s, hs, rfl⟩) | ⟨s, hs, rfl⟩) | ⟨c, hc, rfl⟩) | hf
  · exact Or.inl hf
  · exact Or.inr (Or.inl ⟨s, hs.1, hs.2, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨s, hs.1, hs.2, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, hc, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr hf)))

/-- a mixed form of the list with its centre -/
def Mix (m n : ℤ) (O : Finset (ℤ × ℤ)) (a b : ℤ) (f : Z5) : Prop :=
  (∃ A B L, 0 < A ∧ 0 < B ∧ f = mixed a b A B L) ∧ (((a, b) ∈ O ∧ f = ord (a, b)) ∨ (a = 1 ∧ b = -1 ∧ f = X1) ∨
    (a = 2 * m - 2 ∧ b = -1 ∧ f = X2 m) ∨ (a = -1 ∧ b = 17 ∧ f = Y1) ∨ (a = -1 ∧ b = 2 * n - 2 ∧ f = Y2 n) ∨
    (a = 2 * m + 1 ∧ b = 2 * n + 1 ∧ f = Zf m n))

theorem kinds4 {m n : ℤ} {O : Finset (ℤ × ℤ)} {f : Z5} (hf : f ∈ sel m n O) :
    f = ht ∨ (∃ s, f = Hf s) ∨ (∃ s, f = Kf s) ∨ ∃ a b, Mix m n O a b f := by
  rcases kinds hf with h | ⟨s, -, -, h⟩ | ⟨s, -, -, h⟩ | ⟨c, hc, h⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨s, h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨s, h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨c.1, c.2, ⟨_, _, _, dl_pos _, dl_pos _, h⟩, Or.inl ⟨hc, h⟩⟩))
  · refine Or.inr (Or.inr (Or.inr ?_))
    simp only [spec, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with h | h | h | h | h
    · exact ⟨1, -1, ⟨_, _, _, by norm_num, by norm_num, h⟩, by simp [h]⟩
    · exact ⟨2 * m - 2, -1, ⟨_, _, _, by norm_num, by norm_num, h⟩, by simp [h]⟩
    · exact ⟨-1, 17, ⟨_, _, _, by norm_num, by norm_num, h⟩, by simp [h]⟩
    · exact ⟨-1, 2 * n - 2, ⟨_, _, _, by norm_num, by norm_num, h⟩, by simp [h]⟩
    · exact ⟨2 * m + 1, 2 * n + 1, ⟨_, _, _, by norm_num, by norm_num, h⟩, by simp [h]⟩

theorem mix_eq {m n : ℤ} {O : Finset (ℤ × ℤ)} {S : Set (ℤ × ℤ)} (h : Adm m n O S) {a b : ℤ} {f g : Z5} (hf : Mix m n O a b f)
    (hg : Mix m n O a b g) : f = g := by
  have hm := h.hm
  have hn := h.hn
  have hO : (a, b) ∈ O → 3 ≤ a ∧ a ≤ 2 * m - 3 ∧ 3 ≤ b ∧ b ≤ 2 * n - 3 := fun hc => h.cen _ hc
  rcases hf.2 with ⟨u, e⟩ | ⟨u, v, e⟩ | ⟨u, v, e⟩ | ⟨u, v, e⟩ | ⟨u, v, e⟩ | ⟨u, v, e⟩ <;>
    rcases hg.2 with ⟨u', e'⟩ | ⟨u', v', e'⟩ | ⟨u', v', e'⟩ | ⟨u', v', e'⟩ | ⟨u', v', e'⟩ | ⟨u', v', e'⟩ <;>
    first
      | exact e.trans e'.symm
      | (exfalso; have := hO u; omega)
      | (exfalso; have := hO u'; omega)
      | (exfalso; omega)

/-- the cross products of two proportional integer vectors -/
theorem cross {h h' : Z5} {c : ℝ} (e : toR h' = c • toR h) (i j : Fin 5) : h' i * h j = h' j * h i := by
  have e1 := congrFun e i
  have e2 := congrFun e j
  simp only [toR, Pi.smul_apply, smul_eq_mul] at e1 e2
  have : (h' i : ℝ) * h j = h' j * h i := by rw [e1, e2]; ring
  exact_mod_cast this

theorem sel_indep {m n : ℤ} {O : Finset (ℤ × ℤ)} {S : Set (ℤ × ℤ)} (h : Adm m n O S) {f g : Z5} (hf : f ∈ sel m n O) (hg : g ∈ sel m n O)
    (E : ∀ i j : Fin 5, g i * f j = g j * f i) : g = f := by
  have e02 := E 0 2
  have e04 := E 0 4
  have e24 := E 2 4
  have e12 := E 1 2
  have e34 := E 3 4
  clear E
  rcases kinds4 hf with rfl | ⟨s, rfl⟩ | ⟨s, rfl⟩ | ⟨a, b, hM⟩ <;> rcases kinds4 hg with rfl | ⟨s', rfl⟩ | ⟨s', rfl⟩ | ⟨a', b', hM'⟩
  · rfl
  · simp [ht, Hf] at e02
  · simp [ht, Kf] at e04
  · obtain ⟨A, B, L, hA, hB, rfl⟩ := hM'.1
    simp [ht, mixed] at e02; omega
  · simp [ht, Hf] at e02
  · simp [Hf] at e12
    rw [e12]
  · simp [Kf, Hf] at e24
  · obtain ⟨A, B, L, hA, hB, rfl⟩ := hM'.1
    simp [Hf, mixed] at e24; omega
  · simp [ht, Kf] at e04
  · simp [Kf, Hf] at e24
  · simp [Kf] at e34
    rw [e34]
  · obtain ⟨A, B, L, hA, hB, rfl⟩ := hM'.1
    simp [Kf, mixed] at e24; omega
  · obtain ⟨A, B, L, hA, hB, rfl⟩ := hM.1
    simp [ht, mixed] at e02; omega
  · obtain ⟨A, B, L, hA, hB, rfl⟩ := hM.1
    simp [Hf, mixed] at e24; omega
  · obtain ⟨A, B, L, hA, hB, rfl⟩ := hM.1
    simp [Kf, mixed] at e24; omega
  · obtain ⟨A, B, L, hA, hB, hh⟩ := hM.1
    obtain ⟨A', B', L', hA', hB', hh'⟩ := hM'.1
    rw [hh, hh'] at e12 e34
    simp only [mixed, Matrix.cons_val] at e12 e34
    have ea : a' = a := by
      have : (A * A') * (a' - a) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left (by positivity)
      omega
    have eb : b' = b := by
      have : (B * B') * (b' - b) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left (by positivity)
      omega
    subst ea eb
    exact mix_eq h hM' hM

/-! ### Signs -/
theorem cons_nn (x i : ℤ) : 0 ≤ (x - i) * (x - (i + 1)) := by
  rcases le_or_gt x i with h | h
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem mixed_rays {m n a b A B L : ℤ} (hA : 0 < A) (hB : 0 < B) (h1 : -1 ≤ a) (h2 : a ≤ 2 * m + 1) (h3 : -1 ≤ b) (h4 : b ≤ 2 * n + 1) :
    0 ≤ mixed a b A B L ⬝ᵥ Um ∧ 0 ≤ mixed a b A B L ⬝ᵥ Up m ∧ 0 ≤ mixed a b A B L ⬝ᵥ Vm ∧ 0 ≤ mixed a b A B L ⬝ᵥ Vp n := by
  rw [mixed_Um, mixed_Up, mixed_Vm, mixed_Vp]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> exact mul_nonneg (by omega) (by omega)

theorem sel_nonneg {m n : ℤ} {O : Finset (ℤ × ℤ)} {S : Set (ℤ × ℤ)} (h : Adm m n O S) {f : Z5} (hf : f ∈ sel m n O) :
    ∀ x ∈ pts m n S, 0 ≤ f ⬝ᵥ x := by
  have hm := h.hm
  have hn := h.hn
  rcases kinds hf with rfl | ⟨s, h1, h2, rfl⟩ | ⟨s, h1, h2, rfl⟩ | ⟨c, hc, rfl⟩ | hs
  · refine pts_all (fun s _ => ?_) ?_ ?_ ?_ ?_
    · rw [ht_site]; norm_num
    · rw [ht_Um]
    · rw [ht_Up]
    · rw [ht_Vm]
    · rw [ht_Vp]
  · refine pts_all (fun t _ => ?_) ?_ ?_ ?_ ?_
    · rw [Hf_site]; exact cons_nn _ _
    · rw [Hf_Um]; omega
    · rw [Hf_Up]; omega
    · rw [Hf_Vm]
    · rw [Hf_Vp]
  · refine pts_all (fun t _ => ?_) ?_ ?_ ?_ ?_
    · rw [Kf_site]; exact cons_nn _ _
    · rw [Kf_Um]
    · rw [Kf_Up]
    · rw [Kf_Vm]; omega
    · rw [Kf_Vp]; omega
  · have := h.cen c hc
    obtain ⟨a1, a2, a3, a4⟩ := mixed_rays (m := m) (n := n) (a := c.1) (b := c.2)
      (L := dl c.2 * rr c.1 ^ 2 + dl c.1 * rr c.2 ^ 2 + dl c.2 * dl c.1) (dl_pos c.2) (dl_pos c.1)
      (by omega) (by omega) (by omega) (by omega)
    exact pts_all (h.nnO c hc) a1 a2 a3 a4
  · have nn := h.nnS f hs
    simp only [spec, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨a1, a2, a3, a4⟩ := mixed_rays (m := m) (n := n) (a := 1) (b := -1) (A := 5) (B := 1) (L := 126) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      exact pts_all nn a1 a2 a3 a4
    · obtain ⟨a1, a2, a3, a4⟩ := mixed_rays (m := m) (n := n) (a := 2 * m - 2) (b := -1) (A := 5) (B := 4) (L := 504) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      exact pts_all nn a1 a2 a3 a4
    · obtain ⟨a1, a2, a3, a4⟩ := mixed_rays (m := m) (n := n) (a := -1) (b := 17) (A := 1) (B := 5) (L := 126) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      exact pts_all nn a1 a2 a3 a4
    · obtain ⟨a1, a2, a3, a4⟩ := mixed_rays (m := m) (n := n) (a := -1) (b := 2 * n - 2) (A := 4) (B := 5) (L := 504) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
      exact pts_all nn a1 a2 a3 a4
    · obtain ⟨a1, a2, a3, a4⟩ := mixed_rays (m := m) (n := n) (a := 2 * m + 1) (b := 2 * n + 1) (A := 1) (B := 1) (L := 130) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega)
      exact pts_all nn a1 a2 a3 a4

theorem sel_pos {m n : ℤ} {O : Finset (ℤ × ℤ)} {S : Set (ℤ × ℤ)} (h : Adm m n O S) {f : Z5} (hf : f ∈ sel m n O) :
    ∃ x ∈ pts m n S, 0 < f ⬝ᵥ x := by
  have hm := h.hm
  have hn := h.hn
  rcases kinds hf with rfl | ⟨s, h1, h2, rfl⟩ | ⟨s, h1, h2, rfl⟩ | ⟨c, hc, rfl⟩ | hs
  · exact ⟨_, mS (h.sp (0, 5) (by simp [req])), by rw [ht_site]; norm_num⟩
  · rcases eq_or_lt_of_le h1 with h1 | h1
    · exact ⟨_, mUp, by rw [Hf_Up]; omega⟩
    · exact ⟨_, mUm, by rw [Hf_Um]; omega⟩
  · rcases eq_or_lt_of_le h1 with h1 | h1
    · exact ⟨_, mVp, by rw [Kf_Vp]; omega⟩
    · exact ⟨_, mVm, by rw [Kf_Vm]; omega⟩
  · have := h.cen c hc
    have := dl_pos c.2
    exact ⟨_, mUm, by unfold ord; rw [mixed_Um]; exact mul_pos (by omega) (by omega)⟩
  · simp only [spec, Set.mem_insert_iff, Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, mUm, by unfold X1; rw [mixed_Um]; omega⟩
    · exact ⟨_, mUm, by unfold X2; rw [mixed_Um]; omega⟩
    · exact ⟨_, mVm, by unfold Y1; rw [mixed_Vm]; omega⟩
    · exact ⟨_, mVm, by unfold Y2; rw [mixed_Vm]; omega⟩
    · exact ⟨_, mUm, by unfold Zf; rw [mixed_Um]; omega⟩

theorem sel_rank {m n : ℤ} {O : Finset (ℤ × ℤ)} {S : Set (ℤ × ℤ)} (h : Adm m n O S) {f : Z5} (hf : f ∈ sel m n O) (y : Fin 5 → ℝ)
    (hy : ∀ x ∈ pts m n S, f ⬝ᵥ x = 0 → y ⬝ᵥ toR x = 0) : ∃ c : ℝ, y = c • toR f := by
  rcases kinds hf with rfl | ⟨s, h1, h2, rfl⟩ | ⟨s, h1, h2, rfl⟩ | ⟨c, hc, rfl⟩ | hs
  · exact rank_ht h y hy
  · exact rank_Hf h h1 h2 y hy
  · exact rank_Kf h h1 h2 y hy
  · exact rank_ord h hc y hy
  · exact rank_spec h hs y hy

theorem sel_span {m n : ℤ} {O : Finset (ℤ × ℤ)} {S : Set (ℤ × ℤ)} (h : Adm m n O S) {T : Set Z5} (hT : sel m n O ⊆ T) :
    Submodule.span ℝ (toR '' T) = ⊤ := by
  have hm := h.hm
  have hn := h.hn
  have M : ∀ f ∈ sel m n O, toR f ∈ Submodule.span ℝ (toR '' T) := fun f hf => Submodule.subset_span ⟨f, hT hf, rfl⟩
  rw [eq_top_iff]
  intro y _
  have e : y = y 0 • toR ht + ((y 1 + y 2) / 2) • toR (Hf (-1)) + ((y 2 - y 1) / 2) • toR (Hf 0) +
      ((y 3 + y 4) / 2) • toR (Kf (-1)) + ((y 4 - y 3) / 2) • toR (Kf 0) := by
    funext i
    fin_cases i <;> simp [toR, ht, Hf, Kf] <;> ring
  rw [e]
  refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_) ?_ <;>
    refine Submodule.smul_mem _ _ (M _ ?_)
  · exact Or.inl (Or.inl (Or.inl (Or.inl rfl)))
  · exact Hf_mem (by omega) (by omega)
  · exact Hf_mem (by omega) (by omega)
  · exact Kf_mem (by omega) (by omega)
  · exact Kf_mem (by omega) (by omega)

/-! ### The number of selected forms -/

/-- the selected forms as a finite set -/
def selF (m n : ℤ) (O : Finset (ℤ × ℤ)) : Finset Z5 :=
  {ht} ∪ (Finset.Icc (-1) m).image Hf ∪ (Finset.Icc (-1) n).image Kf ∪ O.image ord ∪ {X1, X2 m, Y1, Y2 n, Zf m n}

theorem selF_coe (m n : ℤ) (O : Finset (ℤ × ℤ)) : (selF m n O : Set Z5) = sel m n O := by
  simp only [selF, sel, spec, Finset.coe_union, Finset.coe_image, Finset.coe_Icc, Finset.coe_singleton, Finset.coe_insert]

theorem mem_selF {m n : ℤ} {O : Finset (ℤ × ℤ)} {f : Z5} : f ∈ selF m n O ↔ f ∈ sel m n O := by
  rw [← selF_coe]; exact Finset.mem_coe.symm

theorem mixed_24 (a b A B L : ℤ) : mixed a b A B L 2 = 4 * A ∧ mixed a b A B L 4 = 4 * B ∧ mixed a b A B L 1 = -(4 * A * a) ∧
    mixed a b A B L 3 = -(4 * B * b) := ⟨rfl, rfl, rfl, rfl⟩

theorem selF_card {m n : ℤ} {O : Finset (ℤ × ℤ)} {S : Set (ℤ × ℤ)} (h : Adm m n O S) : ((selF m n O).card : ℤ) = m + n + 10 + O.card := by
  have hm := h.hm
  have hn := h.hn
  have iH : Function.Injective Hf := fun s t e => by have := congrFun e 1; simp [Hf] at this; omega
  have iK : Function.Injective Kf := fun s t e => by have := congrFun e 3; simp [Kf] at this; omega
  have iO : Function.Injective ord := fun s t e => by
    have e1 := congrFun e 1
    have e2 := congrFun e 2
    have e3 := congrFun e 3
    have e4 := congrFun e 4
    unfold ord at e1 e2 e3 e4
    simp only [(mixed_24 _ _ _ _ _).1, (mixed_24 _ _ _ _ _).2.1, (mixed_24 _ _ _ _ _).2.2.1, (mixed_24 _ _ _ _ _).2.2.2] at e1 e2 e3 e4
    have p1 := dl_pos t.1
    have p2 := dl_pos t.2
    have q2 : dl s.2 = dl t.2 := by linarith
    have q1 : dl s.1 = dl t.1 := by linarith
    rw [q2] at e1; rw [q1] at e3
    refine Prod.ext ?_ ?_
    · exact mul_left_cancel₀ (by omega : 4 * dl t.2 ≠ 0) (by linarith)
    · exact mul_left_cancel₀ (by omega : 4 * dl t.1 ≠ 0) (by linarith)
  have five : ({X1, X2 m, Y1, Y2 n, Zf m n} : Finset Z5).card = 5 := by
    have q : ∀ {f g : Z5}, f 1 * g 2 ≠ f 2 * g 1 ∨ f 3 * g 4 ≠ f 4 * g 3 → f ≠ g := by
      rintro f g hh rfl; rcases hh with hh | hh <;> exact hh (mul_comm _ _)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_singleton]
    all_goals
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      try refine ⟨?_, ?_, ?_, ?_⟩
      all_goals try refine ⟨?_, ?_, ?_⟩
      all_goals try refine ⟨?_, ?_⟩
      all_goals
        apply q
        simp only [X1, X2, Y1, Y2, Zf, mixed, Matrix.cons_val]
        omega
  have mixO : ∀ c : ℤ × ℤ, 0 < ord c 2 ∧ 0 < ord c 4 := fun c => by
    have := dl_pos c.1
    have := dl_pos c.2
    unfold ord
    rw [(mixed_24 _ _ _ _ _).1, (mixed_24 _ _ _ _ _).2.1]; omega
  have mixS : ∀ f ∈ ({X1, X2 m, Y1, Y2 n, Zf m n} : Finset Z5), 0 < f 2 ∧ 0 < f 4 := by
    simp [X1, X2, Y1, Y2, Zf, mixed]
  rw [selF, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
    Finset.card_singleton, Finset.card_image_of_injective _ iH, Finset.card_image_of_injective _ iK, Finset.card_image_of_injective _ iO,
    five, Int.card_Icc, Int.card_Icc]
  · push_cast
    rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; ring
  · rw [Finset.disjoint_left]
    intro f hf hf'
    simp only [Finset.mem_singleton, Finset.mem_image] at hf hf'
    subst hf; obtain ⟨s, -, e⟩ := hf'
    have := congrFun e 2; simp [Hf, ht] at this
  · rw [Finset.disjoint_left]
    intro f hf hf'
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hf hf'
    obtain ⟨s, -, rfl⟩ := hf'
    rcases hf with e | ⟨t, -, e⟩ <;> have := congrFun e 4 <;> simp [Hf, ht, Kf] at this
  · rw [Finset.disjoint_left]
    intro f hf hf'
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hf hf'
    obtain ⟨s, -, rfl⟩ := hf'
    have p := mixO s
    rcases hf with (e | ⟨t, -, e⟩) | ⟨t, -, e⟩
    · rw [e] at p; simp [ht] at p
    · rw [← e] at p; simp [Hf] at p
    · rw [← e] at p; simp [Kf] at p
  · rw [Finset.disjoint_left]
    intro f hf hf'
    have p := mixS f hf'
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hf
    rcases hf with ((e | ⟨t, -, e⟩) | ⟨t, -, e⟩) | ⟨c, hc, e⟩
    · rw [e] at p; simp [ht] at p
    · rw [← e] at p; simp [Hf] at p
    · rw [← e] at p; simp [Kf] at p
    · have hc' := h.cen c hc
      have d1 := dl_pos c.1
      have d2 := dl_pos c.2
      have k : f 1 = -(f 2 * c.1) ∧ f 3 = -(f 4 * c.2) := by rw [← e]; simp [ord, mixed]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hf'
      rcases hf' with rfl | rfl | rfl | rfl | rfl <;> simp only [X1, X2, Y1, Y2, Zf, mixed, Matrix.cons_val] at k <;> omega

/-- Lemma 14.2: an admissible set gives the dual data for the selected forms alone, and their number.

Source: Lemma 14.2 and the count before it.

Hand proof. SIGNS. `ht` is 1 on the sites and 0 on the rays. `H_s` at a site is `(x - s)(x - s - 1) ≥ 0`, on `U-, U+` it is `2(s+1)`,
`2(m-s)` and on `V-, V+` it is 0; `K_s` likewise. A mixed form with centre `(a, b)` has the values `4A(1+a)`, `4A(2m+1-a)`, `4B(1+b)`,
`4B(2n+1-b)` on the rays, and its sign on the sites is a hypothesis. Each form is positive on a ray or, for `ht`, on a site.
RANK. Let `y` vanish where the form vanishes. For `ht`: the four rays give `y1 = ... = y4 = 0`. For `H_s`: `V-, V+` give `y3 = y4 = 0`, and
a site in column `s` (or `U-`) and one in column `s + 1` (or `U+`) give `y1 = -(2s+1) y2`, `y0 = s(s+1) y2`. For a mixed form write `y` in the
coordinates `X = 2x - a`, `Z = 2z - b` as `p X² + β X + q Z² + δ Z + E`. Ordinary form: three corners of a rectangle centred at 0 give `β = δ = 0`
and `p u² + q v² + E = 0`; the two rectangles give `p : q = dl b : dl a` and then `E`. Special form: the four required sites give four equations
in `(p, q, β, δ, E)` with a solution line.
INDEPENDENCE. The entries 2 and 4 separate the kinds `ht`, `H`, `K`, mixed; `H_s`, `K_s` are fixed by the ratio of two entries; a mixed form
is fixed by its centre, because the centres of the special forms are outside the range of `O` and differ from each other.
COUNT. `1 + (m + 2) + (n + 2) + |O| + 5`.

Fidelity. `(H : Set Z5) = sel m n O` says that `H` is the set of selected forms and nothing else; `DualData` is the structure of
`Library.Rational.Defs`. -/
theorem B0_adm (m n : ℤ) (O : Finset (ℤ × ℤ)) (S : Set (ℤ × ℤ)) (h : Adm m n O S) :
    ∃ H : Finset Z5, (H : Set Z5) = sel m n O ∧ DualData (pts m n S) (sel m n O) H ∧ (H.card : ℤ) = m + n + 10 + O.card := by
  refine ⟨selF m n O, selF_coe m n O, ⟨fun f hf => mem_selF.2 hf, fun f hf => sel_nonneg h (mem_selF.1 hf),
    fun f hf => sel_pos h (mem_selF.1 hf), fun f hf => sel_rank h (mem_selF.1 hf),
    fun f hf g hg c e => sel_indep h (mem_selF.1 hf) (mem_selF.1 hg) (cross e), sel_span h (selF_coe m n O).ge⟩, selF_card h⟩

end RatPU
