/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Rational.OnePlane

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Rational.Coordinates

Recovering the forms, second file: from the coordinates of the sites and forms to the quadratic shape and the position of the four rays.

CREDIT. The integer grid, the quadratic functions with a centre, the five special functions and the main steps of the reconstruction are due to A. S. Ziegler,
*Infinitely many projectively unique polytopes in every dimension at least four*, preprint, version 1, 27 December 2026, doi:10.5281/zenodo.25697872, Sections 2 and 3.
There the points of the grid are the vertices. Here, as in Section 14 of the paper, the functions are the vertices and the points of the grid are linear forms.
-/

namespace RatPU

theorem ev_mixed (a b A B L : ℤ) (s : ℤ × ℤ) :
    mixed a b A B L ⬝ᵥ site s = A * (2 * s.1 - a) ^ 2 + B * (2 * s.2 - b) ^ 2 - L := by
  simp [dotProduct, Fin.sum_univ_five, mixed, site]; ring
theorem mixed_Um (a b A B L : ℤ) : mixed a b A B L ⬝ᵥ Um = 4 * A * (1 + a) := by
  simp [dotProduct, Fin.sum_univ_five, mixed, Um]; ring
theorem mixed_Up (m a b A B L : ℤ) : mixed a b A B L ⬝ᵥ Up m = 4 * A * (2 * m + 1 - a) := by
  simp [dotProduct, Fin.sum_univ_five, mixed, Up]; ring
theorem mixed_Vm (a b A B L : ℤ) : mixed a b A B L ⬝ᵥ Vm = 4 * B * (1 + b) := by
  simp [dotProduct, Fin.sum_univ_five, mixed, Vm]; ring
theorem mixed_Vp (n a b A B L : ℤ) : mixed a b A B L ⬝ᵥ Vp n = 4 * B * (2 * n + 1 - b) := by
  simp [dotProduct, Fin.sum_univ_five, mixed, Vp]; ring

theorem Hf_site (i : ℤ) (s : ℤ × ℤ) : Hf i ⬝ᵥ site s = (s.1 - i) * (s.1 - (i + 1)) := by
  simp [dotProduct, Fin.sum_univ_five, Hf, site]; ring
theorem Kf_site (i : ℤ) (s : ℤ × ℤ) : Kf i ⬝ᵥ site s = (s.2 - i) * (s.2 - (i + 1)) := by
  simp [dotProduct, Fin.sum_univ_five, Kf, site]; ring
theorem Hf_Um (i : ℤ) : Hf i ⬝ᵥ Um = 2 * (i + 1) := by simp [dotProduct, Fin.sum_univ_five, Hf, Um]; ring
theorem Hf_Up (m i : ℤ) : Hf i ⬝ᵥ Up m = 2 * (m - i) := by simp [dotProduct, Fin.sum_univ_five, Hf, Up]; ring
theorem Hf_Vm (i : ℤ) : Hf i ⬝ᵥ Vm = 0 := by simp [dotProduct, Fin.sum_univ_five, Hf, Vm]
theorem Hf_Vp (n i : ℤ) : Hf i ⬝ᵥ Vp n = 0 := by simp [dotProduct, Fin.sum_univ_five, Hf, Vp]
theorem Kf_Um (i : ℤ) : Kf i ⬝ᵥ Um = 0 := by simp [dotProduct, Fin.sum_univ_five, Kf, Um]
theorem Kf_Up (m i : ℤ) : Kf i ⬝ᵥ Up m = 0 := by simp [dotProduct, Fin.sum_univ_five, Kf, Up]
theorem Kf_Vm (i : ℤ) : Kf i ⬝ᵥ Vm = 2 * (i + 1) := by simp [dotProduct, Fin.sum_univ_five, Kf, Vm]; ring
theorem Kf_Vp (n i : ℤ) : Kf i ⬝ᵥ Vp n = 2 * (n - i) := by simp [dotProduct, Fin.sum_univ_five, Kf, Vp]; ring

theorem rr_cases (t : ℤ) : (rr t = 1 ∧ t % 2 = 1) ∨ (rr t = 2 ∧ t % 2 = 0) := by unfold rr; omega
theorem dl_pos (t : ℤ) : 0 < dl t := by
  unfold dl; rcases rr_cases t with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> norm_num

/-- half of an even sum -/
theorem half (a σ e : ℤ) (h : σ = 1 ∨ σ = -1) (he : e = 0 ∨ e = 2) : 2 * ((a + σ * (rr a + e)) / 2) - a = σ * (rr a + e) := by
  rcases h with rfl | rfl <;> rcases he with rfl | rfl <;> rcases rr_cases a with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> omega

theorem sq_sign {σ : ℤ} (h : σ = 1 ∨ σ = -1) : σ ^ 2 = 1 := by rcases h with rfl | rfl <;> norm_num

theorem ord_zero1 (c : ℤ × ℤ) (σ τ : ℤ) (h1 : σ = 1 ∨ σ = -1) (h2 : τ = 1 ∨ τ = -1) :
    ord c ⬝ᵥ site ((c.1 + σ * rr c.1) / 2, (c.2 + τ * (rr c.2 + 2)) / 2) = 0 := by
  have e1 := half c.1 σ 0 h1 (Or.inl rfl)
  have e2 := half c.2 τ 2 h2 (Or.inr rfl)
  rw [add_zero] at e1
  unfold ord
  rw [ev_mixed]
  simp only [e1, e2, mul_pow, sq_sign h1, sq_sign h2]
  unfold dl; ring

theorem ord_zero2 (c : ℤ × ℤ) (σ τ : ℤ) (h1 : σ = 1 ∨ σ = -1) (h2 : τ = 1 ∨ τ = -1) :
    ord c ⬝ᵥ site ((c.1 + σ * (rr c.1 + 2)) / 2, (c.2 + τ * rr c.2) / 2) = 0 := by
  have e1 := half c.1 σ 2 h1 (Or.inr rfl)
  have e2 := half c.2 τ 0 h2 (Or.inl rfl)
  rw [add_zero] at e2
  unfold ord
  rw [ev_mixed]
  simp only [e1, e2, mul_pow, sq_sign h1, sq_sign h2]
  unfold dl; ring

/-- three corners of a rectangle give a horizontal and a vertical pair -/
theorem three_eq {S : Set (ℤ × ℤ)} {a b u v : ℤ} (h : Three S a b u v) (F G : ℤ → ℝ) (k : ℝ)
    (hz : ∀ σ τ : ℤ, (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) → ((a + σ * u) / 2, (b + τ * v) / 2) ∈ S →
      k + F ((a + σ * u) / 2) + G ((b + τ * v) / 2) = 0) :
    F ((a + 1 * u) / 2) = F ((a + -1 * u) / 2) ∧ G ((b + 1 * v) / 2) = G ((b + -1 * v) / 2) := by
  obtain ⟨σ, τ, hσ, hτ, H⟩ := h
  have p : ∀ σ' τ' : ℤ, (σ' = 1 ∨ σ' = -1) → (τ' = 1 ∨ τ' = -1) → (σ', τ') ≠ (σ, τ) →
      k + F ((a + σ' * u) / 2) + G ((b + τ' * v) / 2) = 0 := fun σ' τ' h1 h2 h3 => hz σ' τ' h1 h2 (H σ' τ' h1 h2 h3)
  rcases hσ with rfl | rfl <;> rcases hτ with rfl | rfl
  · have e1 := p 1 (-1) (by decide) (by decide) (by decide)
    have e2 := p (-1) 1 (by decide) (by decide) (by decide)
    have e3 := p (-1) (-1) (by decide) (by decide) (by decide)
    constructor <;> linarith
  · have e1 := p 1 1 (by decide) (by decide) (by decide)
    have e2 := p (-1) 1 (by decide) (by decide) (by decide)
    have e3 := p (-1) (-1) (by decide) (by decide) (by decide)
    constructor <;> linarith
  · have e1 := p 1 1 (by decide) (by decide) (by decide)
    have e2 := p 1 (-1) (by decide) (by decide) (by decide)
    have e3 := p (-1) (-1) (by decide) (by decide) (by decide)
    constructor <;> linarith
  · have e1 := p 1 1 (by decide) (by decide) (by decide)
    have e2 := p 1 (-1) (by decide) (by decide) (by decide)
    have e3 := p (-1) 1 (by decide) (by decide) (by decide)
    constructor <;> linarith

/-- the chord patterns at every index give `Par1` and `Par2` -/
theorem pars {m : ℤ} {A B : ℤ → ℝ} (H : ∀ a, 3 ≤ a → a ≤ 2 * m - 3 → ∃ p q : ℝ, 0 < p ∧
      A ((a + 1 * rr a) / 2) * p + B ((a + 1 * rr a) / 2) * q = A ((a + -1 * rr a) / 2) * p + B ((a + -1 * rr a) / 2) * q ∧
      A ((a + 1 * (rr a + 2)) / 2) * p + B ((a + 1 * (rr a + 2)) / 2) * q =
        A ((a + -1 * (rr a + 2)) / 2) * p + B ((a + -1 * (rr a + 2)) / 2) * q) : Par1 m A B ∧ Par2 m A B := by
  constructor
  · intro i h h'
    obtain ⟨p, q, hp, e1, e2⟩ := H (2 * i + 3) (by omega) (by omega)
    have r : rr (2 * i + 3) = 1 := by unfold rr; omega
    rw [r, show (2 * i + 3 + 1 * 1) / 2 = i + 2 by omega, show (2 * i + 3 + -1 * 1) / 2 = i + 1 by omega] at e1
    rw [r, show (2 * i + 3 + 1 * (1 + 2)) / 2 = i + 3 by omega, show (2 * i + 3 + -1 * (1 + 2)) / 2 = i by omega] at e2
    exact ⟨p, q, hp, e1.symm, e2.symm⟩
  · intro i h h'
    obtain ⟨p, q, hp, e1, e2⟩ := H (2 * i + 4) (by omega) (by omega)
    have r : rr (2 * i + 4) = 2 := by unfold rr; omega
    rw [r, show (2 * i + 4 + 1 * 2) / 2 = i + 3 by omega, show (2 * i + 4 + -1 * 2) / 2 = i + 1 by omega] at e1
    rw [r, show (2 * i + 4 + 1 * (2 + 2)) / 2 = i + 4 by omega, show (2 * i + 4 + -1 * (2 + 2)) / 2 = i by omega] at e2
    exact ⟨p, q, hp, e1.symm, e2.symm⟩

/-- the quadratic shape of one coordinate -/
def Qd (m : ℤ) (A : ℤ → ℝ) (a0 a1 a2 : ℝ) : Prop := ∀ x, 0 ≤ x → x ≤ m → A x = a0 + x * a1 + (x : ℝ) ^ 2 * a2

theorem plane_quad {m j : ℤ} (hm : 11 ≤ m) (hj : 0 ≤ j) (hj' : j + 3 ≤ m) {A B h0 h1 h2 : ℤ → ℝ} (P : Pl m A B h0 h1 h2)
    (r : Par1 m A B ∧ Par2 m A B) {D5 D4 D0 : ℝ} (c1 : Con A B j (j + 1) (j + 2) (j + 3) D5 D4 D0)
    (c2 : Con A B m (m - 2) (m - 4) (m - 6) D5 D4 D0) :
    (∃ a0 a1 a2, Qd m A a0 a1 a2) ∧ ∃ b0 b1 b2, Qd m B b0 b1 b2 := by
  obtain ⟨l, hl, ra, rb⟩ := chain (by omega) P r.1 r.2
  have c2' : Con A B (m - 6 + 6) (m - 6 + 4) (m - 6 + 2) (m - 6) D5 D4 D0 := by
    rw [show m - 6 + 6 = m by ring, show m - 6 + 4 = m - 2 by ring, show m - 6 + 2 = m - 4 by ring]; exact c2
  have := two hj hj' (by omega) (by ring) P hl ra rb c1 c2'
  subst this
  exact ⟨quad ra, quad rb⟩

/-- the ray that the first special form of the other plane contains -/
theorem ray_minus {m n j : ℤ} (hj : 0 ≤ j) (hj' : j + 3 ≤ m) (hn : 11 ≤ n) {A B D : ℤ → ℝ} {a0 a1 a2 b0 b1 b2 d0 d1 d2 : ℝ}
    (hA : Qd m A a0 a1 a2) (hB : Qd m B b0 b1 b2) (hD : Qd n D d0 d1 d2)
    (c1 : Con A B j (j + 1) (j + 2) (j + 3) (D 5) (D 4) (D 0)) : d1 = d2 := by
  obtain ⟨c, p, q, v, hp, hv, e0, e1, e2, e3⟩ := c1
  rw [hA _ (by omega) (by omega), hB _ (by omega) (by omega), hD _ (by omega) (by omega)] at e0 e1 e2 e3
  push_cast at e0 e1 e2 e3
  have : v * (d1 - d2) = 0 := by linear_combination (3 * e2 - 3 * e1 - e3 + e0) / 2
  have := (mul_eq_zero.1 this).resolve_left hv.ne'
  linarith

/-- the two rays that `Z` contains -/
theorem ray_plus {m n : ℤ} (hm : 11 ≤ m) (hn : 11 ≤ n) {A C : ℤ → ℝ} {a0 a1 a2 c0 c1 c2 k p q : ℝ} (hp : 0 < p) (hq : 0 < q)
    (hA : Qd m A a0 a1 a2) (hC : Qd n C c0 c1 c2)
    (e1 : k + A (m - 1) * p + C (n - 5) * q = 0) (e2 : k + A (m - 3) * p + C (n - 4) * q = 0)
    (e3 : k + A (m - 4) * p + C (n - 3) * q = 0) (e4 : k + A (m - 5) * p + C (n - 1) * q = 0) :
    a1 + (2 * m + 1) * a2 = 0 ∧ c1 + (2 * n + 1) * c2 = 0 := by
  rw [hA _ (by omega) (by omega), hC _ (by omega) (by omega)] at e1 e2 e3 e4
  push_cast at e1 e2 e3 e4
  constructor
  · have : p * (a1 + (2 * m + 1) * a2) = 0 := by linear_combination (3 * e1 - 8 * e2 + 6 * e3 - e4) / 2
    exact (mul_eq_zero.1 this).resolve_left hp.ne'
  · have : q * (c1 + (2 * n + 1) * c2) = 0 := by linear_combination (-e1 + 6 * e2 - 8 * e3 + 3 * e4) / 2
    exact (mul_eq_zero.1 this).resolve_left hq.ne'

/-- the signs on the two rays -/
theorem ray_sign {m : ℤ} (hm : 11 ≤ m) {A B h0 h1 h2 : ℤ → ℝ} (P : Pl m A B h0 h1 h2) {a0 a1 a2 b0 b1 b2 : ℝ}
    (hA : Qd m A a0 a1 a2) (hB : Qd m B b0 b1 b2) (ha : a1 + (2 * m + 1) * a2 = 0) (hb : b1 = b2) :
    0 < a2 - a1 ∧ 0 < b1 + (2 * m + 1) * b2 := by
  have z0 := (P.z 0 0 (by omega) (by omega) (by omega) (by omega)).2 (Or.inl rfl)
  have z1 := (P.z 0 1 (by omega) (by omega) (by omega) (by omega)).2 (Or.inr rfl)
  have z2 := lt_of_le_of_ne (P.nn 0 2 (by omega) (by omega) (by omega) (by omega)) (fun e => by
    have := (P.z 0 2 (by omega) (by omega) (by omega) (by omega)).1 e.symm; omega)
  rw [hA _ (by omega) (by omega), hB _ (by omega) (by omega)] at z0 z1 z2
  push_cast at z0 z1 z2
  have p1 := P.p1 0 (by omega) (by omega)
  have p2 := P.p2 0 (by omega) (by omega)
  have f : 0 < a2 * h1 0 + b2 * h2 0 := by nlinarith
  have hm' : (11 : ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · have : 0 < (a2 - a1) * h1 0 := by
      have : (a2 - a1) * h1 0 = 2 * (a2 * h1 0 + b2 * h2 0) := by linear_combination z0 - z1 + h2 0 * hb
      rw [this]; linarith
    exact (pos_iff_pos_of_mul_pos this).2 p1
  · have : 0 < (b1 + (2 * m + 1) * b2) * h2 0 := by
      have : (b1 + (2 * m + 1) * b2) * h2 0 = 2 * m * (a2 * h1 0 + b2 * h2 0) := by linear_combination z1 - z0 - h1 0 * ha
      rw [this]; positivity
    exact (pos_iff_pos_of_mul_pos this).2 p2

theorem Hf_mem {m n : ℤ} {O : Finset (ℤ × ℤ)} {i : ℤ} (h : -1 ≤ i) (h' : i ≤ m) : Hf i ∈ sel m n O :=
  Or.inl (Or.inl (Or.inl (Or.inr ⟨i, ⟨h, h'⟩, rfl⟩)))
theorem Kf_mem {m n : ℤ} {O : Finset (ℤ × ℤ)} {i : ℤ} (h : -1 ≤ i) (h' : i ≤ n) : Kf i ∈ sel m n O :=
  Or.inl (Or.inl (Or.inr ⟨i, ⟨h, h'⟩, rfl⟩))
theorem ord_mem {m n : ℤ} {O : Finset (ℤ × ℤ)} {c : ℤ × ℤ} (h : c ∈ O) : ord c ∈ sel m n O := Or.inl (Or.inr ⟨c, h, rfl⟩)
theorem spec_mem {m n : ℤ} {O : Finset (ℤ × ℤ)} {f : Z5} (h : f ∈ spec m n) : f ∈ sel m n O := Or.inr h

theorem pos_of {x : ℝ} {z : ℤ} (h : 0 ≤ x ∧ (x = 0 ↔ z = 0)) (hz : z ≠ 0) : 0 < x := lt_of_le_of_ne h.1 fun e => hz (h.2.1 e.symm)

/-- the numerical form of `partA_proved` -/
theorem core {m n : ℤ} {O : Finset (ℤ × ℤ)} {S : Set (ℤ × ℤ)} (h : Adm m n O S) (co c1 c2 c3 c4 : Z5 → ℝ) (a b c d : ℤ × ℤ → ℝ)
    (hE : ∀ f ∈ sel m n O, ∀ s ∈ S, 0 ≤ co f + a s * c1 f + b s * c2 f + c s * c3 f + d s * c4 f ∧
      (co f + a s * c1 f + b s * c2 f + c s * c3 f + d s * c4 f = 0 ↔ f ⬝ᵥ site s = 0))
    (h1 : ∀ f ∈ sel m n O, 0 ≤ c1 f ∧ (c1 f = 0 ↔ f ⬝ᵥ Um = 0)) (h2 : ∀ f ∈ sel m n O, 0 ≤ c2 f ∧ (c2 f = 0 ↔ f ⬝ᵥ Up m = 0))
    (h3 : ∀ f ∈ sel m n O, 0 ≤ c3 f ∧ (c3 f = 0 ↔ f ⬝ᵥ Vm = 0)) (h4 : ∀ f ∈ sel m n O, 0 ≤ c4 f ∧ (c4 f = 0 ↔ f ⬝ᵥ Vp n = 0)) :
    ∃ a0 a1 a2 b0 b1 b2 e0 e1 e2 d0 d1 d2 : ℝ,
      (∀ s ∈ S, a s = a0 + s.1 * a1 + (s.1 : ℝ) ^ 2 * a2 ∧ b s = b0 + s.1 * b1 + (s.1 : ℝ) ^ 2 * b2 ∧
        c s = e0 + s.2 * e1 + (s.2 : ℝ) ^ 2 * e2 ∧ d s = d0 + s.2 * d1 + (s.2 : ℝ) ^ 2 * d2) ∧
      a1 + (2 * m + 1) * a2 = 0 ∧ b1 = b2 ∧ 0 < a2 - a1 ∧ 0 < b1 + (2 * m + 1) * b2 ∧
      e1 + (2 * n + 1) * e2 = 0 ∧ d1 = d2 ∧ 0 < e2 - e1 ∧ 0 < d1 + (2 * n + 1) * d2 := by
  have hm := h.hm
  have hn := h.hn
  obtain ⟨A, B, hAB, P⟩ := col_const S Prod.fst m (by omega) (fun s hs => ⟨(h.box s hs).1, (h.box s hs).2.1⟩)
    (fun x u v => by obtain ⟨z, hz⟩ := h.col x u v; exact ⟨_, hz, rfl⟩) a b (fun i => co (Hf i)) (fun i => c1 (Hf i)) (fun i => c2 (Hf i))
    (fun i u v s hs => by
      have E := hE _ (Hf_mem (n := n) (O := O) u v) s hs
      rw [(h3 _ (Hf_mem u v)).2.2 (Hf_Vm i), (h4 _ (Hf_mem u v)).2.2 (Hf_Vp n i), Hf_site, mul_eq_zero, sub_eq_zero, sub_eq_zero] at E
      simpa only [mul_zero, add_zero] using E)
    (fun i u v => by have := h1 _ (Hf_mem (n := n) (O := O) u v); rw [Hf_Um] at this; exact ⟨this.1, this.2.trans (by omega)⟩)
    (fun i u v => by have := h2 _ (Hf_mem (n := n) (O := O) u v); rw [Hf_Up] at this; exact ⟨this.1, this.2.trans (by omega)⟩)
  obtain ⟨C, D, hCD, Q⟩ := col_const S Prod.snd n (by omega) (fun s hs => ⟨(h.box s hs).2.2.1, (h.box s hs).2.2.2⟩)
    (fun x u v => by obtain ⟨z, hz⟩ := h.row x u v; exact ⟨_, hz, rfl⟩) c d (fun i => co (Kf i)) (fun i => c3 (Kf i)) (fun i => c4 (Kf i))
    (fun i u v s hs => by
      have E := hE _ (Kf_mem (m := m) (O := O) u v) s hs
      rw [(h1 _ (Kf_mem u v)).2.2 (Kf_Um i), (h2 _ (Kf_mem u v)).2.2 (Kf_Up m i), Kf_site, mul_eq_zero, sub_eq_zero, sub_eq_zero] at E
      simpa only [mul_zero, add_zero] using E)
    (fun i u v => by have := h3 _ (Kf_mem (m := m) (O := O) u v); rw [Kf_Vm] at this; exact ⟨this.1, this.2.trans (by omega)⟩)
    (fun i u v => by have := h4 _ (Kf_mem (m := m) (O := O) u v); rw [Kf_Vp] at this; exact ⟨this.1, this.2.trans (by omega)⟩)
  -- the zero equations in separated form
  have sz : ∀ f ∈ sel m n O, ∀ x z : ℤ, (x, z) ∈ S → f ⬝ᵥ site (x, z) = 0 →
      co f + (A x * c1 f + B x * c2 f) + (C z * c3 f + D z * c4 f) = 0 := by
    intro f hf x z hs h0
    have := (hE f hf _ hs).2.2 h0
    rw [(hAB _ hs).1, (hAB _ hs).2, (hCD _ hs).1, (hCD _ hs).2] at this
    linarith
  have ordp : ∀ t ∈ O, 0 < c1 (ord t) ∧ 0 < c3 (ord t) := by
    intro t ht
    have := h.cen t ht
    constructor
    · refine pos_of (h1 _ (ord_mem ht)) ?_
      unfold ord; rw [mixed_Um]
      have := dl_pos t.2
      exact mul_ne_zero (by omega) (by omega)
    · refine pos_of (h3 _ (ord_mem ht)) ?_
      unfold ord; rw [mixed_Vm]
      have := dl_pos t.1
      exact mul_ne_zero (by omega) (by omega)
  have T1 : ∀ t ∈ O, _ := fun t ht => three_eq (h.rect1 t ht) (fun x => A x * c1 (ord t) + B x * c2 (ord t))
    (fun z => C z * c3 (ord t) + D z * c4 (ord t)) (co (ord t)) (fun σ τ u v hs => sz _ (ord_mem ht) _ _ hs (ord_zero1 t σ τ u v))
  have T2 : ∀ t ∈ O, _ := fun t ht => three_eq (h.rect2 t ht) (fun x => A x * c1 (ord t) + B x * c2 (ord t))
    (fun z => C z * c3 (ord t) + D z * c4 (ord t)) (co (ord t)) (fun σ τ u v hs => sz _ (ord_mem ht) _ _ hs (ord_zero2 t σ τ u v))
  have R1 : Par1 m A B ∧ Par2 m A B := pars fun x u v => by
    obtain ⟨y, hy⟩ := h.cenA x u v
    exact ⟨_, _, (ordp _ hy).1, (T1 _ hy).1, (T2 _ hy).1⟩
  have R2 : Par1 n C D ∧ Par2 n C D := pars fun x u v => by
    obtain ⟨y, hy⟩ := h.cenB x u v
    exact ⟨_, _, (ordp _ hy).2, (T2 _ hy).2, (T1 _ hy).2⟩
  -- the five special forms
  have sX1 : X1 ∈ sel m n O := spec_mem (by simp [spec])
  have sX2 : X2 m ∈ sel m n O := spec_mem (by simp [spec])
  have sY1 : Y1 ∈ sel m n O := spec_mem (by simp [spec])
  have sY2 : Y2 n ∈ sel m n O := spec_mem (by simp [spec])
  have sZ : Zf m n ∈ sel m n O := spec_mem (by simp [spec])
  have rq : ∀ s ∈ req m n, s ∈ S := h.sp
  simp only [req, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] at rq
  obtain ⟨x0, x1, x2, x3, w0, w1, w2, w3, y0, y1, y2, y3, v0, v1, v2, v3, z0, z1, z2, z3⟩ := rq
  have X1V : c3 X1 = 0 := (h3 _ sX1).2.2 (by unfold X1; rw [mixed_Vm]; norm_num)
  have X2V : c3 (X2 m) = 0 := (h3 _ sX2).2.2 (by unfold X2; rw [mixed_Vm]; norm_num)
  have Y1U : c1 Y1 = 0 := (h1 _ sY1).2.2 (by unfold Y1; rw [mixed_Um]; norm_num)
  have Y2U : c1 (Y2 n) = 0 := (h1 _ sY2).2.2 (by unfold Y2; rw [mixed_Um]; norm_num)
  have K1 : Con A B 0 (0 + 1) (0 + 2) (0 + 3) (D 5) (D 4) (D 0) := by
    refine ⟨co X1, c1 X1, c2 X1, c4 X1, pos_of (h1 _ sX1) (by unfold X1; rw [mixed_Um]; omega),
      pos_of (h4 _ sX1) (by unfold X1; rw [mixed_Vp]; omega), ?_, ?_, ?_, ?_⟩
    · have := sz _ sX1 _ _ x0 (by unfold X1; rw [ev_mixed]; norm_num); rw [X1V] at this; linarith
    · have := sz _ sX1 _ _ x1 (by unfold X1; rw [ev_mixed]; norm_num); rw [X1V] at this; rw [zero_add]; linarith
    · have := sz _ sX1 _ _ x2 (by unfold X1; rw [ev_mixed]; norm_num); rw [X1V] at this; rw [zero_add]; linarith
    · have := sz _ sX1 _ _ x3 (by unfold X1; rw [ev_mixed]; norm_num); rw [X1V] at this; rw [zero_add]; linarith
  have K2 : Con A B m (m - 2) (m - 4) (m - 6) (D 5) (D 4) (D 0) := by
    refine ⟨co (X2 m), c1 (X2 m), c2 (X2 m), c4 (X2 m), pos_of (h1 _ sX2) (by unfold X2; rw [mixed_Um]; omega),
      pos_of (h4 _ sX2) (by unfold X2; rw [mixed_Vp]; omega), ?_, ?_, ?_, ?_⟩
    · have := sz _ sX2 _ _ w0 (by unfold X2; rw [ev_mixed]; ring); rw [X2V] at this; linarith
    · have := sz _ sX2 _ _ w1 (by unfold X2; rw [ev_mixed]; ring); rw [X2V] at this; linarith
    · have := sz _ sX2 _ _ w2 (by unfold X2; rw [ev_mixed]; ring); rw [X2V] at this; linarith
    · have := sz _ sX2 _ _ w3 (by unfold X2; rw [ev_mixed]; ring); rw [X2V] at this; linarith
  have L1 : Con C D 8 (8 + 1) (8 + 2) (8 + 3) (B 5) (B 4) (B 0) := by
    refine ⟨co Y1, c3 Y1, c4 Y1, c2 Y1, pos_of (h3 _ sY1) (by unfold Y1; rw [mixed_Vm]; omega),
      pos_of (h2 _ sY1) (by unfold Y1; rw [mixed_Up]; omega), ?_, ?_, ?_, ?_⟩
    · have := sz _ sY1 _ _ y0 (by unfold Y1; rw [ev_mixed]; norm_num); rw [Y1U] at this; linarith
    · have := sz _ sY1 _ _ y1 (by unfold Y1; rw [ev_mixed]; norm_num); rw [Y1U] at this; norm_num; linarith
    · have := sz _ sY1 _ _ y2 (by unfold Y1; rw [ev_mixed]; norm_num); rw [Y1U] at this; norm_num; linarith
    · have := sz _ sY1 _ _ y3 (by unfold Y1; rw [ev_mixed]; norm_num); rw [Y1U] at this; norm_num; linarith
  have L2 : Con C D n (n - 2) (n - 4) (n - 6) (B 5) (B 4) (B 0) := by
    refine ⟨co (Y2 n), c3 (Y2 n), c4 (Y2 n), c2 (Y2 n), pos_of (h3 _ sY2) (by unfold Y2; rw [mixed_Vm]; omega),
      pos_of (h2 _ sY2) (by unfold Y2; rw [mixed_Up]; omega), ?_, ?_, ?_, ?_⟩
    · have := sz _ sY2 _ _ v0 (by unfold Y2; rw [ev_mixed]; ring); rw [Y2U] at this; linarith
    · have := sz _ sY2 _ _ v1 (by unfold Y2; rw [ev_mixed]; ring); rw [Y2U] at this; linarith
    · have := sz _ sY2 _ _ v2 (by unfold Y2; rw [ev_mixed]; ring); rw [Y2U] at this; linarith
    · have := sz _ sY2 _ _ v3 (by unfold Y2; rw [ev_mixed]; ring); rw [Y2U] at this; linarith
  obtain ⟨⟨a0, a1, a2, qA⟩, b0, b1, b2, qB⟩ := plane_quad hm le_rfl (by omega) P R1 K1 K2
  obtain ⟨⟨e0, e1, e2, qC⟩, d0, d1, d2, qD⟩ := plane_quad hn (by norm_num) (by omega) Q R2 L1 L2
  have hd := ray_minus le_rfl (by omega) hn qA qB qD K1
  have hb := ray_minus (by norm_num) (by omega) hm qC qD qB L1
  have Z2 : c2 (Zf m n) = 0 := (h2 _ sZ).2.2 (by unfold Zf; rw [mixed_Up]; ring)
  have Z4 : c4 (Zf m n) = 0 := (h4 _ sZ).2.2 (by unfold Zf; rw [mixed_Vp]; ring)
  have zz : ∀ x z : ℤ, (x, z) ∈ S → Zf m n ⬝ᵥ site (x, z) = 0 →
      co (Zf m n) + A x * c1 (Zf m n) + C z * c3 (Zf m n) = 0 := fun x z hs h0 => by
    have := sz _ sZ x z hs h0; rw [Z2, Z4] at this; linarith
  obtain ⟨ha, he⟩ := ray_plus hm hn (pos_of (h1 _ sZ) (by unfold Zf; rw [mixed_Um]; omega))
    (pos_of (h3 _ sZ) (by unfold Zf; rw [mixed_Vm]; omega)) qA qC
    (zz _ _ z0 (by unfold Zf; rw [ev_mixed]; ring)) (zz _ _ z1 (by unfold Zf; rw [ev_mixed]; ring))
    (zz _ _ z2 (by unfold Zf; rw [ev_mixed]; ring)) (zz _ _ z3 (by unfold Zf; rw [ev_mixed]; ring))
  obtain ⟨sa, sb⟩ := ray_sign hm P qA qB ha hb
  obtain ⟨se, sd⟩ := ray_sign hn Q qC qD he hd
  refine ⟨a0, a1, a2, b0, b1, b2, e0, e1, e2, d0, d1, d2, fun s hs => ?_, ha, hb, sa, sb, he, hd, se, sd⟩
  obtain ⟨u1, u2, u3, u4⟩ := h.box s hs
  exact ⟨(hAB s hs).1.trans (qA _ u1 u2), (hAB s hs).2.trans (qB _ u1 u2), (hCD s hs).1.trans (qC _ u3 u4),
    (hCD s hs).2.trans (qD _ u3 u4)⟩

end RatPU
