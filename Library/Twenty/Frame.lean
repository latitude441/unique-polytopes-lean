/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Twenty.Shift

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Twenty.Frame: the incidences force a frame.
SOURCE: a longer proof in words that is not in this repository, section "Incidences forcing a frame in an arbitrary realization", equations (2), (3), (5). (Equation (4) is in Library.Twenty.Coefficients.)
NAMES. y 1, y 15 are the two U; y 8, y 17, y 12, y 9 are C at the indices 0, 1, 2, 3. `Par` holds the scalars x, y, z, w, d, e, t of the source as functions of the index.
The statements are at index 0; `All P y p` is P at the four indices.
HAND PROOF. In the doc comment of each lemma. The method is always the same: a 2-face gives one linear relation of four vertices (`quad`), facet forms give
independent vertices, and coefficients are compared.
FIDELITY. `nf` : every configuration with the table R20 has positive factors after which the formulas (2), (3) for A, B, D hold at all four indices and
U + J = C + C_+ + C_* + C_-.
-/

namespace PT4
namespace R20
open T21

/-- the scalars at the indices 0, .., 3 -/
structure Par where
  X : ℕ → ℝ
  Y : ℕ → ℝ
  Z : ℕ → ℝ
  W : ℕ → ℝ
  D : ℕ → ℝ
  E : ℕ → ℝ
  T : ℕ → ℝ
def Par.sh (p : Par) : Par := ⟨fun i => p.X (s4 i), fun i => p.Y (s4 i), fun i => p.Z (s4 i), fun i => p.W (s4 i), fun i => p.D (s4 i), fun i => p.E (s4 i), fun i => p.T (s4 i)⟩
theorem Par.sh4 (p : Par) : p.sh.sh.sh.sh = p := by
  simp only [Par.sh, s44]

/-- P at the four indices -/
def All (P : (ℕ → E5) → Par → Prop) (y : ℕ → E5) (p : Par) : Prop :=
  P y p ∧ P (ys y) p.sh ∧ P (ys (ys y)) p.sh.sh ∧ P (ys (ys (ys y))) p.sh.sh.sh

theorem All.sh {P : (ℕ → E5) → Par → Prop} {y : ℕ → E5} {p : Par} (h : All P y p) : All P (ys y) p.sh :=
  ⟨h.2.1, h.2.2.1, h.2.2.2, by rw [ys4, Par.sh4]; exact h.1⟩

/-- the first form: B = -J + x C_- + y C, A = B + z U - w C, D = A - d U + e C_* -/
structure Fm0 (y : ℕ → E5) (p : Par) : Prop where
  pos : 0 < p.X 0 ∧ 0 < p.Y 0 ∧ 0 < p.Z 0 ∧ 0 < p.W 0 ∧ 0 < p.D 0 ∧ 0 < p.E 0
  B : y 7 = p.X 0 • y 9 + p.Y 0 • y 8 - y 15
  A : y 2 = y 7 + p.Z 0 • y 1 - p.W 0 • y 8
  D : y 14 = y 2 - p.D 0 • y 1 + p.E 0 • y 12

/-- the second form, equations (2) and (3): A = -J + x C_- + t C + z U, D = A + d (x_- C_* - U), t = y - z x_+ -/
structure Fm (y : ℕ → E5) (p : Par) : Prop where
  pos : 0 < p.X 0 ∧ 0 < p.Z 0 ∧ 0 < p.D 0 ∧ 0 < p.T 0
  YT : p.Y 0 = p.T 0 + p.Z 0 * p.X 1
  B : y 7 = p.X 0 • y 9 + p.Y 0 • y 8 - y 15
  A : y 2 = p.X 0 • y 9 + p.T 0 • y 8 + p.Z 0 • y 1 - y 15
  D : y 14 = y 2 + p.D 0 • (p.X 3 • y 12 - y 1)

/-- equation (5) -/
def F5 (y : ℕ → E5) : Prop := y 1 + y 15 = y 8 + y 17 + y 12 + y 9
theorem F5.sh {y : ℕ → E5} (h : F5 y) : F5 (ys y) := by
  show y 15 + y 1 = y 17 + y 12 + y 9 + y 8
  rw [add_comm (y 15), h]; abel

/-- **Lemma 1.** HAND PROOF. The polygon (J, C_-, B, C) gives C = p J - q C_- + r B, so (r/p) B = (q/p) C_- + (1/p) C - J.
The polygon (U, A, B, C) gives C = p' U - q' A + r' B; times b/r' with b = r/p: (q' b/r') A = b B + (p' b/r') U - (b/r') C.
The polygon (U, A, D, C_*) gives C_* = p'' U - q'' A + r'' D; times a/q'' with a = q' b/r': (r'' a/q'') D = a A - (p'' a/q'') U + (a/q'') C_*.
All of p, q, r, .. are positive. -/
theorem step0 {x : ℕ → E5} (R : RR x) : ∃ b a δ X Y Z W D E : ℝ, (0 < b ∧ 0 < a ∧ 0 < δ) ∧ (0 < X ∧ 0 < Y ∧ 0 < Z ∧ 0 < W ∧ 0 < D ∧ 0 < E) ∧
    b • x 7 = X • x 9 + Y • x 8 - x 15 ∧ a • x 2 = b • x 7 + Z • x 1 - W • x 8 ∧ δ • x 14 = a • x 2 - D • x 1 + E • x 12 := by
  obtain ⟨h, R⟩ := R
  obtain ⟨p, q, r, hp, hq, hr, e1⟩ := quad R 15 9 7 8 14 23 15 6 1 10 0 rfl
  obtain ⟨p', q', r', hp', hq', hr', e2⟩ := quad R 1 2 7 8 1 11 7 6 14 16 0 rfl
  obtain ⟨p'', q'', r'', hp'', hq'', hr'', e3⟩ := quad R 1 2 14 12 7 8 1 6 16 0 3 rfl
  have hb : 0 < r / p := div_pos hr hp
  obtain ⟨b, eb⟩ : ∃ b, b = r / p := ⟨_, rfl⟩
  rw [← eb] at hb
  have ha : 0 < q' * b / r' := div_pos (mul_pos hq' hb) hr'
  obtain ⟨a, ea⟩ : ∃ a, a = q' * b / r' := ⟨_, rfl⟩
  rw [← ea] at ha
  refine ⟨b, a, r'' * a / q'', q / p, 1 / p, p' * b / r', b / r', p'' * a / q'', a / q'', ⟨hb, ha, by positivity⟩,
    ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity⟩, ?_, ?_, ?_⟩
  · funext i
    have k := congrFun e1 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at k ⊢
    rw [eb]; field_simp; linarith
  · funext i
    have k := congrFun e2 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at k ⊢
    rw [ea]; field_simp; linarith
  · funext i
    have k := congrFun e3 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at k ⊢
    field_simp; linarith

/-- **Lemma 2.** HAND PROOF. `step0` at the four shifts of the configuration gives factors b_i, a_i, d_i on B, A, D at the index i, and the factor 1 is put on the
six vectors U, C. The three relations at the index i are the relations of `Fm0`. -/
theorem scale0 {x : ℕ → E5} (R : RR x) : ∃ (c : ℕ → ℝ) (p : Par), (∀ v, 0 < c v) ∧ (c 1 = 1 ∧ c 15 = 1 ∧ c 8 = 1 ∧ c 17 = 1 ∧ c 12 = 1 ∧ c 9 = 1) ∧
    All Fm0 (fun v => c v • x v) p := by
  obtain ⟨b0, a0, d0, X0, Y0, Z0, W0, D0, E0, ⟨hb0, ha0, hd0⟩, P0, eB0, eA0, eD0⟩ := step0 R
  obtain ⟨b1, a1, d1, X1, Y1, Z1, W1, D1, E1, ⟨hb1, ha1, hd1⟩, P1, eB1, eA1, eD1⟩ := step0 R.sh
  obtain ⟨b2, a2, d2, X2, Y2, Z2, W2, D2, E2, ⟨hb2, ha2, hd2⟩, P2, eB2, eA2, eD2⟩ := step0 R.sh.sh
  obtain ⟨b3, a3, d3, X3, Y3, Z3, W3, D3, E3, ⟨hb3, ha3, hd3⟩, P3, eB3, eA3, eD3⟩ := step0 R.sh.sh.sh
  refine ⟨fun v => [d1, 1, a0, a2, 1, d3, d2, b0, 1, 1, b3, 1, 1, b2, d0, 1, b1, 1, a1, a3].getD v 1,
    ⟨fun i => [X0, X1, X2, X3].getD i 0, fun i => [Y0, Y1, Y2, Y3].getD i 0, fun i => [Z0, Z1, Z2, Z3].getD i 0, fun i => [W0, W1, W2, W3].getD i 0,
      fun i => [D0, D1, D2, D3].getD i 0, fun i => [E0, E1, E2, E3].getD i 0, fun _ => 0⟩,
    fun v => getD_pos _ ?_ v, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨P0, ?_, ?_, ?_⟩, ⟨P1, ?_, ?_, ?_⟩, ⟨P2, ?_, ?_, ?_⟩, ⟨P3, ?_, ?_, ?_⟩⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> first | exact one_pos | assumption
  · show b0 • x 7 = X0 • ((1 : ℝ) • x 9) + Y0 • ((1 : ℝ) • x 8) - (1 : ℝ) • x 15
    simp only [one_smul]; exact eB0
  · show a0 • x 2 = b0 • x 7 + Z0 • ((1 : ℝ) • x 1) - W0 • ((1 : ℝ) • x 8)
    simp only [one_smul]; exact eA0
  · show d0 • x 14 = a0 • x 2 - D0 • ((1 : ℝ) • x 1) + E0 • ((1 : ℝ) • x 12)
    simp only [one_smul]; exact eD0
  · show b1 • x 16 = X1 • ((1 : ℝ) • x 8) + Y1 • ((1 : ℝ) • x 17) - (1 : ℝ) • x 1
    simp only [one_smul]; exact eB1
  · show a1 • x 18 = b1 • x 16 + Z1 • ((1 : ℝ) • x 15) - W1 • ((1 : ℝ) • x 17)
    simp only [one_smul]; exact eA1
  · show d1 • x 0 = a1 • x 18 - D1 • ((1 : ℝ) • x 15) + E1 • ((1 : ℝ) • x 9)
    simp only [one_smul]; exact eD1
  · show b2 • x 13 = X2 • ((1 : ℝ) • x 17) + Y2 • ((1 : ℝ) • x 12) - (1 : ℝ) • x 15
    simp only [one_smul]; exact eB2
  · show a2 • x 3 = b2 • x 13 + Z2 • ((1 : ℝ) • x 1) - W2 • ((1 : ℝ) • x 12)
    simp only [one_smul]; exact eA2
  · show d2 • x 6 = a2 • x 3 - D2 • ((1 : ℝ) • x 1) + E2 • ((1 : ℝ) • x 8)
    simp only [one_smul]; exact eD2
  · show b3 • x 10 = X3 • ((1 : ℝ) • x 12) + Y3 • ((1 : ℝ) • x 9) - (1 : ℝ) • x 1
    simp only [one_smul]; exact eB3
  · show a3 • x 19 = b3 • x 10 + Z3 • ((1 : ℝ) • x 15) - W3 • ((1 : ℝ) • x 9)
    simp only [one_smul]; exact eA3
  · show d3 • x 5 = a3 • x 19 - D3 • ((1 : ℝ) • x 15) + E3 • ((1 : ℝ) • x 17)
    simp only [one_smul]; exact eD3

/-- **Lemma 3.** w = z x_+. HAND PROOF. The polygon (A, B, B_+, C_+) gives C_+ = p A - q B + r B_+. Put A = B + z U - w C and B_+ = x_+ C + y_+ C_+ - U:
(p - q) B + (p z - r) U + (r x_+ - p w) C + (r y_+ - 1) C_+ = 0. The vertices 7, 8, 1, 17 are independent (triangular for the forms 10, 9, 12, 0),
so p z = r and p w = r x_+. Cancel p. -/
theorem wEq {y : ℕ → E5} {p : Par} (R : RR y) (H : All Fm0 y p) : p.W 0 = p.Z 0 * p.X 1 := by
  obtain ⟨h, R⟩ := R
  obtain ⟨p', q, r, hp, hq, hr, e⟩ := quad R 2 7 16 17 11 12 1 17 10 0 1 rfl
  have A0 : y 2 = y 7 + p.Z 0 • y 1 - p.W 0 • y 8 := H.1.A
  have B1 : y 16 = p.X 1 • y 8 + p.Y 1 • y 17 - y 1 := H.2.1.B
  have li : LinearIndependent ℝ ![y 7, y 8, y 1, y 17] :=
    Z.li4 (p := h 10) (q := h 9) (r := h 12) (pq R 10 7 rfl).ne' (zq R 10 8 rfl) (zq R 10 1 rfl) (zq R 10 17 rfl) (pq R 9 8 rfl).ne' (zq R 9 1 rfl) (zq R 9 17 rfl)
      (pq R 12 1 rfl).ne' (zq R 12 17 rfl) (Z.ne_of_dot (pq R 0 17 rfl))
  rw [A0, B1] at e
  obtain ⟨-, k2, k3, -⟩ := cmp4 li (p := p' - q) (q := r * p.X 1 - p' * p.W 0) (r := p' * p.Z 0 - r) (s := r * p.Y 1 - 1) (by
    funext i
    have k := congrFun e i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at k ⊢
    linarith)
  refine mul_left_cancel₀ hp.ne' ?_
  linear_combination -k2 - p.X 1 * k3

/-- **Lemma 4.** e = d x_-. HAND PROOF. The polygon (A, D, B_-, C_-) gives C_- = p A - q D + r B_-. Put D = A - d U + e C_* and B_- = x_- C_* + y_- C_- - U:
(p - q) A + (r x_- - q e) C_* + (q d - r) U + (r y_- - 1) C_- = 0. The vertices 2, 12, 1, 9 are independent (triangular for the forms 5, 2, 3, 0),
so q d = r and q e = r x_-. Cancel q. -/
theorem eEq {y : ℕ → E5} {p : Par} (R : RR y) (H : All Fm0 y p) : p.E 0 = p.D 0 * p.X 3 := by
  obtain ⟨h, R⟩ := R
  obtain ⟨p', q, r, hp, hq, hr, e⟩ := quad R 2 14 10 9 6 8 7 21 3 1 3 rfl
  have D0 : y 14 = y 2 - p.D 0 • y 1 + p.E 0 • y 12 := H.1.D
  have B3 : y 10 = p.X 3 • y 12 + p.Y 3 • y 9 - y 1 := H.2.2.2.B
  have li : LinearIndependent ℝ ![y 2, y 12, y 1, y 9] :=
    Z.li4 (p := h 5) (q := h 2) (r := h 3) (pq R 5 2 rfl).ne' (zq R 5 12 rfl) (zq R 5 1 rfl) (zq R 5 9 rfl) (pq R 2 12 rfl).ne' (zq R 2 1 rfl) (zq R 2 9 rfl)
      (pq R 3 1 rfl).ne' (zq R 3 9 rfl) (Z.ne_of_dot (pq R 0 9 rfl))
  rw [D0, B3] at e
  obtain ⟨-, k2, k3, -⟩ := cmp4 li (p := p' - q) (q := r * p.X 3 - q * p.E 0) (r := q * p.D 0 - r) (s := r * p.Y 3 - 1) (by
    funext i
    have k := congrFun e i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at k ⊢
    linarith)
  refine mul_left_cancel₀ hq.ne' ?_
  linear_combination -k2 - p.X 3 * k3

/-- the scalars of the second form: t = y - z x_+ -/
def Par.tf (p : Par) : Par := ⟨p.X, p.Y, p.Z, p.W, p.D, p.E, fun i => p.Y i - p.Z i * p.X (s4 i)⟩

/-- `toFm` at one index. HAND PROOF. See `toFm`. -/
theorem toFm1 {y : ℕ → E5} {p : Par} (R : RR y) (H : All Fm0 y p) : Fm y p.tf := by
  have w := wEq R H
  have e := eEq R H
  obtain ⟨hX, hY, hZ, hW, hD, hE⟩ := H.1.pos
  have B0 := H.1.B
  have A0 := H.1.A
  have D0 := H.1.D
  have A : y 2 = p.X 0 • y 9 + (p.Y 0 - p.Z 0 * p.X 1) • y 8 + p.Z 0 • y 1 - y 15 := by
    rw [A0, B0, w]; module
  obtain ⟨h, R⟩ := R
  refine ⟨⟨hX, hZ, hD, ?_⟩, ?_, B0, A, ?_⟩
  · show 0 < p.Y 0 - p.Z 0 * p.X 1
    have k := congrArg (fun v => h 2 ⬝ᵥ v) A
    simp only [dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] at k
    rw [zq R 2 9 rfl, zq R 2 1 rfl] at k
    have k1 := pq R 2 2 rfl
    have k2 := pq R 2 15 rfl
    exact Z.pl (b := h 2 ⬝ᵥ y 8) (by linarith) (pq R 2 8 rfl)
  · show p.Y 0 = p.Y 0 - p.Z 0 * p.X 1 + p.Z 0 * p.X 1
    ring
  · show y 14 = y 2 + p.D 0 • (p.X 3 • y 12 - y 1)
    rw [D0, e]; module

/-- **Lemma 5.** The second form. HAND PROOF. Put t = y - z x_+ at each index. With w = z x_+ and e = d x_- the formulas of `Fm0` become those of `Fm`. The form of
facet 2 is 0 on C_-, U and positive on A, J, C. At A = -J + x C_- + t C + z U it gives t h(C) = h(A) + h(J) > 0, so t > 0. The other three indices are the shifts. -/
theorem toFm {y : ℕ → E5} {p : Par} (R : RR y) (H : All Fm0 y p) : ∃ q : Par, All Fm y q := by
  exact ⟨p.tf, toFm1 R H, toFm1 R.sh H.sh, toFm1 R.sh.sh H.sh.sh, toFm1 R.sh.sh.sh H.sh.sh.sh⟩

/-- **Lemma 6.** Equation (3), second part. HAND PROOF. The polygon (B_-, C_-, D_+, A) gives A = p B_- - q C_- + s D_+, and B_- = K + y_- C_- with K = x_- C_* - U. So
D_+ = (1/s) A - (p/s) K + ((q - p y_-)/s) C_-. -/
theorem dPlus {y : ℕ → E5} {p : Par} (R : RR y) (H : All Fm y p) : ∃ r β g : ℝ, 0 < r ∧ 0 < β ∧ y 0 = r • y 2 - β • (p.X 3 • y 12 - y 1) + g • y 9 := by
  obtain ⟨h, R⟩ := R
  obtain ⟨p', q, s, hp, hq, hs, e⟩ := quad R 10 9 0 2 6 8 3 2 9 1 3 rfl
  have B3 : y 10 = p.X 3 • y 12 + p.Y 3 • y 9 - y 1 := H.2.2.2.B
  refine ⟨1 / s, p' / s, (q - p' * p.Y 3) / s, by positivity, by positivity, ?_⟩
  rw [B3] at e
  funext i
  have k := congrFun e i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at k ⊢
  field_simp; linarith

/-- **Lemma 7.** The relation of the six vectors U, C. HAND PROOF. `Fm` at the index 1 gives D_+ = -U + x_+ C + t_+ C_+ + z_+ J + d_+ (x C_- - J). `dPlus` gives
D_+ = r A - b (x_- C_* - U) + g C_- with A = -J + x C_- + t C + z U. The difference is the relation. -/
theorem relv {y : ℕ → E5} {p : Par} (R : RR y) (H : All Fm y p) : ∃ r β g : ℝ, 0 < r ∧ 0 < β ∧
    (1 + r * p.Z 0 + β) • y 1 + (p.D 1 - p.Z 1 - r) • y 15 =
      (p.X 1 - r * p.T 0) • y 8 + p.T 1 • y 17 + (β * p.X 3) • y 12 + (p.X 0 * p.D 1 - r * p.X 0 - g) • y 9 := by
  obtain ⟨r, β, g, hr, hβ, e⟩ := dPlus R H
  have A0 : y 2 = p.X 0 • y 9 + p.T 0 • y 8 + p.Z 0 • y 1 - y 15 := H.1.A
  have A1 : y 18 = p.X 1 • y 8 + p.T 1 • y 17 + p.Z 1 • y 15 - y 1 := H.2.1.A
  have D1 : y 0 = y 18 + p.D 1 • (p.X 0 • y 9 - y 15) := H.2.1.D
  refine ⟨r, β, g, hr, hβ, ?_⟩
  rw [D1, A0, A1] at e
  funext i
  have k := congrFun e i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at k ⊢
  linarith

/-- **Lemma 8.** Five of the six vectors are independent. HAND PROOF. Let a J + b C + c U + d C_+ + e C_- = 0. Multiply by x > 0 and put x C_- = A - t C - z U + J:
(x a + e) J + (x b - e t) C + (x c - e z) U + x d C_+ + e A = 0. The vertices 15, 8, 1, 17, 2 are independent (`indep5`), so e = 0 and then a = b = c = d = 0. -/
theorem li9 {y : ℕ → E5} {p : Par} (R : RR y) (H : All Fm y p) : LinearIndependent ℝ ![y 15, y 8, y 1, y 17, y 9] := by
  obtain ⟨h, R⟩ := R
  have hX := H.1.pos.1
  have A0 := H.1.A
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_five] at hc
  have hc' : c 0 • y 15 + c 1 • y 8 + c 2 • y 1 + c 3 • y 17 + c 4 • y 9 = 0 := hc
  obtain ⟨k0, k1, k2, k3, k4⟩ := cmp5 (indep5 R) (p := p.X 0 * c 0 + c 4) (q := p.X 0 * c 1 - c 4 * p.T 0) (r := p.X 0 * c 2 - c 4 * p.Z 0) (s := p.X 0 * c 3)
    (t := c 4) (by
      funext i
      have k := congrFun hc' i
      have a := congrFun A0 i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at k a ⊢
      linear_combination p.X 0 * k + c 4 * a)
  rw [k4, zero_mul, sub_zero] at k1 k2
  rw [k4, add_zero] at k0
  have z : ∀ {a : ℝ}, p.X 0 * a = 0 → a = 0 := fun h => (mul_eq_zero.mp h).resolve_left hX.ne'
  intro i
  fin_cases i
  · exact z k0
  · exact z k1
  · exact z k2
  · exact z k3
  · exact k4

/-- `relv` with names for the coefficients. HAND PROOF. a = 1 + r z + b, t = t_+, m = b x_- are positive. -/
theorem relv' {y : ℕ → E5} {p : Par} (R : RR y) (H : All Fm y p) : ∃ a j k t m q : ℝ, 0 < a ∧ 0 < t ∧ 0 < m ∧
    a • y 1 + j • y 15 = k • y 8 + t • y 17 + m • y 12 + q • y 9 := by
  obtain ⟨r, β, g, hr, hβ, e⟩ := relv R H
  have hZ : 0 < p.Z 0 := H.1.pos.2.1
  have hT : 0 < p.T 1 := H.2.1.pos.2.2.2
  have hX : 0 < p.X 3 := H.2.2.2.pos.1
  exact ⟨_, _, _, _, _, _, by positivity, hT, mul_pos hβ hX, e⟩

/-- **Lemma 9.** The sign step. HAND PROOF. `relv` is a U + p J = k C + t C_+ + m C_* + q C_- with a, t, m > 0. The same at the indices 1 and 2:
a1 J + p1 U = k1 C_+ + t1 C_* + m1 C_- + q1 C and a2 U + p2 J = k2 C_* + t2 C_- + m2 C + q2 C_+, with a1, t1, m1, a2, t2, m2 > 0. Eliminate C_* from 0 and 1, and from
0 and 2. The five other vectors are independent (`li9`), so t1 p = m a1, t1 q = m m1, k2 a = m a2, k2 k = m m2. So p, q > 0, k2 > 0 and k > 0. -/
theorem posrel {y : ℕ → E5} {p : Par} (R : RR y) (H : All Fm y p) : ∃ u0 u1 g8 g17 g12 g9 : ℝ, (0 < u0 ∧ 0 < u1 ∧ 0 < g8 ∧ 0 < g17 ∧ 0 < g12 ∧ 0 < g9) ∧
    u0 • y 1 + u1 • y 15 = g8 • y 8 + g17 • y 17 + g12 • y 12 + g9 • y 9 := by
  obtain ⟨a, j, k, t, m, q, ha, ht, hm, e0⟩ := relv' R H
  obtain ⟨a1, j1, k1, t1, m1, q1, ha1, ht1, hm1, e1⟩ := relv' R.sh H.sh
  obtain ⟨a2, j2, k2, t2, m2, q2, ha2, ht2, hm2, e2⟩ := relv' R.sh.sh H.sh.sh
  have e1' : a1 • y 15 + j1 • y 1 = k1 • y 17 + t1 • y 12 + m1 • y 9 + q1 • y 8 := e1
  have e2' : a2 • y 1 + j2 • y 15 = k2 • y 12 + t2 • y 9 + m2 • y 8 + q2 • y 17 := e2
  have li := li9 R H
  obtain ⟨u1, -, -, -, u5⟩ := cmp5 li (p := t1 * j - m * a1) (q := m * q1 - t1 * k) (r := t1 * a - m * j1) (s := m * k1 - t1 * t) (t := m * m1 - t1 * q) (by
    funext i
    have c0 := congrFun e0 i
    have c1 := congrFun e1' i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at c0 c1 ⊢
    linear_combination t1 * c0 - m * c1)
  obtain ⟨-, w2, w3, -, -⟩ := cmp5 li (p := k2 * j - m * j2) (q := m * m2 - k2 * k) (r := k2 * a - m * a2) (s := m * q2 - k2 * t) (t := m * t2 - k2 * q) (by
    funext i
    have c0 := congrFun e0 i
    have c2 := congrFun e2' i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at c0 c2 ⊢
    linear_combination k2 * c0 - m * c2)
  have hj : 0 < j := Z.pl (b := t1) (by linarith [mul_pos hm ha1]) ht1
  have hq : 0 < q := Z.pl (b := t1) (by linarith [mul_pos hm hm1]) ht1
  have hk2 : 0 < k2 := Z.pl (b := a) (by linarith [mul_pos hm ha2]) ha
  have hk : 0 < k := Z.pl (b := k2) (by linarith [mul_pos hm hm2]) hk2
  exact ⟨a, j, k, t, m, q, ⟨ha, hj, hk, ht, hm, hq⟩, e0⟩

/-- **Lemma 10. The normal form.** HAND PROOF. `scale0` and `toFm` give the form `Fm` after positive factors c, and `posrel` a relation of the six vectors with positive
coefficients. Put these coefficients on the six vectors (factors d). The new configuration has the table R20 and the relation (5). `scale0` and `toFm` again give the
form `Fm`; the new factors c' are 1 on the six vectors, so (5) stays. The factors are c' d c. -/
theorem nf {x : ℕ → E5} (R : RR x) : ∃ (c : ℕ → ℝ) (p : Par), (∀ v, 0 < c v) ∧ All Fm (fun v => c v • x v) p ∧ F5 (fun v => c v • x v) := by
  obtain ⟨c, p, hc, -, H⟩ := scale0 R
  have R1 := rescale R hc
  obtain ⟨q, H1⟩ := toFm R1 H
  obtain ⟨u0, u1, g8, g17, g12, g9, ⟨h0, h1, h8, h17, h12, h9⟩, e⟩ := posrel R1 H1
  obtain ⟨d, ed⟩ : ∃ d : ℕ → ℝ, d = fun v => [1, u0, 1, 1, 1, 1, 1, 1, g8, g9, 1, 1, g12, 1, 1, u1, 1, g17, 1, 1].getD v 1 := ⟨_, rfl⟩
  have hd : ∀ v, 0 < d v := by
    intro v
    rw [ed]
    refine getD_pos _ (fun a ha => ?_) v
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> first | exact one_pos | assumption
  have R2 := rescale R1 hd
  obtain ⟨c', p', hc', ⟨i1, i15, i8, i17, i12, i9⟩, H'⟩ := scale0 R2
  obtain ⟨q', H2⟩ := toFm (rescale R2 hc') H'
  have E : (fun v => (c' v * (d v * c v)) • x v) = fun v => c' v • (d v • (c v • x v)) := by
    funext v; rw [mul_smul, mul_smul]
  refine ⟨fun v => c' v * (d v * c v), q', fun v => mul_pos (hc' v) (mul_pos (hd v) (hc v)), ?_⟩
  show All Fm (fun v => (c' v * (d v * c v)) • x v) q' ∧ F5 (fun v => (c' v * (d v * c v)) • x v)
  rw [E]
  refine ⟨H2, ?_⟩
  show c' 1 • (d 1 • (c 1 • x 1)) + c' 15 • (d 15 • (c 15 • x 15)) = c' 8 • (d 8 • (c 8 • x 8)) + c' 17 • (d 17 • (c 17 • x 17)) + c' 12 • (d 12 • (c 12 • x 12)) +
    c' 9 • (d 9 • (c 9 • x 9))
  rw [i1, i15, i8, i17, i12, i9, ed]
  simp only [one_smul]
  exact e

end R20
end PT4
