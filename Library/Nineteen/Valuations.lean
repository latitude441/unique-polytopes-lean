/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Nineteen.Checker

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Nineteen.Valuations: valuations given by trees of reals.
SOURCE: the same as Library.Nineteen.Checker. HAND PROOF. A tree t of reals gives the valuation S * t.at; the relations and boxes are checked entry by entry.
FIDELITY. Bookkeeping only.
-/

namespace PT4
namespace R19

/-- binary trees of reals -/
inductive TR where
  | nil : TR
  | nd (a : ℝ) (L R : TR) : TR

def TR.at : TR → P → ℝ
  | .nil, _ => 0
  | .nd a _ _, .h => a
  | .nd _ L _, .l p => L.at p
  | .nd _ _ R, .r p => R.at p

/-- all entries are nonnegative -/
def TR.Nn : TR → Prop
  | .nil => True
  | .nd a L R => 0 ≤ a ∧ L.Nn ∧ R.Nn

theorem TR.Nn.at : ∀ {t : TR}, t.Nn → ∀ p, 0 ≤ t.at p
  | .nil, _, _ => le_refl _
  | .nd _ _ _, h, .h => h.1
  | .nd _ _ _, h, .l p => h.2.1.at p
  | .nd _ _ _, h, .r p => h.2.2.at p

/-- one relation, not scaled -/
def Hv (k : Nat) (c a b : ℝ) : Prop := (k = 0 → c = a + b) ∧ (k = 1 → c = a * b)
theorem Hv0 {c a b : ℝ} (h : c = a + b) : Hv 0 c a b := ⟨fun _ => h, fun h => absurd h (by decide)⟩
theorem Hv1 {c a b : ℝ} (h : c = a * b) : Hv 1 c a b := ⟨fun h => absurd h (by decide), fun _ => h⟩
theorem Hv.s {c a b : ℝ} (h : Hv 0 c a b) : c = a + b := h.1 rfl
theorem Hv.m {c a b : ℝ} (h : Hv 1 c a b) : c = a * b := h.2 rfl

def RT.Ev (t : TR) : RT → Prop
  | .nil => True
  | .nd k z x y L R => Hv k (t.at z) (t.at x) (t.at y) ∧ L.Ev t ∧ R.Ev t

/-- the scaled valuation -/
def TR.val (t : TR) (S : Nat) (p : P) : ℝ := S * t.at p

theorem TR.val_nn {t : TR} (h : t.Nn) (S : Nat) : ∀ p, 0 ≤ t.val S p := fun p => mul_nonneg (Nat.cast_nonneg S) (h.at p)

theorem RT.Ev.ok {t : TR} (S : Nat) : ∀ {r : RT}, r.Ev t → r.Ok (t.val S) S
  | .nil, _ => trivial
  | .nd k z x y L R, h => ⟨⟨fun e => by show (S : ℝ) * _ = S * _ + S * _; rw [h.1.1 e]; ring, fun e => by show (S : ℝ) * (S * _) = S * _ * (S * _); rw [h.1.2 e]; ring⟩, h.2.1.ok S, h.2.2.ok S⟩

/-- the box in unscaled form -/
def T.Bx (S : Nat) : T → TR → Prop
  | .nil, _ => True
  | .nd _ _ _ _, .nil => False
  | .nd a b L R, .nd c L' R' => ((a = 0 ∨ (a : ℝ) ≤ S * c) ∧ (b = 0 ∨ (S : ℝ) * c ≤ b)) ∧ L.Bx S L' ∧ R.Bx S R'

theorem T.Bx.ok {S : Nat} : ∀ {b : T} {t : TR}, b.Bx S t → t.Nn → b.Ok (t.val S) id
  | b, t, h, hn => go b t (fun p => p) (t.val S) (fun _ => rfl) h hn
where
  go : ∀ (b : T) (t : TR) (g : P → P) (v : P → ℝ), (∀ p, v (g p) = S * t.at p) → b.Bx S t → t.Nn → b.Ok v g
  | .nil, _, _, _, _, _, _ => trivial
  | .nd _ _ _ _, .nil, _, _, _, h, _ => h.elim
  | .nd a b L R, .nd c L' R', g, v, e, h, hn => by
    refine ⟨⟨?_, fun hb => ?_⟩, go L L' _ v (fun p => e (.l p)) h.2.1 hn.2.1, go R R' _ v (fun p => e (.r p)) h.2.2 hn.2.2⟩
    · rw [e .h]
      rcases h.1.1 with h0 | h0
      · rw [h0, Nat.cast_zero]; exact mul_nonneg (Nat.cast_nonneg S) hn.1
      · exact h0
    · rw [e .h]
      rcases h.1.2 with h0 | h0
      · exact absurd h0 hb
      · exact h0

theorem InBox.at {t : TR} {S : Nat} {Q : List (P × Nat × Nat)} (h : InBox (t.val S) Q) {i : P} {a b : Nat} (hm : (i, a, b) ∈ Q) : (a : ℝ) ≤ S * t.at i ∧ (S : ℝ) * t.at i ≤ b := h _ hm

/-- the largest difference over a list of places -/
theorem maxd (t t' : TR) : ∀ L : List P, ∃ D : ℝ, 0 ≤ D ∧ (∀ p ∈ L, |t.at p - t'.at p| ≤ D) ∧ (D = 0 ∨ ∃ p ∈ L, |t.at p - t'.at p| = D)
  | [] => ⟨0, le_refl _, fun _ h => absurd h (by simp), .inl rfl⟩
  | p :: L => by
    obtain ⟨D, h0, h1, h2⟩ := maxd t t' L
    rcases le_total (|t.at p - t'.at p|) D with h | h
    · refine ⟨D, h0, fun q hq => ?_, h2.imp id fun ⟨q, hq, e⟩ => ⟨q, List.mem_cons_of_mem _ hq, e⟩⟩
      rcases List.mem_cons.mp hq with rfl | hq
      exacts [h, h1 q hq]
    · refine ⟨_, abs_nonneg _, fun q hq => ?_, .inr ⟨p, by simp, rfl⟩⟩
      rcases List.mem_cons.mp hq with rfl | hq
      exacts [le_refl _, (h1 q hq).trans h]

/-- the difference of two products: with means a, b and E = 1 + delta / D -/
theorem dm {D z x y z' x' y' a b ex ey ez T : ℝ} (hD : D ≠ 0) (h : z = x * y) (h' : z' = x' * y') (ha : a = (x + x') / 2) (hb : b = (y + y') / 2)
    (hx : ex = 1 + (x - x') / D) (hy : ey = 1 + (y - y') / D) (hz : ez = 1 + (z - z') / D) (hT : T = a + b) : a * ey + b * ex + 1 = ez + T := by
  rw [hT, hx, hy, hz, ha, hb, h, h']; field_simp; ring
theorem dmc {D z x y z' x' y' a b ex ey ez T : ℝ} (hD : D ≠ 0) (h : z = x * y) (h' : z' = x' * y') (ha : a = (x + x') / 2) (hb : b = (y + y') / 2)
    (hx : ex = 1 + (x - x') / D) (hy : ey = 1 + (y - y') / D) (hz : ez = 1 + (z - z') / D) (hT : T = b + a) : a * ey + b * ex + 1 = ez + T :=
  dm hD h h' ha hb hx hy hz (hT.trans (add_comm _ _))
/-- the difference of two sums -/
theorem ds {D z x y z' x' y' ex ey ez : ℝ} (hD : D ≠ 0) (h : z = x + y) (h' : z' = x' + y')
    (hx : ex = 1 + (x - x') / D) (hy : ey = 1 + (y - y') / D) (hz : ez = 1 + (z - z') / D) : ex + ey = ez + 1 := by
  rw [hx, hy, hz, h, h']; field_simp; ring

theorem half {t t' : TR} {L : List P} (h : ∀ D : ℝ, 0 < D → (∀ p ∈ L, |t.at p - t'.at p| ≤ D) → ∀ p ∈ L, |t.at p - t'.at p| ≤ D / 2) : ∀ p ∈ L, t.at p = t'.at p := by
  obtain ⟨D, h0, h1, h2⟩ := maxd t t' L
  have e : D = 0 := by
    rcases h2 with h2 | ⟨p, hp, e⟩
    · exact h2
    · by_contra hD
      have hD' : 0 < D := lt_of_le_of_ne h0 (Ne.symm hD)
      have := h D hD' h1 p hp
      linarith
  intro p hp
  have := h1 p hp
  rw [e] at this
  exact sub_eq_zero.mp (abs_nonpos_iff.mp this)

/-- entry E of a used class: bounds, and the conclusion from the target box -/
theorem eB {S : Nat} (hS : 0 < (S : ℝ)) {d D : ℝ} (hD : 0 < D) (h : |d| ≤ D) {n : Nat} (hn : (n : ℝ) = 2 * S) : 0 ≤ 1 + d / D ∧ (S : ℝ) * (1 + d / D) ≤ n := by
  obtain ⟨h1, h2⟩ := abs_le.mp h
  have a1 : -1 ≤ d / D := by rw [le_div_iff₀ hD]; linarith
  have a2 : d / D ≤ 1 := by rw [div_le_iff₀ hD]; linarith
  exact ⟨by linarith, by rw [hn]; nlinarith⟩
theorem eH {S : Nat} (hS : 0 < (S : ℝ)) {d D : ℝ} (hD : 0 < D) {m n : Nat} (hm : (m : ℝ) = S / 2) (hn : (n : ℝ) = 3 * S / 2) (h : (m : ℝ) ≤ S * (1 + d / D) ∧ (S : ℝ) * (1 + d / D) ≤ n) :
    |d| ≤ D / 2 := by
  obtain ⟨h1, h2⟩ := h
  have e : d = d / D * D := (div_mul_cancel₀ _ hD.ne').symm
  have a1 : -(1 / 2) ≤ d / D := by rw [hm] at h1; nlinarith
  have a2 : d / D ≤ 1 / 2 := by rw [hn] at h2; nlinarith
  rw [abs_le]; constructor <;> rw [e] <;> nlinarith

end R19
end PT4
