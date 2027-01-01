/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalSystems.Placement
public import Library.LocalSystems.ColumnChoice
public import Library.LocalSystems.LiftedCaps
public import Library.LocalSystems.FewRimCells

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # The columns and the caps of the arithmetic system of a system of equations

HAND PROOF. The extra columns are the two columns of each name. The caps are: one chord cap for each printed chord (`Pc`, `pq`), and one square cap for each a in S. The four columns {c₁, c₂}, {c₃, c₄} of a printed chord have different numbers x₁ + x₂ = x₃ + x₄, and the equation holds at all solutions (`pq_ok`). We name them such that x₁ < x₃ < x₄ < x₂ (`exists_cd`): this changes the order in the pairs or the order of the pairs, and does not change the condition that the two vectors are parallel.
The chord cap has a row distance B such that all rim cells are named. The square cap for a in S is moved to h = t - 1, where t is the integer of the group of a;
its columns are the integer t - 2 and the first columns of r_a, p_a and -p_a. The columns x with x - h = r_a ± p_a - 1 are not in the grid. The placement gives (A1), (A2), (A3), (A5). For a chord cap the lifting condition and the condition in (A4) say that two vectors are parallel, and for a square cap that r' = ½p'².

FIDELITY. This is the printed choice of the caps: C₁ has exactly the caps of the printed list, and their number is `card_caps`. -/

open PT4.Arith PT4.PapLay PT4.LocSch PT4.LocSco

namespace PT4.LocSys

section
variable {I K : Type} [Fintype I] {G : NSys I K} {J Kn : ℕ} {l : K → List (Bool × Zt G)}

/-- four columns with a chord cap -/
structure Cd (W : ℤ × ℤ) (t : Nm G J Kn l → ℤ) (ζ : Zt G → ℝ) (c₁ c₂ c₃ c₄ : Cl' G J Kn l) : Prop where
  v₁ : Val W c₁
  v₂ : Val W c₂
  v₃ : Val W c₃
  v₄ : Val W c₄
  h13 : rc t ζ c₁ < rc t ζ c₃
  h34 : rc t ζ c₃ < rc t ζ c₄
  hs : rc t ζ c₁ + rc t ζ c₂ = rc t ζ c₃ + rc t ζ c₄
  sn : Snd t c₁ c₂ c₃ c₄

/-- each printed chord, with its four columns in the order x₁ < x₃ < x₄ < x₂ -/
theorem exists_cd {W : ℤ × ℤ} {t : Nm G J Kn l → ℤ} {ζ : Zt G → ℝ} {q : Qd G J Kn l} (h : Vq W t ζ q) :
    ∃ q' : Qd G J Kn l, Cd W t ζ q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 ∧ ∀ (A : Type) [CommRing A] (α : ℝ → A × A), Cr4 t ζ α q' → Cr4 t ζ α q := by
  have sw : ∀ {A : Type} [CommRing A] {a b c d : A × A}, Crs a b c d → Crs b a c d := fun {A} _ {a b c d} h => by unfold Crs at h ⊢; linear_combination -h
  have sw' : ∀ {A : Type} [CommRing A] {a b c d : A × A}, Crs a b c d → Crs a b d c := fun {A} _ {a b c d} h => by unfold Crs at h ⊢; linear_combination -h
  have sv : ∀ {A : Type} [CommRing A] {a b c d : A × A}, Crs a b c d → Crs c d a b := fun {A} _ {a b c d} h => by unfold Crs at h ⊢; linear_combination -h
  have H1 : ∀ q : Qd G J Kn l, Vq W t ζ q → rc t ζ q.1 < rc t ζ q.2.1 → rc t ζ q.2.2.1 < rc t ζ q.2.2.2 →
      ∃ q' : Qd G J Kn l, Cd W t ζ q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 ∧ ∀ (A : Type) [CommRing A] (α : ℝ → A × A), Cr4 t ζ α q' → Cr4 t ζ α q := fun q h h12 h34 => by
    rcases lt_or_gt_of_ne h.n13 with a | a
    · exact ⟨q, ⟨h.v₁, h.v₂, h.v₃, h.v₄, a, h34, h.hs, h.sn⟩, fun A _ α k => k⟩
    · exact ⟨(q.2.2.1, q.2.2.2, q.1, q.2.1), ⟨h.v₃, h.v₄, h.v₁, h.v₂, a, h12, h.hs.symm, fun A _ _ k z q => (h.sn A k z q).symm⟩, fun A _ α k => sv k⟩
  obtain ⟨c₁, c₂, c₃, c₄⟩ := q
  obtain ⟨v₁, v₂, v₃, v₄, s, n12, n13, n14, n34, sn⟩ := h
  simp only at v₁ v₂ v₃ v₄ s n12 n13 n14 n34 sn
  rcases lt_or_gt_of_ne n12 with a | a <;> rcases lt_or_gt_of_ne n34 with b | b
  · exact H1 _ ⟨v₁, v₂, v₃, v₄, s, n12, n13, n14, n34, sn⟩ a b
  · obtain ⟨q', h1, h2⟩ := H1 (c₁, c₂, c₄, c₃) ⟨v₁, v₂, v₄, v₃, s.trans (add_comm _ _), n12, n14, n13, n34.symm, fun A _ _ k z q => (sn A k z q).trans (add_comm _ _)⟩ a b
    exact ⟨q', h1, fun A _ α k => sw' (h2 A α k)⟩
  · obtain ⟨q', h1, h2⟩ := H1 (c₂, c₁, c₃, c₄) ⟨v₂, v₁, v₃, v₄, (add_comm _ _).trans s, n12.symm, fun e => n14 (by simp only at e; linarith), fun e => n13 (by simp only at e; linarith), n34, fun A _ _ k z q => (add_comm _ _).trans (sn A k z q)⟩ a b
    exact ⟨q', h1, fun A _ α k => sw (h2 A α k)⟩
  · obtain ⟨q', h1, h2⟩ := H1 (c₂, c₁, c₄, c₃) ⟨v₂, v₁, v₄, v₃, (add_comm _ _).trans (s.trans (add_comm _ _)), n12.symm, fun e => n13 (by simp only at e; linarith), fun e => n14 (by simp only at e; linarith), n34.symm, fun A _ _ k z q => (add_comm _ _).trans ((sn A k z q).trans (add_comm _ _))⟩ a b
    exact ⟨q', h1, fun A _ α k => sw (sw' (h2 A α k))⟩

/-- what the chord cap does -/
def ChP (N1 M1 : ℕ) (Y : Finset ℝ) (t : Nm G J Kn l → ℤ) (ζ : Zt G → ℝ) (c₁ c₂ c₃ c₄ : Cl' G J Kn l) (w : Ell) : Prop :=
  (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) (α : ℝ → A × A), (∀ x, ResP L α x) →
    (Lifts L (ColS N1 Y) (RowS M1) α w ↔ Mult (α (rc t ζ c₂) - α (rc t ζ c₁)) (α (rc t ζ c₄) - α (rc t ζ c₃)))) ∧
  ∀ α : ℝ → ℝ × ℝ, Fits (nn N1 Y) (mm M1) (col N1 Y) row α w → Crs (α (rc t ζ c₁)) (α (rc t ζ c₂)) (α (rc t ζ c₃)) (α (rc t ζ c₄))

/-- the four columns of the square cap are good -/
def Sq4 {A : Type} [CommRing A] (t : Nm G J Kn l → ℤ) (ζ : Zt G → ℝ) (α : ℝ → A × A) (a : {a // a ∈ G.S}) (p' r' : A) : Prop :=
  α (rc t ζ (.inr (t (.neg a) - 2))) = ((t (.neg a) : A) - 2, ((t (.neg a) : A) - 2) ^ 2) ∧ α (rc t ζ (.inl (.z (.inr a), 0))) = (r' + (t (.neg a) : A), (r' + (t (.neg a) : A)) ^ 2) ∧
  α (rc t ζ (.inl (.z (.inl a.1), 0))) = (p' + (t (.neg a) : A), (p' + (t (.neg a) : A)) ^ 2) ∧ α (rc t ζ (.inl (.neg a, 0))) = (-p' + (t (.neg a) : A), (-p' + (t (.neg a) : A)) ^ 2)

/-- what the square cap does -/
def SqP (N1 M1 : ℕ) (Y : Finset ℝ) (t : Nm G J Kn l → ℤ) (ζ : Zt G → ℝ) (a : {a // a ∈ G.S}) (w : Ell) : Prop :=
  (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) (α : ℝ → A × A) (p' r' : A), L.π p' = ζ (.inl a.1) → L.π r' = ζ (.inr a) → Sq4 t ζ α a p' r' →
    (Lifts L (ColS N1 Y) (RowS M1) α w ↔ r' = algebraMap ℝ A (1 / 2) * p' ^ 2)) ∧
  ∀ (α : ℝ → ℝ × ℝ) (p' r' : ℝ), Sq4 t ζ α a p' r' → r' + 2 ≠ 0 → Fits (nn N1 Y) (mm M1) (col N1 Y) row α w → r' = 1 / 2 * p' ^ 2

/-- the layout: the extra columns, one chord cap for each printed chord, one square cap for each a in S, and no other caps -/
structure Lay (T : ℤ) (W : ℤ × ℤ) (t : Nm G J Kn l → ℤ) (ζ : Zt G → ℝ) (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset Ell) : Prop where
  hY : ∀ y ∈ Y, 0 < y ∧ y < N1 ∧ ∀ k : ℤ, y ≠ k
  memY : ∀ y, y ∈ Y ↔ ∃ i, ∃ e : ℕ, e ≤ 1 ∧ rc t ζ (.inl (i, e)) = y
  win : ∀ n : ℤ, W.1 ≤ n → n ≤ W.2 → 0 ≤ n ∧ n ≤ N1
  cl : ∀ c, Val W c → rc t ζ c ∈ ColS N1 Y
  ch : ∀ q : Pc G J Kn l, ∃ q' : Qd G J Kn l, Cd W t ζ q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 ∧ (∀ (A : Type) [CommRing A] (α : ℝ → A × A), Cr4 t ζ α q' → Cr4 t ζ α (pq t T q)) ∧
    ∃ w ∈ C₁, ChP N1 M1 Y t ζ q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 w
  sq : ∀ a, ∃ w ∈ C₁, SqP N1 M1 Y t ζ a w
  all : ∀ w ∈ C₁, (∃ c₁ c₂ c₃ c₄, Cd W t ζ c₁ c₂ c₃ c₄ ∧ ChP N1 M1 Y t ζ c₁ c₂ c₃ c₄ w) ∨ ∃ a, SqP N1 M1 Y t ζ a w
  num : C₁.card = Nat.card (Pc G J Kn l) + G.S.card
  sys : A4 N1 M1 Y C₁ → System N1 M1 Y C₁
  a5 : A5 N1 M1 Y C₁

theorem good_of {A : Type} [CommRing A] {α : ℝ → A × A} {x y : ℝ} {v v' : A} (h : α x = (v, v ^ 2)) (e : x = y) (e' : v = v') : α y = (v', v' ^ 2) := by subst e; subst e'; exact h

/-- THE PRINTED NUMBER OF CAPS. For n unknowns p_a, of which |S| have a square, and equations with q_e terms the caps are: three for each name p_a, r_a, κ; four for each name -p_a, κ_j (0 < j < J), κ + m p_a (0 < m ≤ K), s_j (0 < j < q_e); one for κ_(J-1) and κ; one for each equation (an equation has at least two terms, or it is 0 = 0 and is left out); and one square cap for each a in S.
HAND PROOF. The caps of different indices are in different rows, so they are different. Count the indices. FIDELITY. The list is the printed one, and C₁ has no other caps (`Lay.all`). -/
theorem card_caps [Fintype K] {T : ℤ} {W : ℤ × ℤ} {t : Nm G J Kn l → ℤ} {ζ : Zt G → ℝ} {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset Ell} (Λ : Lay T W t ζ N1 M1 Y C₁) (hJ : 2 ≤ J) :
    C₁.card = 3 * (Fintype.card I + G.S.card + 1) + 4 * (G.S.card + (J - 1) + Fintype.card I * Kn + ∑ e, ((l e).length - 1)) + 1 + (Finset.univ.filter fun e : K => 2 ≤ (l e).length).card + G.S.card := by
  rw [Λ.num, card_pc hJ]

theorem exists_lay [Finite K] {t : Nm G J Kn l → ℤ} {ζ : Zt G → ℝ} {T M : ℤ} (P : Pos (nv (1 / J : ℝ) ζ) t T M (T - 2 * M, T + 3 * M)) (N : ℕ) (hN : (N : ℤ) ≤ T) (sol : G.Sol (fun a => ζ (.inl a)) fun a => ζ (.inr a))
    (hl : ∀ e, ∀ {A : Type} [CommRing A] (z : Zt G → A), ls (l e) z = ∑ a, (G.cp e a : A) * z (.inl a) + ∑ a, (G.cr e a : A) * z (.inr a))
    (hr : ∀ a : {a // a ∈ G.S}, ζ (.inr a) = 1 / 2 * ζ (.inl a.1) ^ 2) (hp : ∀ a, 2 < ζ (.inl a)) (hn : ∀ a : {a // a ∈ G.S}, NI (ζ (.inr a) + ζ (.inl a.1)) ∧ NI (ζ (.inr a) - ζ (.inl a.1)))
    (hS : ∀ a : {a // a ∈ G.S}, ζ (.inl a.1) ^ 2 ≤ M ∧ t (.z (.inl a.1)) = t (.neg a) ∧ t (.z (.inr a)) = t (.neg a) ∧
      ∀ i, ∀ e : ℕ, e ≤ 1 → nv (1 / J : ℝ) ζ i + t i + e ≠ t (.neg a) - 2 + ζ (.inr a) - ζ (.inl a.1) ∧ nv (1 / J : ℝ) ζ i + t i + e ≠ t (.neg a) - 2 + ζ (.inr a) + ζ (.inl a.1)) :
    ∃ (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset Ell), N ≤ N1 ∧ Lay T (T - 2 * M, T + 3 * M) t ζ N1 M1 Y C₁ := by
  classical
  haveI := Fintype.ofFinite (Nm G J Kn l)
  set W : ℤ × ℤ := (T - 2 * M, T + 3 * M) with hW
  have M0 := P.M0; have rm := P.room
  have M0' : (0 : ℝ) < M := by exact_mod_cast M0
  have rm' : (5 : ℝ) * M + 10 ≤ T := by exact_mod_cast rm
  let N1 : ℕ := (T + 6 * M).toNat
  have hN1 : (N1 : ℤ) = T + 6 * M := Int.toNat_of_nonneg (by omega)
  have hN1' : (N1 : ℝ) = T + 6 * M := by exact_mod_cast hN1
  let Y : Finset ℝ := Finset.univ.image fun q : Nm G J Kn l × Fin 2 => rc t ζ (.inl (q.1, (q.2 : ℕ)))
  have memY : ∀ y, y ∈ Y ↔ ∃ i, ∃ e : ℕ, e ≤ 1 ∧ rc t ζ (.inl (i, e)) = y := fun y => by
    simp only [Y, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, rfl⟩; exact ⟨q.1, q.2, by have := q.2.isLt; omega, rfl⟩
    · rintro ⟨i, e, he, rfl⟩; exact ⟨(i, ⟨e, by omega⟩), rfl⟩
  have bn : ∀ i, ∀ e : ℕ, e ≤ 1 → (T : ℝ) < rc t ζ (.inl (i, e)) ∧ rc t ζ (.inl (i, e)) < T + M := fun i e he => by
    have h1 := P.lo i; have h2 := P.hi i
    have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
    have e1 : (e : ℝ) ≤ 1 := by exact_mod_cast he
    show (T : ℝ) < nv (1 / J : ℝ) ζ i + t i + e ∧ nv (1 / J : ℝ) ζ i + t i + e < T + M
    constructor <;> linarith
  have hY : ∀ y ∈ Y, 0 < y ∧ y < N1 ∧ ∀ k : ℤ, y ≠ k := fun y hy => by
    obtain ⟨i, e, he, rfl⟩ := (memY y).1 hy
    obtain ⟨h1, h2⟩ := bn i e he
    exact ⟨by linarith, by rw [hN1']; linarith, fun k => nm_ne_int P i e k⟩
  have hg : PT4.Arith.Good N1 Y := hY
  have win : ∀ n : ℤ, W.1 ≤ n → n ≤ W.2 → 0 ≤ n ∧ n ≤ N1 := fun n h1 h2 => by simp only [hW] at h1 h2; omega
  have cl : ∀ c, Val W c → rc t ζ c ∈ ColS N1 Y := by
    rintro (⟨i, e⟩ | n) h
    · exact col_surj hg (Or.inl ((memY _).2 ⟨i, e, h, rfl⟩))
    · obtain ⟨h1, h2⟩ := win n h.1 h.2
      refine col_surj hg (Or.inr ⟨n.toNat, by omega, ?_⟩)
      show (n : ℝ) = (n.toNat : ℝ)
      rw [← Int.cast_natCast, Int.toNat_of_nonneg h1]
  have bv : ∀ c, Val W c → (T : ℝ) - 2 * M ≤ rc t ζ c ∧ rc t ζ c ≤ T + 3 * M := by
    rintro (⟨i, e⟩ | n) h
    · obtain ⟨h1, h2⟩ := bn i e h; constructor <;> linarith
    · obtain ⟨h1, h2⟩ := h
      simp only [hW] at h1 h2
      show (T : ℝ) - 2 * M ≤ (n : ℝ) ∧ (n : ℝ) ≤ T + 3 * M
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have cs : ∀ {x : ℝ}, x ∈ ColS N1 Y → x ∈ colSet N1 Y := by rintro _ ⟨s, hs, rfl⟩; exact mem_colSet.2 (col_mem hg hs)
  -- the chord caps
  choose Q hQ hQ' using fun q : Pc G J Kn l => exists_cd (pq_ok P sol hl q)
  choose B hB nmB using fun q : Pc G J Kn l => chordB_rim (colSet N1 Y) (hQ q).h13 (hQ q).h34 (hQ q).hs
  -- the square caps
  let hh : {a // a ∈ G.S} → ℝ := fun a => (t (.neg a) : ℝ) - 1
  have s1 : ∀ a, rc t ζ (.inr (t (.neg a) - 2)) = hh a - 1 := fun a => by simp only [rc, cv, hh]; push_cast; ring
  have s2 : ∀ a, rc t ζ (.inl (.z (.inr a), 0)) = hh a + ζ (.inl a.1) ^ 2 / 2 + 1 := fun a => by simp only [rc, cv, nv, hh, (hS a).2.2.1, hr a]; push_cast; ring
  have s3 : ∀ a : {a // a ∈ G.S}, rc t ζ (.inl (.z (.inl a.1), 0)) = hh a + ζ (.inl a.1) + 1 := fun a => by simp only [rc, cv, nv, hh, (hS a).2.1]; push_cast; ring
  have s4 : ∀ a : {a // a ∈ G.S}, rc t ζ (.inl (.neg a, 0)) = hh a + 1 - ζ (.inl a.1) := fun a => by simp only [rc, cv, nv, hh]; push_cast; ring
  have v1 : ∀ a, Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inr (t (.neg a) - 2)) := fun a => by
    have := P.lt (.neg a); have := P.ht (.neg a)
    constructor <;> simp only [hW] <;> omega
  have k1 : ∀ a, hh a - 1 ∈ ColS N1 Y := fun a => s1 a ▸ cl _ (v1 a)
  have k2 : ∀ a, hh a + ζ (.inl a.1) ^ 2 / 2 + 1 ∈ ColS N1 Y := fun a => s2 a ▸ cl _ (Nat.zero_le _)
  have k3 : ∀ a : {a // a ∈ G.S}, hh a + ζ (.inl a.1) + 1 ∈ ColS N1 Y := fun a => s3 a ▸ cl _ (Nat.zero_le _)
  have k4 : ∀ a : {a // a ∈ G.S}, hh a + 1 - ζ (.inl a.1) ∈ ColS N1 Y := fun a => s4 a ▸ cl _ (Nat.zero_le _)
  have no : ∀ a : {a // a ∈ G.S}, hh a + ζ (.inl a.1) ^ 2 / 2 - ζ (.inl a.1) - 1 ∉ colSet N1 Y ∧ hh a + ζ (.inl a.1) ^ 2 / 2 + ζ (.inl a.1) - 1 ∉ colSet N1 Y := fun a => by
    have r := hr a
    constructor <;> intro h <;> rcases mem_colSet.1 h with h | ⟨k, -, h⟩
    · obtain ⟨i, e, he, q⟩ := (memY _).1 h
      exact ((hS a).2.2.2 i e he).1 ((show _ = _ from q).trans (by simp only [hh]; rw [r]; ring))
    · exact (hn a).2 (k + 2 - t (.neg a)) (by simp only [hh] at h; push_cast; rw [r]; linarith)
    · obtain ⟨i, e, he, q⟩ := (memY _).1 h
      exact ((hS a).2.2.2 i e he).2 ((show _ = _ from q).trans (by simp only [hh]; rw [r]; ring))
    · exact (hn a).1 (k + 2 - t (.neg a)) (by simp only [hh] at h; push_cast; rw [r]; linarith)
  choose μ ν m0 m1 m2 nmS using fun a : {a // a ∈ G.S} => squareB_rim (colSet N1 Y) (p := ζ (.inl a.1)) (h := hh a) (hp a.1) (fun h => absurd h (no a).1) (fun h => absurd h (no a).2)
  let w : Pc G J Kn l ⊕ {a // a ∈ G.S} → Ell := Sum.elim (fun q => chordB (rc t ζ (Q q).1) (rc t ζ (Q q).2.1) (rc t ζ (Q q).2.2.2) 0 (B q)) fun a => squareB (ζ (.inl a.1)) (hh a) 0 (μ a) (ν a)
  have ok : ∀ i, Okc (ColS N1 Y) N1 (w i) := by
    rintro (q | a)
    · have b1 := bv _ (hQ q).v₁; have b2 := bv _ (hQ q).v₂
      exact chordB_ok (hQ q).h13 (hQ q).h34 (hQ q).hs (hB q) (cl _ (hQ q).v₁) (cl _ (hQ q).v₂) (cl _ (hQ q).v₃) (by linarith) (by rw [hN1']; linarith)
    · have q := (hS a).1
      have a1 : (T : ℝ) + 1 ≤ t (.neg a) := by have := P.lt (.neg a); exact_mod_cast this
      have a2 : (t (.neg a) : ℝ) < T + M := by have := P.ht (.neg a); exact_mod_cast this
      exact squareB_ok (hp a.1) (m0 a) (m1 a) (m2 a) (k1 a) (k2 a) (k3 a) (by simp only [hh]; linarith) (by simp only [hh]; rw [hN1']; linarith)
  obtain ⟨M1, d, C₁, mem, num, rows, a5, sys⟩ := place (by omega : 1 ≤ N1) hY w ok
  have rz : ∀ {z : ℝ}, z ∈ RowS M1 → ∃ k : ℤ, z = k := by rintro _ ⟨r, -, rfl⟩; exact ⟨r, by simp [row]⟩
  have CH : ∀ q : Pc G J Kn l, ChP N1 M1 Y t ζ (Q q).1 (Q q).2.1 (Q q).2.2.1 (Q q).2.2.2 (mv (w (.inl q)) (d (.inl q))) := fun q => by
    have B1 : (1 : ℝ) < B q := by have : (2 : ℝ) ≤ B q := by exact_mod_cast hB q
                                  linarith
    have nm := chordB_named (d := (d (.inl q) : ℝ)) (B := (B q : ℝ)) (hQ q).hs B1
    have r1 : (d (.inl q) : ℝ) + 1 ∈ RowS M1 := by have := rows (.inl q) (rc t ζ (Q q).1) (d (.inl q) + 1) (le_of_eq (nm _ _ (Or.inl ⟨Or.inl rfl, Or.inl (by push_cast; ring)⟩))); push_cast at this; exact this
    have r2 : (d (.inl q) : ℝ) - 1 ∈ RowS M1 := by have := rows (.inl q) (rc t ζ (Q q).1) (d (.inl q) - 1) (le_of_eq (nm _ _ (Or.inl ⟨Or.inl rfl, Or.inr (by push_cast; ring)⟩))); push_cast at this; exact this
    have r3 : (d (.inl q) : ℝ) + B q ∈ RowS M1 := by have := rows (.inl q) (rc t ζ (Q q).2.2.1) (d (.inl q) + B q) (le_of_eq (nm _ _ (Or.inr ⟨Or.inl rfl, Or.inl (by push_cast; ring)⟩))); push_cast at this; exact this
    have r4 : (d (.inl q) : ℝ) - B q ∈ RowS M1 := by have := rows (.inl q) (rc t ζ (Q q).2.2.1) (d (.inl q) - B q) (le_of_eq (nm _ _ (Or.inr ⟨Or.inl rfl, Or.inr (by push_cast; ring)⟩))); push_cast at this; exact this
    refine ⟨fun A _ _ L α R => chord_lift L (hQ q).h13 (hQ q).h34 (hQ q).hs B1 (cl _ (hQ q).v₁) (cl _ (hQ q).v₂) (cl _ (hQ q).v₃) (cl _ (hQ q).v₄) r1 r3 (R _) (R _) (R _) (R _) fun x hx z hz h => ?_,
      fun α h => chord_fits (hQ q).hs B1 (cl _ (hQ q).v₁) (cl _ (hQ q).v₂) (cl _ (hQ q).v₃) (cl _ (hQ q).v₄) r1 r2 r3 r4 h⟩
    obtain ⟨k, rfl⟩ := rz hz
    exact nmB q _ x (cs hx) k h
  have SQ : ∀ a, SqP N1 M1 Y t ζ a (mv (w (.inr a)) (d (.inr a))) := fun a => by
    have nm := fun x z => squareB_named (h := hh a) (d := (d (.inr a) : ℝ)) (hp a.1) (m0 a) (m1 a) (m2 a) x z
    have r1 : (d (.inr a) : ℝ) + b1 (μ a) (ν a) ∈ RowS M1 := by have := rows (.inr a) _ (d (.inr a) + b1 (μ a) (ν a)) (le_of_eq (nm _ _ (Or.inr (Or.inr ⟨rfl, Or.inl (by push_cast; ring)⟩)))); push_cast at this; exact this
    have r2 : (d (.inr a) : ℝ) + b2 (μ a) (ν a) ∈ RowS M1 := by have := rows (.inr a) _ (d (.inr a) + b2 (μ a) (ν a)) (le_of_eq (nm _ _ (Or.inl ⟨Or.inl rfl, Or.inl (by push_cast; ring)⟩))); push_cast at this; exact this
    have r2' : (d (.inr a) : ℝ) - b2 (μ a) (ν a) ∈ RowS M1 := by have := rows (.inr a) _ (d (.inr a) - b2 (μ a) (ν a)) (le_of_eq (nm _ _ (Or.inl ⟨Or.inl rfl, Or.inr (by push_cast; ring)⟩))); push_cast at this; exact this
    have r3 : (d (.inr a) : ℝ) + b3 (μ a) (ν a) ∈ RowS M1 := by have := rows (.inr a) _ (d (.inr a) + b3 (μ a) (ν a)) (le_of_eq (nm _ _ (Or.inr (Or.inl ⟨rfl, Or.inl (by push_cast; ring)⟩)))); push_cast at this; exact this
    refine ⟨fun A _ _ L α p' r' hp' hr' g => square_lift L (hp a.1) (m0 a) (m1 a) (m2 a) (k1 a) (k2 a) (k3 a) (k4 a) r1 r2 r2' r3 hp' (by rw [hr', hr a]; ring) (good_of g.1 (s1 a) ?_) (good_of g.2.1 (s2 a) ?_) (good_of g.2.2.1 (s3 a) ?_) (good_of g.2.2.2 (s4 a) ?_) fun x hx z hz h => ?_,
      fun α p' r' g ne h => square_fits (hp a.1) (m0 a) (m1 a) (m2 a) (k1 a) (k2 a) (k3 a) (k4 a) r1 r2 r2' r3 (good_of g.1 (s1 a) ?_) (good_of g.2.1 (s2 a) ?_) (good_of g.2.2.1 (s3 a) ?_) (good_of g.2.2.2 (s4 a) ?_) ne h⟩
    · simp only [hh, map_sub, map_intCast, map_one]; ring
    · simp only [hh, map_sub, map_intCast, map_one]; ring
    · simp only [hh, map_sub, map_intCast, map_one]; ring
    · simp only [hh, map_sub, map_intCast, map_one]; ring
    · obtain ⟨k, rfl⟩ := rz hz
      exact nmS a _ x (cs hx) k h
    · simp only [hh]; ring
    · simp only [hh]; ring
    · simp only [hh]; ring
    · simp only [hh]; ring
  refine ⟨N1, M1, Y, C₁, by omega, hY, memY, win, cl, fun q => ⟨Q q, hQ q, hQ' q, _, (mem _).2 ⟨.inl q, rfl⟩, CH q⟩, fun a => ⟨_, (mem _).2 ⟨.inr a, rfl⟩, SQ a⟩, fun v hv => ?_, by rw [num, Nat.card_sum, Nat.card_eq_fintype_card (α := {a // a ∈ G.S}), Fintype.card_coe], sys, a5⟩
  obtain ⟨q | a, rfl⟩ := (mem v).1 hv
  · exact Or.inl ⟨_, _, _, _, hQ q, CH q⟩
  · exact Or.inr ⟨a, SQ a⟩

end

end PT4.LocSys
