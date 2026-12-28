/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Library.LocalSystems.Placement
import Library.LocalSystems.ColumnChoice
import Library.LocalSystems.LiftedCaps
import Library.LocalSystems.FewRimCells

/-! # The columns and the caps of the arithmetic system of a system of equations

HAND PROOF. The extra columns are the two columns of each name. The caps are: one chord cap for each four columns with x₁ < x₃ < x₄ and x₁ + x₂ = x₃ + x₄ for which this equation holds at all solutions, with a row distance B such that all rim cells are named, and one square cap for each a in S, moved to h = t - 1, where t is the integer of the group of a;
its columns are the integer t - 2 and the first columns of r_a, p_a and -p_a. The columns x with x - h = r_a ± p_a - 1 are not in the grid. The placement gives (A1), (A2), (A3), (A5). For a chord cap the lifting condition and the condition in (A4) say that two vectors are parallel, and for a square cap that r' = ½p'².

FIDELITY. This is the printed choice of the caps, with all true chords in place of a list of the chords that are needed. -/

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

/-- the layout -/
structure Lay (W : ℤ × ℤ) (t : Nm G J Kn l → ℤ) (ζ : Zt G → ℝ) (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset Ell) : Prop where
  hY : ∀ y ∈ Y, 0 < y ∧ y < N1 ∧ ∀ k : ℤ, y ≠ k
  memY : ∀ y, y ∈ Y ↔ ∃ i, ∃ e : ℕ, e ≤ 1 ∧ rc t ζ (.inl (i, e)) = y
  win : ∀ n : ℤ, W.1 ≤ n → n ≤ W.2 → 0 ≤ n ∧ n ≤ N1
  cl : ∀ c, Val W c → rc t ζ c ∈ ColS N1 Y
  ch : ∀ c₁ c₂ c₃ c₄, Cd W t ζ c₁ c₂ c₃ c₄ → ∃ w ∈ C₁, ChP N1 M1 Y t ζ c₁ c₂ c₃ c₄ w
  sq : ∀ a, ∃ w ∈ C₁, SqP N1 M1 Y t ζ a w
  all : ∀ w ∈ C₁, (∃ c₁ c₂ c₃ c₄, Cd W t ζ c₁ c₂ c₃ c₄ ∧ ChP N1 M1 Y t ζ c₁ c₂ c₃ c₄ w) ∨ ∃ a, SqP N1 M1 Y t ζ a w
  sys : A4 N1 M1 Y C₁ → System N1 M1 Y C₁
  a5 : A5 N1 M1 Y C₁

theorem good_of {A : Type} [CommRing A] {α : ℝ → A × A} {x y : ℝ} {v v' : A} (h : α x = (v, v ^ 2)) (e : x = y) (e' : v = v') : α y = (v', v' ^ 2) := by subst e; subst e'; exact h

theorem val_finite [Finite K] (W : ℤ × ℤ) : {c : Cl' G J Kn l | Val W c}.Finite := by
  refine (((Set.finite_univ (α := Nm G J Kn l)).prod (Set.finite_Iic 1)).image Sum.inl |>.union ((Set.finite_Icc W.1 W.2).image Sum.inr)).subset ?_
  rintro (⟨i, e⟩ | n) h
  · exact Or.inl ⟨(i, e), ⟨trivial, h⟩, rfl⟩
  · exact Or.inr ⟨n, h, rfl⟩

theorem exists_lay [Finite K] {t : Nm G J Kn l → ℤ} {ζ : Zt G → ℝ} {T M : ℤ} (P : Pos (nv (1 / J : ℝ) ζ) t T M (T - 2 * M, T + 3 * M)) (N : ℕ) (hN : (N : ℤ) ≤ T)
    (hr : ∀ a : {a // a ∈ G.S}, ζ (.inr a) = 1 / 2 * ζ (.inl a.1) ^ 2) (hp : ∀ a, 2 < ζ (.inl a)) (hn : ∀ a : {a // a ∈ G.S}, NI (ζ (.inr a) + ζ (.inl a.1)) ∧ NI (ζ (.inr a) - ζ (.inl a.1)))
    (hS : ∀ a : {a // a ∈ G.S}, ζ (.inl a.1) ^ 2 ≤ M ∧ t (.z (.inl a.1)) = t (.neg a) ∧ t (.z (.inr a)) = t (.neg a) ∧
      ∀ i, ∀ e : ℕ, e ≤ 1 → nv (1 / J : ℝ) ζ i + t i + e ≠ t (.neg a) - 2 + ζ (.inr a) - ζ (.inl a.1) ∧ nv (1 / J : ℝ) ζ i + t i + e ≠ t (.neg a) - 2 + ζ (.inr a) + ζ (.inl a.1)) :
    ∃ (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset Ell), N ≤ N1 ∧ Lay (T - 2 * M, T + 3 * M) t ζ N1 M1 Y C₁ := by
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
  let κ₁ : Type := {q : Cl' G J Kn l × Cl' G J Kn l × Cl' G J Kn l × Cl' G J Kn l // Cd W t ζ q.1 q.2.1 q.2.2.1 q.2.2.2}
  haveI : Finite κ₁ := by
    have V := val_finite (G := G) (J := J) (Kn := Kn) (l := l) W
    have fin : {q : Cl' G J Kn l × Cl' G J Kn l × Cl' G J Kn l × Cl' G J Kn l | Cd W t ζ q.1 q.2.1 q.2.2.1 q.2.2.2}.Finite := (V.prod (V.prod (V.prod V))).subset fun q h => ⟨h.v₁, h.v₂, h.v₃, h.v₄⟩
    exact fin.to_subtype
  choose B hB nmB using fun q : κ₁ => chordB_rim (colSet N1 Y) q.2.h13 q.2.h34 q.2.hs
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
  let w : κ₁ ⊕ {a // a ∈ G.S} → Ell := Sum.elim (fun q => chordB (rc t ζ q.1.1) (rc t ζ q.1.2.1) (rc t ζ q.1.2.2.2) 0 (B q)) fun a => squareB (ζ (.inl a.1)) (hh a) 0 (μ a) (ν a)
  have ok : ∀ i, Okc (ColS N1 Y) N1 (w i) := by
    rintro (q | a)
    · have b1 := bv _ q.2.v₁; have b2 := bv _ q.2.v₂
      exact chordB_ok q.2.h13 q.2.h34 q.2.hs (hB q) (cl _ q.2.v₁) (cl _ q.2.v₂) (cl _ q.2.v₃) (by linarith) (by rw [hN1']; linarith)
    · have q := (hS a).1
      have a1 : (T : ℝ) + 1 ≤ t (.neg a) := by have := P.lt (.neg a); exact_mod_cast this
      have a2 : (t (.neg a) : ℝ) < T + M := by have := P.ht (.neg a); exact_mod_cast this
      exact squareB_ok (hp a.1) (m0 a) (m1 a) (m2 a) (k1 a) (k2 a) (k3 a) (by simp only [hh]; linarith) (by simp only [hh]; rw [hN1']; linarith)
  obtain ⟨M1, d, C₁, mem, rows, a5, sys⟩ := place (by omega : 1 ≤ N1) hY w ok
  have rz : ∀ {z : ℝ}, z ∈ RowS M1 → ∃ k : ℤ, z = k := by rintro _ ⟨r, -, rfl⟩; exact ⟨r, by simp [row]⟩
  have CH : ∀ q : κ₁, ChP N1 M1 Y t ζ q.1.1 q.1.2.1 q.1.2.2.1 q.1.2.2.2 (mv (w (.inl q)) (d (.inl q))) := fun q => by
    have B1 : (1 : ℝ) < B q := by have : (2 : ℝ) ≤ B q := by exact_mod_cast hB q
                                  linarith
    have nm := chordB_named (d := (d (.inl q) : ℝ)) (B := (B q : ℝ)) q.2.hs B1
    have r1 : (d (.inl q) : ℝ) + 1 ∈ RowS M1 := by have := rows (.inl q) (rc t ζ q.1.1) (d (.inl q) + 1) (le_of_eq (nm _ _ (Or.inl ⟨Or.inl rfl, Or.inl (by push_cast; ring)⟩))); push_cast at this; exact this
    have r2 : (d (.inl q) : ℝ) - 1 ∈ RowS M1 := by have := rows (.inl q) (rc t ζ q.1.1) (d (.inl q) - 1) (le_of_eq (nm _ _ (Or.inl ⟨Or.inl rfl, Or.inr (by push_cast; ring)⟩))); push_cast at this; exact this
    have r3 : (d (.inl q) : ℝ) + B q ∈ RowS M1 := by have := rows (.inl q) (rc t ζ q.1.2.2.1) (d (.inl q) + B q) (le_of_eq (nm _ _ (Or.inr ⟨Or.inl rfl, Or.inl (by push_cast; ring)⟩))); push_cast at this; exact this
    have r4 : (d (.inl q) : ℝ) - B q ∈ RowS M1 := by have := rows (.inl q) (rc t ζ q.1.2.2.1) (d (.inl q) - B q) (le_of_eq (nm _ _ (Or.inr ⟨Or.inl rfl, Or.inr (by push_cast; ring)⟩))); push_cast at this; exact this
    refine ⟨fun A _ _ L α R => chord_lift L q.2.h13 q.2.h34 q.2.hs B1 (cl _ q.2.v₁) (cl _ q.2.v₂) (cl _ q.2.v₃) (cl _ q.2.v₄) r1 r3 (R _) (R _) (R _) (R _) fun x hx z hz h => ?_,
      fun α h => chord_fits q.2.hs B1 (cl _ q.2.v₁) (cl _ q.2.v₂) (cl _ q.2.v₃) (cl _ q.2.v₄) r1 r2 r3 r4 h⟩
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
  refine ⟨N1, M1, Y, C₁, by omega, hY, memY, win, cl, fun c₁ c₂ c₃ c₄ h => ⟨_, (mem _).2 ⟨.inl ⟨(c₁, c₂, c₃, c₄), h⟩, rfl⟩, CH ⟨(c₁, c₂, c₃, c₄), h⟩⟩, fun a => ⟨_, (mem _).2 ⟨.inr a, rfl⟩, SQ a⟩, fun v hv => ?_, sys, a5⟩
  obtain ⟨q | a, rfl⟩ := (mem v).1 hv
  · exact Or.inl ⟨_, _, _, _, q.2, CH q⟩
  · exact Or.inr ⟨a, SQ a⟩

end

end PT4.LocSys
