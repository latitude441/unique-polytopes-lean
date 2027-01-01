/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalSystems.Names
public import Library.LocalSystems.LocalCorrespondence

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # The choice of J and of the integers of the columns, and caps that fit points of the plane

HAND PROOF. (1) For a real number x the number 1/J + x is an integer for at most one J ≥ 2, since two values of 1/J differ by less than 1. So for a finite set of numbers x there is a J for which no 1/J + x is an integer.
(2) Names are put into groups: p_a, r_a and -p_a for a in S are one group, and each other name is a group alone. All names of a group get the same integer t = T + 1 + D(g+1), where g is the number of the group and D is larger than 10 times all numbers of the names. Columns of different groups are far apart. Two numbers in one group differ by ±2p_a or ±(r_a ± p_a), which is not an integer.
The numbers t - 2 + r_a ± p_a are not columns: in the same group the difference with a column would make r_a, r_a ± 2p_a or p_a an integer.
(3) A cap that fits points of the plane, in the weak sense of (A4): for the chord cap the two rows d ± 1 give f(α_{x₁}) = f(α_{x₂}), and the rows d ± B give f(α_{x₃}) = f(α_{x₄}). If the linear part of f is 0, then g is constant at four rows, so f + g is 0 everywhere, a contradiction. So the two differences are parallel. For the square cap the same computation as over A gives r' = ½p'².

FIDELITY. `Fits` is the condition in (A4). -/

open PT4.Arith PT4.PapLay

namespace PT4.LocSys

theorem exists_J {F : Set ℝ} (hF : F.Finite) : ∃ J : ℕ, 2 ≤ J ∧ ∀ x ∈ F, NI (1 / J + x) := by
  have sub : ∀ x : ℝ, {J : ℕ | 2 ≤ J ∧ ¬ NI (1 / J + x)}.Subsingleton := by
    rintro x J ⟨h, k⟩ J' ⟨h', k'⟩
    unfold NI at k k'; push Not at k k'
    obtain ⟨m, hm⟩ := k; obtain ⟨m', hm'⟩ := k'
    have b : ∀ {J : ℕ}, 2 ≤ J → 0 < (1 / J : ℝ) ∧ (1 / J : ℝ) ≤ 1 / 2 := fun {J} h => by
      have : (2 : ℝ) ≤ J := by exact_mod_cast h
      exact ⟨by positivity, one_div_le_one_div_of_le two_pos this⟩
    have b1 := b h; have b2 := b h'
    have a1 : ((m - m' : ℤ) : ℝ) < 1 := by push_cast; linarith
    have a2 : (-1 : ℝ) < ((m - m' : ℤ) : ℝ) := by push_cast; linarith
    have a1' : m - m' < 1 := by exact_mod_cast a1
    have a2' : -1 < m - m' := by exact_mod_cast a2
    have : m = m' := by omega
    subst this
    have : (1 / J : ℝ) = 1 / J' := by linarith
    simpa using this
  have fin : (⋃ x ∈ F, {J : ℕ | 2 ≤ J ∧ ¬ NI (1 / J + x)}).Finite := hF.biUnion fun x _ => (sub x).finite
  obtain ⟨J, h1, h2⟩ := (Set.Ici_infinite 2).exists_notMem_finite fin
  refine ⟨J, h1, fun x hx => ?_⟩
  by_contra k
  exact h2 (Set.mem_biUnion hx ⟨h1, k⟩)

theorem NI.neg {x : ℝ} (h : NI x) : NI (-x) := fun k e => h (-k) (by push_cast; linarith)

section
variable {I K : Type} {G : NSys I K} {J Kn : ℕ} {l : K → List (Bool × Zt G)}

open Classical in
/-- the first name of the group -/
noncomputable def rep : Nm G J Kn l → Nm G J Kn l
  | .z (.inl a) => if h : a ∈ G.S then .neg ⟨a, h⟩ else .z (.inl a)
  | .z (.inr a) => .neg a
  | x => x

theorem rep_or (i : Nm G J Kn l) : rep i = i ∨ ∃ a : {a // a ∈ G.S}, rep i = .neg a ∧ (i = .z (.inl a.1) ∨ i = .z (.inr a)) := by
  rcases i with (a | a) | _ | a | j | ⟨a, m⟩ | ⟨e, j⟩
  · by_cases h : a ∈ G.S
    · exact Or.inr ⟨⟨a, h⟩, by simp [rep, h], Or.inl rfl⟩
    · exact Or.inl (by simp [rep, h])
  · exact Or.inr ⟨a, rfl, Or.inr rfl⟩
  all_goals exact Or.inl rfl

theorem rep_p (a : {a // a ∈ G.S}) : rep (.z (.inl a.1) : Nm G J Kn l) = .neg a := by simp [rep, a.2]

theorem rep_neg {i : Nm G J Kn l} {a : {a // a ∈ G.S}} (h : rep i = .neg a) : i = .neg a ∨ i = .z (.inl a.1) ∨ i = .z (.inr a) := by
  rcases rep_or i with q | ⟨b, q, q'⟩
  · left; rw [← q, h]
  · rw [q] at h; obtain rfl := Nm.neg.inj h; exact Or.inr q'

/-- the choice of the integers -/
theorem exists_pos [Finite I] [Finite K] {ζ : Zt G → ℝ} (ni : ∀ i : Nm G J Kn l, NI (nv (1 / J : ℝ) ζ i))
    (h : ∀ a : {a // a ∈ G.S}, NI (2 * ζ (.inl a.1)) ∧ NI (ζ (.inr a)) ∧ NI (ζ (.inr a) + ζ (.inl a.1)) ∧ NI (ζ (.inr a) - ζ (.inl a.1)) ∧ NI (ζ (.inr a) + 2 * ζ (.inl a.1)) ∧ NI (ζ (.inr a) - 2 * ζ (.inl a.1)))
    (hp : ∀ a : {a // a ∈ G.S}, NI (ζ (.inl a.1))) (N0 : ℕ) :
    ∃ (t : Nm G J Kn l → ℤ) (T M : ℤ), Pos (nv (1 / J : ℝ) ζ) t T M (T - 2 * M, T + 3 * M) ∧ (N0 : ℤ) ≤ T ∧ (∀ a : {a // a ∈ G.S}, ζ (.inl a.1) ^ 2 ≤ M ∧ t (.z (.inl a.1)) = t (.neg a) ∧ t (.z (.inr a)) = t (.neg a) ∧
      ∀ i, ∀ e : ℕ, e ≤ 1 → nv (1 / J : ℝ) ζ i + t i + e ≠ t (.neg a) - 2 + ζ (.inr a) - ζ (.inl a.1) ∧ nv (1 / J : ℝ) ζ i + t i + e ≠ t (.neg a) - 2 + ζ (.inr a) + ζ (.inl a.1)) := by
  classical
  set s : Nm G J Kn l → ℝ := nv (1 / J : ℝ) ζ with hs
  obtain ⟨n, ⟨eq⟩⟩ := Finite.exists_equiv_fin (Nm G J Kn l)
  obtain ⟨L, hL⟩ : ∃ L : ℕ, ∀ i, |s i| ≤ L ∧ (s i) ^ 2 ≤ L := by
    obtain ⟨M1, h1⟩ := (Set.finite_range fun i => |s i|).bddAbove
    obtain ⟨M2, h2⟩ := (Set.finite_range fun i => s i ^ 2).bddAbove
    obtain ⟨L, h3⟩ := exists_nat_ge (max M1 M2)
    exact ⟨L, fun i => ⟨(h1 ⟨i, rfl⟩).trans ((le_max_left _ _).trans h3), (h2 ⟨i, rfl⟩).trans ((le_max_right _ _).trans h3)⟩⟩
  let g : Nm G J Kn l → ℕ := fun i => eq (rep i)
  have gn : ∀ i, g i + 1 ≤ n := fun i => (eq (rep i)).isLt
  have gi : ∀ {i j}, g i = g j → rep i = rep j := fun q => eq.injective (Fin.ext q)
  let D : ℤ := 10 * L + 10
  let M : ℤ := D * (n + 2)
  let T : ℤ := 5 * M + 10 + N0
  let t : Nm G J Kn l → ℤ := fun i => T + 1 + D * (g i + 1)
  have D0 : 0 < D := by positivity
  have DL : (D : ℝ) = 10 * L + 10 := by simp [D]
  have L0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have b1 : ∀ i, T + 1 + D ≤ t i := fun i => by simp only [t]; nlinarith [mul_nonneg D0.le (Int.natCast_nonneg (g i))]
  have b2 : ∀ i, t i ≤ T + 1 + M - 2 * D := fun i => by
    have : ((g i : ℤ) + 1) ≤ n := by exact_mod_cast gn i
    simp only [t, M]; nlinarith [mul_le_mul_of_nonneg_left this D0.le]
  have b1' : ∀ i, (T : ℝ) + 1 + D ≤ t i := fun i => by exact_mod_cast b1 i
  have b2' : ∀ i, (t i : ℝ) ≤ T + 1 + M - 2 * D := fun i => by exact_mod_cast b2 i
  have ab : ∀ i, -(L : ℝ) ≤ s i ∧ s i ≤ L := fun i => abs_le.1 (hL i).1
  have M0 : 0 < M := by positivity
  have ML : (L : ℤ) ≤ M := by simp only [M, D]; nlinarith [Int.natCast_nonneg L, Int.natCast_nonneg n, mul_nonneg (Int.natCast_nonneg L) (Int.natCast_nonneg n)]
  have far : ∀ {i j}, g i ≠ g j → ∀ x : ℝ, |x| < D → (t i : ℝ) - t j ≠ x := fun {i j} q x hx e => by
    have k : (t i : ℝ) - t j = ((D * ((g i : ℤ) - g j) : ℤ) : ℝ) := by simp only [t]; push_cast; ring
    rw [← e, k] at hx
    have hx : |D * ((g i : ℤ) - g j)| < D := by exact_mod_cast hx
    rw [abs_mul, abs_of_pos D0] at hx
    have : 1 ≤ |(g i : ℤ) - g j| := Int.one_le_abs (sub_ne_zero.2 (by exact_mod_cast q))
    nlinarith
  have e01 : ∀ {e : ℕ}, e ≤ 1 → (0 : ℝ) ≤ e ∧ (e : ℝ) ≤ 1 := fun h => ⟨Nat.cast_nonneg _, by exact_mod_cast h⟩
  have teq : ∀ {i j}, rep i = rep j → t i = t j := fun q => by simp only [t, g, q]
  refine ⟨t, T, M, ⟨ni, ?_, fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, ?_, M0, le_rfl, le_rfl⟩, by simp only [T]; omega, fun a => ⟨?_, teq (by rw [rep_p]; rfl), teq rfl, fun i e he => ?_⟩⟩
  · intro i j ij e e' he he' q
    have E := e01 he; have E' := e01 he'
    by_cases gg : g i = g j
    · have rr := gi gg
      have tt := teq rr
      have key : NI (s i - s j) := by
        obtain ⟨a, hi, hj⟩ : ∃ a, rep i = .neg a ∧ rep j = .neg a := by
          rcases rep_or i with q1 | ⟨a, q1, -⟩
          · rcases rep_or j with q2 | ⟨a, q2, -⟩
            · exact absurd (q1.symm.trans (rr.trans q2)) ij
            · exact ⟨a, rr.trans q2, q2⟩
          · exact ⟨a, q1, rr.symm.trans q1⟩
        obtain ⟨p1, -, p3, p4, -, -⟩ := h a
        rcases rep_neg hi with rfl | rfl | rfl <;> rcases rep_neg hj with rfl | rfl | rfl <;> first | exact absurd rfl ij | skip
        all_goals simp only [hs, nv]
        · convert p1.neg using 1; ring
        · convert p3.neg using 1; ring
        · convert p1 using 1; ring
        · convert p4.neg using 1; ring
        · convert p3 using 1; ring
        · exact p4
      exact key ((e' : ℤ) - e) (by rw [tt] at q; push_cast; linarith)
    · have := ab i; have := ab j
      exact far gg (s j - s i + e' - e) (by rw [abs_lt, DL]; constructor <;> linarith) (by linarith)
  · have := ab i; have := b1' i; rw [DL] at this; linarith
  · have := ab i; have := b2' i; rw [DL] at this; linarith
  · have := b1 i; omega
  · have := b2 i; omega
  · simp only [T]; omega
  · have := (hL (.z (.inl a.1))).2
    exact this.trans (by exact_mod_cast ML)
  · have E := e01 he
    have A1 := ab (.z (.inl a.1)); have A2 := ab (.z (.inr a)); have A := ab i
    simp only [hs, nv] at A1 A2
    by_cases gg : g i = g (.neg a)
    · have rr : rep i = .neg a := gi gg
      have tt : t i = t (.neg a) := teq rr
      obtain ⟨p1, p2, p3, p4, p5, p6⟩ := h a
      have p7 := hp a
      rw [tt]
      rcases rep_neg rr with rfl | rfl | rfl <;> simp only [hs, nv] <;> constructor <;> intro q
      · exact p2 (2 + e) (by push_cast; linarith)
      · exact p5 (2 + e) (by push_cast; linarith)
      · exact p6 (2 + e) (by push_cast; linarith)
      · exact p2 (2 + e) (by push_cast; linarith)
      · exact p7 (-2 - e) (by push_cast; linarith)
      · exact p7 (2 + e) (by push_cast; linarith)
    · constructor <;> intro q
      · exact far gg (-2 + ζ (.inr a) - ζ (.inl a.1) - s i - e) (by rw [abs_lt, DL]; constructor <;> linarith) (by linarith)
      · exact far gg (-2 + ζ (.inr a) + ζ (.inl a.1) - s i - e) (by rw [abs_lt, DL]; constructor <;> linarith) (by linarith)

end

/-! ## Caps that fit points of the plane -/

theorem chord_fits {N1 M1 : ℕ} {Y : Finset ℝ} {α : ℝ → ℝ × ℝ} {x₁ x₂ x₃ x₄ d B : ℝ} (hs : x₁ + x₂ = x₃ + x₄) (hB : 1 < B) (c₁ : x₁ ∈ ColS N1 Y) (c₂ : x₂ ∈ ColS N1 Y) (c₃ : x₃ ∈ ColS N1 Y) (c₄ : x₄ ∈ ColS N1 Y)
    (r₁ : d + 1 ∈ RowS M1) (r₂ : d - 1 ∈ RowS M1) (r₃ : d + B ∈ RowS M1) (r₄ : d - B ∈ RowS M1) (h : Fits (nn N1 Y) (mm M1) (col N1 Y) row α (chordB x₁ x₂ x₄ d B)) :
    Crs (α x₁) (α x₂) (α x₃) (α x₄) := by
  obtain ⟨f, g, h1, t0, -, r0, -, h2⟩ := h
  have v : ∀ x ∈ ColS N1 Y, ∀ z ∈ RowS M1, (chordB x₁ x₂ x₄ d B).F x z = 0 → aff f (α x) + (g 0 + g 1 * z + g 2 * z ^ 2) = 0 := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨r, hr, rfl⟩ q; exact h1 t ht r hr q
  have nm := chordB_named (d := d) hs hB
  have a1 := v _ c₁ _ r₁ (nm _ _ (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩))
  have a2 := v _ c₁ _ r₂ (nm _ _ (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩))
  have a3 := v _ c₂ _ r₁ (nm _ _ (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩))
  have a4 := v _ c₃ _ r₃ (nm _ _ (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩))
  have a5 := v _ c₄ _ r₃ (nm _ _ (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩))
  simp only [aff] at a1 a2 a3 a4 a5
  have par : ∀ {f1 f2 u1 u2 v1 v2 : ℝ}, f1 * u1 + f2 * u2 = 0 → f1 * v1 + f2 * v2 = 0 → (f1 ≠ 0 ∨ f2 ≠ 0) → u1 * v2 = u2 * v1 := fun {f1 f2 u1 u2 v1 v2} h1 h2 h => by
    rcases h with h | h
    · apply mul_left_cancel₀ h; linear_combination v2 * h1 - u2 * h2
    · apply mul_left_cancel₀ h; linear_combination (-v1) * h1 + u1 * h2
  refine par (f1 := f 1) (f2 := f 2) (by linear_combination a3 - a1) (by linear_combination a5 - a4) ?_
  by_contra k
  rw [not_or, not_not, not_not] at k
  rw [k.1, k.2] at a1 a2 a4
  have g1 : g 1 = -2 * d * g 2 := by linear_combination (a1 - a2) / 2
  have K : B ^ 2 - 1 ≠ 0 := by nlinarith
  have g2 : g 2 = 0 := mul_left_cancel₀ K (by rw [g1] at a1 a4; linear_combination a4 - a1)
  rw [g2, mul_zero] at g1
  rw [g1, g2] at a1
  apply h2; simp only [aff, k.1, k.2, g1, g2]; linear_combination a1

theorem square_fits {N1 M1 : ℕ} {Y : Finset ℝ} {α : ℝ → ℝ × ℝ} {p h d : ℝ} {μ ν : ℤ} {p' r' : ℝ} (hp : 2 < p) (h0 : 0 < ν) (h1 : 2 * ν < μ) (h2 : μ < 3 * ν)
    (c₁ : h - 1 ∈ ColS N1 Y) (c₂ : h + p ^ 2 / 2 + 1 ∈ ColS N1 Y) (c₃ : h + p + 1 ∈ ColS N1 Y) (c₄ : h + 1 - p ∈ ColS N1 Y)
    (r₁ : d + b1 μ ν ∈ RowS M1) (r₂ : d + b2 μ ν ∈ RowS M1) (r₂' : d - b2 μ ν ∈ RowS M1) (r₃ : d + b3 μ ν ∈ RowS M1)
    (g₁ : α (h - 1) = (h - 1, (h - 1) ^ 2)) (g₂ : α (h + p ^ 2 / 2 + 1) = (h + r' + 1, (h + r' + 1) ^ 2)) (g₃ : α (h + p + 1) = (h + p' + 1, (h + p' + 1) ^ 2)) (g₄ : α (h + 1 - p) = (h + 1 - p', (h + 1 - p') ^ 2))
    (ne : r' + 2 ≠ 0) (hf : Fits (nn N1 Y) (mm M1) (col N1 Y) row α (squareB p h d μ ν)) : r' = 1 / 2 * p' ^ 2 := by
  obtain ⟨f, g, k1, t0, -, r0, -, k2⟩ := hf
  have v : ∀ x ∈ ColS N1 Y, ∀ z ∈ RowS M1, (squareB p h d μ ν).F x z = 0 → aff f (α x) + (g 0 + g 1 * z + g 2 * z ^ 2) = 0 := by
    rintro _ ⟨t, ht, rfl⟩ _ ⟨r, hr, rfl⟩ q; exact k1 t ht r hr q
  have nm := fun x z => squareB_named (h := h) (d := d) hp h0 h1 h2 x z
  have a1 := v _ c₁ _ r₂ (nm _ _ (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩))
  have a2 := v _ c₁ _ r₂' (nm _ _ (Or.inl ⟨Or.inl rfl, Or.inr rfl⟩))
  have a3 := v _ c₂ _ r₂ (nm _ _ (Or.inl ⟨Or.inr rfl, Or.inl rfl⟩))
  have a4 := v _ c₃ _ r₃ (nm _ _ (Or.inr (Or.inl ⟨rfl, Or.inl rfl⟩)))
  have a5 := v _ c₄ _ r₁ (nm _ _ (Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)))
  rw [g₁] at a1 a2; rw [g₂] at a3; rw [g₃] at a4; rw [g₄] at a5
  simp only [aff] at a1 a2 a3 a4 a5
  obtain ⟨-, -, -, b4, b5, b6⟩ := b_facts h0 h1 h2
  have b20 : (b2 μ ν : ℝ) ≠ 0 := by have : 0 < b2 μ ν := by simp only [b2]; positivity
                                    exact_mod_cast this.ne'
  have b4' : (b2 μ ν : ℝ) ^ 2 - (b1 μ ν : ℝ) ^ 2 = eN μ ν := by exact_mod_cast b4
  have b5' : (b3 μ ν : ℝ) ^ 2 - (b2 μ ν : ℝ) ^ 2 = eN μ ν := by exact_mod_cast b5
  have e0 : (eN μ ν : ℝ) ≠ 0 := by exact_mod_cast b6.ne'
  have g1 : g 1 = -2 * d * g 2 := mul_left_cancel₀ b20 (by linear_combination (a1 - a2) / 2)
  have f1 : f 1 = -(2 * h + r') * f 2 := mul_left_cancel₀ ne (by linear_combination a3 - a1)
  rw [g1, f1] at a1 a4 a5
  have key : f 2 * (r' - 1 / 2 * p' ^ 2) = 0 := by linear_combination (-1 / 4) * (a4 + a5 - 2 * a1) + (1 / 4) * g 2 * (b5' - b4')
  rcases mul_eq_zero.1 key with q | q
  · exfalso
    rw [q] at a1 a4 f1
    have g2 : g 2 = 0 := mul_left_cancel₀ e0 (by rw [← b5']; linear_combination a4 - a1)
    rw [g2, mul_zero] at g1
    rw [g2] at a1
    apply k2; simp only [aff, f1, q, g1, g2]; linear_combination a1
  · linarith

end PT4.LocSys
