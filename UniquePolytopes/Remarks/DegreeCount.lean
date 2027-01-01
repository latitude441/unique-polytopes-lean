/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.DegreeCountSteps

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Many types with a least field of exponential degree

HAND PROOF. Let `S_i` be the arithmetic system of Proposition 11.5 after `i` steps (`states`). It has at most `10 i` caps and at most `5 i` columns that are not integers. Its caps have bounded regions, and all its columns are between `-30` and `60`, with
bounds that do not depend on `i`. So it fits into a grid with a bounded number `n_1` of integer columns and with `m_1 <= 20000 i + 1` rows. The construction of the module `DenseSystem` uses only four numbers of the given system: `n_1`, `m_1`, the number
of its caps and the number of its columns that are not integers. So for each scale `r` and each `s` it gives a host with `B <= 250000 (i+1) + 120 r s` vertices, for all `i` with the same constants (`dense_system`, `dense_root`).
Let `0 < ε <= 1` and `c_0 = 10^(-8)`, and let `i <= c_0 ε N`. Then `250000 (i+1) <= (ε/200) N` for `N >= 10^8/ε`. Take `r = floor(N^(1/2 - η))` with `η = ε/100`, and `s = floor(sqrt N) + 1`. Then `120 r s <= 240 N^(1-η) <= (ε/200) N` for large `N`.
So `B <= η N`, for all these `i` at the same time. The rest is the count of Proposition 11.6: fill `M = N - B >= (1-η) N` squares with caps of the pool. There are at least `r^((8 - ε/10) M) >= N^((4 - ε/2) N)` choices, and at most `N^8` of them have
one combinatorial type (`numbers_uniform`). Each polytope has exactly `N` vertices and the least field `Q(2^(1/2^i))`, of degree `2^i`.
For the second statement take `i = floor(c_0 ε N)`. Then `2^i >= 2^(c_0 ε N - 1) >= 2^((c_0 ε/2) N)` for `N >= 2/(c_0 ε)`.
For `degree_count_large` take the same `i`. Since `i + 1 > c_0 ε N`, the degree `2^i` is more than `2^(c_0 ε N - 1)`. For `degree_large` take `ε = 1`. Then the number of types is at least `N^(3N) > 0`, and we take one of them.

PRINTED TEXT.
Proposition: There is a number $c_0>0$ with the following property. Let $0<\varepsilon\le1$. For all sufficiently large $N$ and for each integer $k$ with $0\le k\le c_0\varepsilon N$ there are at least $N^{(4-\varepsilon)N}$ combinatorial types of
projectively unique $4$-polytopes with exactly $N$ vertices and with the least field of realization $\mathbb{Q}(2^{1/2^k})$. This field has degree $2^k$ over $\mathbb{Q}$. Here the bound for $N$ depends only on $\varepsilon$, and not on $k$.
Text after it: For $k=\lfloor c_0\varepsilon N\rfloor$ the degree is more than $2^{c_0\varepsilon N-1}$. With $\varepsilon=1$ this gives, for every sufficiently large $N$, a projectively unique $4$-polytope with exactly $N$ vertices whose least field
of realization has degree more than $2^{c_0N-1}$.

STATEMENTS.
* `degree_count` : the proposition; the printed `k` is `i` here. The bound `N0` for "sufficiently large" depends only on `ε`, not on `i`. The field is `ℚ⟮2 ^ (1 / 2 ^ i)⟯` with the real power. The types are a list of `k >= N^((4-ε)N)` polytopes, each given by the family
  of its vertices, no two of them combinatorially equivalent.
* `finrank_two` : this field has degree `2^i`.
* `degree_count_field` : for each `ε > 0` there is `c > 0` such that for all large `N` one field of degree at least `2^(cN)` is the least field of `N^((4-ε)N)` types with exactly `N` vertices.
* `degree_count_large` : the first sentence of the text, and the count of Section 1 for one common least field of large degree. The number `c₀` is that of the proposition: the theorem repeats the proposition for it.
* `degree_large` : the second sentence of the text. A separate AI reader compared these last two theorems with the print, without the proofs: FAITHFUL for `degree_large`; `degree_count_large` does not name the field for `k = floor(c_0 ε N)`, and `degree_count_floor` in `DegreeCountFloor.lean` does.

FIDELITY. `degree_count` with `finrank_two` has the content of the printed proposition; no difference in strength is known. "Least field of realization `K`" is: for each subfield `L` of `ℝ` there is a realization over `L` if and only if `K ≤ L`, as in the paper.
-/

namespace UniquePolytopes.Strength.Dense

open PT4.PapLay PT4.Arith PT4.PapSys UniquePolytopes.DegreeSteps

/-! ### 1. The family of polytopes over one given system, with an explicit size of the host -/

/-- As `dense`, for a given system with the caps `S` and the columns `Bs`, and with a bound for the host in terms of the numbers of the system. -/
theorem dense_system (K : Subfield ℝ) {S : List PT4.Fld.Ell} {Bs : Set ℝ} (fin : Bs.Finite) (ok : ∀ w ∈ S, PT4.Fld.OK w Bs)
    (fix : ∀ (A : Set ℝ) (a : ℝ → ℝ × ℝ), Hyp S Bs A a → ∀ x ∈ Bs, a x = PT4.Fld.pt x) (H R0 T0 U0 : ℕ) (hH : ∀ w ∈ S, w.rho / w.mu + 1 ≤ H) (hR : ∀ w ∈ S, w.rho / w.la + 1 + w.c ≤ R0)
    (hB1 : ∀ x ∈ Bs, 0 < x + T0) (hB2 : ∀ x ∈ Bs, x < U0) (fld : ∀ L : Subfield ℝ, (∀ b ∈ Bs, (∀ k : ℤ, b ≠ k) → b + T0 ∈ L) ↔ K ≤ L) :
    ∀ r s : ℕ, 0 < r → ∃ B : ℕ, B ≤ 12 * (1 + R0 + T0 + U0 + (2 * S.length * H + 1) + (XX fin T0).card + 110) + S.length + 120 * (r * s) ∧ ∀ M : ℕ, M ≤ s * s → ∀ P : Finset Ell, (∀ w ∈ P, Pool.Nice r w) →
    ∃ (I : (Fin M → P) → Type) (_ : ∀ f, Fintype (I f)) (v : ∀ f, I f → Fin 4 → ℝ),
      (∀ f, Challenge.IsPolytope (v f) ∧ Challenge.ProjectivelyUnique (v f) ∧ Fintype.card (I f) = B + M ∧
        ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v f) L ↔ K ≤ L) ∧
      ∀ f₀, Nat.card {f // Challenge.CombEquiv (v f₀) (v f)} ≤ (B + M) ^ 8 := by
  classical
  let X := XX fin T0
  let C := PP S H T0
  have sys : ∀ N0 : ℕ, 1 ≤ N0 → System (N0 + R0 + T0 + U0) (2 * S.length * H + N0) X C := fun N0 h =>
    placementE fin ok fix N0 h H R0 T0 U0 hH hR hB1 hB2
  let n1 := 1 + R0 + T0 + U0
  let m1 := 2 * S.length * H + 1
  have cC : C.card ≤ S.length := card_PP S H T0
  intro r s hr
  let N1 := 5 * r * s + 1 + R0 + T0 + U0
  let M1 := 2 * S.length * H + (5 * r * s + 1)
  have hs0 : System N1 M1 X C := sys _ (by omega)
  let B := nn N1 X + mm M1 + (C0 N1 M1 X).card + C.card
  have rs : 5 * r * s = 5 * (r * s) := by ring
  refine ⟨B, ?_, fun M hM P hP => ?_⟩
  · have h2 := card_C0 N1 M1 X
    have e1 : nn N1 X ≤ N1 + X.card + 101 := by simp only [nn]; omega
    have e2 : mm M1 ≤ M1 + 101 := by simp only [mm]; omega
    have e3 : N1 = n1 + 5 * (r * s) := by simp only [N1, n1]; omega
    have e4 : M1 = m1 + 5 * (r * s) := by simp only [M1, m1]; omega
    simp only [B]; simp only [n1, m1, X] at *; omega
  have R : (0 : ℝ) < r := by exact_mod_cast hr
  let ce : Fin M → P → Ell := fun k w => tr (cx n1 r s k) (cz m1 r s k) w.1
  let E : (Fin M → P) → Finset Ell := fun f => Finset.univ.image fun k => ce k (f k)
  have memE : ∀ f w, w ∈ E f → ∃ k, ce k (f k) = w := fun f w h => by
    obtain ⟨k, -, h⟩ := Finset.mem_image.1 h; exact ⟨k, h⟩
  have spos : ∀ k : Fin M, 0 < s := fun k => by
    rcases Nat.eq_zero_or_pos s with rfl | h
    · exact absurd k.2 (by omega)
    · exact h
  have region : ∀ k (w : P) (x z : ℝ), (ce k w).F x z ≤ 0 → |x - (n1 + 2 * r + 5 * r * ((k % s : ℕ) : ℝ))| < 2 * r ∧ |z - (m1 + 2 * r + 5 * r * ((k / s : ℕ) : ℝ))| < 2 * r := by
    intro k w x z h
    simp only [ce, tr_F] at h
    have := (hP w.1 w.2).box _ _ h
    simp only [cx, cz] at this
    push_cast at this ⊢
    exact this
  have centre : ∀ k (w : P), (ce k w).F (cx n1 r s k) (cz m1 r s k) = -1 := by
    intro k w; simp only [ce, tr_F, sub_self]; exact (hP w.1 w.2).zero
  have same : ∀ {k k' : Fin M} {w w' : P} {x z : ℝ}, (ce k w).F x z ≤ 0 → (ce k' w').F x z ≤ 0 → k = k' := by
    intro k k' w w' x z h h'
    obtain ⟨a1, a2⟩ := region k w x z h
    obtain ⟨b1, b2⟩ := region k' w' x z h'
    have e1 := near hr a1 b1
    have e2 := near hr a2 b2
    refine Fin.ext ?_
    rw [← Nat.mod_add_div k s, ← Nat.mod_add_div k' s, e1, e2]
  have boxE : ∀ k (w : P) (x z : ℝ), (ce k w).F x z ≤ 0 → ((n1 : ℝ) ≤ x ∧ x < N1) ∧ (m1 : ℝ) ≤ z ∧ z < M1 := by
    intro k w x z h
    obtain ⟨a1, a2⟩ := region k w x z h
    obtain ⟨a3, a4⟩ := abs_lt.1 a1
    obtain ⟨a5, a6⟩ := abs_lt.1 a2
    have c1 : (k % s : ℕ) + 1 ≤ s := Nat.mod_lt _ (spos k)
    have c2 : (k / s : ℕ) + 1 ≤ s := Nat.div_lt_of_lt_mul (lt_of_lt_of_le k.2 hM)
    have c1 : ((k % s : ℕ) : ℝ) + 1 ≤ s := by exact_mod_cast c1
    have c2 : ((k / s : ℕ) : ℝ) + 1 ≤ s := by exact_mod_cast c2
    have n1' : (N1 : ℝ) = n1 + 5 * r * s := by simp only [N1, n1]; push_cast; ring
    have m1' : (M1 : ℝ) = m1 + 5 * r * s := by simp only [M1, m1]; push_cast; ring
    have d1 := mul_le_mul_of_nonneg_left c1 R.le
    have d2 := mul_le_mul_of_nonneg_left c2 R.le
    have d3 : (0 : ℝ) ≤ r * ((k % s : ℕ) : ℝ) := by positivity
    have d4 : (0 : ℝ) ≤ r * ((k / s : ℕ) : ℝ) := by positivity
    refine ⟨⟨by linarith, ?_⟩, by linarith, ?_⟩
    · rw [n1']; linarith
    · rw [m1']; linarith
  have small : ∀ w ∈ C, ∀ x z : ℝ, (n1 : ℝ) ≤ x ∨ (m1 : ℝ) ≤ z → 0 < w.F x z := (sys 1 le_rfl).A1
  have hs : ∀ f, System N1 M1 X (C ∪ E f) := by
    intro f
    refine extend (n1 := n1) (m1 := m1) hs0 small (E f) (fun w hw => ?_) (fun w hw x z h => ?_) (fun w hw => ?_) (fun w hw w' hw' ne x z h => ?_) fun w hw e he => ?_
    · obtain ⟨k, rfl⟩ := memE f w hw
      exact ⟨(hP _ (f k).2).la, (hP _ (f k).2).mu, (hP _ (f k).2).rho⟩
    · obtain ⟨k, rfl⟩ := memE f w hw
      exact boxE k _ x z h
    · obtain ⟨k, rfl⟩ := memE f w hw
      exact ⟨_, _, by rw [centre]; norm_num⟩
    · obtain ⟨k, rfl⟩ := memE f w hw
      obtain ⟨k', rfl⟩ := memE f w' hw'
      by_contra hc
      exact ne (by rw [same h (not_lt.1 hc)])
    · obtain ⟨k, rfl⟩ := memE f w hw
      generalize hp : cx n1 r s k = p at *
      generalize hq : cz m1 r s k = q at *
      obtain ⟨t, ht⟩ := (hP _ (f k).2).rigid ![e 0 + e 1 * p + e 2 * p ^ 2 + e 3 * q + e 4 * q ^ 2, e 1 + 2 * p * e 2, e 2, e 3 + 2 * q * e 4, e 4] fun m n h => by
        have := he (m + p) (n + q) (by simp only [ce, tr_F, hp, hq]; push_cast; rw [add_sub_cancel_right, add_sub_cancel_right]; exact h)
        simp only [ev] at this ⊢
        simp only [Matrix.cons_val]
        push_cast at this
        linear_combination this
      refine ⟨t, fun y s' => ?_⟩
      have := ht (y - p) (s' - q)
      simp only [ce, tr_F, hp, hq]
      rw [← this]
      simp only [ev, Matrix.cons_val]; ring
  have cardE : ∀ f, (E f).card = M := by
    intro f
    rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
    intro k k' h
    have h : ce k (f k) = ce k' (f k') := h
    exact same (w := f k) (w' := f k') (x := cx n1 r s k) (z := cz m1 r s k) (by rw [centre]; norm_num) (by rw [← h, centre]; norm_num)
  have dCE : ∀ f, Disjoint C (E f) := by
    intro f
    rw [Finset.disjoint_left]
    intro w h1 h2
    obtain ⟨k, rfl⟩ := memE f w h2
    have h3 : (ce k (f k)).F (cx n1 r s k) (cz m1 r s k) ≤ 0 := by rw [centre]; norm_num
    exact absurd (small _ h1 _ _ (Or.inl (boxE k _ _ _ h3).1.1)) (not_lt.2 h3)
  have card : ∀ f, Fintype.card (Name (nn N1 X) (mm M1) (CC N1 M1 X (C ∪ E f))) = B + M := by
    intro f
    have h1 : (CC N1 M1 X (C ∪ E f)).card = (C0 N1 M1 X).card + (C.card + M) := by
      rw [CC, Finset.card_union_of_disjoint (c0_disj (hs f)), Finset.card_union_of_disjoint (dCE f), cardE]
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    rw [h1]; simp only [B]; omega
  refine ⟨fun f => Name (nn N1 X) (mm M1) (CC N1 M1 X (C ∪ E f)), fun f => inferInstance, fun f => pp (hs f), fun f => ?_, fun f₀ => ?_⟩
  · obtain ⟨h1, h2, -, h4⟩ := pp_props (hs f)
    refine ⟨h1, h2, card f, fun L => ?_⟩
    rw [h4 L, ← fld L]
    constructor
    · exact fun h b hb hk => h _ ((mem_XX _ _ _).2 ⟨b, hb, hk, rfl⟩)
    · intro h y hy
      obtain ⟨b, hb, hk, rfl⟩ := (mem_XX _ _ _).1 hy
      exact h b hb hk
  · let F := {f // Challenge.CombEquiv (pp (hs f₀)) (pp (hs f))}
    have maps : ∀ f : F, ∃ σ, PU6.IsCombIso (pp (hs f.1)) (pp (hs f₀)) σ := fun f => PT4.Cap.Cnt.ce_symm f.2
    choose σ hσ using maps
    have inj : Function.Injective (fun f : F => fun q => σ f (mark N1 M1 X _ q)) := by
      intro f f' e
      let ρ := (σ f).trans (σ f').symm
      have hρ : PU6.IsCombIso (pp (hs f.1)) (pp (hs f'.1)) ρ := PT4.G.comb_trans (hσ f) (PT4.G.comb_symm (hσ f'))
      have fixed : ∀ q, ρ (mark N1 M1 X _ q) = mark N1 M1 X _ q := fun q =>
        (congrArg (σ f').symm (congrFun e q)).trans ((σ f').symm_apply_apply _)
      have pr := (pp_props (hs f.1)).2.1 _ _ (pp_props (hs f'.1)).1 ρ hρ
      refine Subtype.ext (funext fun k => ?_)
      obtain ⟨w', hw', t, ht, eq⟩ := same_cap_fun (hs f.1) (hs f'.1) pr fixed (w := ce k (f.1 k)) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k)))
      have at0 := eq (cx n1 r s k) (cz m1 r s k)
      rw [centre] at at0
      have neg : w'.F (cx n1 r s k) (cz m1 r s k) ≤ 0 := by
        by_contra hc; push Not at hc; nlinarith [mul_pos ht hc]
      rcases Finset.mem_union.1 hw' with h | h
      · exact absurd (small _ h _ _ (Or.inl (boxE k (f.1 k) _ _ (by rw [centre]; norm_num)).1.1)) (not_lt.2 neg)
      · obtain ⟨k', rfl⟩ := memE _ _ h
        obtain rfl : k = k' := same (x := cx n1 r s k) (z := cz m1 r s k) (w := f.1 k) (by rw [centre]; norm_num) neg
        rw [centre] at at0
        obtain rfl : t = 1 := by linarith
        refine Subtype.ext (ell_ext (fun y s' => ?_) (hP _ (f.1 k).2).la (hP _ (f.1 k).2).mu)
        have := eq (y + cx n1 r s k) (s' + cz m1 r s k)
        simp only [ce, tr_F, add_sub_cancel_right, one_mul] at this
        exact this
    rw [Nat.card_eq_fintype_card]
    refine (Fintype.card_le_of_injective _ inj).trans ?_
    rw [Fintype.card_fun]
    have e8 : Fintype.card (Fin 4 ⊕ Fin 4) = 8 := by simp
    rw [e8]
    exact (Nat.pow_le_pow_left (card f₀).le 8)

end UniquePolytopes.Strength.Dense

namespace UniquePolytopes.Strength

open Module IntermediateField PT4.PapSys
open PT4.Fld (pt OK)

/-! ### 2. The systems of the tower of square roots, with one constant for all steps -/

/-- The host for the field `Q(2^(1/2^i))` has at most `250000 (i+1) + 120 r s` vertices. -/
theorem dense_root (i : ℕ) : ∃ a : ℕ, a ≤ 250000 * (i + 1) ∧ ∀ r s : ℕ, 0 < r → ∃ B : ℕ, B ≤ a + 120 * (r * s) ∧ ∀ M : ℕ, M ≤ s * s → ∀ P : Finset PT4.Arith.Ell, (∀ w ∈ P, Pool.Nice r w) →
    ∃ (I : (Fin M → P) → Type) (_ : ∀ f, Fintype (I f)) (v : ∀ f, I f → Fin 4 → ℝ),
      (∀ f, Challenge.IsPolytope (v f) ∧ Challenge.ProjectivelyUnique (v f) ∧ Fintype.card (I f) = B + M ∧
        ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v f) L ↔ ℚ⟮root i⟯.toSubfield ≤ L) ∧
      ∀ f₀, Nat.card {f // Challenge.CombEquiv (v f₀) (v f)} ≤ (B + M) ^ 8 := by
  classical
  obtain ⟨S, B, I⟩ := states i
  have ok : ∀ w ∈ S, OK w B := fun w hw => (I.caps w hw).1
  have fld : ∀ L : Subfield ℝ, (∀ b ∈ B, (∀ k : ℤ, b ≠ k) → b + (31 : ℕ) ∈ L) ↔ ℚ⟮root i⟯.toSubfield ≤ L := by
    intro L
    have mem : root i ∈ L ↔ 4 * root i ∈ L := by
      constructor
      · exact fun h => L.mul_mem (ofNat_mem L 4) h
      · intro h
        have : root i = 4 * root i / 4 := by ring
        rw [this]; exact L.div_mem h (ofNat_mem L 4)
    have le : ℚ⟮root i⟯.toSubfield ≤ L ↔ root i ∈ L := by
      constructor
      · exact fun h => h (IntermediateField.mem_adjoin_simple_self ℚ (root i))
      · intro h
        let L' : IntermediateField ℚ ℝ := L.toIntermediateField fun q => by simp
        have : ℚ⟮root i⟯ ≤ L' := IntermediateField.adjoin_simple_le_iff.2 h
        exact this
    rw [le, mem]
    constructor
    · intro h
      by_cases hk : ∀ k : ℤ, 4 * root i ≠ k
      · have := h _ I.q0 hk
        simpa using L.sub_mem this (natCast_mem L 31)
      · push Not at hk
        obtain ⟨k, hk⟩ := hk
        rw [hk]; exact intCast_mem L k
    · exact fun h b hb _ => L.add_mem (I.fld L h b hb) (natCast_mem L 31)
  have D := Dense.dense_system ℚ⟮root i⟯.toSubfield I.fin ok I.fix 1000 1000 31 61 (fun w hw => by exact_mod_cast (I.caps w hw).2.1)
    (fun w hw => by exact_mod_cast (I.caps w hw).2.2) (fun x hx => by have := (I.box x hx).1; push_cast; linarith)
    (fun x hx => by have := (I.box x hx).2; push_cast; linarith) fld
  refine ⟨_, ?_, D⟩
  obtain ⟨E, hE, cov⟩ := I.cols
  have hY := mem_XX I.fin 31
  have hYc : (XX I.fin 31).card ≤ E.card := by
    refine Finset.card_le_card_of_injOn (fun y => y - (31 : ℕ)) ?_ ?_
    · intro y hy
      obtain ⟨b, hb, hk, rfl⟩ := (hY y).1 hy
      have : b ∈ E := by
        rcases cov b hb with ⟨k, h⟩ | h
        exacts [absurd h (hk k), h]
      simpa using this
    · intro y _ y' _ h; exact sub_left_injective h
  have := I.len
  have : 2 * S.length * 1000 ≤ 2 * (10 * i) * 1000 := by nlinarith
  omega

/-! ### 3. The numbers, uniform in the size of the given system -/

/-- As `numbers_four`, for all `a ≤ (ε/200) N` at the same time. -/
theorem numbers_uniform (r0 : ℕ) (ε : ℝ) (h0 : 0 < ε) (h1 : ε ≤ 1) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ a : ℕ, (a : ℝ) ≤ ε / 200 * N → ∃ r s : ℕ, 0 < r ∧ r0 ≤ r ∧ N ≤ s * s ∧ a + 120 * (r * s) ≤ N ∧
    ∀ M : ℕ, N ≤ a + 120 * (r * s) + M → ∀ Q : ℝ, (r : ℝ) ^ (8 - ε / 10) ≤ Q → ((N : ℝ) ^ ((4 - ε) * N) + 1) * (N : ℝ) ^ 8 ≤ Q ^ M := by
  let η : ℝ := ε / 100
  have hη : 0 < η := by simp only [η]; positivity
  have hη1 : η ≤ 1 / 100 := by simp only [η]; linarith
  have t1 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ η) Filter.atTop Filter.atTop := (tendsto_rpow_atTop hη).comp tendsto_natCast_atTop_atTop
  have t2 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 2 - 2 * η)) Filter.atTop Filter.atTop := (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  have t3 : Filter.Tendsto (fun N : ℕ => (N : ℝ)) Filter.atTop Filter.atTop := tendsto_natCast_atTop_atTop
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 ((t1.eventually_ge_atTop (max 2 (480 / η))).and ((t2.eventually_ge_atTop (max 1 r0)).and (t3.eventually_ge_atTop (max 2 (18 / ε)))))
  refine ⟨N0, fun N hN a ha => ?_⟩
  obtain ⟨e1, e2, e3⟩ := hN0 N hN
  obtain ⟨e1, e1'⟩ := max_le_iff.1 e1
  obtain ⟨e2, e2'⟩ := max_le_iff.1 e2
  obtain ⟨e3, e3'⟩ := max_le_iff.1 e3
  have Npos : (0 : ℝ) < N := by linarith
  have N1 : (1 : ℝ) ≤ N := by linarith
  let r : ℕ := ⌊(N : ℝ) ^ (1 / 2 - η)⌋₊
  let s : ℕ := Nat.sqrt N + 1
  have split : (N : ℝ) ^ (1 / 2 - η) = (N : ℝ) ^ (1 / 2 - 2 * η) * (N : ℝ) ^ η := by rw [← Real.rpow_add Npos]; congr 1; ring
  have rlow : (N : ℝ) ^ (1 / 2 - 2 * η) ≤ r := by
    have := Nat.lt_floor_add_one ((N : ℝ) ^ (1 / 2 - η))
    have h2 : (N : ℝ) ^ (1 / 2 - 2 * η) * 2 ≤ (N : ℝ) ^ (1 / 2 - η) := by rw [split]; gcongr
    show _ ≤ ((⌊(N : ℝ) ^ (1 / 2 - η)⌋₊ : ℕ) : ℝ)
    linarith
  have rup : (r : ℝ) ≤ (N : ℝ) ^ (1 / 2 - η) := Nat.floor_le (by positivity)
  have r1 : (1 : ℝ) ≤ r := e2.trans rlow
  have sup : (s : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    have h2 : ((Nat.sqrt N : ℕ) : ℝ) ≤ √N := Real.nat_sqrt_le_real_sqrt
    have h3 : (1 : ℝ) ≤ √N := Real.one_le_sqrt.2 N1
    simp only [s]; push_cast; linarith
  have rs : ((a : ℝ) + 120 * (r * s)) ≤ η * N := by
    have h2 : (r : ℝ) * s ≤ 2 * (N : ℝ) ^ (1 - η) := by
      calc (r : ℝ) * s ≤ (N : ℝ) ^ (1 / 2 - η) * (2 * (N : ℝ) ^ (1 / 2 : ℝ)) := by gcongr
        _ = 2 * ((N : ℝ) ^ (1 / 2 - η) * (N : ℝ) ^ (1 / 2 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add Npos]; congr 2; ring
    have h4 : (N : ℝ) = (N : ℝ) ^ (1 - η) * (N : ℝ) ^ η := by rw [← Real.rpow_add Npos]; simp
    rw [div_le_iff₀ hη] at e1'
    have h5 : 480 * (N : ℝ) ^ (1 - η) ≤ η * N := by
      calc 480 * (N : ℝ) ^ (1 - η) ≤ ((N : ℝ) ^ η * η) * (N : ℝ) ^ (1 - η) := by gcongr
        _ = η * ((N : ℝ) ^ (1 - η) * (N : ℝ) ^ η) := by ring
        _ = _ := by rw [← h4]
    have h6 : ε / 200 * (N : ℝ) = η * N / 2 := by simp only [η]; ring
    linarith
  refine ⟨r, s, by exact_mod_cast (by linarith : (0 : ℝ) < r), by exact_mod_cast e2'.trans rlow, ?_, ?_, fun M hM Q hQ => ?_⟩
  · exact (Nat.lt_succ_sqrt N).le
  · have : ((a : ℝ) + 120 * (r * s)) ≤ N := rs.trans (by nlinarith)
    exact_mod_cast this
  have hM' : (N : ℝ) ≤ a + 120 * (r * s) + M := by exact_mod_cast hM
  have Mlow : (1 - η) * N ≤ M := by linarith
  have ex : (4 - ε / 2) ≤ (1 / 2 - 2 * η) * (8 - ε / 10) * (1 - η) := by simp only [η]; nlinarith [mul_pos h0 h0, mul_pos (mul_pos h0 h0) h0]
  have big : (N : ℝ) ^ ((4 - ε / 2) * N) ≤ Q ^ M := by
    have p1 : 0 ≤ 8 - ε / 10 := by linarith
    have p2 : (1 : ℝ) ≤ (N : ℝ) ^ ((1 / 2 - 2 * η) * (8 - ε / 10)) := Real.one_le_rpow N1 (mul_nonneg (by linarith) p1)
    calc (N : ℝ) ^ ((4 - ε / 2) * N) ≤ (N : ℝ) ^ ((1 / 2 - 2 * η) * (8 - ε / 10) * (1 - η) * N) := Real.rpow_le_rpow_of_exponent_le N1 (by gcongr)
      _ = ((N : ℝ) ^ ((1 / 2 - 2 * η) * (8 - ε / 10))) ^ ((1 - η) * N) := by rw [← Real.rpow_mul Npos.le]; congr 1; ring
      _ ≤ ((N : ℝ) ^ ((1 / 2 - 2 * η) * (8 - ε / 10))) ^ (M : ℝ) := Real.rpow_le_rpow_of_exponent_le p2 Mlow
      _ = ((N : ℝ) ^ ((1 / 2 - 2 * η) * (8 - ε / 10))) ^ M := Real.rpow_natCast _ _
      _ = (((N : ℝ) ^ (1 / 2 - 2 * η)) ^ (8 - ε / 10)) ^ M := by rw [← Real.rpow_mul Npos.le]
      _ ≤ ((r : ℝ) ^ (8 - ε / 10)) ^ M := by
          refine pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by positivity) rlow p1) _
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hQ _
  refine le_trans ?_ big
  have b1 : (1 : ℝ) ≤ (N : ℝ) ^ ((4 - ε) * N) := Real.one_le_rpow N1 (mul_nonneg (by linarith) Npos.le)
  calc ((N : ℝ) ^ ((4 - ε) * N) + 1) * (N : ℝ) ^ 8 ≤ ((N : ℝ) ^ ((4 - ε) * N) * N) * (N : ℝ) ^ 8 := by gcongr; nlinarith
    _ = (N : ℝ) ^ ((4 - ε) * N + 9) := by rw [Real.rpow_add Npos, show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
    _ ≤ _ := by
        refine Real.rpow_le_rpow_of_exponent_le N1 ?_
        rw [div_le_iff₀ h0] at e3'
        linarith

/-! ### 4. The theorems -/

theorem root_eq (i : ℕ) : root i = (2 : ℝ) ^ (1 / 2 ^ i : ℝ) := by
  have h0 : (0 : ℝ) ≤ root i := by linarith [(root_bounds i).1]
  have h := Real.pow_rpow_inv_natCast h0 (show 2 ^ i ≠ 0 by positivity)
  rw [root_pow] at h
  rw [← h]; push_cast; rw [one_div]

/-- the field `Q(2^(1/2^i))` has degree `2^i`
Printed words: "This field has degree 2^k over ℚ."
HAND PROOF. The number 2^(1/2^i) is a zero of x^(2^i) - 2, which is irreducible over ℚ by the criterion of Eisenstein.
FIDELITY. The same as the printed words. -/
theorem finrank_two (i : ℕ) : finrank ℚ (ℚ⟮(2 : ℝ) ^ (1 / 2 ^ i : ℝ)⟯.toSubfield) = 2 ^ i := by
  rw [← root_eq]; exact finrank_root i

/-- **`N^((4-ε)N)` types with the least field `Q(2^(1/2^i))`, for each `i ≤ c₀ ε N`**, with exactly `N` vertices. -/
theorem degree_count : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ i : ℕ, (i : ℝ) ≤ c₀ * ε * N →
    ∃ (k : ℕ) (V : Fin k → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin 4 → ℝ), (N : ℝ) ^ ((4 - ε) * N) ≤ k ∧
      (∀ t, Challenge.IsPolytope (v t) ∧ Challenge.ProjectivelyUnique (v t) ∧ Fintype.card (V t) = N ∧
        ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v t) L ↔ ℚ⟮(2 : ℝ) ^ (1 / 2 ^ i : ℝ)⟯.toSubfield ≤ L) ∧
      ∀ t t', t ≠ t' → ¬ Challenge.CombEquiv (v t) (v t') := by
  classical
  refine ⟨1 / 10 ^ 8, by positivity, fun ε h0 h1 => ?_⟩
  obtain ⟨r0, hr0⟩ := Pool.pool (ε / 10) (by positivity)
  obtain ⟨N0, hN0⟩ := numbers_uniform r0 ε h0 h1
  refine ⟨max N0 (max 1 ⌈10 ^ 8 / ε⌉₊), fun N hN i hi => ?_⟩
  obtain ⟨hN, hN'⟩ := max_le_iff.1 hN
  obtain ⟨N1, N2⟩ := max_le_iff.1 hN'
  have N2 : 10 ^ 8 / ε ≤ (N : ℝ) := Nat.ceil_le.1 N2
  rw [div_le_iff₀ h0] at N2
  rw [← root_eq]
  obtain ⟨a, ha, fam⟩ := dense_root i
  have ha : (a : ℝ) ≤ ε / 200 * N := by
    have h2 : (a : ℝ) ≤ 250000 * (i + 1) := by exact_mod_cast ha
    linarith
  obtain ⟨r, s, rp, rr, hs, hB, est⟩ := hN0 N hN a ha
  obtain ⟨B, B1, fam⟩ := fam r s rp
  obtain ⟨P, nice, cP⟩ := hr0 r rr
  obtain ⟨M, hM⟩ : ∃ M, B + M = N := ⟨N - B, by omega⟩
  obtain ⟨I, fI, v, h1, h2⟩ := fam M (by omega) P nice
  rw [hM] at h2
  have est := est M (by omega) P.card cP
  let k := ⌈(N : ℝ) ^ ((4 - ε) * N)⌉₊
  have size : k * N ^ 8 ≤ Fintype.card (Fin M → P) := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have h3 : (k : ℝ) ≤ (N : ℝ) ^ ((4 - ε) * N) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have : ((k * N ^ 8 : ℕ) : ℝ) ≤ (P.card : ℝ) ^ M := by
      refine le_trans ?_ est
      rw [Nat.cast_mul, Nat.cast_pow]; gcongr
    exact_mod_cast this
  obtain ⟨φ, hφ⟩ := PT4.Cap.Cnt.classes (fun f g => Challenge.CombEquiv (v f) (v g))
    (fun _ => PT4.Cap.Cnt.ce_refl _) (fun _ _ h => PT4.Cap.Cnt.ce_symm h) (fun _ _ _ h h' => PT4.Cap.Cnt.ce_trans h h')
    _ (pow_pos N1 8) h2 k size
  refine ⟨k, fun t => I (φ t), fun t => fI _, fun t => v (φ t), Nat.le_ceil _, fun t => ?_, hφ⟩
  obtain ⟨p1, p2, p3, p4⟩ := h1 (φ t)
  exact ⟨p1, p2, p3.trans hM, p4⟩

/-- **For all large `N` one field of degree at least `2^(cN)` is the least field of `N^((4-ε)N)` types with exactly `N` vertices.** -/
theorem degree_count_field (ε : ℝ) (hε : 0 < ε) : ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∃ K : Subfield ℝ, FiniteDimensional ℚ K ∧ (2 : ℝ) ^ (c * N) ≤ finrank ℚ K ∧
    ∃ (k : ℕ) (V : Fin k → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin 4 → ℝ), (N : ℝ) ^ ((4 - ε) * N) ≤ k ∧
      (∀ t, Challenge.IsPolytope (v t) ∧ Challenge.ProjectivelyUnique (v t) ∧ Fintype.card (V t) = N ∧
        ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v t) L ↔ K ≤ L) ∧
      ∀ t t', t ≠ t' → ¬ Challenge.CombEquiv (v t) (v t') := by
  obtain ⟨c₀, h0, main⟩ := degree_count
  have d0 : 0 < min ε 1 := lt_min hε one_pos
  obtain ⟨N0, hN0⟩ := main (min ε 1) d0 (min_le_right _ _)
  have e0 : 0 < c₀ * min ε 1 := by positivity
  refine ⟨c₀ * min ε 1 / 2, by positivity, max N0 (max 1 ⌈2 / (c₀ * min ε 1)⌉₊), fun N hN => ?_⟩
  obtain ⟨hN, hN'⟩ := max_le_iff.1 hN
  obtain ⟨N1, N2⟩ := max_le_iff.1 hN'
  have N2 : 2 / (c₀ * min ε 1) ≤ (N : ℝ) := Nat.ceil_le.1 N2
  rw [div_le_iff₀ e0] at N2
  have N1 : (1 : ℝ) ≤ N := by exact_mod_cast N1
  let i := ⌊c₀ * min ε 1 * N⌋₊
  have hi : (i : ℝ) ≤ c₀ * min ε 1 * N := Nat.floor_le (by positivity)
  have hi' : c₀ * min ε 1 * N < i + 1 := Nat.lt_floor_add_one _
  obtain ⟨k, V, fV, v, a1, a2, a3⟩ := hN0 N hN i hi
  have deg := finrank_two i
  refine ⟨_, FiniteDimensional.of_finrank_pos (by rw [deg]; positivity), ?_, k, V, fV, v, le_trans ?_ a1, a2, a3⟩
  · rw [deg, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    linarith
  · refine Real.rpow_le_rpow_of_exponent_le N1 ?_
    have := min_le_left ε 1
    gcongr

/-- **The text after Proposition 11.7, and the same count in Section 1.** The number `c₀` of Proposition 11.7 has a second property. Let `0 < ε ≤ 1`. For all large `N` one field of degree more than `2^(c₀ ε N - 1)` is the least field of `N^((4-ε)N)` types with exactly `N` vertices. -/
theorem degree_count_large : ∃ c₀ : ℝ, 0 < c₀ ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ i : ℕ, (i : ℝ) ≤ c₀ * ε * N →
      ∃ (k : ℕ) (V : Fin k → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin 4 → ℝ), (N : ℝ) ^ ((4 - ε) * N) ≤ k ∧
        (∀ t, Challenge.IsPolytope (v t) ∧ Challenge.ProjectivelyUnique (v t) ∧ Fintype.card (V t) = N ∧
          ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v t) L ↔ ℚ⟮(2 : ℝ) ^ (1 / 2 ^ i : ℝ)⟯.toSubfield ≤ L) ∧
        ∀ t t', t ≠ t' → ¬ Challenge.CombEquiv (v t) (v t')) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∃ K : Subfield ℝ, FiniteDimensional ℚ K ∧ (2 : ℝ) ^ (c₀ * ε * N - 1) < finrank ℚ K ∧
      ∃ (k : ℕ) (V : Fin k → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin 4 → ℝ), (N : ℝ) ^ ((4 - ε) * N) ≤ k ∧
        (∀ t, Challenge.IsPolytope (v t) ∧ Challenge.ProjectivelyUnique (v t) ∧ Fintype.card (V t) = N ∧
          ∀ L : Subfield ℝ, Challenge.HasRealizationOver (v t) L ↔ K ≤ L) ∧
        ∀ t t', t ≠ t' → ¬ Challenge.CombEquiv (v t) (v t') := by
  obtain ⟨c₀, h0, main⟩ := degree_count
  refine ⟨c₀, h0, main, fun ε hε h1 => ?_⟩
  obtain ⟨N0, hN0⟩ := main ε hε h1
  refine ⟨N0, fun N hN => ?_⟩
  have hi : ((⌊c₀ * ε * N⌋₊ : ℕ) : ℝ) ≤ c₀ * ε * N := Nat.floor_le (by positivity)
  have hi' : c₀ * ε * N < (⌊c₀ * ε * N⌋₊ : ℕ) + 1 := Nat.lt_floor_add_one _
  have deg := finrank_two ⌊c₀ * ε * N⌋₊
  refine ⟨_, FiniteDimensional.of_finrank_pos (by rw [deg]; positivity), ?_, hN0 N hN _ hi⟩
  rw [deg, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
  exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)

/-- **The sentence after Proposition 11.7.** For every large `N` there is a projectively unique `4`-polytope with exactly `N` vertices whose least field has degree more than `2^(c₀ N - 1)`. This is `degree_count_large` with `ε = 1` and one of the types. -/
theorem degree_large : ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (V : Type) (_ : Fintype V) (v : V → Fin 4 → ℝ) (K : Subfield ℝ), Challenge.IsPolytope v ∧ Challenge.ProjectivelyUnique v ∧ Fintype.card V = N ∧
      FiniteDimensional ℚ K ∧ (∀ L : Subfield ℝ, Challenge.HasRealizationOver v L ↔ K ≤ L) ∧ (2 : ℝ) ^ (c₀ * N - 1) < finrank ℚ K := by
  obtain ⟨c₀, h0, -, main⟩ := degree_count_large
  obtain ⟨N0, hN0⟩ := main 1 one_pos le_rfl
  refine ⟨c₀, h0, max N0 1, fun N hN => ?_⟩
  obtain ⟨hN, hN'⟩ := max_le_iff.1 hN
  obtain ⟨K, fd, deg, k, V, fV, v, hk, h, -⟩ := hN0 N hN
  have N1 : (0 : ℝ) < N := by exact_mod_cast hN'
  have k0 : 0 < k := by exact_mod_cast (Real.rpow_pos_of_pos N1 _).trans_le hk
  obtain ⟨p1, p2, p3, p4⟩ := h ⟨0, k0⟩
  exact ⟨V ⟨0, k0⟩, fV _, v ⟨0, k0⟩, K, p1, p2, p3, fd, p4, by simpa using deg⟩

end UniquePolytopes.Strength
