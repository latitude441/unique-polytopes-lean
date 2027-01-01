/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Statements
public import Library.Restriction.Defs

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The positive semidefinite rank of the polytopes of Theorem 1.1

SOURCE. "Projectively unique polytopes in every dimension at least four: their number and their fields of realization", Section 12, after Proposition 12.9: "It is at least 5 for each 4-polytope, and there are exactly 31 combinatorial types of 4-polytopes for
which it can be equal to 5. ... So all but finitely many types in Theorem 1.1 for d = 4 have a rank larger than 5."

CITED HYPOTHESIS (`GPRT`). J. Gouveia, K. Pashkovich, R. Z. Robinson, R. R. Thomas, Four-dimensional polytopes of minimum positive semidefinite rank, J. Combin. Theory Ser. A 145 (2017), 184-226 (read in the version
arXiv:1506.00187). The definition of the slack matrix and of its psd rank is on pages 2 and 3 there; page 2: "If P is a d-polytope, then rank_psd(P) ≥ d+1, and if equality holds, we say that P is psd-minimal"; Theorem 4.1:
"There are exactly 31 combinatorial classes of psd-minimal 4-polytopes."

HAND PROOF. Take 4-polytopes of pairwise different combinatorial types, and consider those of them that have the type of a polytope w with `rank_psd(w) ≤ 5`. By the lower bound the rank of w is 5, so its type is one of the 31 types.
Two different members have different types. So there are at most 31 such members. The second statement applies this to the infinite sequence of projectively unique 4-polytopes of Theorem 1.1: after the at most 31 members are left out, an
infinite sequence is left. (`psdRank_spec`) The rank is the minimum of a set that is not empty: with k = f_0, the diagonal matrices with one entry 1 for the vertices and with the row of the slack matrix for the facets are a factorization.

FIDELITY. `psdRank v` is the smallest k such that the slack matrix has a factorization `S_{F,i} = trace(W_F U_i)` with real symmetric positive semidefinite k × k matrices. The slack matrix is formed from forms `b_F + Σ a_{F,k} y_k` that define the
facets; the source fixes no scale of the forms either, and a positive factor of a form can be put into `W_F`. `rank_larger` speaks of each polytope w of the type, not only of the chosen one. The reader saw the Lean statements without their comments and without the paper; the words SAME, STRONGER and WEAKER are the result of a comparison of that reading with the text of the paper.
* rank_larger : STRONGER.
* rank_of_unique : STRONGER.
-/

namespace UniquePolytopes.PsdRank

open PT4Fin PT4FlagP
open PU6 (IsPolytope ProjectivelyUnique CombEquiv)

variable {ι : Type}

/-- the slack matrix: the value of the form of the facet `F` at the vertex `i` -/
def slack {d : ℕ} (v : ι → Fin d → ℝ) (b : Fct v → ℝ) (a : Fct v → Fin d → ℝ) (F : Fct v) (i : ι) : ℝ := b F + ∑ k, a F k * v i k

/-- a factorization of a matrix through the cone of the positive semidefinite `k × k` matrices -/
def PsdFactorization {Φ : Type} (S : Φ → ι → ℝ) (k : ℕ) : Prop :=
  ∃ (W : Φ → Matrix (Fin k) (Fin k) ℝ) (U : ι → Matrix (Fin k) (Fin k) ℝ), (∀ F, (W F).PosSemidef) ∧ (∀ i, (U i).PosSemidef) ∧ ∀ F i, S F i = (W F * U i).trace

/-- the positive semidefinite rank of a polytope -/
noncomputable def psdRank {d : ℕ} (v : ι → Fin d → ℝ) : ℕ := sInf {k | ∃ b a, FacetForms v b a ∧ PsdFactorization (slack v b a) k}

/-- the rank is attained -/
theorem psdRank_spec [Fintype ι] {d : ℕ} (v : ι → Fin d → ℝ) : ∃ b a, FacetForms v b a ∧ PsdFactorization (slack v b a) (psdRank v) := by
  classical
  have ne : {k | ∃ b a, FacetForms v b a ∧ PsdFactorization (slack v b a) k}.Nonempty := by
    obtain ⟨b, a, hf⟩ := PL.F2.exists_forms v
    let e := Fintype.equivFin ι
    refine ⟨Fintype.card ι, b, a, hf, fun F => Matrix.diagonal fun k => slack v b a F (e.symm k), fun i => Matrix.diagonal (Pi.single (e i) 1), fun F => ?_, fun i => ?_, fun F i => ?_⟩
    · exact Matrix.PosSemidef.diagonal fun k => (hf F (e.symm k)).1
    · refine Matrix.PosSemidef.diagonal fun k => ?_
      by_cases h : k = e i
      · subst h; simp
      · simp [Pi.single_eq_of_ne h]
    · rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      simp [Pi.single_apply]
  exact Nat.sInf_mem ne

/-- The published theorem: the rank of a 4-polytope is at least 5, and there are exactly 31 combinatorial types of 4-polytopes for which it can be equal to 5. -/
structure GPRT : Prop where
  lower : ∀ (ι : Type) [Fintype ι] (v : ι → Fin 4 → ℝ), IsPolytope v → 5 ≤ psdRank v
  classes : ∃ (V : Fin 31 → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin 4 → ℝ), (∀ t, IsPolytope (v t) ∧ psdRank (v t) = 5) ∧
    (∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t)) ∧ ∀ (κ : Type) [Fintype κ] (w : κ → Fin 4 → ℝ), IsPolytope w → psdRank w = 5 → ∃ t, CombEquiv (v t) w

theorem ce_symm {κ : Type} {v : ι → Fin 4 → ℝ} {w : κ → Fin 4 → ℝ} : CombEquiv v w → CombEquiv w v
  | ⟨σ, h⟩ => ⟨σ.symm, PT4.G.comb_symm h⟩

theorem ce_trans {κ μ : Type} {v : ι → Fin 4 → ℝ} {w : κ → Fin 4 → ℝ} {u : μ → Fin 4 → ℝ} : CombEquiv v w → CombEquiv w u → CombEquiv v u
  | ⟨σ, h⟩, ⟨τ, h'⟩ => ⟨σ.trans τ, PT4.G.comb_trans h h'⟩

/-- **At most 31 types.** Among 4-polytopes of pairwise different types there are at most 31 whose type contains a polytope with a rank that is not larger than 5. -/
theorem rank_larger (cited : GPRT) {T : Type} (V : T → Type) [∀ t, Fintype (V t)] (v : ∀ t, V t → Fin 4 → ℝ) (ne : ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t)) :
    {t | ¬ ∀ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ), IsPolytope w → CombEquiv (v t) w → 5 < psdRank w}.encard ≤ 31 := by
  classical
  obtain ⟨V', _, v', -, -, all⟩ := cited.classes
  have h : ∀ t, (¬ ∀ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ), IsPolytope w → CombEquiv (v t) w → 5 < psdRank w) → ∃ s, CombEquiv (v' s) (v t) := by
    intro t ht
    push Not at ht
    obtain ⟨κ, _, w, h1, h2, h3⟩ := ht
    obtain ⟨s, hs⟩ := all κ w h1 (le_antisymm h3 (cited.lower κ w h1))
    exact ⟨s, ce_trans hs (ce_symm h2)⟩
  choose! f hf using h
  have inj : Set.InjOn f {t | ¬ ∀ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ), IsPolytope w → CombEquiv (v t) w → 5 < psdRank w} := by
    intro s hs t ht e
    by_contra hst
    have h2 := hf t ht
    rw [← e] at h2
    exact ne s t hst (ce_trans (ce_symm (hf s hs)) h2)
  calc _ ≤ (Set.univ : Set (Fin 31)).encard := Set.encard_le_encard_of_injOn (fun _ _ => Set.mem_univ _) inj
    _ = 31 := by simp [Set.encard_univ]

/-- **The types of Theorem 1.1.** There is an infinite sequence of projectively unique 4-polytopes of pairwise different types, and in each such sequence all members but at most 31 have a rank larger than 5, in each realization of their types. -/
theorem rank_of_unique (cited : GPRT) :
    (∃ (V : ℕ → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin 4 → ℝ), (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧ ∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t)) ∧
    ∀ (V : ℕ → Type) (_ : ∀ t, Fintype (V t)) (v : ∀ t, V t → Fin 4 → ℝ), (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) → (∀ s t, s ≠ t → ¬ CombEquiv (v s) (v t)) →
      {t | ¬ ∀ (κ : Type) (_ : Fintype κ) (w : κ → Fin 4 → ℝ), IsPolytope w → CombEquiv (v t) w → 5 < psdRank w}.encard ≤ 31 :=
  ⟨(UniquePolytopes.thm_main 4 le_rfl).2, fun V _ v _ ne => rank_larger cited V v ne⟩

end UniquePolytopes.PsdRank

#print axioms UniquePolytopes.PsdRank.psdRank_spec
#print axioms UniquePolytopes.PsdRank.rank_larger
#print axioms UniquePolytopes.PsdRank.rank_of_unique
