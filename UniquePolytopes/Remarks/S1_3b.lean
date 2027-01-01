/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.S1_3

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Remark 1.3 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization".

remark_1_3_a. This is the theorem thm_strong_hub of the repository, which has its hand proof in Statements.lean (every_vertex_number_all_dim): there are projectively unique 4-polytopes with 21 and with 22 vertices and a family that has n + 17 vertices for each n >= 6. So each N >= 21 occurs for d = 4. A pyramid over a projectively unique polytope is projectively unique and has one more dimension and one more vertex. So each N >= d + 17 occurs in dimension d. The present theorem only restates it with the type Pol of the module on Remark 1.3; for d = 4 the number d + 17 is 21.

labellings_le. A labelled type is the family of the vertex sets of the faces of a polytope whose vertices have the names 0, .., N - 1. Let t be a type, and let q be a polytope of the type t. If p is a polytope of the type t, then there is a permutation s of the names such that Z is a face of p if and only if s(Z) is a face of q. So the labelled type of p is determined by s. There are N! permutations. So t has at most N! labellings. Each labelled type is a labelling of the type of its polytope. So the number of the labelled types is at most N! times the number of the types (labelled_le of the module on Remark 1.3).

=== STATEMENTS
* remark_1_3_a : For each d >= 4 and each N >= d + 17 there is a projectively unique d-polytope with exactly N vertices. For d = 4 there is one for each N >= 21.
  Reader verdict: SAME.
* labellings : (definition) The set of the labelled types of all polytopes of the type t.
* labellings_le : Let N and d be natural numbers. Each type t of d-polytopes with N vertices has at most N! labellings. Each labelled type is a labelling of some type. The number of the labelled types is at most N! times the number of the types.
  Reader verdict: STRONGER than the sentence "Each type has at most N! labellings": all N and d, and the bound for the total number too.

No published theorem enters as a hypothesis.

=== PRINTED TEXT (verbatim)
\begin{remark}[further bounds]\label{thm:strong}
The following bounds are \cite[Theorems~1.1 and~1.2]{CU}, and the proofs there do not use the present paper. Here we prove only the case $d=4$ of part~\ref{strong:dim}, which is the case $d=4$ of Theorem~\ref{thm:count}, and none of our proofs uses any other case of the two bounds. Let $d\ge4$.
\begin{enumerate}[label=\textup{(\alph*)}]
\item\label{strong:hub} For each $N\ge d+17$ there is a projectively unique $d$-polytope with exactly $N$ vertices. For $d=4$ this is each $N\ge21$.
\item\label{strong:dim} Let $\varepsilon>0$. For all sufficiently large $N$ there are at least $N^{(d(\lfloor d/2\rfloor-1)-\varepsilon)N}$ projectively unique $d$-polytopes with exactly $N$ vertices, no two of them combinatorially equivalent.
\end{enumerate}
We do not claim that the constant $d(\lfloor d/2\rfloor-1)$ in~\ref{strong:dim} or the bound $d+17$ in~\ref{strong:hub} is the best possible.

For $d=4$ we compare the bound $N^{(4-\varepsilon)N}$ of Theorem~\ref{thm:count} with a published lower bound for the number of all $4$-polytopes. There are at least $(N!)^{2-o(1)}$ labelled types of $4$-polytopes with $N$ vertices \cite[Theorem~1.1]{PPS}.
Each type has at most $N!$ labellings, so this gives at least $N^{(1-\varepsilon)N}$ types without labels for all sufficiently large $N$. Our types are counted without labels too. So for $d=4$ the exponent $4$ in Theorem~\ref{thm:count} is larger than the exponent $1$ of this bound for all types.
These are comparisons of lower bounds. They do not say that the projectively unique types are a positive proportion of all types.
\end{remark}

=== FIDELITY
What Lean states: see STATEMENTS above. Differences from the printed text. (1) Part (a) is proved here with no hypothesis, although the paper does not prove it and cites another paper for it; the proof is that of the repository. (2) Part (b) and the comparison are thm_strong_dim of the repository and remark_1_3_comparison of the module on Remark 1.3. (3) The vertices are given by N different points in convex position; so "exactly N vertices" is the number of the names. (4) The sentence "We do not claim that the constant ... or the bound ... is the best possible" says what is open and is not stated.
Fidelity: the reader verdicts above. This module covers part (a) and the step with N! only; part (b) and the comparison are in the two places named in (2).
-/

set_option autoImplicit false

namespace UniquePolytopes.Remark13

open PU6 (IsPolytope IsFace IsCombIso CombEquiv ProjectivelyUnique)

/-- **Remark 1.3 (a).** For each `d ≥ 4` and each `N ≥ d + 17` there is a projectively unique `d`-polytope with exactly `N` vertices. For `d = 4` this is each `N ≥ 21`. -/
theorem remark_1_3_a :
    (∀ d : ℕ, 4 ≤ d → ∀ N : ℕ, d + 17 ≤ N → ∃ p : Pol N d, ProjectivelyUnique p.1) ∧
    ∀ N : ℕ, 21 ≤ N → ∃ p : Pol N 4, ProjectivelyUnique p.1 := by
  have h : ∀ d : ℕ, 4 ≤ d → ∀ N : ℕ, d + 17 ≤ N → ∃ p : Pol N d, ProjectivelyUnique p.1 := fun d hd N hN => by
    obtain ⟨p, h1, h2⟩ := thm_strong_hub d hd N hN
    exact ⟨⟨p, h1⟩, h2⟩
  exact ⟨h, fun N hN => h 4 le_rfl N hN⟩

/-- The labellings of the type `t`: the labelled types of the polytopes of the type `t`. -/
def labellings {N d : ℕ} (t : Types N d) : Set (Set (Set (Fin N))) := {L | ∃ p : Pol N d, (⟦p⟧ : Types N d) = t ∧ L = {Z | IsFace p.1 Z}}

/-- **Remark 1.3, the step "each type has at most `N!` labellings"**, for one type `t`. Each labelled type is a labelling of a type, and so there are at most `N!` times as many labelled types as types. -/
theorem labellings_le (N d : ℕ) :
    (∀ t : Types N d, (labellings t).Finite ∧ (labellings t).ncard ≤ N.factorial) ∧ (⋃ t : Types N d, labellings t) = Labelled N d ∧ labelledNumber N d ≤ N.factorial * typeNumber N d := by
  refine ⟨fun t => ?_, ?_, labelled_le N d⟩
  · obtain ⟨q, rfl⟩ := Quotient.exists_rep t
    have h1 : labellings (⟦q⟧ : Types N d) ⊆ Set.range fun σ : Equiv.Perm (Fin N) => {Z : Set (Fin N) | IsFace q.1 (σ '' Z)} := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨σ, hσ⟩ : CombEquiv p.1 q.1 := Quotient.exact hp
      exact ⟨σ, Set.ext fun Z => (hσ Z).symm⟩
    have h2 := Set.finite_range fun σ : Equiv.Perm (Fin N) => {Z : Set (Fin N) | IsFace q.1 (σ '' Z)}
    refine ⟨h2.subset h1, (Set.ncard_le_ncard h1 h2).trans ?_⟩
    rw [← Set.image_univ]
    refine (Set.ncard_image_le Set.finite_univ).trans (le_of_eq ?_)
    rw [Set.ncard_univ, Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  · ext L
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨_, p, -, rfl⟩; exact ⟨p, rfl⟩
    · rintro ⟨p, rfl⟩; exact ⟨⟦p⟧, p, rfl, rfl⟩

end UniquePolytopes.Remark13
