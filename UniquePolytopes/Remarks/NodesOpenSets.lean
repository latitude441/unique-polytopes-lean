/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Remarks.ProductOfNodes

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# A product of `ab` plane nodes in the complex solutions near `P(a,b)`, on open sets
-/

namespace UniquePolytopes.Strength

open Matrix Filter Topology
open PT4.Red PT4.Arith PT4.Acn PT4.PapForm PL.U3
open PL.F2 (sys toC base IsNorm Vars)
open PT4FlagP (FacetForms)

/-- **Proposition 12.8 (e), the statement on the maps, with open sets.**

PRINTED (Proposition 12.8 (e)): "Let P = P(a,b) with a, b ≥ 1, and let the five vertices and the tree be chosen in any way. Let Delta in C^2 be the set of all (xi, zeta) with (12.5).
There are an open neighbourhood U of 0 in C^2, an open neighbourhood V of p in the space of the 5(f_0 + f_3) unknowns, and holomorphic maps Psi: U^(ab) -> V,
Lambda: V -> (C^2)^(ab) with Psi(0) = p, with Lambda(Psi(t)) = t for all t in U^(ab), and with Psi(t) in Z for all t in (Delta cap U)^(ab)."

HAND PROOF. `Strength.nodes` gives maps `Psi`, `Lambda` analytic at `0` and at `p` with `Psi 0 = p`, and the two identities for all `t` near `0`. The set `V` of the points at
which `Lambda` is analytic is open and contains `p`. `Psi` is continuous at `0`, so for all `t` near `0` we have: `Psi` is analytic at `t`, `Psi t` is in `V`,
`Lambda (Psi t) = t`, and `Psi t` is in `Z` if every component of `t` is in `Delta`. Let `W` be an open neighbourhood of `0` in the product on which all this holds. The index set
is finite, so `W` contains a product of open neighbourhoods `u_c` of `0` in `C^2`. Put `U` equal to the intersection of the finitely many `u_c`. Then `U` is open, contains `0`,
and `U^(ab)` is contained in `W`.

FIDELITY. `p` is `toC (base P β α)`, the point of the realization; `Z` is the set of the common zeros of the normalized system `sys P β α B Tr`; `Delta` is the set of the zeros
of `cubic` (formula (12.5) of the paper); `U^(ab)` is `Set.univ.pi fun _ : Fin a × Fin b => U`; "holomorphic" is `AnalyticOnNhd ℂ` (analytic at each point of the set, which
implies `DifferentiableOn ℂ`). `IsPab a b P` says that `P` is `P(a,b)`; `FacetForms P β α` is a choice of the facet forms; `IsNorm P B Tr` says that `B` is any choice of five
independent vertices and `Tr` any spanning tree. `[Fintype (Vars P)]` fixes the finite set of the unknowns. Lean also allows `a = 0` or `b = 0`,
where the statement is trivial. The last sentence of the printed item, on the linearized equations, is `jacobian_kernel`. No hypothesis, no cited theorem. -/
theorem nodes_openSets (a b : ℕ) {P : NmP a b → Fin 4 → ℝ} (hP : IsPab a b P) {β : PT4Fin.Fct P → ℝ} {α : PT4Fin.Fct P → Fin 4 → ℝ} (hf : FacetForms P β α)
    {B : Fin (4 + 1) → NmP a b} {Tr : SimpleGraph (NmP a b ⊕ PT4Fin.Fct P)} (hN : IsNorm P B Tr) [Fintype (Vars P)] :
    ∃ (U : Set (ℂ × ℂ)) (V : Set (Vars P → ℂ)) (Ψ : (Fin a × Fin b → ℂ × ℂ) → Vars P → ℂ) (Λ : (Vars P → ℂ) → Fin a × Fin b → ℂ × ℂ),
      IsOpen U ∧ (0 : ℂ × ℂ) ∈ U ∧ IsOpen V ∧ toC (base P β α) ∈ V ∧
      AnalyticOnNhd ℂ Ψ (Set.univ.pi fun _ => U) ∧ AnalyticOnNhd ℂ Λ V ∧
      Set.MapsTo Ψ (Set.univ.pi fun _ => U) V ∧ Ψ 0 = toC (base P β α) ∧
      (∀ t ∈ Set.univ.pi (fun _ : Fin a × Fin b => U), Λ (Ψ t) = t) ∧
      ∀ t ∈ Set.univ.pi (fun _ : Fin a × Fin b => {w : ℂ × ℂ | cubic w.1 w.2 = 0} ∩ U),
        ∀ k, MvPolynomial.eval (Ψ t) (sys P β α B Tr k) = 0 := by
  obtain ⟨Ψ, Λ, aΨ, aΛ, Ψ0, hinv, hZ⟩ := nodes a b hP hf hN
  set V : Set (Vars P → ℂ) := {z | AnalyticAt ℂ Λ z} with hV
  have Vo : IsOpen V := isOpen_analyticAt ℂ Λ
  have pV : toC (base P β α) ∈ V := aΛ
  have mem : ∀ᶠ t in 𝓝 0, Ψ t ∈ V := aΨ.continuousAt.preimage_mem_nhds (by rw [Ψ0]; exact Vo.mem_nhds pV)
  obtain ⟨W, hW, Wo, W0⟩ := eventually_nhds_iff.1 (aΨ.eventually_analyticAt.and (mem.and (hinv.and hZ)))
  obtain ⟨u, hu, huW⟩ := isOpen_pi_iff'.1 Wo 0 W0
  set U : Set (ℂ × ℂ) := ⋂ c, u c with hU
  have sub : (Set.univ.pi fun _ : Fin a × Fin b => U) ⊆ W := fun t ht =>
    huW fun c _ => Set.mem_iInter.1 (ht c (Set.mem_univ c)) c
  refine ⟨U, V, Ψ, Λ, isOpen_iInter_of_finite fun c => (hu c).1, Set.mem_iInter.2 fun c => (hu c).2, Vo, pV,
    fun t ht => (hW t (sub ht)).1, fun z hz => hz, fun t ht => (hW t (sub ht)).2.1, Ψ0, fun t ht => (hW t (sub ht)).2.2.1, fun t ht => ?_⟩
  exact (hW t (sub fun c hc => (ht c hc).2)).2.2.2 fun c => (ht c (Set.mem_univ c)).1

end UniquePolytopes.Strength
