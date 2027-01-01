/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Twenty.Table
public import Library.Hub.NMain
public import Library.DimSix.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Twenty.Polytopes: from the uniqueness of the vector configurations with the table R20 to the words of Library.DimSix.Main.
SOURCE: the same steps for T21 in Library.TwentyOne.Main (hpoly, hpu, homog_all), written again for 20 vertices so that no elimination module of T21 is imported.
HAND PROOF. `Unique20` says: two configurations with the table R20 differ by one linear isomorphism and positive factors. The sum of the 28 forms is
positive on all points, and the sum of the forms of the facets at a vertex is 0 exactly at that vertex, so the 20 points are the vertices of a homogeneous
polytope (`hpoly`). If the faces of a configuration are faces of another one, then the other one has the table R20 also, with new forms (`hpu`).
FIDELITY. `exists_unique20` is conditional on `Unique20`; it uses the definitions IsPolytope and ProjectivelyUnique of Library.DimSix.Main, as the T21 result.
Completeness of the facet list, 2-faces and f-vector are not stated and not used.
-/

open Module

namespace PT4
namespace R20
open T21

section
variable {x h : ℕ → E5}

theorem span_top (R : Re Tab20 20 F20 x h) : Submodule.span ℝ (Set.range fun v : Fin 20 => x v) = ⊤ := by
  have ht := (indep5 R).span_eq_top_of_card_eq_finrank (by simp)
  refine top_le_iff.mp (ht ▸ Submodule.span_mono ?_)
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact ⟨15, rfl⟩
  · exact ⟨8, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨17, rfl⟩
  · exact ⟨2, rfl⟩

/-- each vertex is off a facet, and two vertices are separated by a facet -/
theorem sep1 : ((List.range 20).all fun v => (List.range 28).any fun f => ofc f v) = true := by decide +kernel
theorem sep2 : ((List.range 20).all fun v => (List.range 20).all fun w => decide (v = w) || (List.range 28).any fun f => inc f v && ofc f w) = true := by
  decide +kernel

theorem hpoly (R : Re Tab20 20 F20 x h) : PU6.HPoly fun v : Fin 20 => x v := by
  classical
  have hs1 := sep1
  have hs2 := sep2
  simp only [List.all_eq_true, List.any_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hs1 hs2
  have nn : ∀ f ∈ Finset.range 28, ∀ v : Fin 20, 0 ≤ h f ⬝ᵥ x v := fun f hf v => (R f (List.mem_range.mpr (Finset.mem_range.mp hf)) v v.2).1
  refine ⟨span_top R, ⟨∑ f ∈ Finset.range 28, HubN.dl (h f), fun v => ?_⟩,
    fun v => ⟨∑ f ∈ (Finset.range 28).filter (fun f => inc f v = true), HubN.dl (h f), ?_, fun w hw => ?_⟩⟩
  · obtain ⟨f, h1, h2⟩ := hs1 v v.2
    rw [LinearMap.sum_apply]
    refine Finset.sum_pos' (fun f hf => by rw [HubN.dl_apply]; exact nn f hf v) ⟨f, Finset.mem_range.mpr h1, ?_⟩
    rw [HubN.dl_apply]; exact pq R f v h2
  · rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun f hf => ?_
    rw [Finset.mem_filter] at hf
    rw [HubN.dl_apply]; exact zq R f v hf.2
  · obtain ⟨f, h1, h2, h3⟩ := (hs2 v v.2 w w.2).resolve_left (fun e => hw (Fin.ext e).symm)
    rw [LinearMap.sum_apply]
    refine Finset.sum_pos' (fun f hf => by rw [HubN.dl_apply]; exact nn f (Finset.mem_filter.mp hf).1 w)
      ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1, h2⟩, ?_⟩
    rw [HubN.dl_apply]; exact pq R f w h3
end

/-- **The uniqueness statement for vector configurations**: two configurations with the table R20 differ by a linear isomorphism and positive factors -/
def Unique20 : Prop := ∀ x h x' h' : ℕ → E5, Re Tab20 20 F20 x h → Re Tab20 20 F20 x' h' →
  ∃ (e : E5 ≃ₗ[ℝ] E5) (c : ℕ → ℝ), ∀ v < 20, 0 < c v ∧ x' v = c v • e (x v)

theorem hpu (hU : Unique20) {x h : ℕ → E5} (R : Re Tab20 20 F20 x h) : PU6.HPU fun v : Fin 20 => x v := by
  classical
  intro E' _ _ _ hd x' hF
  let e : E' ≃ₗ[ℝ] E5 := LinearEquiv.ofFinrankEq _ _ hd
  have key : ∀ f, ∃ u : E5, f ∈ F20 → ∀ v : Fin 20, 0 ≤ u ⬝ᵥ e (x' v) ∧ (u ⬝ᵥ e (x' v) = 0 ↔ (Tab20.getD f []).contains (v : ℕ) = true) := by
    intro f
    by_cases hf : f ∈ F20
    · obtain ⟨H', h'⟩ := hF (HubN.dl (h f)) (fun v => by rw [HubN.dl_apply]; exact (R f hf v v.2).1)
      refine ⟨fun i => H' (e.symm (fun j => if i = j then 1 else 0)), fun _ v => ?_⟩
      have h1 := LinearMap.pi_apply_eq_sum_univ (H'.comp e.symm.toLinearMap) (e (x' v))
      have h2 : (fun i => H' (e.symm (fun j => if i = j then 1 else 0))) ⬝ᵥ e (x' v) = H' (x' v) := by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, smul_eq_mul] at h1
        rw [h1]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [h2]
      refine ⟨(h' v).1, (h' v).2.trans ?_⟩
      rw [HubN.dl_apply]; exact (R f hf v v.2).2
    · exact ⟨0, fun h0 => absurd h0 hf⟩
  choose h' hh using key
  have R' : Re Tab20 20 F20 (fun v => if hv : v < 20 then e (x' ⟨v, hv⟩) else 0) h' := by
    intro f hf v hv
    simp only [hv, dite_true]
    exact hh f hf ⟨v, hv⟩
  obtain ⟨g, c, hc⟩ := hU _ _ _ _ R R'
  refine ⟨g.trans e.symm, fun v => c v, fun v => ⟨(hc v v.2).1, ?_⟩⟩
  have h1 := (hc v v.2).2
  simp only [v.2, dite_true] at h1
  have h2 := congrArg e.symm h1
  simpa using h2

theorem homog_all (hU : Unique20) (r : ℕ) : ∃ (ι E : Type) (_ : Fintype ι) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : FiniteDimensional ℝ E)
    (x : ι → E), Fintype.card ι = 20 + r ∧ finrank ℝ E = 4 + r + 1 ∧ PU6.HPoly x ∧ PU6.HPU x := by
  induction r with
  | zero =>
    obtain ⟨x, h, R⟩ := model20
    exact ⟨Fin 20, E5, inferInstance, inferInstance, inferInstance, inferInstance, fun v => x v, by simp, by simp, hpoly R, hpu hU R⟩
  | succ r ih =>
    obtain ⟨ι, E, i1, i2, i3, i4, x, k1, k2, k3, k4⟩ := ih
    refine ⟨Option ι, E × ℝ, inferInstance, inferInstance, inferInstance, inferInstance, PU6.pyr x, ?_, ?_, PU6.HPoly_pyr x k3, PU6.HPU_pyr x k4⟩
    · rw [Fintype.card_option, k1]; ring
    · rw [Module.finrank_prod, Module.finrank_self, k2]; ring

/-- d + 16 vertices in dimension d, from the uniqueness of R20 -/
theorem exists_all_dim (hU : Unique20) (d : ℕ) (hd : 4 ≤ d) : ∃ p : Fin (d + 16) → Fin d → ℝ, PU6.IsPolytope p ∧ PU6.ProjectivelyUnique p := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨ι, E, i1, i2, i3, i4, x, h1, h2, h3, h4⟩ := homog_all hU r
  let s : Fin (4 + r + 16) ≃ ι := (finCongr (by rw [h1]; omega)).trans (Fintype.equivFin ι).symm
  exact PU6.affine_of_homog h2 (x ∘ s) (PU6.HPoly_equiv x s h3) (PU6.HPU_equiv x s h4)

/-- **A projectively unique 4-polytope with 20 vertices**, from the uniqueness of R20 -/
theorem exists_unique20 (hU : Unique20) : ∃ p : Fin 20 → Fin 4 → ℝ, PU6.IsPolytope p ∧ PU6.ProjectivelyUnique p :=
  exists_all_dim hU 4 le_rfl

end R20
end PT4
