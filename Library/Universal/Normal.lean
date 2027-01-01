/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Restrict.Main
public import Library.Universal.Map

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The file holds only auxiliary facts of the argument that follows. The main statement of the argument is not used in this repository, so it is not in the file.

The space of classes is a subset of a euclidean space, and the restriction map is continuous (every dimension d, every realization).
(A) `G2_all` gives a finite set of coordinates ν, a set S in ℝ^ν and a homeomorphism Θ : M(v) → S. So the normal form N(w) = Θ(class of w) in ℝ^ν is continuous in w; it takes one value on two realizations exactly if they are projectively equivalent with names; and the map of the classes is an embedding. A subspace of ℝ^ν is Hausdorff.
(D) Apply `G2_all` to the one marked face e. It gives G : S → polytopes, with regular coordinates, such that the face e of each realization in the class c is projectively G(Θ c). So restrMap c = class of G(Θ c): a composition of continuous maps.

Witness (exact, by hand): the 4-dimensional cross-polytope, frame e1, e2, e3, e4, -e1, first other vertex w = -e2 + t e3 (a realization for small t). The frame coordinates of w are (1 - t/2, -1, t, 0, 1 - t/2). For t /= 0 the entry at e3 is on the forest, so it is normalized to 1; for t = 0 it is 0. This does not touch Theorem H, which works on one pattern at a time.

Notes on the statements. `Real v` is the space of all realizations with names of the face lattice of v, with the topology of (ℝ^d)^V; `Cls v` is its quotient by the projective maps defined on the whole polytope, with the quotient topology; nothing is asked on the number of classes or on the dimension of the face.

=== STATEMENTS
* reg_cont : a quotient of polynomials without zeros of the denominator is continuous
* cl_quot : The class map is a quotient map
-/

/-! # Universal: normal

An extract: this file holds only the declarations that the theorems of this repository use. -/

namespace PT4.Topo

export PT4.G (Real)

end PT4.Topo

namespace PT4.Topo

open PU6 (IsPolytope IsFace IsCombIso IsProjIso)

open PT4.G

/-- a quotient of polynomials without zeros of the denominator is continuous -/
theorem reg_cont {X ν : Type} [TopologicalSpace X] {co : X → ν → ℝ} (hc : Continuous co) {f : X → ℝ} (h : Reg co f) : Continuous f := by
  obtain ⟨p, q, h⟩ := h
  have e : f = fun x => MvPolynomial.aeval (co x) p / MvPolynomial.aeval (co x) q := funext fun x => (h x).2
  have k : ∀ r : MvPolynomial ν ℚ, Continuous fun x => MvPolynomial.aeval (co x) r := fun r => by
    induction r using MvPolynomial.induction_on with
    | C a => simp only [MvPolynomial.aeval_C]; exact continuous_const
    | add p q hp hq => simp only [map_add]; exact hp.add hq
    | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X]; exact hp.mul ((continuous_apply i).comp hc)
  rw [e]
  exact (k p).div (k q) fun x => (h x).1

/-- the class map is a quotient map -/
theorem cl_quot {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Topology.IsQuotientMap (cl : Real v → Cls v) := isQuotientMap_quot_mk

theorem cl_cont {V : Type} {d : ℕ} (v : V → Fin d → ℝ) : Continuous (cl : Real v → Cls v) := (cl_quot v).continuous

end PT4.Topo
