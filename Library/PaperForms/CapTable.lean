/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GridForms.Parallel

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 3.1 (lem_holes), Theorem 3.4 (thm_PnT) and Lemma 3.5 (lem_kernel) of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization".

OBJECTS. th = 2 pi/n, a_t = (cos t th, sin t th) for t in Z/n, and v_t is the point of R^2 with a_t.v_t = a_(t+1).v_t = 1. Points of R^4 are pairs (y,z) of points of R^2. For a cell (t,r) in Z/n x Z/n put phi_(t,r)(y,z) = 1 - a_t.y - a_r.z. For each cell (i,j) there are five points of R^4, the caps D, D', X, X', O at (i,j); with c = cos th,
D(i,j) = (v_i, 2 a_j)/(1+2c), X(i,j) = (a_i, (1+2c) a_j)/(2c(1+c)), O(i,j) = (a_i, a_j)/(1+c),
and D'(i,j), X'(i,j) are D(j,i), X(j,i) with the two factors exchanged. The hole of a cap is the set of the cells with phi < 0 at the cap, and the rim is the set of the cells with phi = 0. For a finite set T of cells, C is the set of caps of the construction (six forced caps in each row and one cap O for each cell of T). A cell is open if it is in no hole of a cap of C. T is allowed if each (t,r) in T has t-5r = q in Z/n for an odd q with 37 <= q, q+11 <= n.

1. lem_holes. Let b(s) = c - cos(s th). Then b(0) = -(1-c), b(1) = b(-1) = 0, b(2) = b(-2) = (1-c)(1+2c), and b(s) is larger for all other s. The number 1 - a_t.v_i is 0 for t = i, i+1, it is 2(1-c) for t = i-1, i+2, and it is larger for all other t. The three products
(1+2c) phi(D(i,j)) = (1 - a_t.v_i) + 2 b(r-j),
2c(1+c) phi(X(i,j)) = b(t-i) + (1+2c) b(r-j),
(1+c) phi(O(i,j)) = b(t-i) + b(r-j) + (1-c)
have positive factors on the left side. In the row r = j the first is (1 - a_t.v_i) - 2(1-c), which is negative for t = i, i+1 and zero for t = i-1, i+2. In the rows j+1, j-1 it is 1 - a_t.v_i, zero for t = i, i+1. In all other rows it is positive. For X: in the row j it is b(t-i) - (1+2c)(1-c), negative for t = i, i+1, i-1 and zero for t = i+2, i-2; in the rows j+1, j-1 it is b(t-i), negative for t = i and zero for t = i+1, i-1; in all other rows it is at least -(1-c)+(1+2c)^2(1-c) > 0. For O: in the row j it is b(t-i), negative for t = i and zero for t = i+1, i-1; in the rows j+1, j-1 it is b(t-i)+(1-c), zero for t = i only; in all other rows it is positive. The exchange of the two factors gives D' and X'. In Lean the signs are the theorem cap_sign for a vector of R^5 that is a positive multiple of (1, cap); phi_zero_iff' and phi_neg_iff move it to phi.

2. thm_PnT. The set of the points v_t, u_r and the caps of C is the range of the vertex family of the module on linked caps (points_range). So the theorem follows from theorem1 and theorem1_hull of that module: the points are the extreme points of their convex hull, their number is 8n+|T|, and the family is a projectively unique 4-polytope.

3. lem_kernel. Let x be one of the points. For the inclusion of the span of (1,x) in the common kernel, note that the linear form phi_(t,r)(s,y,z) = s - a_t.y - a_r.z has the value phi_(t,r)(x) = 0 at (1,x). For the other inclusion let (s,y,z) be in the common kernel. If x is a polygon vertex (v_t, 0), there are three open cells in the column t, so a_r.z has the same value for three different r. Three points of a circle are not on a line, so z = 0 and s = a_t.y; the column t+1 gives s = a_(t+1).y. So y = s v_t. The vertices (0, v_r) are treated in the same way. If x is a cap, all cells of its rim are open, and the linear equations of the rim have only the multiples of (1,x) as solutions. This is the kernel theorem of the module on linked caps, moved by the linear bijection between R x R^4 and R^5.

=== STATEMENTS
* lem_holes : Let n >= 42 be coprime to 5 and let i, j be in Z/n. In Z/n x Z/n: the set of cells s with phi_s < 0 at D(i,j) is {(i,j),(i+1,j)} and the set with phi_s = 0 is {(i-1,j),(i+2,j),(i,j+1),(i,j-1),(i+1,j+1),(i+1,j-1)}. For D'(i,j) the sets are {(i,j),(i,j+1)} and {(i,j-1),(i,j+2),(i+1,j),(i-1,j),(i+1,j+1),(i-1,j+1)}. For X(i,j) they are {(i,j),(i+1,j),(i-1,j),(i,j+1),(i,j-1)} and {(i+2,j),(i-2,j),(i+1,j+1),(i+1,j-1),(i-1,j+1),(i-1,j-1)}. For X'(i,j) they are the same negative set and {(i,j+2),(i,j-2),(i+1,j+1),(i+1,j-1),(i-1,j+1),(i-1,j-1)}. For O(i,j) they are {(i,j)} and {(i+1,j),(i-1,j),(i,j+1),(i,j-1)}. The hypothesis that n is coprime to 5 is stated and not used; the proof needs only n >= 7.
  Reader verdict: FAITHFUL
* thm_PnT : Let n >= 42 be coprime to 5 and let T be a finite set of cells such that each (t,r) in T has t-5r = q in Z/n for an odd natural q with 37 <= q and q+11 <= n. Let Q be the set of the points (v_t,0), (0,v_r) and the caps of C. Then the set of the extreme points of the convex hull of Q is Q, Q has exactly 8n+|T| elements, and there is a family of points with the range Q that lists without repetition the vertices of a 4-dimensional polytope and that is projectively unique in the labelled form: each bijection of the vertices onto the vertices of a polytope in R^4 that carries faces to faces in both directions is induced by a projective map.
  Reader verdict: FAITHFUL
* lem_kernel : Let n >= 42 be coprime to 5, let T be an allowed finite set of cells, and let x be one of the points (v_t,0), (0,v_r) or a cap of C. Then the intersection of the kernels of the linear forms phi_s(a,y,z) = a - a_t.y - a_r.z on R x R^4, over all open cells s = (t,r) with phi_s(x) = 0, is the span of (1,x).
  Reader verdict: FAITHFUL
-/

/-! Lemma 3.1 (lem:holes), Theorem 3.4 (thm:PnT) and Lemma 3.5 (lem:kernel) of the paper "Projectively unique polytopes in every dimension at least four: their number and their fields of realization", in the printed form.

NOTATION (module Library.LinkedCaps.Points and Library.GridForms.SameCap). th = 2 pi/n, a_t = (cos t th, sin t th), v_t the point with
a_t . v_t = a_(t+1) . v_t = 1 (`PT4.Lnk.v_spec`), `pr y z` the point (y,z) of R^2 x R^2, `phi (t,r) (y,z) = 1 - a_t . y - a_r . z`
the function (3.1) of the cell (t,r), `capPt` the five caps (3.2) with c = cos th, `CapSet S` the set C of caps of Table 3.2 for the
set S = T of cells, `Open S s`: the cell s lies in no hole of a cap in C. -/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PL.U1

open PT4.Cap (Cl Kind T T_apply cap shift InHole InBd cap_sign th)

open PT4.Lnk (a v pr capPt pt Th cap_pt Allowed good_of_allowed)

open PT4.PapForm (phi CapSet Open phi_neg_iff capSet_iff open_iff)

section

variable {n : ℕ}

/-- the value of a cell at a cap is 0 exactly for the cells of the table of rims -/
theorem phi_zero_iff' [NeZero n] (hn : 7 ≤ n) (k : Kind) (c s : Cl n) : phi s (capPt k c) = 0 ↔ InBd k c s := by
  obtain ⟨h, h0, e⟩ := cap_pt hn k c
  have hT : T s (cap k c) = h * phi s (capPt k c) := by
    rw [e, map_smul, smul_eq_mul, T_apply]
    simp only [phi, a, dotProduct, Fin.sum_univ_two, Th, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  obtain ⟨h1, h2, h3⟩ := cap_sign hn k c s
  constructor
  · intro hp
    have h4 : T s (cap k c) = 0 := by rw [hT, hp, mul_zero]
    by_contra b
    by_cases hh : InHole k c s
    · exact (h1 hh).ne h4
    · exact (h3 hh b).ne' h4
  · intro b
    have h4 := h2 b
    rw [hT] at h4
    exact (mul_eq_zero.1 h4).resolve_left h0.ne'

/-- **Lemma 3.1** (and Table 3.1, lem:holes). For n >= 42 prime to 5 and each place (i,j), the hole (cells with
negative value) and the rim (cells with value 0) of each of the five caps:
D: hole (i,j),(i+1,j); rim (i-1,j),(i+2,j),(i,j+-1),(i+1,j+-1).   D': hole (i,j),(i,j+1); rim (i,j-1),(i,j+2),(i+-1,j),(i+-1,j+1).
X: hole (i,j),(i+-1,j),(i,j+-1); rim (i+-2,j),(i+-1,j+-1).        X': the same hole; rim (i,j+-2),(i+-1,j+-1).
O: hole (i,j); rim (i+-1,j),(i,j+-1).
HAND PROOF. Let b(s) = c - cos(s th). Then b(0) = -(1-c), b(+-1) = 0, b(+-2) = (1-c)(1+2c), and b(s) > b(2) for all other s. The
products (1+2c) phi(D), 2c(1+c) phi(X), (1+c) phi(O) are (1 - a_t . v_i) + 2 b(r-j), b(t-i) + (1+2c) b(r-j), b(t-i) + b(r-j) + (1-c).
Here 1 - a_t . v_i is 0 for t = i, i+1, it is 2(1-c) for t = i-1, i+2, and larger for all other t. The signs follow for each row r.
D' and X' follow by exchange of the two factors. In Lean the signs are the theorem `PT4.Cap.cap_sign` for a positive multiple of
the vector (1, cap).
FIDELITY. As printed, with all choices of signs written out, for sets of cells in Z/n x Z/n. Lean needs only n >= 7; the hypotheses are
those of the section. The second sentence of the lemma (for D' and X' exchange the two coordinates in D and X) is not a statement of its
own: the sets of D' and X' are written out, and they are those of D and X with the coordinates exchanged. -/
theorem lem_holes (hn : 42 ≤ n) (_h5 : n.Coprime 5) (i j : ZMod n) :
    ({s : Cl n | phi s (capPt .D (i, j)) < 0} = {(i, j), (i + 1, j)} ∧
      {s : Cl n | phi s (capPt .D (i, j)) = 0} = {(i - 1, j), (i + 2, j), (i, j + 1), (i, j - 1), (i + 1, j + 1), (i + 1, j - 1)}) ∧
    ({s : Cl n | phi s (capPt .D' (i, j)) < 0} = {(i, j), (i, j + 1)} ∧
      {s : Cl n | phi s (capPt .D' (i, j)) = 0} = {(i, j - 1), (i, j + 2), (i + 1, j), (i - 1, j), (i + 1, j + 1), (i - 1, j + 1)}) ∧
    ({s : Cl n | phi s (capPt .X (i, j)) < 0} = {(i, j), (i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)} ∧
      {s : Cl n | phi s (capPt .X (i, j)) = 0} = {(i + 2, j), (i - 2, j), (i + 1, j + 1), (i + 1, j - 1), (i - 1, j + 1), (i - 1, j - 1)}) ∧
    ({s : Cl n | phi s (capPt .X' (i, j)) < 0} = {(i, j), (i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)} ∧
      {s : Cl n | phi s (capPt .X' (i, j)) = 0} = {(i, j + 2), (i, j - 2), (i + 1, j + 1), (i + 1, j - 1), (i - 1, j + 1), (i - 1, j - 1)}) ∧
    ({s : Cl n | phi s (capPt .O (i, j)) < 0} = {(i, j)} ∧
      {s : Cl n | phi s (capPt .O (i, j)) = 0} = {(i + 1, j), (i - 1, j), (i, j + 1), (i, j - 1)}) := by
  have : NeZero n := ⟨by omega⟩
  have h7 : 7 ≤ n := by omega
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> ext s <;>
    simp only [Set.mem_ofPred_eq, phi_neg_iff h7, phi_zero_iff' h7, InHole, InBd, Kind.hole, Kind.bd, shift, List.mem_cons, List.not_mem_nil,
      or_false, exists_eq_or_imp, exists_eq_left, Set.mem_insert_iff, Set.mem_singleton_iff, Int.cast_zero, Int.cast_one, Int.cast_neg,
      Int.cast_ofNat, add_zero, ← sub_eq_add_neg]

/-- the points v_t, u_r and the caps of P_{n,T} -/
def Points (S : Finset (Cl n)) : Set (Fin 4 → ℝ) := {x | (∃ t : ZMod n, x = pr (v t) 0) ∨ (∃ r : ZMod n, x = pr 0 (v r)) ∨ x ∈ CapSet S}

/-- the points are the vertices of the family P_{n,T} -/
theorem points_range (S : Finset (Cl n)) : Points S = Set.range (PT4.Lnk.P S) := by
  ext x
  constructor
  · rintro (⟨t, rfl⟩ | ⟨r, rfl⟩ | h)
    · exact ⟨.inl (.inl t), rfl⟩
    · exact ⟨.inl (.inr r), rfl⟩
    · obtain ⟨c, rfl⟩ := (capSet_iff S x).1 h
      exact ⟨.inr c, rfl⟩
  · rintro ⟨(t | r) | c, rfl⟩
    · exact .inl ⟨t, rfl⟩
    · exact .inr (.inl ⟨r, rfl⟩)
    · exact .inr (.inr ((capSet_iff S _).2 ⟨c, rfl⟩))

/-- **Theorem 3.4** (thm:PnT). Let n >= 42 be prime to 5, and let T be a set of cells whose residues t - 5 r are
odd numbers from 37 to n - 11 modulo n. P_{n,T} is the convex hull of the points v_t, u_r and the caps in C. It has exactly 8 n + |T|
vertices, and it is projectively unique.
HAND PROOF. This is the theorem `PT4.Lnk.theorem1` (and `PT4.Lnk.theorem1_hull` for the convex hull); its proof is that of
Sections 4 to 6 of the paper.
FIDELITY. The set of the extreme points of the convex hull is the set of the listed points, it has 8 n + |T| elements, the family of these
points is a 4-polytope, and EACH isomorphism of its face lattice onto that of a 4-polytope is induced by a projective map (the labelled
form of Section 2). -/
theorem thm_PnT (hn : 42 ≤ n) (h5 : n.Coprime 5) (S : Finset (Cl n)) (hS : Allowed S) :
    (convexHull ℝ (Points S)).extremePoints ℝ = Points S ∧ (Points S).ncard = 8 * n + S.card ∧
      ∃ p : PT4.Lnk.Vx n S → Fin 4 → ℝ, Set.range p = Points S ∧ PU6.IsPolytope p ∧ PU6.ProjectivelyUnique p := by
  obtain ⟨-, h1, h2, -⟩ := PT4.Lnk.theorem1_hull hn h5 S hS
  obtain ⟨h3, h4, -⟩ := PT4.Lnk.theorem1 hn h5 S hS
  rw [points_range]
  exact ⟨h1, h2, PT4.Lnk.P S, rfl, h3, h4⟩

/-- the linear form phi_(t,r)(s, y, z) = s - a_t . y - a_r . z on R^5 = R x R^4 -/
noncomputable def phiL (s : Cl n) : Dual ℝ (ℝ × (Fin 4 → ℝ)) := (T s).comp (Th : (ℝ × (Fin 4 → ℝ)) →ₗ[ℝ] (Fin 5 → ℝ))

theorem phiL_apply (s : Cl n) (X : ℝ × (Fin 4 → ℝ)) : phiL s X = X.1 - a s.1 ⬝ᵥ ![X.2 0, X.2 1] - a s.2 ⬝ᵥ ![X.2 2, X.2 3] := by
  show T s (Th X) = _
  rw [T_apply]
  simp only [a, dotProduct, Fin.sum_univ_two, Th, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  ring

theorem phiL_point (s : Cl n) (x : Fin 4 → ℝ) : phiL s (1, x) = phi s x := by rw [phiL_apply]; rfl

/-- **Lemma 3.5** (lem:kernel). Let x be one of the points v_t, u_r, w in C. The forms phi_(t,r) of all open
cells (t,r) with phi_(t,r)(x) = 0 have the common kernel <x> in R^5.
HAND PROOF. Let (s,y,z) be in the common kernel. For x = v_t there are three open cells in column t, so a_r . z has one value at three
points a_r of the circle, z = 0 and s = a_t . y; in the same way s = a_(t+1) . y, so y = s v_t. The case u_r is similar. For a cap all cells
of its rim are open, and the equations of the rim give the multiples of the cap: for D(i,j), y = l v_i, z = 2 l a_j, s = (1+2c) l; for
X(i,j), y = l a_i, z = (1+2c) l a_j, s = 2c(1+c) l; for O(i,j), y = l a_i, z = l a_j, s = (1+c) l; D' and X' by exchange. In Lean this is
the theorem `PT4.Lnk.kernel`, moved to R x R^4. The other inclusion is clear.
FIDELITY. As printed: the intersection of the kernels is the span of (1,x), as subspaces of R x R^4. The hypotheses are those of the
section: n >= 42 prime to 5, T = S a set of cells as in Table 3.2. -/
theorem lem_kernel (hn : 42 ≤ n) (h5 : n.Coprime 5) (S : Finset (Cl n)) (hS : Allowed S) {x : Fin 4 → ℝ} (hx : x ∈ Points S) :
    (⨅ s ∈ {s : Cl n | Open S s ∧ phi s x = 0}, LinearMap.ker (phiL s)) = Submodule.span ℝ {((1, x) : ℝ × (Fin 4 → ℝ))} := by
  have : NeZero n := ⟨by omega⟩
  have h7 : 7 ≤ n := by omega
  have hg := good_of_allowed hS
  rw [points_range] at hx
  obtain ⟨b, rfl⟩ := hx
  obtain ⟨h, h0, e⟩ := PT4.Lnk.vx_pt h7 (fun s : S => (s : Cl n)) b
  have zero : ∀ s, PT4.Lnk.Valid (fun s : S => (s : Cl n)) s → PT4.Lnk.Inc (fun s : S => (s : Cl n)) s b → phi s (PT4.Lnk.P S b) = 0 := by
    intro s hs hi
    have h1 := (PT4.Lnk.Ker.model h7 (fun s : S => (s : Cl n)) s hs b).2.2 hi
    rw [e, map_smul, smul_eq_mul] at h1
    rw [← phiL_point]
    exact (mul_eq_zero.1 h1).resolve_left h0.ne'
  apply le_antisymm
  · intro X hX
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Set.mem_ofPred_eq] at hX
    obtain ⟨c, hc⟩ := PT4.Lnk.kernel hn (PT4.Lnk.unit5 h5) _ hg b (Th X) fun s hs hi =>
      hX s ⟨(open_iff h7 s).2 hs, zero s hs hi⟩
    rw [e, smul_smul, ← map_smul] at hc
    exact Submodule.mem_span_singleton.2 ⟨c * h, (Th.injective hc).symm⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Set.mem_ofPred_eq]
    intro s hs
    rw [phiL_point]
    exact hs.2

end

end PL.U1
