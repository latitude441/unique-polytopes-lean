/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.Minors
public import Library.LocalStructure.Helpers
public import Library.LocalStructure.Naturality

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
THE DEFORMATIONS OF A POLYTOPE ARE THE SLACK MATRICES IN NORMAL FORM OVER A.
v a d-polytope, T a spanning forest of the graph "vertex i is not on facet Z", w a realization of v, c its slack matrix in normal form (0 at the incidences, positive elsewhere, 1 on T). For a test ring A let Pt(A) be the matrices M (vertex by facet) over A with
reduction c, 0 at the incidences, 1 on T and all minors of size d + 2 equal to 0. Then `Fm` : M -> (rows of M in d + 1 fixed columns, times a fixed real matrix) is a bijection from Pt(A) to Def_w(A), natural in A.
HAND PROOF. Let c(i,Z) = k_i a_Z.(1, w_i), k_i > 0. (1) `frame`: a flag of faces inside a facet Z gives vertices b_1..b_d in Z and facets z_1..z_d with a triangular table; with a vertex i0 outside Z and Z itself: d + 1 vertices and d + 1 facets such that the
minor of EVERY matrix of the pattern is not 0. So the vectors (1, w_b) are independent and the forms a_z are independent (matrix W). (2) `kill_fac`: so a form over A that is 0 on the points X_i, i in Z, and on X_i0 is 0; `prop_fac`: two forms that are 0 on
the points of Z are proportional if one of them has a unit value at i0. (3) `fm_real`: X_i = (M(i,z_l))_l W⁻¹ has the reduction k_i (1, w_i). By `minors_loc` the column Z of M is a combination of the columns z_l, so there is a form alpha_Z over A with
alpha_Z . X_i = M(i,Z) for all i: it is 0 on Z and its reduction has the value c(i,Z)/k_i at (1, w_i). (4) `fm_inj`: let g(X_i) = u_i X'_i. The forms alpha_Z and alpha'_Z o g are both 0 on the points of Z, so u_i M'(i,Z) = s_Z M(i,Z) for all i. On T this is
u_i = s_Z, so along paths of T it is true for all non-incidences (`forest_const`), and M' = M. No assumption that the graph is connected. (5) `fm_surj`: X a realization over A with forms alpha_Z. N(i,Z) = alpha_Z . X_i is a unit with positive reduction off the
incidences. The units with positive reduction are a group; `potential` on the forest T gives q_i, q_Z in it with M = q_i N(i,Z) q_Z⁻¹ equal to 1 on T. The minors of M are 0 (`det_fac`); its reduction is a slack matrix of w in normal form, so it is c
(`slack_unique`). And X_i of M is q_i X_i P with P a matrix over A with unit determinant.
FIDELITY. `AReal`, `Eqv`, `Def`, `dmap` are the definitions of `Library/LocalStructure/TestRings.lean` / `Library/LocalStructure/Naturality.lean`. `Real v`: every realization w with the same names and the same faces, not only v. All d >= 0.

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
Let v be a d-polytope, T a spanning forest of the graph whose edges are the pairs (vertex, facet) with the vertex not on the facet, w a realization of v, and c the real matrix (vertices by facets) of w that is 0 at the incidences, positive elsewhere and 1 on T: c(i,Z) = k_i a_Z.(1, w_i) with k_i > 0. For a test ring A let `Pt` be the condition on a matrix M over A: residue c, 0 at the incidences, 1 on T, all minors of size d + 2 are 0. (`frame`) For each facet Z of v and each vertex i0 off Z there are d + 1 vertices, each on Z or equal to i0, and d + 1 facets, such that this minor of every matrix with the pattern of v is not 0. (`kill_fac`) A form over A that is 0 on the points X_i of a facet and at one further point is 0. (`fm_real`) `Fm` carries each such M to an A-realization of w: the rows of M in d + 1 fixed columns, times one fixed real matrix. (`fm_inj`) Matrices with equivalent images are equal. (`fm_surj`) Each A-realization of w is equivalent to the image of such a matrix.
-/

/-! # Local structure: matrices

An extract: this file holds only the declarations that the theorems of this repository use. -/

namespace PT4.LocSco

export PT4.G (Real)

end PT4.LocSco

open Module Matrix
set_option linter.unusedSectionVars false
namespace PT4.LocSco

open PT4.LocSch PT4.GConv
open PU6 (IsPolytope IsFace)
open PT4.G (Real)
open PT4Fin (Eh hom)
variable {V : Type} [Finite V] {d : ℕ} {v : V → Fin d → ℝ}
/-- a form on ℝ × ℝ^d as a coefficient vector -/
theorem vec_of (f : Dual ℝ (Eh d)) : ∃ α : Fin (d + 1) → ℝ, ∀ x, f (1, x) = α ⬝ᵥ hz x := by
  refine ⟨Fin.cons (f (1, 0)) fun k => f (0, Pi.single k 1), fun x => ?_⟩
  rw [hz, cdot, mul_one]
  have e : ((1, x) : Eh d) = (1, 0) + ∑ k, x k • ((0, Pi.single k 1) : Eh d) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, zero_add]
      funext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [e, map_add, map_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- a coefficient vector as a form -/
def dual_of (α : Fin (d + 1) → ℝ) : Dual ℝ (Eh d) := (dotProductBilin ℝ ℝ α).comp (cd d)

theorem dual_of_val (α : Fin (d + 1) → ℝ) (x : Fin d → ℝ) : dual_of α (1, x) = α ⬝ᵥ hz x := rfl

theorem det_scale {R : Type} [CommRing R] {n : ℕ} (ρ : Fin n → R) (h : Fin n → Fin n → R) : (Matrix.of fun k => ρ k • h k).det = (∏ k, ρ k) * (Matrix.of h).det := by
  rw [← Matrix.det_diagonal, ← Matrix.det_mul]
  congr 1
  ext i j
  rw [Matrix.diagonal_mul]; rfl

/-- (1) d + 1 vertices, d of them on the facet Z and one the given vertex i0 off Z, and d + 1 facets, such that the minor of every matrix of the pattern is not 0 -/
theorem frame (hv : IsPolytope v) (Z : Fac v) {i0 : V} (h0 : i0 ∉ Z.1) : ∃ (b : Fin (d + 1) → V) (z : Fin (d + 1) → Fac v), (∀ k, b k ∈ Z.1 ∨ b k = i0) ∧
    ∀ M, Pos v M → (Matrix.of fun k l => M (b k, z l)).det ≠ 0 := by
  have fl : ∀ n, rk (hom v) Z.1 = n → ∃ (j : Fin n → V) (z : Fin n → Fac v), (∀ k, j k ∈ Z.1) ∧ (∀ k l, l < k → j l ∈ (z k).1) ∧ ∀ k, j k ∉ (z k).1 := by
    rintro _ rfl; exact flag (fac_sep v) (vf_empty v) ((isFace_vf v _).1 Z.2.1)
  obtain ⟨j, z, j1, j2, j3⟩ := fl d (rk_fac hv Z)
  refine ⟨Fin.snoc j i0, Fin.snoc z Z, fun k => ?_, fun M hM => ?_⟩
  · refine Fin.lastCases ?_ (fun k => ?_) k
    · right; simp
    · left; simpa using j1 k
  · rw [← Matrix.det_transpose, Matrix.det_of_isUpperTriangular]
    · refine Finset.prod_ne_zero_iff.2 fun k _ => ?_
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simpa using (hM.pos _ _ h0).ne'
      · simpa using (hM.pos _ _ (j3 k)).ne'
    · intro k l hl
      have hl' : l < k := hl
      have hq : l ≠ Fin.last d := fun q => by rw [q] at hl'; exact absurd (Fin.le_last k) (not_le.2 hl')
      obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2 hq
      revert hl'
      refine Fin.lastCases ?_ (fun k => ?_) k
      · intro _; simpa using hM.zero _ _ (j1 l)
      · intro hl'; simpa using hM.zero _ _ (j2 k l (by simpa using hl'))

/-- the data of a realization w with its slack matrix c: factors k, forms a -/
structure Ctx (w : Real v) (c : V × Fac v → ℝ) (k : V → ℝ) (a : Fac v → Fin (d + 1) → ℝ) : Prop where
  pos : Pos v c
  kp : ∀ i, 0 < k i
  sl : ∀ i Z, c (i, Z) = k i * (a Z ⬝ᵥ hz (w.1 i))

omit [Finite V] in
theorem ctx_of {w : Real v} {c : V × Fac v → ℝ} (h : Pos v c) (s : IsSlack w.1 c) : ∃ k a, Ctx w c k a := by
  obtain ⟨k, f, h1, h2⟩ := s
  choose a ha using fun Z => vec_of (f Z)
  exact ⟨k, a, h, h1, fun i Z => by rw [h2, ha]⟩

/-- the columns of the forms a at the facets z -/
def Wm (a : Fac v → Fin (d + 1) → ℝ) (z : Fin (d + 1) → Fac v) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun m l => a (z l) m

variable {w : Real v} {c : V × Fac v → ℝ} {k : V → ℝ} {a : Fac v → Fin (d + 1) → ℝ}
omit [Finite V] in
theorem Ctx.fact (C : Ctx w c k a) (b : Fin (d + 1) → V) (z : Fin (d + 1) → Fac v) : (Matrix.of fun s l => c (b s, z l)).det =
    (∏ s, k (b s)) * (Matrix.of fun s => hz (w.1 (b s))).det * (Wm a z).det := by
  rw [← det_scale, ← Matrix.det_mul]
  congr 1
  ext s l
  rw [Matrix.mul_apply, Matrix.of_apply, C.sl, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by show _ = k (b s) * hz (w.1 (b s)) m * a (z l) m; ring

omit [Finite V] in
theorem Ctx.ind (C : Ctx w c k a) {b : Fin (d + 1) → V} {z : Fin (d + 1) → Fac v} (h : ∀ M, Pos v M → (Matrix.of fun k l => M (b k, z l)).det ≠ 0) :
    (Matrix.of fun s => hz (w.1 (b s))).det ≠ 0 ∧ (Wm a z).det ≠ 0 := by
  have := h c C.pos
  rw [C.fact] at this
  exact ⟨right_ne_zero_of_mul (left_ne_zero_of_mul this), right_ne_zero_of_mul this⟩

theorem nonemptyV (hv : IsPolytope v) : Nonempty V := by
  by_contra q
  rw [not_nonempty_iff] at q
  have h := rk_univ hv
  rw [show (Set.univ : Set V) = ∅ from Set.eq_empty_of_isEmpty _, rk_empty] at h
  omega

theorem frame0 (hv : IsPolytope v) : ∃ (b : Fin (d + 1) → V) (z : Fin (d + 1) → Fac v), ∀ M, Pos v M → (Matrix.of fun k l => M (b k, z l)).det ≠ 0 := by
  obtain ⟨i⟩ := nonemptyV hv
  obtain ⟨Z, -, hZ⟩ := fac_sep v ∅ (vf_empty v) i (Set.notMem_empty i)
  obtain ⟨b, z, -, h⟩ := frame hv Z hZ
  exact ⟨b, z, h⟩

variable {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A)
/-- (2) a form over A that is 0 on the points of a facet and at one more point is 0 -/
theorem kill_fac (hv : IsPolytope v) (C : Ctx w c k a) {X : V → Fin (d + 1) → A} (hX : ∀ i, ∃ ρ : ℝ, 0 < ρ ∧ L.pv (X i) = ρ • hz (w.1 i)) (Z : Fac v) {i0 : V} (h0 : i0 ∉ Z.1)
    (β : Fin (d + 1) → A) (h1 : ∀ i ∈ Z.1, β ⬝ᵥ X i = 0) (h2 : β ⬝ᵥ X i0 = 0) : β = 0 := by
  obtain ⟨b, z, hb, h⟩ := frame hv Z h0
  choose ρ hρ e using hX
  refine kill L (fun s => X (b s)) ?_ β fun s => ?_
  · rw [show (Matrix.of fun s => L.pv (X (b s))) = Matrix.of fun s => ρ (b s) • hz (w.1 (b s)) from by congr 1; funext s; exact e _, det_scale]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun s _ => (hρ _).ne') (C.ind h).1
  · rcases hb s with q | q
    · exact h1 _ q
    · rw [q]; exact h2

theorem prop_fac (hv : IsPolytope v) (C : Ctx w c k a) {X : V → Fin (d + 1) → A} (hX : ∀ i, ∃ ρ : ℝ, 0 < ρ ∧ L.pv (X i) = ρ • hz (w.1 i)) (Z : Fac v) {i0 : V} (h0 : i0 ∉ Z.1)
    (β β' : Fin (d + 1) → A) (h1 : ∀ i ∈ Z.1, β ⬝ᵥ X i = 0) (h1' : ∀ i ∈ Z.1, β' ⬝ᵥ X i = 0) (h2 : IsUnit (β ⬝ᵥ X i0)) : ∃ s : A, ∀ i, β' ⬝ᵥ X i = s * (β ⬝ᵥ X i) := by
  obtain ⟨t, ht⟩ := h2.exists_left_inv
  have e : β' - (β' ⬝ᵥ X i0 * t) • β = 0 := kill_fac L hv C hX Z h0 _
    (fun i hi => by rw [sub_dotProduct, smul_dotProduct, h1 i hi, h1' i hi]; simp)
    (by rw [sub_dotProduct, smul_dotProduct, smul_eq_mul, mul_assoc, ht, mul_one, sub_self])
  exact ⟨β' ⬝ᵥ X i0 * t, fun i => by
    have e' := congrArg (fun y => y ⬝ᵥ X i) (sub_eq_zero.1 e)
    simpa only [smul_dotProduct, smul_eq_mul] using e'⟩

/-! ## 3. The matrices over A and the map -/

/-- the matrices over A in normal form with reduction c: 0 at the incidences, 1 on T, all minors of size d + 2 are 0 -/
structure Pt (T : SimpleGraph (V ⊕ Fac v)) (c : V × Fac v → ℝ) (M : V × Fac v → A) : Prop where
  res : ∀ p, L.π (M p) = c p
  zero : ∀ i (Z : Fac v), i ∈ Z.1 → M (i, Z) = 0
  one : ∀ i Z, T.Adj (.inl i) (.inr Z) → M (i, Z) = 1
  mins : ∀ (x : Fin (d + 1 + 1) → V) (y : Fin (d + 1 + 1) → Fac v), (Matrix.of fun s l => M (x s, y l)).det = 0

/-- the realization of a matrix: the rows in the columns z, times the real matrix U -/
def Fm (z : Fin (d + 1) → Fac v) (U : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (M : V × Fac v → A) (i : V) : Fin (d + 1) → A :=
  (fun l => M (i, z l)) ᵥ* U.map (algebraMap ℝ A)

theorem pv_vecMul {n : ℕ} (x : Fin n → A) (U : Matrix (Fin n) (Fin n) A) : L.pv (x ᵥ* U) = L.pv x ᵥ* U.map L.π := by
  funext j; simp [Loc.pv, Matrix.vecMul, dotProduct, map_sum, map_mul]

theorem map_alg {n : ℕ} (U : Matrix (Fin n) (Fin n) ℝ) : (U.map (algebraMap ℝ A)).map L.π = U := by ext i j; simp

variable {T : SimpleGraph (V ⊕ Fac v)} {z : Fin (d + 1) → Fac v} {b : Fin (d + 1) → V}
omit [Finite V] in
theorem fm_res (C : Ctx w c k a) (hz0 : (Wm a z).det ≠ 0) {M : V × Fac v → A} (hM : ∀ p, L.π (M p) = c p) (i : V) : L.pv (Fm z (Wm a z)⁻¹ M i) = k i • hz (w.1 i) := by
  rw [Fm, pv_vecMul, map_alg]
  have e : L.pv (fun l => M (i, z l)) = (k i • hz (w.1 i)) ᵥ* Wm a z := by
    funext l
    show L.π (M (i, z l)) = _
    rw [hM, C.sl, smul_vecMul, Pi.smul_apply, smul_eq_mul, dotProduct_comm]; rfl
  rw [e, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hz0), Matrix.vecMul_one]

omit [Finite V] in
/-- (3) the form of the facet Z over A: its value at the point i is the entry (i, Z) -/
theorem fm_form (h : ∀ M, Pos v M → (Matrix.of fun k l => M (b k, z l)).det ≠ 0) (C : Ctx w c k a) (hz0 : (Wm a z).det ≠ 0) {M : V × Fac v → A} (hM : Pt L T c M) (Z : Fac v) :
    ∃ α : Fin (d + 1) → A, ∀ i, α ⬝ᵥ Fm z (Wm a z)⁻¹ M i = M (i, Z) := by
  obtain ⟨q, hq⟩ := (minors_loc L (Matrix.of fun i Z => M (i, Z)) b z (by
    have := h c C.pos
    convert this using 2
    ext s l; exact hM.res _)).1 (fun x y => hM.mins x y) Z
  refine ⟨(Wm a z).map (algebraMap ℝ A) *ᵥ q, fun i => ?_⟩
  rw [dotProduct_comm, Fm, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.map_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hz0),
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.vecMul_one]
  exact (hq i).symm

omit [Finite V] in
theorem fm_real (h : ∀ M, Pos v M → (Matrix.of fun k l => M (b k, z l)).det ≠ 0) (C : Ctx w c k a) (hz0 : (Wm a z).det ≠ 0) {M : V × Fac v → A} (hM : Pt L T c M) :
    AReal L w.1 (Fm z (Wm a z)⁻¹ M) := by
  have hr := fm_res L C hz0 hM.res
  refine ⟨fun i => ⟨k i, C.kp i, hr i⟩, fun Z hZ => ?_⟩
  have hZ' : PT4Fin.IsFacet v Z := (fac_real w Z).1 hZ
  obtain ⟨α, hα⟩ := fm_form L h C hz0 hM ⟨Z, hZ'⟩
  have e : ∀ i, k i * (L.pv α ⬝ᵥ hz (w.1 i)) = c (i, ⟨Z, hZ'⟩) := fun i => by
    rw [← hM.res, ← hα i, pv_dot, hr, dotProduct_smul, smul_eq_mul]
  refine ⟨α, fun i => ?_, fun i => ⟨fun q => ?_, fun q => ?_⟩, fun i hi => ?_⟩
  · have := C.pos.nn i ⟨Z, hZ'⟩
    rw [← e] at this
    exact nonneg_of_mul_nonneg_right this (C.kp i)
  · by_contra hi
    have := C.pos.pos i ⟨Z, hZ'⟩ hi
    rw [← e, q, mul_zero] at this
    exact lt_irrefl _ this
  · have := C.pos.zero i ⟨Z, hZ'⟩ q
    rw [← e] at this
    exact (mul_eq_zero.1 this).resolve_left (C.kp i).ne'
  · rw [hα]; exact hM.zero i ⟨Z, hZ'⟩ hi

/-- (4) equivalent realizations come from equal matrices -/
theorem fm_inj (hv : IsPolytope v) (hT : SpanForest T (graph v)) (h : ∀ M, Pos v M → (Matrix.of fun k l => M (b k, z l)).det ≠ 0) (C : Ctx w c k a) (hz0 : (Wm a z).det ≠ 0)
    {M M' : V × Fac v → A} (hM : Pt L T c M) (hM' : Pt L T c M') (e : Eqv L (Fm z (Wm a z)⁻¹ M) (Fm z (Wm a z)⁻¹ M')) : M = M' := by
  obtain ⟨g, u, hu⟩ := e
  have hX : ∀ i, ∃ ρ : ℝ, 0 < ρ ∧ L.pv (Fm z (Wm a z)⁻¹ M i) = ρ • hz (w.1 i) := fun i => ⟨k i, C.kp i, fm_res L C hz0 hM.res i⟩
  have key : ∀ Z : Fac v, ∃ s : A, ∀ i, u i * M' (i, Z) = s * M (i, Z) := fun Z => by
    obtain ⟨α, hα⟩ := fm_form L h C hz0 hM Z
    obtain ⟨α', hα'⟩ := fm_form L h C hz0 hM' Z
    obtain ⟨i0, h0⟩ := (Set.ne_univ_iff_exists_notMem Z.1).1 Z.2.2.1
    let G := LinearMap.toMatrix' g.toLinearMap
    have hG : ∀ i, (α' ᵥ* G) ⬝ᵥ Fm z (Wm a z)⁻¹ M i = u i * M' (i, Z) := fun i => by
      have e1 : g (Fm z (Wm a z)⁻¹ M i) = G *ᵥ Fm z (Wm a z)⁻¹ M i := by rw [LinearMap.toMatrix'_mulVec]; rfl
      rw [← Matrix.dotProduct_mulVec, ← e1, (hu i).2, dotProduct_smul, hα', smul_eq_mul]
    obtain ⟨s, hs⟩ := prop_fac L hv C hX Z h0 α (α' ᵥ* G) (fun i hi => by rw [hα]; exact hM.zero i Z hi)
      (fun i hi => by rw [hG, hM'.zero i Z hi, mul_zero]) (by rw [hα]; exact L.unit (by rw [hM.res]; exact (C.pos.pos i0 Z h0).ne'))
    exact ⟨s, fun i => by rw [← hG, hs, hα]⟩
  choose s hs using key
  let q : V ⊕ Fac v → A := Sum.elim u s
  have e : ∀ i Z, T.Adj (.inl i) (.inr Z) → q (.inl i) = q (.inr Z) := fun i Z ht => by
    have := hs Z i
    rw [hM.one i Z ht, hM'.one i Z ht, mul_one, mul_one] at this
    exact this
  have key := @forest_const _ _ _ _ hT q (fun x y hxy => by
    rcases graph_cases (hT.1 hxy) with ⟨i, Z, rfl, rfl, -⟩ | ⟨i, Z, rfl, rfl, -⟩
    · exact e i Z hxy
    · exact (e i Z hxy.symm).symm)
  funext ⟨i, Z⟩
  by_cases hi : i ∈ Z.1
  · rw [hM.zero i Z hi, hM'.zero i Z hi]
  · have h1 : u i = s Z := key ((graph_adj i Z).2 hi)
    have h2 := hs Z i
    rw [← h1] at h2
    exact ((L.unit (hu i).1.ne').mul_left_cancel h2).symm

/-! ## 4. Every realization over A comes from a matrix -/

/-- the units of A with positive reduction -/
def Up : Subgroup Aˣ where
  carrier := {x | 0 < L.π (x : A)}
  mul_mem' {x y} hx hy := by show 0 < L.π ((x * y : Aˣ) : A); rw [Units.val_mul, map_mul]; exact mul_pos hx hy
  one_mem' := by show 0 < L.π ((1 : Aˣ) : A); simp
  inv_mem' {x} hx := by
    show 0 < L.π ((x⁻¹ : Aˣ) : A)
    have e : L.π ((x⁻¹ : Aˣ) : A) * L.π (x : A) = 1 := by rw [← map_mul, Units.inv_mul, map_one]
    exact pos_of_mul_pos_left (by rw [e]; exact one_pos) (le_of_lt hx)

/-- scaling a matrix with unit entries off the incidences to 1 on the forest -/
theorem scale (hT : SpanForest T (graph v)) (N : V → Fac v → A) (hN : ∀ i (Z : Fac v), i ∉ Z.1 → 0 < L.π (N i Z)) :
    ∃ (p : V → Aˣ) (q : Fac v → Aˣ), (∀ i, 0 < L.π (p i : A)) ∧ (∀ Z, 0 < L.π (q Z : A)) ∧ ∀ i Z, T.Adj (.inl i) (.inr Z) → (p i : A) * N i Z * q Z = 1 := by
  classical
  have hun : ∀ i (Z : Fac v), i ∉ Z.1 → ∃ x : Up L, ((x : Aˣ) : A) = N i Z := fun i Z hi => by
    obtain ⟨x, hx⟩ := L.unit (hN i Z hi).ne'
    exact ⟨⟨x, by show 0 < L.π (x : A); rw [hx]; exact hN i Z hi⟩, hx⟩
  let e : V → Fac v → Up L := fun i Z => if hi : i ∉ Z.1 then (hun i Z hi).choose else 1
  have he : ∀ i (Z : Fac v), i ∉ Z.1 → ((e i Z : Aˣ) : A) = N i Z := fun i Z hi => by
    have : e i Z = (hun i Z hi).choose := dite_eq_left hi
    rw [this]; exact (hun i Z hi).choose_spec
  let co : V ⊕ Fac v → V ⊕ Fac v → Additive (Up L) := fun x y => match x, y with
    | .inl i, .inr Z => Additive.ofMul (e i Z)
    | .inr Z, .inl i => - Additive.ofMul (e i Z)
    | _, _ => 0
  obtain ⟨r, hr⟩ := potential co (fun x y => by rcases x with x | x <;> rcases y with y | y <;> simp [co]) _ T rfl hT.2.1
  refine ⟨fun i => ((r (.inl i)).toMul : Up L), fun Z => (((r (.inr Z)).toMul⁻¹ : Up L) : Aˣ), fun i => (r (.inl i)).toMul.2, fun Z => ((r (.inr Z)).toMul⁻¹).2, fun i Z ht => ?_⟩
  have h1 : (r (.inr Z)).toMul = (r (.inl i)).toMul * e i Z := by
    have := hr _ _ ht
    rw [this]; rfl
  have hi : i ∉ Z.1 := (graph_adj i Z).1 (hT.1 ht)
  show (((r (.inl i)).toMul : Up L) : Aˣ).val * N i Z * (((r (.inr Z)).toMul⁻¹ : Up L) : Aˣ).val = 1
  rw [← he i Z hi, h1, ← Units.val_mul, ← Units.val_mul, ← Subgroup.coe_mul, ← Subgroup.coe_mul, mul_inv_cancel]; rfl

/-- a linear automorphism from a matrix with unit determinant -/
noncomputable def gm {n : ℕ} (P : Matrix (Fin n) (Fin n) A) (hP : IsUnit P.det) : (Fin n → A) ≃ₗ[A] (Fin n → A) :=
  LinearEquiv.ofLinearMap P.vecMulLinear P⁻¹.vecMulLinear
    (LinearMap.ext fun x => by show (x ᵥ* P⁻¹) ᵥ* P = x; rw [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hP, Matrix.vecMul_one])
    (LinearMap.ext fun x => by show (x ᵥ* P) ᵥ* P⁻¹ = x; rw [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hP, Matrix.vecMul_one])

theorem gm_val {n : ℕ} (P : Matrix (Fin n) (Fin n) A) (hP : IsUnit P.det) (x : Fin n → A) : gm P hP x = x ᵥ* P := rfl

/-- (5) -/
theorem fm_surj (hT : SpanForest T (graph v)) (h : ∀ M, Pos v M → (Matrix.of fun k l => M (b k, z l)).det ≠ 0) (C : Ctx w c k a) (hz0 : (Wm a z).det ≠ 0)
    (c1 : ∀ i Z, T.Adj (.inl i) (.inr Z) → c (i, Z) = 1) {X : V → Fin (d + 1) → A} (hX : AReal L w.1 X) : ∃ M, Pt L T c M ∧ Eqv L (Fm z (Wm a z)⁻¹ M) X := by
  choose ρ hρ eρ using hX.res
  choose α a1 a2 a3 using fun Z : Fac v => hX.fac Z.1 ((fac_real w Z.1).2 Z.2)
  have pN : ∀ i Z, L.π (α Z ⬝ᵥ X i) = ρ i * (L.pv (α Z) ⬝ᵥ hz (w.1 i)) := fun i Z => by rw [pv_dot, eρ, dotProduct_smul, smul_eq_mul]
  have pp : ∀ i (Z : Fac v), i ∉ Z.1 → 0 < L.π (α Z ⬝ᵥ X i) := fun i Z hi => by
    rw [pN]; exact mul_pos (hρ i) (lt_of_le_of_ne (a1 Z i) fun q => hi ((a2 Z i).1 q.symm))
  obtain ⟨p, q, hp, hq, h1⟩ := scale L hT (fun i Z => α Z ⬝ᵥ X i) pp
  let M : V × Fac v → A := fun x => (p x.1 : A) * (α x.2 ⬝ᵥ X x.1) * q x.2
  have M0 : ∀ i (Z : Fac v), i ∈ Z.1 → M (i, Z) = 0 := fun i Z hi => by
    show (p i : A) * (α Z ⬝ᵥ X i) * q Z = 0
    rw [a3 Z i hi, mul_zero, zero_mul]
  have rM : ∀ i Z, L.π (M (i, Z)) = L.π (p i : A) * L.π (α Z ⬝ᵥ X i) * L.π (q Z : A) := fun i Z => by
    show L.π ((p i : A) * (α Z ⬝ᵥ X i) * q Z) = _
    rw [map_mul, map_mul]
  have res : (fun x => L.π (M x)) = c := by
    refine slack_unique hT w ⟨fun i Z hi => ?_, fun i Z hi => ?_⟩ C.pos ?_ ⟨k, fun Z => dual_of (a Z), C.kp, fun i Z => C.sl i Z⟩ (fun i Z ht => ?_) c1
    · show L.π (M (i, Z)) = 0
      rw [M0 i Z hi, map_zero]
    · show 0 < L.π (M (i, Z))
      rw [rM]; exact mul_pos (mul_pos (hp i) (pp i Z hi)) (hq Z)
    · refine ⟨fun i => L.π (p i : A) * ρ i, fun Z => L.π (q Z : A) • dual_of (L.pv (α Z)), fun i => mul_pos (hp i) (hρ i), fun i Z => ?_⟩
      show L.π (M (i, Z)) = _
      rw [rM, pN, LinearMap.smul_apply, dual_of_val, smul_eq_mul]; ring
    · show L.π (M (i, Z)) = 1
      rw [show M (i, Z) = 1 from h1 i Z ht, map_one]
  have fac : ∀ i Z, M (i, Z) = ((p i : A) • X i) ⬝ᵥ ((q Z : A) • α Z) := fun i Z => by
    show (p i : A) * (α Z ⬝ᵥ X i) * q Z = _
    rw [smul_dotProduct, dotProduct_smul, dotProduct_comm (X i), smul_eq_mul, smul_eq_mul]; ring
  have hM : Pt L T c M := ⟨fun x => congrFun res x, M0, h1, fun x y => by
    have e : (Matrix.of fun s l => M (x s, y l)) = (Matrix.of fun s m => ((p (x s) : A) • X (x s)) m) * Matrix.of fun m l => ((q (y l) : A) • α (y l)) m := by
      ext s l
      rw [Matrix.of_apply, fac, Matrix.mul_apply]; rfl
    rw [e, det_fac]⟩
  let P : Matrix (Fin (d + 1)) (Fin (d + 1)) A := Matrix.of fun m l => ((q (z l) : A) • α (z l)) m
  have rowP : ∀ i, (fun l => M (i, z l)) = ((p i : A) • X i) ᵥ* P := fun i => by funext l; rw [fac]; rfl
  have hP : IsUnit P.det := by
    have hu : IsUnit (Matrix.of fun s l => M (b s, z l)).det := unit_det L _ (by
      have := h c C.pos
      convert this using 2
      ext s l; exact hM.res _)
    have e : (Matrix.of fun s l => M (b s, z l)) = (Matrix.of fun s => (p (b s) : A) • X (b s)) * P := by
      ext s l
      exact congrFun (rowP (b s)) l
    rw [e, Matrix.det_mul] at hu
    exact isUnit_of_mul_isUnit_right hu
  have hU : IsUnit ((Wm a z)⁻¹.map (algebraMap ℝ A)).det := unit_det L _ (by
    rw [map_alg, Matrix.det_nonsing_inv]; exact (IsUnit.ringInverse (isUnit_iff_ne_zero.2 hz0)).ne_zero)
  refine ⟨M, hM, (Eqv.equivalence L V (d + 1)).symm ⟨gm (P * (Wm a z)⁻¹.map (algebraMap ℝ A)) (by rw [Matrix.det_mul]; exact hP.mul hU), fun i => ((p i)⁻¹ : Aˣ), fun i => ⟨((⟨p i, hp i⟩ : Up L)⁻¹).2, ?_⟩⟩⟩
  rw [gm_val, Fm, rowP, ← Matrix.vecMul_vecMul, Matrix.smul_vecMul, Matrix.smul_vecMul, smul_smul, Units.inv_mul, one_smul]

end PT4.LocSco
