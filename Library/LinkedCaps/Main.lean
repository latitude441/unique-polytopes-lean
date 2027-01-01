/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.DimSix.Main
public import Library.LinkedCaps.Combinatorics
public import Library.LinkedCaps.Planes
public import Library.LinkedCaps.Centre
public import Library.LinkedCaps.Levels
public import Library.LinkedCaps.Kernel
public import Library.LinkedCaps.Points

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Theorem 3.4 (theorem1 and theorem1_hull) and Theorem 1.1 (every_number_all_dim) of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization".

OBJECTS. Let n >= 1, th = 2 pi/n, and let a_t = (cos t th, sin t th) for t in Z/n. v_t is the point of R^2 with a_t.v_t = a_(t+1).v_t = 1. A CELL is a pair (t,r) in Z/n x Z/n. The vertices of the family are the n points (v_t, 0), the n points (0, v_r), and the caps. There are six forced caps for each row j in Z/n, one in each of six families, at the cells (5j+e, j) with e = 19, 22 (type D), e = 16, 31 (type D'), e = 0 (type X), e = 8 (type X'), and one optional cap of type O at each place z(k), k in a set K of names. `pt z` is this family of points in R^4. `vx z` is the family of vectors of R^5 that are positive multiples of (1, point). The condition GOOD on z says that the places z(k) are different and that each z(k) = (t,r) has t-5r = 2e+1 in Z/n for some natural e with e >= 18 and 2e+12 <= n. The condition ALLOWED on a finite set T of cells says that each (t,r) in T has t-5r = q in Z/n for an odd natural q with 37 <= q and q+11 <= n. A cell is VALID when it is in no hole of a cap. The form of the cell (t,r) is T_(t,r)(s,y,z) = s - a_t.y - a_r.z.
A family of vectors x_i of a real space E is a HOMOGENEOUS POLYTOPE if the x_i span E, some linear form is positive at all x_i, and for each i some linear form is 0 at x_i and positive at all other x_j. It is HOMOGENEOUSLY UNIQUE if the following holds for each space E' of the same dimension and each family x'_i in E': if for each linear form on E that is >= 0 at all x_i there is a linear form on E' that is >= 0 at all x'_i and is zero at the same indices, then there are a linear bijection g from E to E' and numbers k_i > 0 with x'_i = k_i g(x_i).

1. unique. Let dim E = 5, let x be a family of vectors of E with the names of the vertices, and let F be linear forms on E for the cells such that, for valid cells, F_(t,r) is >= 0 at all x and zero exactly at the vertices that lie on the facet of (t,r). The planes argument says that all vectors x of the first polygon are in one space of dimension three, and the same for the second polygon, by the following step. Each row j has two linked domino caps, with the centres (i, j) and (i+3, j), and the same holds for the columns. Suppose that four consecutive vectors U_(j-2), U_(j-1), U_j, U_(j+1) of the second polygon are independent. Each of the two cap vectors is a combination of these four, with a part in U_(j-2), U_(j+1) that is not 0. The forms of the rim cells of a cap in the row j are 0 at U_(j-1), at U_j and at the cap vector. These rim cells are (i-1, j), (i+2, j) for the first cap and (i+2, j), (i+5, j) for the second cap. The common cell (i+2, j) shows that the two caps give the same ratio of the coefficients of U_(j-2) and U_(j+1), so the forms of the three cells (i-1, j), (i+2, j), (i+5, j) are 0 on one space of dimension three. In dimension five these three forms are dependent. But the forms of three valid cells of one row in columns that are far from each other are independent, as the values at the first polygon show. This is a contradiction, so U_(j+1) is in the span of the three vectors before it. These two spaces have sum E, and there is a common vector o in them with F_(t,r)(o) > 0 at all valid cells. The caps of the types X and X' then fix the ratios F_(t,r)(x_i) / F_(t,r)(o): for each polygon vertex i there is c > 0 with F_(t,r)(x_i) = F_(t,r)(o) c A(t-i), where A(t-i) = 1 - a_t.v_i is the value in the regular polygon (theorem levels, used for each of the two factors). The gluing theorem then gives the linear bijection g and the factors c_a > 0 for all vertices, also for the caps, because a cap is the only vector, up to a factor, at which all forms of its valid rim cells are zero.

2. hpu. Let x' be a family in E', dim E' = 5, as in the definition. For each valid cell the form T_(t,r) is >= 0 on the vectors vx and zero exactly at its incident vertices. So there are forms F_(t,r) on E' with the same zeros, and 1 applies.

3. card_Vx. The names of the vertices are n+n polygon vertices, 6n forced caps and the elements of K. The number is 8n + |K|.

4. points. Each vector of the model is a positive multiple of (1, point of the family) (theorem vx_pt). The model is a homogeneous polytope (theorem hpoly) and is homogeneously unique by 2. The passage from vectors to points (theorem of_homog) gives that the points are the vertices of a 4-polytope and that it is projectively unique.

5. unit5. If n is coprime to 5, then 5 has an inverse in Z/n. good_of_allowed. Different elements of T are different cells, and an odd q with 37 <= q and q+11 <= n is 2e+1 with e >= 18 and 2e+12 <= n.

6. theorem1. By 5 the elements of T are good places, so 4 applies. The number of vertices is 8n + |T| by 3.

7. theorem1_hull. A family of points that is convexly independent is the set of the extreme points of its convex hull (theorem extreme). The points span R^4 affinely and are different, so the hull spans R^4 and the number of points is 8n+|T|. The last part is the comparison of the two definitions of projective uniqueness (theorem bridge_unique).

8. exists_T. The numbers q = 37, 39, ... with q+11 <= n are at least (n-46)/2 (rounded down) many, and they give different residues. For each q there are n cells. So there are at least n floor((n-46)/2) allowed cells, and each smaller number k is the size of an allowed set.

9. pick. Let N >= 384. Take n = floor(N/8) or n = floor(N/8)-1, so that n is coprime to 5; then k = N-8n is at most 15. For N/8 = 48 rounded down, n = 48 is coprime to 5; otherwise n >= 48 also after the subtraction. As n floor((n-46)/2) >= 48, k is in the range.

10. homog_all. Induction on r. For r = 0 use 9, 8 and the model of 4, with dimension 5 = 4+0+1. In the step the pyramid is taken: one new vector in one new dimension. Pyramids keep both properties.

11. every_number_all_dim. Put r = d-4 and apply 10 to N-r >= 384. This gives N vectors in a space of dimension d+1 that are a homogeneous polytope and homogeneously unique. The passage to affine points gives N points in R^d that are the vertices of a projectively unique d-polytope.

=== STATEMENTS
* unique : Let n >= 42, let 5 be a unit in Z/n, let z be a good list of places of optional caps (names in any type K, no finiteness is needed here), let E be a real vector space of dimension 5, and let x be a family of vectors of E (one for each vertex name) and F a family of linear forms on E (one for each cell) that realize the incidences of the model at the valid cells. Then there are a linear bijection g from R^5 to E and real numbers c_a such that for each vertex name a: c_a > 0 and x_a = c_a g(vx_a).
  Reader verdict: FAITHFUL
* hpu : Let n >= 42, let 5 be a unit in Z/n and let z be good. Then the family vx of vectors of R^5 is homogeneously unique: for each real space E' with dim E' = 5 and each family x' in E' such that each linear form on R^5 that is >= 0 on vx has a linear form on E' that is >= 0 on x' with the same zero set, there are a linear bijection g and numbers k_i > 0 with x'_i = k_i g(vx_i). Only this one direction of the face correspondence is a hypothesis.
  Reader verdict: FAITHFUL
* card_Vx : For n nonzero (as a standing instance) and a finite set K of names, the number of vertex names is 8n + |K|.
  Reader verdict: FAITHFUL
* points : Let n >= 42, let 5 be a unit in Z/n, K finite, and z good. Then the family of points in R^4 (the points (v_t,0), (0,v_r) and the caps) lists without repetition the vertices of a 4-dimensional polytope, and this polytope is projectively unique in the labelled form: each bijection of its vertices onto the vertices of a polytope in R^4 that carries faces to faces in both directions is induced by a projective map, that is, by an invertible linear map of R x R^4 that carries (1, v_i) to a positive multiple of (1, w_i).
  Reader verdict: FAITHFUL
* unit5 : For each natural number n that is coprime to 5, the element 5 of Z/n is a unit.
  Reader verdict: FAITHFUL
* good_of_allowed : Let T be a finite set of cells of Z/n x Z/n such that each (t,r) in T has t - 5r = q in Z/n for some odd natural number q with 37 <= q and q+11 <= n. Then the inclusion of T, as a list of places with the names T, is good.
  Reader verdict: FAITHFUL
* theorem1 : Let n >= 42 be coprime to 5 and let T be a finite allowed set of cells. Then the family P(T) of points of R^4 is the list of the vertices of a 4-polytope, this polytope is projectively unique in the labelled form, and the number of vertex names is 8n + |T|.
  Reader verdict: FAITHFUL
* theorem1_hull : Let n >= 42 be coprime to 5 and let T be a finite allowed set of cells. Then the affine span of the convex hull of the points P(T) is R^4, the set of the extreme points of this hull is the set of the points P(T), this set has exactly 8n + |T| elements, and the hull is projectively unique in the sense that any two polytopes in finite-dimensional normed spaces whose face lattices (exposed faces, ordered by inclusion) are isomorphic to that of the hull are projectively equivalent.
  Reader verdict: FAITHFUL
* pick : For each natural N >= 384 there are natural numbers n and k with n >= 48, n coprime to 5, k <= n floor((n-46)/2), and N = 8n + k.
  Reader verdict: FAITHFUL
* homog_all : For all natural r and all natural N >= 384 there are a finite index set of N + r elements, a real vector space E of dimension 4 + r + 1, and a family x of vectors of E with this index set that is a homogeneous polytope and is homogeneously unique.
  Reader verdict: FAITHFUL
* every_number_all_dim : For each natural d >= 4 and each natural N >= 384 + (d-4) there is a family v of N points in R^d that lists without repetition the vertices of a d-dimensional polytope, and this polytope is projectively unique in the labelled form.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4.Lnk

open PT4.Cap

section

variable {n : ℕ} [NeZero n] {κ : Type}

/-- every realization of the table is the image of the model -/
theorem unique (hn : 42 ≤ n) (h5 : IsUnit (5 : ZMod n)) (z : κ → Cl n) (hz : Good z) {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (hd : finrank ℝ E = 5) (x : Vx n κ → E) (F : Cl n → Dual ℝ E) (H : Rz z x F) :
    ∃ (g : E5 ≃ₗ[ℝ] E) (c : Vx n κ → ℝ), ∀ a, 0 < c a ∧ x a = c a • g (vx z a) := by
  have h10 : 10 ≤ n := by omega
  obtain ⟨S1, S2⟩ := sides hn h5 z hz x F H
  have pU := planes h10 hd S1
  have pV := planes h10 hd S2
  obtain ⟨o, o1, o2, o3, o4⟩ := centre h10 hd S1 S2 pU pV
  have l1 := levels h10 hd S1 S2 pU pV o o1 o2 o3 o4
  have l2 := levels h10 hd S2 S1 pV pU o o2 o1 (fun r t h => o3 t r h) (fun y => by
    obtain ⟨a, ha, b, hb, e⟩ := o4 y
    exact ⟨b, hb, a, ha, by rw [e, add_comm]⟩)
  exact glue hn h5 z hz hd x F H o (fun s hs => o3 s.1 s.2 hs) l1 l2

theorem hpu (hn : 42 ≤ n) (h5 : IsUnit (5 : ZMod n)) (z : κ → Cl n) (hz : Good z) : PU6.HPU (vx z) := by
  intro E' _ _ _ hd x' hF
  have key : ∀ s : Cl n, ∃ F : Dual ℝ E', Valid z s → ∀ a, 0 ≤ F (x' a) ∧ (F (x' a) = 0 ↔ Inc z s a) := by
    intro s
    by_cases hs : Valid z s
    · obtain ⟨F, h⟩ := hF (T s) (fun a => (Ker.model (by omega) z s hs a).1)
      exact ⟨F, fun _ a => ⟨(h a).1, (h a).2.trans (Ker.model (by omega) z s hs a).2⟩⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose F hF' using key
  exact unique hn h5 z hz (by rw [hd]; simp) x' F (fun s hs a => hF' s hs a)

theorem card_Vx [Fintype κ] : Fintype.card (Vx n κ) = 8 * n + Fintype.card κ := by
  simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_fin]; ring

/-- the explicit points of the text, for a list z of places of the optional caps -/
theorem points (hn : 42 ≤ n) (h5 : IsUnit (5 : ZMod n)) [Fintype κ] (z : κ → Cl n) (hz : Good z) : PU6.IsPolytope (pt z) ∧ PU6.ProjectivelyUnique (pt z) := by
  choose l hl hx using vx_pt (n := n) (by omega) z
  exact of_homog Th (vx z) (pt z) l hl hx (hpoly hn h5 z hz) (hpu hn h5 z hz)

end

theorem unit5 {n : ℕ} (h : n.Coprime 5) : IsUnit (5 : ZMod n) := by
  have := (ZMod.isUnit_iff_coprime 5 n).2 h.symm
  simpa using this

section

variable {n : ℕ}

/-- the condition on the set T in the text: the residues t - 5 r of its cells are odd numbers from 37 to n - 11 -/
def Allowed (T : Finset (Cl n)) : Prop := ∀ s ∈ T, ∃ r : ℕ, Odd r ∧ 37 ≤ r ∧ r + 11 ≤ n ∧ s.1 - 5 * s.2 = (r : ZMod n)

/-- the vertices of the polytope P_(n,T) of the text -/
noncomputable def P (T : Finset (Cl n)) : Vx n T → Fin 4 → ℝ := pt (fun s : T => (s : Cl n))

theorem good_of_allowed {T : Finset (Cl n)} (hT : Allowed T) : Good (fun s : T => (s : Cl n)) := by
  refine ⟨Subtype.val_injective, fun s => ?_⟩
  obtain ⟨r, ⟨e, he⟩, h1, h2, h3⟩ := hT s s.2
  exact ⟨e, by omega, by omega, by rw [h3, he]⟩

/-- **Theorem 1.** Let n >= 42 be prime to 5, and let T be a set of cells as in the text. The points v_t, u_r, the 6 n forced caps and the caps O(i,j), (i,j) in T, are the vertices of a 4-polytope with 8 n + |T| vertices, and this polytope is projectively unique: every isomorphism of its face lattice with the
face lattice of a polytope is induced by a projective map. -/
theorem theorem1 (hn : 42 ≤ n) (h5 : n.Coprime 5) (T : Finset (Cl n)) (hT : Allowed T) :
    PU6.IsPolytope (P T) ∧ PU6.ProjectivelyUnique (P T) ∧ Nat.card (Vx n T) = 8 * n + T.card := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨h1, h2⟩ := points hn (unit5 h5) _ (good_of_allowed hT)
  exact ⟨h1, h2, by rw [Nat.card_eq_fintype_card, card_Vx, Fintype.card_coe]⟩

/-- the extreme points of the hull of points in convex position are these points -/
theorem extreme {ι : Type} [Finite ι] {d : ℕ} {v : ι → Fin d → ℝ} (hv : ConvexIndependent ℝ v) : (convexHull ℝ (Set.range v)).extremePoints ℝ = Set.range v := by
  have sub : (convexHull ℝ (Set.range v)).extremePoints ℝ ⊆ Set.range v := extremePoints_convexHull_subset
  refine Set.Subset.antisymm sub ?_
  rintro _ ⟨i, rfl⟩
  by_contra hi
  have fin := (Set.finite_range v)
  have km := closure_convexHull_extremePoints (fin.isCompact_convexHull (𝕜 := ℝ)) (convex_convexHull ℝ (Set.range v))
  rw [((fin.subset sub).isClosed_convexHull (𝕜 := ℝ)).closure_eq] at km
  have h1 : v i ∈ convexHull ℝ ((convexHull ℝ (Set.range v)).extremePoints ℝ) := by rw [km]; exact subset_convexHull ℝ _ ⟨i, rfl⟩
  have h2 : (convexHull ℝ (Set.range v)).extremePoints ℝ ⊆ v '' {j | j ≠ i} := by
    intro y hy
    obtain ⟨j, rfl⟩ := sub hy
    exact ⟨j, fun e => hi (e ▸ hy), rfl⟩
  exact hv {j | j ≠ i} i (convexHull_mono h2 h1) rfl

/-- **Theorem 1 for the convex hull, in the words of the library** (module Library.PolytopeCones.ProjectivelyUnique): the hull of the points spans R^4, has exactly 8 n + |T| vertices (extreme points), and any two polytopes with its face lattice are projectively equivalent by a map that respects the isomorphisms. -/
theorem theorem1_hull (hn : 42 ≤ n) (h5 : n.Coprime 5) (T : Finset (Cl n)) (hT : Allowed T) :
    affineSpan ℝ (convexHull ℝ (Set.range (P T))) = ⊤ ∧ (convexHull ℝ (Set.range (P T))).extremePoints ℝ = Set.range (P T) ∧ (Set.range (P T)).ncard = 8 * n + T.card ∧
      WeightedSlack.ProjectivelyUnique (convexHull ℝ (Set.range (P T))) := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨h1, h2, h3⟩ := theorem1 hn h5 T hT
  refine ⟨by rw [affineSpan_convexHull]; exact h1.1, extreme h1.2, ?_, PU8.Lib.bridge_unique (v := P T) h1 h2⟩
  rw [← h3, ← Set.image_univ, Set.ncard_image_of_injective _ h1.2.injective, Set.ncard_univ]

/-! ## 3. The numbers of vertices -/
/-- allowed sets T of each size up to n floor((n - 46)/2) -/
theorem exists_T (k : ℕ) (hk : k ≤ n * ((n - 46) / 2)) : ∃ T : Finset (Cl n), Allowed T ∧ T.card = k := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact ⟨∅, fun s hs => absurd hs (Finset.notMem_empty s), rfl⟩
  have hn0 : n ≠ 0 := by rintro rfl; omega
  have : NeZero n := ⟨hn0⟩
  let y : Fin ((n - 46) / 2) × ZMod n → Cl n := fun a => (5 * a.2 + ((37 + 2 * (a.1 : ℕ) : ℕ) : ZMod n), a.2)
  have hy : Function.Injective y := by
    rintro ⟨b, j⟩ ⟨b', j'⟩ h
    have h2 : j = j' := congrArg Prod.snd h
    subst h2
    have h1 : ((37 + 2 * (b : ℕ) : ℕ) : ZMod n) = ((37 + 2 * (b' : ℕ) : ℕ) : ZMod n) := add_left_cancel (congrArg Prod.fst h)
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by have := b.2; omega), Nat.mod_eq_of_lt (by have := b'.2; omega)] at h1
    have : b = b' := Fin.ext (by omega)
    rw [this]
  have hc : (Finset.univ.image y).card = n * ((n - 46) / 2) := by
    rw [Finset.card_image_of_injective _ hy, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, ZMod.card, Nat.mul_comm]
  obtain ⟨T, hT, hTc⟩ := Finset.exists_subset_card_eq (hk.trans hc.ge)
  refine ⟨T, fun s hs => ?_, hTc⟩
  obtain ⟨⟨b, j⟩, _, rfl⟩ := Finset.mem_image.1 (hT hs)
  refine ⟨37 + 2 * (b : ℕ), ⟨18 + (b : ℕ), by ring⟩, by omega, by have := b.2; omega, ?_⟩
  show 5 * j + ((37 + 2 * (b : ℕ) : ℕ) : ZMod n) - 5 * j = _
  ring

end

/-- each N >= 384 is 8 n + k with n >= 48 prime to 5 and k <= 15 -/
theorem pick (N : ℕ) (hN : 384 ≤ N) : ∃ n k : ℕ, 48 ≤ n ∧ n.Coprime 5 ∧ k ≤ n * ((n - 46) / 2) ∧ N = 8 * n + k := by
  have key : ∀ n k : ℕ, 48 ≤ n → ¬ 5 ∣ n → k ≤ 15 → N = 8 * n + k → ∃ n k : ℕ, 48 ≤ n ∧ n.Coprime 5 ∧ k ≤ n * ((n - 46) / 2) ∧ N = 8 * n + k := by
    intro n k h1 h2 h3 h4
    refine ⟨n, k, h1, ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).2 h2).symm, ?_, h4⟩
    have h6 : 1 ≤ (n - 46) / 2 := by omega
    calc k ≤ n * 1 := by omega
      _ ≤ n * ((n - 46) / 2) := Nat.mul_le_mul_left n h6
  by_cases h : 5 ∣ N / 8
  · exact key (N / 8 - 1) (N - 8 * (N / 8 - 1)) (by omega) (by omega) (by omega) (by omega)
  · exact key (N / 8) (N - 8 * (N / 8)) (by omega) h (by omega) (by omega)

/-! ## 4. Every dimension d >= 4, by pyramids -/
/-- the homogeneous theorem in dimension 4 + r -/
theorem homog_all (r N : ℕ) (hN : 384 ≤ N) : ∃ (ι E : Type) (_ : Fintype ι) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : FiniteDimensional ℝ E)
    (x : ι → E), Fintype.card ι = N + r ∧ finrank ℝ E = 4 + r + 1 ∧ PU6.HPoly x ∧ PU6.HPU x := by
  induction r with
  | zero =>
    obtain ⟨n, k, h1, h2, h3, h4⟩ := pick N hN
    have : NeZero n := ⟨by omega⟩
    obtain ⟨T, hT, hc⟩ := exists_T (n := n) k h3
    have hg := good_of_allowed hT
    refine ⟨Vx n T, E5, inferInstance, inferInstance, inferInstance, inferInstance, vx _, ?_, by simp, hpoly (by omega) (unit5 h2) _ hg, hpu (by omega) (unit5 h2) _ hg⟩
    rw [card_Vx, Fintype.card_coe]; omega
  | succ r ih =>
    obtain ⟨ι, E, i1, i2, i3, i4, x, h1, h2, h3, h4⟩ := ih
    refine ⟨Option ι, E × ℝ, inferInstance, inferInstance, inferInstance, inferInstance, PU6.pyr x, ?_, ?_, PU6.HPoly_pyr x h3, PU6.HPU_pyr x h4⟩
    · rw [Fintype.card_option, h1]; ring
    · rw [Module.finrank_prod, Module.finrank_self, h2]; ring

/-- **For each dimension d >= 4 and each N >= 384 + (d - 4) there is a projectively unique d-polytope with exactly N vertices.** -/
theorem every_number_all_dim (d : ℕ) (hd : 4 ≤ d) (N : ℕ) (hN : 384 + (d - 4) ≤ N) :
    ∃ v : Fin N → Fin d → ℝ, PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨ι, E, i1, i2, i3, i4, x, h1, h2, h3, h4⟩ := homog_all r (N - r) (by omega)
  let s : Fin N ≃ ι := (finCongr (by rw [h1]; omega)).trans (Fintype.equivFin ι).symm
  exact PU6.affine_of_homog h2 (x ∘ s) (PU6.HPoly_equiv x s h3) (PU6.HPU_equiv x s h4)

end PT4.Lnk
