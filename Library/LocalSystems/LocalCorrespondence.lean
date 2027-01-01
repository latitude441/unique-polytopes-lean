/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalSystems.Families
public import Library.LocalSystems.FourVerticesSystem
public import Library.LocalStructure.Lifts

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # A-realizations of P(C) and families of points

HAND PROOF. Let C be a finite set of caps that contains C₁ and has the properties of `HostC`, and let p be P(C). Let P be the matrix over ℝ that maps the function of each vertex to a positive multiple of (1, p_i). Vectors G_i over A for the vertices are ADAPTED to a family α if their residues are the functions v_t, u_r, w and G_i is 0 at (α_x, z) for each open cell (x, z) at which the function of i is 0.
(1) Each family with the condition of the proposition has adapted vectors: u_r, the line through two neighbouring points, the lifts F_w of the caps in C₁, and the lifts of the other caps, which exist for all families (`HostC.lift`).
(2) Adapted vectors give the A-realization P G. The form of an open cell is the evaluation at (α_x, z). Each other facet has four vertices (`HostC.four`), and `form_four` gives a form.
(3) Each A-realization of p is equivalent to P G for vectors G adapted to a family with the condition. This is `planar_dataC`, which has the steps 1 to 4 of the printed proof: the A-realization gives vectors with exactly the real residues and forms of the open cells (`liftC`); by (G2) and (G3) the forms are multiples of evaluations at points a_t, b_r of A² (`redA`); the caps D, X, D', X' and the three level caps put the points of the integer columns and of the rows on p + k u + k² w (`integer_pointsA`); an affine map moves them to (k, k²).
(4) Two systems of vectors adapted to one family are unit multiples of each other, since the evaluations at the open cells of a vertex have over ℝ the function of the vertex as their only common zero, up to a factor (`kerC`, `mulA`). For a cap this is its rigidity. For v_t the cells are in two columns with three open cells each, by (G2); a function that is 0 at three cells of a column does not depend on z.
(5) Let P G and P G' be equivalent and adapted to α and α'. Then a linear bijection g maps G_i to a unit multiple of G'_i. By (4) the vectors of four rows and of four pairs of neighbouring integer columns > N₁ are eigenvectors of g. By `eigA`, after a translation in x, g is a scalar ν on the functions c₀ + c₁ x + x².
So the lines through the points of the columns t, t+1 for α and for α' are equal. A point in Y is on the lines of two pairs, and the difference of their slopes has a residue ≠ 0. So α = α'.
(6) All conditions are preserved by homomorphisms, so (4) gives the naturality.

FIDELITY. `Fam` is the set of the families (α_x) for x ∈ Y with the residues (x, x²) and with the printed condition (`Lifts`): for each w ∈ C₁ there is a function with the residue w that is 0 at (α_x, z) for all rim cells (x, z) of w, where α_k = (k, k²) for the integer columns. `Def L p` is the set of the classes of A-realizations of p, `dmap` its map for a homomorphism, `famMap` that of the families.
`HostC` is a list of properties of a set C, not a printed definition. `SystemCorrespondence.lean` proves it for the printed set C₀ ∪ C₁ of each arithmetic system with (A5). p is each polytope with `IsP`, the description of P(C) in the theorem on completion. -/

open scoped Matrix
open Module PT4.Red PT4.Arith PT4.Cls PT4.LocSch PT4.PapLay
open PT4.LocSb (mulA)

namespace PT4.LocSys

variable {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset Ell}

/-- the columns -/
def ColS (N1 : ℕ) (Y : Finset ℝ) : Set ℝ := {x | ∃ t < nn N1 Y, col N1 Y t = x}

/-- the rows -/
def RowS (M1 : ℕ) : Set ℝ := {z | ∃ r < mm M1, row r = z}

section
variable {A : Type} [CommRing A] [Algebra ℝ A]

/-- the families of the proposition: α_x has the residue (x, x²), and each cap in C₁ can be lifted -/
def FamP (N1 M1 : ℕ) {Y : Finset ℝ} (C₁ : Finset Ell) (L : Loc A) (α : {x // x ∈ Y} → A × A) : Prop :=
  (∀ x, L.π (α x).1 = x.1 ∧ L.π (α x).2 = x.1 ^ 2) ∧ ∀ w ∈ C₁, Lifts L (ColS N1 Y) (RowS M1) (ext α) w

/-- the set of the families -/
def Fam (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset Ell) (L : Loc A) : Type := {α : {x // x ∈ Y} → A × A // FamP N1 M1 C₁ L α}

/-- for a family with the residues (x, x²) on Y the extended family has these residues at each real x. HAND PROOF. Outside Y the point is (x, x²). -/
theorem ext_res {L : Loc A} {α : {x // x ∈ Y} → A × A} (h : ∀ x, L.π (α x).1 = x.1 ∧ L.π (α x).2 = x.1 ^ 2) (x : ℝ) : L.π (ext α x).1 = x ∧ L.π (ext α x).2 = x ^ 2 := by
  by_cases hx : x ∈ Y
  · have := h ⟨x, hx⟩; rwa [← ext_mem α ⟨x, hx⟩] at this
  · rw [ext_not α hx]; simp [ptA]

end

/-- a cap in C has the rim cells of the list R -/
def RimC (C : Finset Ell) (R : List (ℤ × ℤ)) : Prop := ∃ w ∈ C, ∀ q ∈ R, w.F (q.1 : ℝ) (q.2 : ℝ) = 0

open PT4.Red.Int in
/-- WHAT THE CORRESPONDENCE USES of a finite set C of caps that contains C₁: (G1), (G2), (G3), rigid caps, four vertices on each facet that is not the facet of an open cell, a lift of each cap outside C₁ for all families, and the caps with integer columns that fix the points of the integer columns and of the rows. The columns are the integers 0, .., N1 + 100 and the numbers of Y, the rows are 0, .., M1 + 100. -/
structure HostC (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ C : Finset Ell) : Prop where
  hY : PT4.Arith.Good N1 Y
  caps : ∀ w ∈ C, IsCap w ∧ Rigid (nn N1 Y) (mm M1) (col N1 Y) row w
  sub : ∀ w ∈ C₁, w ∈ C
  g1 : G1 (nn N1 Y) (mm M1) (col N1 Y) row C
  g2 : G2 (nn N1 Y) (mm M1) (col N1 Y) row C
  g3 : G3 (nn N1 Y) (mm M1) (col N1 Y) row C
  four : ∀ p : Name (nn N1 Y) (mm M1) C → Fin 4 → ℝ, IsP (nn N1 Y) (mm M1) (col N1 Y) row C p → ∀ Z, PT4.PapLay.IsFacet p Z →
    (∃ t < nn N1 Y, ∃ r < mm M1, Opn (col N1 Y) row C t r ∧ Z = {i | fun_ (nn N1 Y) (mm M1) (col N1 Y) row C i (col N1 Y t) (row r) = 0}) ∨ Z.ncard = 4
  lift : ∀ w ∈ C, w ∈ C₁ ∨ ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) (α : {x // x ∈ Y} → A × A), (∀ x, L.π (ext α x).1 = x ∧ L.π (ext α x).2 = x ^ 2) → Lifts L (ColS N1 Y) (RowS M1) (ext α) w
  capD : ∀ i : ℤ, 1 ≤ i → i ≤ (N1 + 100 : ℤ) - 2 → ∃ j : ℤ, 1 ≤ j ∧ j ≤ (M1 + 100 : ℤ) - 1 ∧ RimC C (rimD i j)
  capX : ∀ i : ℤ, 2 ≤ i → i ≤ (N1 + 100 : ℤ) - 2 → ∃ j : ℤ, 1 ≤ j ∧ j ≤ (M1 + 100 : ℤ) - 1 ∧ RimC C (rimX i j)
  capD' : ∀ j : ℤ, 1 ≤ j → j ≤ (M1 + 100 : ℤ) - 2 → ∃ i : ℤ, 1 ≤ i ∧ i ≤ (N1 + 100 : ℤ) - 1 ∧ RimC C (rimD' i j)
  capX' : ∀ j : ℤ, 2 ≤ j → j ≤ (M1 + 100 : ℤ) - 2 → ∃ i : ℤ, 1 ≤ i ∧ i ≤ (N1 + 100 : ℤ) - 1 ∧ RimC C (rimX' i j)
  capL1 : RimC C (rimL1 (N1 + 40) (M1 + 45))
  capL2 : RimC C (rimL2 (N1 + 48) (M1 + 45))
  capL3 : RimC C (rimL3 (N1 + 47) (M1 + 56))

section
variable {A : Type} [CommRing A] [Algebra ℝ A] {C : Finset Ell}

/-- the function of a name as a vector (the first argument only names C) -/
noncomputable def cf (_ : HostC N1 M1 Y C₁ C) : Name (nn N1 Y) (mm M1) C → Fin 5 → ℝ
  | .inl t => ![side (nn N1 Y) (col N1 Y) t 0, side (nn N1 Y) (col N1 Y) t 1, side (nn N1 Y) (col N1 Y) t 2, 0, 0]
  | .inr (.inl r) => ![side (mm M1) row r 0, 0, 0, side (mm M1) row r 1, side (mm M1) row r 2]
  | .inr (.inr w) => w.1.vec

/-- the coefficients of a side of a polygon give its function. HAND PROOF. Expand, for the closing side also. -/
theorem side_v {n : ℕ} {f : ℕ → ℝ} {t : ℕ} (ht : t < n) (y : ℝ) : side n f t 0 + side n f t 1 * y + side n f t 2 * y ^ 2 = vfun n f t y := by
  by_cases h : t + 1 < n
  · simp only [side, vfun, h, ite_true, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  · have e : n - 1 = t := by omega
    simp only [side, vfun, h, ite_false, e, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- the vector of a name has the printed function. HAND PROOF. `side_v` for the sides, `ev_cap` for the caps. -/
theorem cf_ev (hs : HostC N1 M1 Y C₁ C) (i : Name (nn N1 Y) (mm M1) C) (y s : ℝ) : ev (cf hs i) y s = fun_ (nn N1 Y) (mm M1) (col N1 Y) row C i y s := by
  rcases i with t | r | w
  · show _ = vfun _ _ _ _
    rw [← side_v t.isLt]; simp only [cf, ev, Matrix.cons_val]; ring
  · show _ = vfun _ _ _ _
    rw [← side_v r.isLt]; simp only [cf, ev, Matrix.cons_val]; ring
  · exact ev_cap w.1 y s

/-- H is 0 at (α_x, z) for each open cell (x, z) at which the function of i is 0 -/
def Van (_ : HostC N1 M1 Y C₁ C) (α : ℝ → A × A) (i : Name (nn N1 Y) (mm M1) C) (H : Fin 5 → A) : Prop :=
  ∀ t < nn N1 Y, ∀ r < mm M1, Opn (col N1 Y) row C t r → fun_ (nn N1 Y) (mm M1) (col N1 Y) row C i (col N1 Y t) (row r) = 0 → evA H (α (col N1 Y t)) (row r) = 0

/-- vectors adapted to α -/
def Ad (hs : HostC N1 M1 Y C₁ C) (L : Loc A) (α : {x // x ∈ Y} → A × A) (G : Name (nn N1 Y) (mm M1) C → Fin 5 → A) : Prop :=
  ∀ i, L.pv (G i) = cf hs i ∧ Van hs (ext α) i (G i)

/-- the form of the cell (a, z) at a vector H is the value of H at the point a and the row z. HAND PROOF. Expand. -/
theorem tP_ev (a : A × A) (z : ℝ) (H : Fin 5 → A) : tP a (ptA (algebraMap ℝ A z)) ⬝ᵥ H = evA H a z := by rw [tP_dot]; simp only [evA, ptA]; ring

/-! ## 1. Existence -/

/-- the function of the column side t: (y - x_t)(y - x_(t+1)), and (y - x_0)(x_t - y) for the last column. HAND PROOF. Compare the values with `cf_ev`. -/
theorem cf_col (hs : HostC N1 M1 Y C₁ C) (t : Fin (nn N1 Y)) : cf hs (.inl t) = if (t : ℕ) + 1 < nn N1 Y then ![col N1 Y t * col N1 Y (t + 1), -(col N1 Y t + col N1 Y (t + 1)), 1, 0, 0] else ![-(col N1 Y t * col N1 Y 0), col N1 Y t + col N1 Y 0, -1, 0, 0] := by
  refine ev_inj fun y s => ?_
  rw [cf_ev]
  show vfun _ _ _ _ = _
  by_cases h : (t : ℕ) + 1 < nn N1 Y
  · simp only [vfun, h, ite_true, ev, Matrix.cons_val]; ring
  · have e : nn N1 Y - 1 = t := by have := t.isLt; omega
    simp only [vfun, h, ite_false, ev, Matrix.cons_val, e]; ring

/-- the function of the row side r: (s - r)(s - r - 1), and the closing side for the last row. HAND PROOF. Compare the values with `cf_ev`. -/
theorem cf_row (hs : HostC N1 M1 Y C₁ C) (r : Fin (mm M1)) : cf hs (.inr (.inl r)) = if (r : ℕ) + 1 < mm M1 then ![row r * row (r + 1), 0, 0, -(row r + row (r + 1)), 1] else ![-(row r * row 0), 0, 0, row r + row 0, -1] := by
  refine ev_inj fun y s => ?_
  rw [cf_ev]
  show vfun _ _ _ _ = _
  by_cases h : (r : ℕ) + 1 < mm M1
  · simp only [vfun, h, ite_true, ev, Matrix.cons_val]; ring
  · have e : mm M1 - 1 = r := by have := r.isLt; omega
    simp only [vfun, h, ite_false, ev, Matrix.cons_val, e]; ring

/-- two columns with one value have one number. HAND PROOF. The columns increase. -/
theorem col_inj (hs : HostC N1 M1 Y C₁ C) {s t : ℕ} (hs' : s < nn N1 Y) (ht : t < nn N1 Y) (h : col N1 Y s = col N1 Y t) : s = t := by
  rcases lt_trichotomy s t with q | q | q
  · exact absurd h (col_mono hs.hY q ht).ne
  · exact q
  · exact absurd h (col_mono hs.hY q hs').ne'

/-- the vector (c₀, c₁, 1, 0, 0) of a line through the points of the columns t, t + 1 has the residue of the column side t and is 0 at all open cells of this side. HAND PROOF. These cells are in the columns t and t + 1. -/
theorem line_van (hs : HostC N1 M1 Y C₁ C) (L : Loc A) {α : {x // x ∈ Y} → A × A} {t : ℕ} (ht : t + 1 < nn N1 Y) {c₀ c₁ : A} (r0 : L.π c₀ = col N1 Y t * col N1 Y (t + 1)) (r1 : L.π c₁ = -(col N1 Y t + col N1 Y (t + 1)))
    (e0 : c₀ + c₁ * (ext α (col N1 Y t)).1 + (ext α (col N1 Y t)).2 = 0) (e1 : c₀ + c₁ * (ext α (col N1 Y (t + 1))).1 + (ext α (col N1 Y (t + 1))).2 = 0) :
    L.pv ![c₀, c₁, 1, 0, 0] = cf hs (.inl ⟨t, by omega⟩) ∧ Van hs (ext α) (.inl ⟨t, by omega⟩) ![c₀, c₁, 1, 0, 0] := by
  constructor
  · rw [cf_col]; simp only [ht, ite_true]
    ext k; fin_cases k <;> simp [Loc.pv, r0, r1]
  · intro t' _ r _ _ h
    have h : vfun (nn N1 Y) (col N1 Y) t (col N1 Y t') = 0 := h
    simp only [vfun, ht, ite_true, mul_eq_zero, sub_eq_zero] at h
    rcases h with h | h <;> rw [h] <;> simp only [evA, Matrix.cons_val]
    · linear_combination e0
    · linear_combination e1

/-- (1): each family with the condition has adapted vectors. HAND PROOF. The line through two neighbouring points for a column side, constant coefficients for a row side, the lift of the condition for a cap in C₁ and `HostC.lift` for the other caps. -/
theorem exists_ad (hs : HostC N1 M1 Y C₁ C) (L : Loc A) {α : {x // x ∈ Y} → A × A} (h : FamP N1 M1 C₁ L α) : ∃ G, Ad hs L α G := by
  have R := ext_res h.1
  suffices H : ∀ i, ∃ H, L.pv H = cf hs i ∧ Van hs (ext α) i H by choose G hG using H; exact ⟨G, hG⟩
  have hg : PT4.Arith.Good N1 Y := hs.hY
  have n4 : 4 ≤ nn N1 Y := by simp only [nn]; omega
  rintro (t | r | w)
  · by_cases ht : (t : ℕ) + 1 < nn N1 Y
    · obtain ⟨c₀, c₁, r0, r1, e0, e1⟩ := line L (R (col N1 Y t)) (R (col N1 Y (t + 1))) (col_mono hg (Nat.lt_succ_self _) ht).ne
      exact ⟨_, line_van hs L ht r0 r1 e0 e1⟩
    · obtain ⟨c₀, c₁, r0, r1, e0, e1⟩ := line L (R (col N1 Y t)) (R (col N1 Y 0)) (col_mono hg (show 0 < (t : ℕ) by omega) t.isLt).ne'
      refine ⟨![-c₀, -c₁, -1, 0, 0], ?_, ?_⟩
      · rw [cf_col]; simp only [ht, ite_false]
        ext k; fin_cases k <;> simp [Loc.pv, r0, r1]
      · intro t' _ r _ _ h
        have h : vfun (nn N1 Y) (col N1 Y) t (col N1 Y t') = 0 := h
        have e : nn N1 Y - 1 = t := by have := t.isLt; omega
        simp only [vfun, ht, ite_false, mul_eq_zero, sub_eq_zero, e] at h
        rcases h with h | h
        · rw [h]; simp only [evA, Matrix.cons_val]; linear_combination -e1
        · rw [← h]; simp only [evA, Matrix.cons_val]; linear_combination -e0
  · refine ⟨fun k => algebraMap ℝ A (cf hs (.inr (.inl r)) k), pv_alg L _, fun t _ s _ _ h => ?_⟩
    rw [← cf_ev hs] at h
    have a1 : cf hs (.inr (.inl r)) 1 = 0 := rfl
    have a2 : cf hs (.inr (.inl r)) 2 = 0 := rfl
    have := congrArg (algebraMap ℝ A) h
    simp only [ev, a1, a2, map_add, map_mul, map_pow, map_zero] at this
    simp only [evA, a1, a2, map_zero]; linear_combination this
  · -- a cap: in C₁ by the condition of the family, else by `HostC.lift`
    obtain ⟨F, f1, f2⟩ : Lifts L (ColS N1 Y) (RowS M1) (ext α) w.1 := (hs.lift w.1 w.2).elim (fun h1 => h.2 w.1 h1) fun h1 => h1 A L α R
    exact ⟨F, f1, fun t ht r hr _ q => f2 _ ⟨t, ht, rfl⟩ _ ⟨r, hr, rfl⟩ q⟩

/-! ## 2. Uniqueness up to units -/

/-- a function a + b z + c z² with three zeros is 0. HAND PROOF. Take differences twice. -/
theorem quad3 {a b c u v w : ℝ} (h1 : u < v) (h2 : v < w) (e1 : a + b * u + c * u ^ 2 = 0) (e2 : a + b * v + c * v ^ 2 = 0) (e3 : a + b * w + c * w ^ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have k1 : b + c * (u + v) = 0 := mul_left_cancel₀ (sub_pos.2 h1).ne' (by linear_combination e2 - e1)
  have k2 : b + c * (v + w) = 0 := mul_left_cancel₀ (sub_pos.2 h2).ne' (by linear_combination e3 - e2)
  have c0 : c = 0 := mul_left_cancel₀ (sub_pos.2 (h1.trans h2)).ne' (by linear_combination k2 - k1)
  subst c0
  have b0 : b = 0 := by linear_combination k1
  subst b0
  exact ⟨by linear_combination e1, rfl, rfl⟩

/-- the rows increase -/
theorem row_mono {a b : ℕ} (h : a < b) : row a < row b := by simp only [row]; exact_mod_cast h

/-- a function that is 0 at the open cells of a column does not depend on z, and it is 0 on this column. HAND PROOF. By (G2) there are three open cells, so `quad3` applies. -/
theorem col_open (hs : HostC N1 M1 Y C₁ C) {t : ℕ} (ht : t < nn N1 Y) {e : Fin 5 → ℝ} (h : ∀ r < mm M1, Opn (col N1 Y) row C t r → ev e (col N1 Y t) (row r) = 0) :
    e 0 + e 1 * col N1 Y t + e 2 * col N1 Y t ^ 2 = 0 ∧ e 3 = 0 ∧ e 4 = 0 := by
  obtain ⟨r₁, r₂, r₃, a, b, c, o1, o2, o3⟩ := hs.g2.2 t ht
  exact quad3 (row_mono a) (row_mono b) (h r₁ (by omega) o1) (h r₂ (by omega) o2) (h r₃ c o3)

/-- a function that is 0 at the open cells of a row does not depend on x, and it is 0 on this row. HAND PROOF. By (G2) there are three open cells, so `quad3` applies. -/
theorem row_open (hs : HostC N1 M1 Y C₁ C) {r : ℕ} (hr : r < mm M1) {e : Fin 5 → ℝ} (h : ∀ t < nn N1 Y, Opn (col N1 Y) row C t r → ev e (col N1 Y t) (row r) = 0) :
    e 0 + e 3 * row r + e 4 * row r ^ 2 = 0 ∧ e 1 = 0 ∧ e 2 = 0 := by
  obtain ⟨t₁, t₂, t₃, a, b, c, o1, o2, o3⟩ := hs.g2.1 r hr
  have k := fun t q o => h t q o
  exact quad3 (col_mono hs.hY a (by omega)) (col_mono hs.hY b c) (by have := k t₁ (by omega) o1; simp only [ev] at this; linear_combination this)
    (by have := k t₂ (by omega) o2; simp only [ev] at this; linear_combination this) (by have := k t₃ c o3; simp only [ev] at this; linear_combination this)

/-- a function a + b y + c y² with the zeros u ≠ v is c (y - u)(y - v). HAND PROOF. Take the difference of the two equations. -/
theorem quad2 {a b c u v : ℝ} (h : u ≠ v) (e1 : a + b * u + c * u ^ 2 = 0) (e2 : a + b * v + c * v ^ 2 = 0) : a = c * (u * v) ∧ b = c * -(u + v) := by
  have k : b = c * -(u + v) := mul_left_cancel₀ (sub_ne_zero.2 h) (by linear_combination e1 - e2)
  exact ⟨by rw [k] at e1; linear_combination e1, k⟩

/-- THE KERNEL: a function that is 0 at all open cells at which the function of i is 0 is a multiple of the function of i. HAND PROOF. A side: by `col_open` (`row_open`) the function does not depend on z (on x) and has the two zeros of the side, so `quad2` applies. A cap: all rim cells are open by (G1), and the cap is rigid. -/
theorem kerC (hs : HostC N1 M1 Y C₁ C) (i : Name (nn N1 Y) (mm M1) C) (e : Fin 5 → ℝ)
    (h : ∀ t < nn N1 Y, ∀ r < mm M1, Opn (col N1 Y) row C t r → fun_ (nn N1 Y) (mm M1) (col N1 Y) row C i (col N1 Y t) (row r) = 0 → ev e (col N1 Y t) (row r) = 0) : ∃ l : ℝ, e = l • cf hs i := by
  rcases i with t | r | w
  · by_cases ht : (t : ℕ) + 1 < nn N1 Y
    · obtain ⟨a1, a2, a3⟩ := col_open hs t.isLt (e := e) fun r hr o => h t t.isLt r hr o (by show vfun _ _ _ _ = 0; simp [vfun, ht])
      obtain ⟨b1, -, -⟩ := col_open hs ht (e := e) fun r hr o => h _ ht r hr o (by show vfun _ _ _ _ = 0; simp [vfun, ht])
      obtain ⟨c1, c2⟩ := quad2 (col_mono hs.hY (Nat.lt_succ_self _) ht).ne a1 b1
      refine ⟨e 2, ?_⟩
      rw [cf_col]; simp only [ht, ite_true]
      ext k; fin_cases k <;> simp [a2, a3, c1, c2]
    · have e' : nn N1 Y - 1 = t := by have := t.isLt; omega
      have n0 : 0 < (t : ℕ) := by have := t.isLt; simp only [nn] at this ht; omega
      obtain ⟨a1, a2, a3⟩ := col_open hs t.isLt (e := e) fun r hr o => h t t.isLt r hr o (by show vfun _ _ _ _ = 0; simp only [vfun, ht, ite_false, e']; ring)
      obtain ⟨b1, -, -⟩ := col_open hs (t := 0) (by omega) (e := e) fun r hr o => h 0 (by omega) r hr o (by show vfun _ _ _ _ = 0; simp only [vfun, ht, ite_false, e']; ring)
      obtain ⟨c1, c2⟩ := quad2 (col_mono hs.hY n0 t.isLt).ne' a1 b1
      refine ⟨-e 2, ?_⟩
      rw [cf_col]; simp only [ht, ite_false]
      ext k; fin_cases k <;> simp [a2, a3, c1, c2]
      ring
  · by_cases hr : (r : ℕ) + 1 < mm M1
    · obtain ⟨a1, a2, a3⟩ := row_open hs r.isLt (e := e) fun t ht o => h t ht r r.isLt o (by show vfun _ _ _ _ = 0; simp [vfun, hr])
      obtain ⟨b1, -, -⟩ := row_open hs hr (e := e) fun t ht o => h t ht _ hr o (by show vfun _ _ _ _ = 0; simp [vfun, hr])
      obtain ⟨c1, c2⟩ := quad2 (row_mono (Nat.lt_succ_self _)).ne a1 b1
      refine ⟨e 4, ?_⟩
      rw [cf_row]; simp only [hr, ite_true]
      ext k; fin_cases k <;> simp [a2, a3, c1, c2]
    · have e' : mm M1 - 1 = r := by have := r.isLt; omega
      have n0 : 0 < (r : ℕ) := by have := r.isLt; simp only [mm] at this hr; omega
      obtain ⟨a1, a2, a3⟩ := row_open hs r.isLt (e := e) fun t ht o => h t ht r r.isLt o (by show vfun _ _ _ _ = 0; simp only [vfun, hr, ite_false, e']; ring)
      obtain ⟨b1, -, -⟩ := row_open hs (r := 0) (by omega) (e := e) fun t ht o => h t ht 0 (by omega) o (by show vfun _ _ _ _ = 0; simp only [vfun, hr, ite_false, e']; ring)
      obtain ⟨c1, c2⟩ := quad2 (row_mono n0).ne' a1 b1
      refine ⟨-e 4, ?_⟩
      rw [cf_row]; simp only [hr, ite_false]
      ext k; fin_cases k <;> simp [a2, a3, c1, c2]
      ring
  · obtain ⟨k, hk⟩ := (hs.caps w.1 w.2).2 e fun t ht r hr q => h t ht r hr (hs.g1.2.2 w.1 w.2 t ht r hr q) q
    refine ⟨k, ev_inj fun y s => ?_⟩
    rw [hk, ← ev_cap]
    show _ = ev (k • w.1.vec) y s
    simp only [ev, Pi.smul_apply, smul_eq_mul]; ring

/-- the function of a name is not 0. HAND PROOF. The coefficient of y² of a column side is 1 or -1, that of s² of a row side also, and λ > 0 for a cap. -/
theorem cf_ne (hs : HostC N1 M1 Y C₁ C) (i : Name (nn N1 Y) (mm M1) C) : cf hs i ≠ 0 := by
  intro e
  rcases i with t | r | w
  · have := congrFun e 2
    rw [cf_col] at this; split_ifs at this <;> simp at this
  · have := congrFun e 4
    rw [cf_row] at this; split_ifs at this <;> simp at this
  · exact (hs.caps w.1 w.2).1.1.ne' (congrFun e 2)

/-- a linear form that is 0 at the functions of all names is 0. HAND PROOF. Three neighbouring column sides and three neighbouring row sides give a triangular system. -/
theorem spanC (hs : HostC N1 M1 Y C₁ C) (x : Fin 5 → ℝ) (h : ∀ i, x ⬝ᵥ cf hs i = 0) : x = 0 := by
  have k3 : ∀ {p q s u v w z : ℝ}, u < v → v < w → w < z → u * v * p - (u + v) * q + s = 0 → v * w * p - (v + w) * q + s = 0 → w * z * p - (w + z) * q + s = 0 → p = 0 ∧ q = 0 ∧ s = 0 := by
    intro p q s u v w z h1 h2 h3 e1 e2 e3
    have a : q = v * p := mul_left_cancel₀ (sub_pos.2 (h1.trans h2)).ne' (by linear_combination e1 - e2)
    have b : q = w * p := mul_left_cancel₀ (sub_pos.2 (h2.trans h3)).ne' (by linear_combination e2 - e3)
    have p0 : p = 0 := mul_left_cancel₀ (sub_pos.2 h2).ne' (by linear_combination a - b)
    subst p0
    have q0 : q = 0 := by linear_combination a
    subst q0
    exact ⟨rfl, rfl, by linear_combination e1⟩
  have n5 : 5 ≤ nn N1 Y := by simp only [nn]; omega
  have m5 : 5 ≤ mm M1 := by simp only [mm]; omega
  have C' : ∀ t, t + 1 < nn N1 Y → col N1 Y t * col N1 Y (t + 1) * x 0 - (col N1 Y t + col N1 Y (t + 1)) * x 1 + x 2 = 0 := fun t ht => by
    have := h (.inl ⟨t, by omega⟩)
    rw [cf_col] at this
    simp only [ht, ite_true, dotProduct, Fin.sum_univ_five, Matrix.cons_val] at this
    linear_combination this
  have R' : ∀ r, r + 1 < mm M1 → row r * row (r + 1) * x 0 - (row r + row (r + 1)) * x 3 + x 4 = 0 := fun r hr => by
    have := h (.inr (.inl ⟨r, by omega⟩))
    rw [cf_row] at this
    simp only [hr, ite_true, dotProduct, Fin.sum_univ_five, Matrix.cons_val] at this
    linear_combination this
  obtain ⟨x0, x1, x2⟩ := k3 (col_mono hs.hY (show 0 < 1 by omega) (by omega)) (col_mono hs.hY (show 1 < 2 by omega) (by omega)) (col_mono hs.hY (show 2 < 3 by omega) (by omega)) (C' 0 (by omega)) (C' 1 (by omega)) (C' 2 (by omega))
  obtain ⟨-, x3, x4⟩ := k3 (row_mono (show 0 < 1 by omega)) (row_mono (show 1 < 2 by omega)) (row_mono (show 2 < 3 by omega)) (R' 0 (by omega)) (R' 1 (by omega)) (R' 2 (by omega))
  ext k; fin_cases k <;> assumption

/-- (4): two vectors adapted to one family are unit multiples of each other. HAND PROOF. `mulA` with the evaluations at the open cells of i, whose real kernel is `kerC`. -/
theorem mulN (hs : HostC N1 M1 Y C₁ C) {L : Loc A} {α : ℝ → A × A} (R : ∀ x, L.π (α x).1 = x ∧ L.π (α x).2 = x ^ 2) (i : Name (nn N1 Y) (mm M1) C) {H H' : Fin 5 → A}
    (r : L.pv H = cf hs i) (r' : L.pv H' = cf hs i) (v : Van hs α i H) (v' : Van hs α i H') : ∃ u : A, 0 < L.π u ∧ H = u • H' := by
  classical
  let J := {p : Fin (nn N1 Y) × Fin (mm M1) // Opn (col N1 Y) row C p.1 p.2 ∧ fun_ (nn N1 Y) (mm M1) (col N1 Y) row C i (col N1 Y p.1) (row p.2) = 0}
  haveI : Fintype J := Fintype.ofFinite J
  refine mulA L (J := J) (fun j => tP (α (col N1 Y j.1.1)) (ptA (algebraMap ℝ A (row j.1.2)))) (w0 := cf hs i) (cf_ne hs i) (fun x hx => ?_)
    (fun j => by rw [tP_ev]; exact v _ j.1.1.isLt _ j.1.2.isLt j.2.1 j.2.2) (fun j => by rw [tP_ev]; exact v' _ j.1.1.isLt _ j.1.2.isLt j.2.1 j.2.2) one_pos one_pos (by rw [one_smul, r]) (by rw [one_smul, r'])
  refine kerC hs i x fun t ht s hs' o z => ?_
  have k := hx ⟨(⟨t, ht⟩, ⟨s, hs'⟩), o, z⟩
  have e : L.pv (tP (α (col N1 Y t)) (ptA (algebraMap ℝ A (row s)))) ⬝ᵥ x = ev x (col N1 Y t) (row s) := by
    simp only [dotProduct, Fin.sum_univ_five, Loc.pv, tP, ptA, Matrix.cons_val, (R _).1, (R _).2, map_one, map_pow, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, ev]; ring
  rw [← e]; exact k

/-! ## The table of the open cells -/

/-- the value of a column side at a column. HAND PROOF. Expand. -/
theorem tab_col (hs : HostC N1 M1 Y C₁ C) (i t : ZMod (nn N1 Y)) (z : ℝ) : T (pt (col N1 Y t.val)) (pt z) (cf hs (.inl i)) =
    side (nn N1 Y) (col N1 Y) i.val 0 + col N1 Y t.val * side (nn N1 Y) (col N1 Y) i.val 1 + col N1 Y t.val ^ 2 * side (nn N1 Y) (col N1 Y) i.val 2 := by
  show T _ _ ![side (nn N1 Y) (col N1 Y) i.val 0, side (nn N1 Y) (col N1 Y) i.val 1, side (nn N1 Y) (col N1 Y) i.val 2, 0, 0] = _
  simp only [T, pt, Matrix.cons_val]; ring

/-- the value of a row side at a row -/
theorem tab_row (hs : HostC N1 M1 Y C₁ C) (j r : ZMod (mm M1)) (y : ℝ) : T (pt y) (pt (r.val : ℝ)) (cf hs (.inr (.inl j))) =
    side (mm M1) row j.val 0 + row r.val * side (mm M1) row j.val 1 + row r.val ^ 2 * side (mm M1) row j.val 2 := by
  show T _ _ ![side (mm M1) row j.val 0, 0, 0, side (mm M1) row j.val 1, side (mm M1) row j.val 2] = _
  simp only [T, pt, row, Matrix.cons_val]; ring

/-- the columns increase, in the notation of `Inc1` -/
theorem inc_c (hs : HostC N1 M1 Y C₁ C) : Inc1 (nn N1 Y) (col N1 Y) := fun _ _ h h' => col_mono hs.hY h h'

/-- the rows increase, in the notation of `Inc1` -/
theorem inc_r : Inc1 (mm M1) row := fun _ _ h _ => row_mono h

/-- the value of the function of a name as a linear form of its vector. HAND PROOF. `cf_ev` and `ev_T`. -/
theorem fun_T (hs : HostC N1 M1 Y C₁ C) (i : Name (nn N1 Y) (mm M1) C) (y s : ℝ) : fun_ (nn N1 Y) (mm M1) (col N1 Y) row C i y s = T (pt y) (pt s) (cf hs i) := by rw [← cf_ev hs, ev_T]

/-- at the columns a column side i is ≥ 0, and it is 0 exactly at the columns i and i + 1. HAND PROOF. `side_val` for the columns. -/
theorem tabV (hs : HostC N1 M1 Y C₁ C) (i t : ZMod (nn N1 Y)) (z : ℝ) : 0 ≤ T (pt (col N1 Y t.val)) (pt z) (cf hs (.inl i)) ∧ (T (pt (col N1 Y t.val)) (pt z) (cf hs (.inl i)) = 0 ↔ t = i ∨ t = i + 1) := by
  rw [tab_col]; exact side_val (by simp only [nn]; omega) (inc_c hs) i t

/-- at the rows a row side j is ≥ 0, and it is 0 exactly at the rows j and j + 1. HAND PROOF. `side_val` for the rows. -/
theorem tabU (hs : HostC N1 M1 Y C₁ C) (j r : ZMod (mm M1)) (y : ℝ) : 0 ≤ T (pt y) (pt (r.val : ℝ)) (cf hs (.inr (.inl j))) ∧ (T (pt y) (pt (r.val : ℝ)) (cf hs (.inr (.inl j))) = 0 ↔ r = j ∨ r = j + 1) := by
  rw [tab_row]; exact side_val (by simp only [mm]; omega) inc_r j r

/-- the function of each name is ≥ 0 at each open cell. HAND PROOF. `tabV`, `tabU`, and the definition of an open cell for a cap. -/
theorem fun_nonneg (hs : HostC N1 M1 Y C₁ C) (i : Name (nn N1 Y) (mm M1) C) {t r : ℕ} (ht : t < nn N1 Y) (hr : r < mm M1) (o : Opn (col N1 Y) row C t r) :
    0 ≤ fun_ (nn N1 Y) (mm M1) (col N1 Y) row C i (col N1 Y t) (row r) := by
  rw [fun_T hs]
  rcases i with i | j | w
  · have := (tabV hs i (t : ZMod (nn N1 Y)) (row r)).1
    rwa [PT4.Arith.vt ht] at this
  · have := (tabU hs j (r : ZMod (mm M1)) (col N1 Y t)).1
    rwa [PT4.Arith.vr hr] at this
  · show 0 ≤ T _ _ w.1.vec
    rw [T_vec]; exact o w.1 w.2

/-! ## 3. Adapted vectors give A-realizations -/

/-- the chart of P(C): inverse real matrices P, Q such that P maps the function of each name to a positive multiple of (1, p_i). HAND PROOF. This is the bijection of `IsP` as a matrix. -/
theorem chart5 (hs : HostC N1 M1 Y C₁ C) {p : Name (nn N1 Y) (mm M1) C → Fin 4 → ℝ} (hp : IsP (nn N1 Y) (mm M1) (col N1 Y) row C p) :
    ∃ P Q : Matrix (Fin 5) (Fin 5) ℝ, P * Q = 1 ∧ Q * P = 1 ∧ ∀ i, ∃ k : ℝ, 0 < k ∧ P *ᵥ cf hs i = k • hz (p i) := by
  obtain ⟨Θ, h⟩ := hp.bij
  refine ⟨Pm Θ.symm, Qm Θ.symm, PQ _, QP _, fun i => ?_⟩
  obtain ⟨e, he, k, k0, hk⟩ := h i
  have ee : cf hs i = e := ev_inj fun y s => by rw [cf_ev, he]
  refine ⟨k, k0, ?_⟩
  rw [ee, Pm, LinearMap.toMatrix'_mulVec, LinearMap.comp_apply]
  show consL 4 (Θ e) = _
  rw [hk, map_smul]; rfl

/-- (2): adapted vectors give an A-realization P G of P(C). HAND PROOF. The facet of an open cell has the evaluation at (α_x, z). Each other facet has four vertices, and `form_four` gives a form. -/
theorem ad_areal (hs : HostC N1 M1 Y C₁ C) {p : Name (nn N1 Y) (mm M1) C → Fin 4 → ℝ} (hp : IsP (nn N1 Y) (mm M1) (col N1 Y) row C p)
    {P Q : Matrix (Fin 5) (Fin 5) ℝ} (PQ' : P * Q = 1) (hP : ∀ i, ∃ k : ℝ, 0 < k ∧ P *ᵥ cf hs i = k • hz (p i)) {L : Loc A} {α : {x // x ∈ Y} → A × A}
    (R : ∀ x, L.π (ext α x).1 = x ∧ L.π (ext α x).2 = x ^ 2) {G : Name (nn N1 Y) (mm M1) C → Fin 5 → A} (h : Ad hs L α G) : AReal L p fun i => P.map (algebraMap ℝ A) *ᵥ G i := by
  have QP' : Q * P = 1 := mul_eq_one_comm.1 PQ'
  choose k k0 hk using hP
  refine ⟨fun i => ⟨k i, k0 i, by rw [pv_mulVec, (h i).1, hk]⟩, fun Z hZ => ?_⟩
  rcases hs.four p hp Z hZ with ⟨t, ht, r, hr, o, rfl⟩ | c4
  · have val : ∀ i, L.pv (tP (ext α (col N1 Y t)) (ptA (algebraMap ℝ A (row r))) ᵥ* Q.map (algebraMap ℝ A)) ⬝ᵥ hz (p i) = (k i)⁻¹ * fun_ (nn N1 Y) (mm M1) (col N1 Y) row C i (col N1 Y t) (row r) := fun i => by
      have e : hz (p i) = (k i)⁻¹ • (P *ᵥ cf hs i) := by rw [hk, smul_smul, inv_mul_cancel₀ (k0 i).ne', one_smul]
      rw [PT4.LocSch.pv_vecMul, e, dotProduct_smul, smul_eq_mul, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, QP', Matrix.vecMul_one, ← cf_ev hs]
      congr 1
      simp only [dotProduct, Fin.sum_univ_five, Loc.pv, tP, ptA, Matrix.cons_val, (R _).1, (R _).2, map_one, map_pow, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, ev]; ring
    refine ⟨tP (ext α (col N1 Y t)) (ptA (algebraMap ℝ A (row r))) ᵥ* Q.map (algebraMap ℝ A), fun i => ?_, fun i => ?_, fun i hi => ?_⟩
    · rw [val]; exact mul_nonneg (inv_pos.2 (k0 i)).le (fun_nonneg hs i ht hr o)
    · rw [val, mul_eq_zero, or_iff_right (inv_pos.2 (k0 i)).ne']; rfl
    · rw [dot_vecMul _ _ _ _ QP', tP_ev]; exact (h i).2 t ht r hr o hi
  · obtain ⟨φ, f0, f1, f2, f3⟩ := facet_form (p := p) (fun x hx => by
      have z : ∀ i, (x ᵥ* P) ⬝ᵥ cf hs i = 0 := fun i => by rw [← Matrix.dotProduct_mulVec, hk, dotProduct_smul, hx, smul_zero]
      have : x ᵥ* P = 0 := spanC hs _ z
      rw [← Matrix.vecMul_one x, ← PQ', ← Matrix.vecMul_vecMul, this, Matrix.zero_vecMul]) hZ
    have cd : Nat.card Z = 4 := by rw [Nat.card_coe_set_eq]; exact c4
    haveI : Finite Z := Nat.finite_of_card_ne_zero (by rw [cd]; norm_num)
    let e := (Finite.equivFinOfCardEq cd).symm
    obtain ⟨β, b1, b2⟩ := form_four L (φ := φ) f0 (y := fun j => k (e j).1 • hz (p (e j).1)) (fun j => by rw [dotProduct_smul, (f2 _).2 (e j).2, smul_zero])
      (fun x hx => f3 x fun i hi => by
        have := hx (e.symm ⟨i, hi⟩)
        rw [Equiv.apply_symm_apply, dotProduct_smul, smul_eq_mul] at this
        exact (mul_eq_zero.1 this).resolve_left (k0 i).ne') (X := fun j => P.map (algebraMap ℝ A) *ᵥ G (e j).1) (fun j => by rw [pv_mulVec, (h _).1, hk])
    refine ⟨β, fun i => by rw [b1]; exact f1 i, fun i => by rw [b1]; exact f2 i, fun i hi => ?_⟩
    have := b2 (e.symm ⟨i, hi⟩)
    rwa [Equiv.apply_symm_apply] at this

/-! ## 4. The real table -/

/-- the cell (t, r) is open -/
def okC (N1 M1 : ℕ) (Y : Finset ℝ) (C : Finset Ell) (t : ZMod (nn N1 Y)) (r : ZMod (mm M1)) : Prop := Opn (col N1 Y) row C t.val r.val

/-- the cell (t, r) is a rim cell of the cap c -/
def rimK (N1 M1 : ℕ) (Y : Finset ℝ) (C : Finset Ell) (c : {w // w ∈ C}) (t : ZMod (nn N1 Y)) (r : ZMod (mm M1)) : Prop := c.1.F (col N1 Y t.val) (row r.val) = 0

/-- `okC` at the residues of a column number and a row number -/
theorem okC_cast {t r : ℕ} (ht : t < nn N1 Y) (hr : r < mm M1) : okC N1 M1 Y C (t : ZMod (nn N1 Y)) (r : ZMod (mm M1)) ↔ Opn (col N1 Y) row C t r := by
  unfold okC; rw [PT4.Arith.vt ht, PT4.Arith.vr hr]

/-- `rimK` at the residues of a column number and a row number -/
theorem rimK_cast {c : {w // w ∈ C}} {t r : ℕ} (ht : t < nn N1 Y) (hr : r < mm M1) : rimK N1 M1 Y C c (t : ZMod (nn N1 Y)) (r : ZMod (mm M1)) ↔ c.1.F (col N1 Y t) (row r) = 0 := by
  unfold rimK; rw [PT4.Arith.vt ht, PT4.Arith.vr hr]

/-- a cap with the zeros (x, z), (x', z), (x, z') is λ (y - x)(y - x') + μ (s - z)(s - z'). HAND PROOF. Equal values at x and x' put the centre in the middle; the same for z and z'. -/
theorem four_corners {w : Ell} {x x' z z' : ℝ} (hx : x ≠ x') (hz : z ≠ z') (h1 : w.F x z = 0) (h2 : w.F x' z = 0) (h3 : w.F x z' = 0) (y s : ℝ) :
    w.F y s = w.la * ((y - x) * (y - x')) + w.mu * ((s - z) * (s - z')) := by
  simp only [Ell.F] at h1 h2 h3 ⊢
  have a : w.la * (x + x' - 2 * w.c) = 0 := mul_left_cancel₀ (sub_ne_zero.2 hx) (by linear_combination h1 - h2)
  have b : w.mu * (z + z' - 2 * w.d) = 0 := mul_left_cancel₀ (sub_ne_zero.2 hz) (by linear_combination h1 - h3)
  linear_combination h1 + (y - x) * a + (s - z) * b

/-- for an increasing sequence f, (f t - f i)(f t - f j) ≥ 0 if t is not between i and j -/
theorem prod_nn {f : ℕ → ℝ} {n : ℕ} (mono : ∀ a b, a < b → b < n → f a < f b) {t i j : ℕ} (ht : t < n) (hj : j < n) (hij : i ≤ j) (h : t ≤ i ∨ j ≤ t) : 0 ≤ (f t - f i) * (f t - f j) := by
  have le : ∀ a b, a ≤ b → b < n → f a ≤ f b := fun a b h h' => by
    rcases h.eq_or_lt with e | e
    · rw [e]
    · exact (mono a b e h').le
  rcases h with h | h
  · exact mul_nonneg_iff.2 (Or.inr ⟨sub_nonpos.2 (le _ _ h (by omega)), sub_nonpos.2 (le _ _ (by omega) hj)⟩)
  · exact mul_nonneg_iff.2 (Or.inl ⟨sub_nonneg.2 (le _ _ (by omega) ht), sub_nonneg.2 (le _ _ h ht)⟩)

/-- THE FIFTH RIM CELL, for a pair of columns. A rigid cap with the rim cells {i, i+1} × {r-1, r+1} has one more rim cell in the row r.
HAND PROOF. The cap is λ (y - x_i)(y - x_(i+1)) + μ (s - r + 1)(s - r - 1). In the rows other than r both terms are ≥ 0 at all columns, so its zeros there are in the columns i, i+1. If the row r has no other zero, then (y - x_i)(y - x_(i+1)) is 0 on the rim, so by rigidity it is a multiple of the cap. At (x_i, r) it is 0 and the cap is < 0. So the multiple is 0, a contradiction. -/
theorem fifth_row (hs : HostC N1 M1 Y C₁ C) {w : Ell} (hw : w ∈ C) {i r : ℕ} (hi : i + 1 < nn N1 Y) (h1 : 1 ≤ r) (hr : r + 1 < mm M1) (c1 : w.F (col N1 Y i) (row (r - 1)) = 0) (c2 : w.F (col N1 Y (i + 1)) (row (r - 1)) = 0)
    (c3 : w.F (col N1 Y i) (row (r + 1)) = 0) : ∃ t < nn N1 Y, w.F (col N1 Y t) (row r) = 0 ∧ t ≠ i ∧ t ≠ i + 1 := by
  obtain ⟨⟨la, mu, -⟩, rig⟩ := hs.caps w hw
  have li := inc_c hs i (i + 1) (Nat.lt_succ_self _) hi
  have F := four_corners li.ne (row_mono (show r - 1 < r + 1 by omega)).ne c1 c2 c3
  by_contra no
  obtain ⟨k, hk⟩ := rig ![col N1 Y i * col N1 Y (i + 1), -(col N1 Y i + col N1 Y (i + 1)), 1, 0, 0] fun t ht s hs' z => by
    have e : (col N1 Y t - col N1 Y i) * (col N1 Y t - col N1 Y (i + 1)) = 0 := by
      by_cases q : s = r
      · subst q
        by_cases q1 : t = i
        · rw [q1]; ring
        · by_cases q2 : t = i + 1
          · rw [q2]; ring
          · exact absurd ⟨t, ht, z, q1, q2⟩ no
      · have p1 := prod_nn (inc_c hs) ht hi (Nat.le_succ i) (by omega)
        have p2 := prod_nn (f := row) (n := mm M1) inc_r hs' hr (show r - 1 ≤ r + 1 by omega) (by omega)
        rw [F] at z
        refine le_antisymm ?_ p1
        by_contra c
        have a := mul_pos la (not_le.1 c)
        have b := mul_nonneg mu.le p2
        linarith
    simp only [ev, Matrix.cons_val]; linear_combination e
  have a := hk (col N1 Y i) (row r)
  rw [F] at a
  simp only [ev, Matrix.cons_val] at a
  have n1 := row_mono (show r - 1 < r by omega)
  have n2 := row_mono (show r < r + 1 by omega)
  have neg : w.mu * ((row r - row (r - 1)) * (row r - row (r + 1))) ≠ 0 := (mul_neg_of_pos_of_neg mu (mul_neg_of_pos_of_neg (sub_pos.2 n1) (sub_neg.2 n2))).ne
  have k0 : k = 0 := (mul_eq_zero.1 (show k * _ = 0 by linear_combination -a)).resolve_right neg
  have b := hk (col N1 Y i - 1) 0
  rw [k0, zero_mul] at b
  simp only [ev, Matrix.cons_val] at b
  have : (1 : ℝ) + (col N1 Y (i + 1) - col N1 Y i) = 0 := by linear_combination b
  linarith

/-- THE FIFTH RIM CELL, for a pair of rows. HAND PROOF. That of `fifth_row` with rows and columns exchanged. -/
theorem fifth_col (hs : HostC N1 M1 Y C₁ C) {w : Ell} (hw : w ∈ C) {t j : ℕ} (hj : j + 1 < mm M1) (h1 : 1 ≤ t) (ht : t + 1 < nn N1 Y) (c1 : w.F (col N1 Y (t - 1)) (row j) = 0) (c2 : w.F (col N1 Y (t + 1)) (row j) = 0)
    (c3 : w.F (col N1 Y (t - 1)) (row (j + 1)) = 0) : ∃ r < mm M1, w.F (col N1 Y t) (row r) = 0 ∧ r ≠ j ∧ r ≠ j + 1 := by
  obtain ⟨⟨la, mu, -⟩, rig⟩ := hs.caps w hw
  have li := row_mono (Nat.lt_succ_self j)
  have F := four_corners (inc_c hs (t - 1) (t + 1) (by omega) ht).ne li.ne c1 c2 c3
  by_contra no
  obtain ⟨k, hk⟩ := rig ![row j * row (j + 1), 0, 0, -(row j + row (j + 1)), 1] fun s hs' r hr z => by
    have e : (row r - row j) * (row r - row (j + 1)) = 0 := by
      by_cases q : s = t
      · subst q
        by_cases q1 : r = j
        · rw [q1]; ring
        · by_cases q2 : r = j + 1
          · rw [q2]; ring
          · exact absurd ⟨r, hr, z, q1, q2⟩ no
      · have p1 := prod_nn (f := row) (n := mm M1) inc_r hr hj (Nat.le_succ j) (by omega)
        have p2 := prod_nn (inc_c hs) hs' ht (show t - 1 ≤ t + 1 by omega) (by omega)
        rw [F] at z
        refine le_antisymm ?_ p1
        by_contra c
        have a := mul_pos mu (not_le.1 c)
        have b := mul_nonneg la.le p2
        linarith
    simp only [ev, Matrix.cons_val]; linear_combination e
  have a := hk (col N1 Y t) (row j)
  rw [F] at a
  simp only [ev, Matrix.cons_val] at a
  have n1 := inc_c hs (t - 1) t (by omega) (by omega)
  have n2 := inc_c hs t (t + 1) (by omega) ht
  have neg : w.la * ((col N1 Y t - col N1 Y (t - 1)) * (col N1 Y t - col N1 Y (t + 1))) ≠ 0 := (mul_neg_of_pos_of_neg la (mul_neg_of_pos_of_neg (sub_pos.2 n1) (sub_neg.2 n2))).ne
  have k0 : k = 0 := (mul_eq_zero.1 (show k * _ = 0 by linear_combination -a)).resolve_right neg
  have b := hk 0 (row j - 1)
  rw [k0, zero_mul] at b
  simp only [ev, Matrix.cons_val] at b
  have : (1 : ℝ) + (row (j + 1) - row j) = 0 := by linear_combination b
  linarith

/-- one of three different numbers is not a and not b -/
theorem pick3 {S : ℕ → Prop} {n t₁ t₂ t₃ : ℕ} (h1 : t₁ < t₂) (h2 : t₂ < t₃) (h3 : t₃ < n) (o1 : S t₁) (o2 : S t₂) (o3 : S t₃) (a b : ℕ) : ∃ t < n, S t ∧ t ≠ a ∧ t ≠ b := by
  by_cases k1 : t₁ ≠ a ∧ t₁ ≠ b
  · exact ⟨t₁, by omega, o1, k1⟩
  by_cases k2 : t₂ ≠ a ∧ t₂ ≠ b
  · exact ⟨t₂, by omega, o2, k2⟩
  exact ⟨t₃, h3, o3, by omega, by omega⟩

/-- numbers that are not equal and not neighbours, as residues -/
theorem apart_of {n i j : ℕ} (hi : i + 2 ≤ n) (hj : j + 2 ≤ n) (h : Far n i j) : Apart (i : ZMod n) (j : ZMod n) := by
  obtain ⟨n1, n2, n3⟩ := h
  rw [Nat.mod_eq_of_lt (by omega)] at n2 n3
  refine ⟨PT4.Arith.cast_ne (by omega) (by omega) n1, ?_, ?_⟩
  · rw [PT4.Arith.succ_cast]; exact PT4.Arith.cast_ne (by omega) (by omega) fun e => n3 e.symm
  · rw [PT4.Arith.succ_cast]; exact PT4.Arith.cast_ne (by omega) (by omega) fun e => n2 e.symm

/-- each cap has an open cell that is not in its rim. HAND PROOF. Take a hole cell of the cap. Its row has three open cells. If all three are zeros, then the cap is 0 in the whole row. -/
theorem off_rim (hs : HostC N1 M1 Y C₁ C) (c : {w // w ∈ C}) : ∃ t r, okC N1 M1 Y C t r ∧ ¬ rimK N1 M1 Y C c t r := by
  obtain ⟨t, ht, r, hr, neg⟩ := hs.g1.1 c.1 c.2
  obtain ⟨t₁, t₂, t₃, a, b, c', o1, o2, o3⟩ := hs.g2.1 r hr
  by_contra no
  have z : ∀ s < nn N1 Y, Opn (col N1 Y) row C s r → ev c.1.vec (col N1 Y s) (row r) = 0 := fun s h o => by
    rw [ev_cap]
    by_contra q
    exact no ⟨s, r, (okC_cast h hr).2 o, fun k => q ((rimK_cast h hr).1 k)⟩
  have e1 := z t₁ (by omega) o1; have e2 := z t₂ (by omega) o2; have e3 := z t₃ c' o3
  simp only [ev] at e1 e2 e3
  obtain ⟨x0, x1, x2⟩ := quad3 (a := c.1.vec 0 + c.1.vec 3 * row r + c.1.vec 4 * row r ^ 2) (b := c.1.vec 1) (c := c.1.vec 2) (inc_c hs _ _ a (by omega)) (inc_c hs _ _ b c') (by linear_combination e1) (by linear_combination e2) (by linear_combination e3)
  have : ev c.1.vec (col N1 Y t) (row r) = 0 := by simp only [ev]; rw [x1, x2]; linear_combination x0
  rw [ev_cap] at this
  exact neg.ne this

/-- the real table of P(C): the signs of all functions at the open cells, with three dominoes in each row but the last ones. HAND PROOF. `tabV`, `tabU`, (G2), (G3), `off_rim`, and `fifth_row` for the fifth rim cell. -/
theorem sideC (hs : HostC N1 M1 Y C₁ C) : Side (fun t : ZMod (nn N1 Y) => cf hs (.inl t)) (fun r : ZMod (mm M1) => cf hs (.inr (.inl r))) (fun c : {w // w ∈ C} => cf hs (.inr (.inr c)))
    (fun t r => TL (pt (col N1 Y t.val)) (pt (r.val : ℝ))) (okC N1 M1 Y C) (rimK N1 M1 Y C) where
  fv := fun t r _ i => tabV hs i t _
  fu := fun t r _ j => tabU hs j r _
  fw := fun t r o c => ⟨by show 0 ≤ T _ _ c.1.vec; rw [T_vec]; exact o c.1 c.2, by show T _ _ c.1.vec = 0 ↔ _; rw [T_vec]; exact Iff.rfl⟩
  off := off_rim hs
  row := fun r a b => by
    obtain ⟨t₁, t₂, t₃, h1, h2, h3, o1, o2, o3⟩ := hs.g2.1 r.val (ZMod.val_lt r)
    obtain ⟨t, ht, o, n1, n2⟩ := pick3 (S := fun t => Opn (col N1 Y) row C t r.val) h1 h2 h3 o1 o2 o3 a.val b.val
    exact ⟨(t : ZMod (nn N1 Y)), by unfold okC; rw [PT4.Arith.vt ht]; exact o, fun e => n1 (by rw [← e, PT4.Arith.vt ht]), fun e => n2 (by rw [← e, PT4.Arith.vt ht])⟩
  dom := by
    refine ⟨((mm M1 - 1 : ℕ) : ZMod (mm M1)), fun j h1 h2 _ => ?_⟩
    obtain ⟨q1, q2⟩ := PT4.Arith.middle (by simp only [mm]; omega) j h1 h2
    obtain ⟨r, hr, rfl⟩ : ∃ r : ℕ, r < mm M1 ∧ j = (r : ZMod (mm M1)) := ⟨j.val, ZMod.val_lt j, (ZMod.natCast_zmod_val j).symm⟩
    rw [PT4.Arith.vr hr] at q1 q2
    obtain ⟨i, hi, far, cp⟩ := hs.g3.1 r q1 q2
    choose w hw F using cp
    have D : ∀ k, Dom (okC N1 M1 Y C) (rimK N1 M1 Y C) ⟨w k, hw k⟩ ((i k : ℕ) : ZMod (nn N1 Y)) (r : ZMod (mm M1)) := fun k => by
      have ik := hi k
      have g : ∀ a b, (a = i k ∨ a = i k + 1) → (b = r - 1 ∨ b = r + 1) → okC N1 M1 Y C (a : ZMod (nn N1 Y)) (b : ZMod (mm M1)) ∧ rimK N1 M1 Y C ⟨w k, hw k⟩ (a : ZMod (nn N1 Y)) (b : ZMod (mm M1)) := fun a b ha hb =>
        ⟨(okC_cast (by omega) (by omega)).2 (F k a b ha hb).1, (rimK_cast (by omega) (by omega)).2 (F k a b ha hb).2⟩
      obtain ⟨t, ht, z, n1, n2⟩ := fifth_row hs (hw k) (show i k + 1 < nn N1 Y by omega) q1 (show r + 1 < mm M1 by omega) (F k _ _ (Or.inl rfl) (Or.inl rfl)).2 (F k _ _ (Or.inr rfl) (Or.inl rfl)).2 (F k _ _ (Or.inl rfl) (Or.inr rfl)).2
      unfold Dom
      rw [PT4.Arith.pred_cast q1, PT4.Arith.succ_cast, PT4.Arith.succ_cast]
      exact ⟨⟨(g _ _ (Or.inl rfl) (Or.inl rfl)).1, (g _ _ (Or.inr rfl) (Or.inl rfl)).1, (g _ _ (Or.inl rfl) (Or.inr rfl)).1, (g _ _ (Or.inr rfl) (Or.inr rfl)).1⟩,
        ⟨(g _ _ (Or.inl rfl) (Or.inl rfl)).2, (g _ _ (Or.inr rfl) (Or.inl rfl)).2, (g _ _ (Or.inl rfl) (Or.inr rfl)).2, (g _ _ (Or.inr rfl) (Or.inr rfl)).2⟩,
        (t : ZMod (nn N1 Y)), (okC_cast ht hr).2 (hs.g1.2.2 _ (hw k) t ht r hr z), (rimK_cast ht hr).2 z, PT4.Arith.cast_ne ht (by omega) n1, PT4.Arith.cast_ne ht (by omega) n2⟩
    exact ⟨_, _, _, _, _, _, D 0, D 1, D 2, apart_of (hi 0) (hi 1) (far 0 1 (by decide)), apart_of (hi 0) (hi 2) (far 0 2 (by decide)), apart_of (hi 1) (hi 2) (far 1 2 (by decide))⟩

/-- the real table of P(C), rows and columns exchanged. HAND PROOF. That of `sideC` with `fifth_col`. -/
theorem sideC' (hs : HostC N1 M1 Y C₁ C) : Side (fun r : ZMod (mm M1) => cf hs (.inr (.inl r))) (fun t : ZMod (nn N1 Y) => cf hs (.inl t)) (fun c : {w // w ∈ C} => cf hs (.inr (.inr c)))
    (fun r t => TL (pt (col N1 Y t.val)) (pt (r.val : ℝ))) (fun r t => okC N1 M1 Y C t r) (fun c r t => rimK N1 M1 Y C c t r) where
  fv := fun r t _ j => tabU hs j r _
  fu := fun r t _ i => tabV hs i t _
  fw := fun r t o c => (sideC hs).fw t r o c
  off := fun c => by obtain ⟨t, r, o, k⟩ := off_rim hs c; exact ⟨r, t, o, k⟩
  row := fun t a b => by
    obtain ⟨t₁, t₂, t₃, h1, h2, h3, o1, o2, o3⟩ := hs.g2.2 t.val (ZMod.val_lt t)
    obtain ⟨r, hr, o, n1, n2⟩ := pick3 (S := fun r => Opn (col N1 Y) row C t.val r) h1 h2 h3 o1 o2 o3 a.val b.val
    exact ⟨(r : ZMod (mm M1)), by unfold okC; rw [PT4.Arith.vr hr]; exact o, fun e => n1 (by rw [← e, PT4.Arith.vr hr]), fun e => n2 (by rw [← e, PT4.Arith.vr hr])⟩
  dom := by
    refine ⟨((nn N1 Y - 1 : ℕ) : ZMod (nn N1 Y)), fun j h1 h2 _ => ?_⟩
    obtain ⟨q1, q2⟩ := PT4.Arith.middle (by simp only [nn]; omega) j h1 h2
    obtain ⟨t, ht, rfl⟩ : ∃ t : ℕ, t < nn N1 Y ∧ j = (t : ZMod (nn N1 Y)) := ⟨j.val, ZMod.val_lt j, (ZMod.natCast_zmod_val j).symm⟩
    rw [PT4.Arith.vt ht] at q1 q2
    obtain ⟨i, hi, far, cp⟩ := hs.g3.2 t q1 q2
    choose w hw F using cp
    have D : ∀ k, Dom (fun r t => okC N1 M1 Y C t r) (fun c r t => rimK N1 M1 Y C c t r) ⟨w k, hw k⟩ ((i k : ℕ) : ZMod (mm M1)) (t : ZMod (nn N1 Y)) := fun k => by
      have ik := hi k
      have g : ∀ a b, (a = t - 1 ∨ a = t + 1) → (b = i k ∨ b = i k + 1) → okC N1 M1 Y C (a : ZMod (nn N1 Y)) (b : ZMod (mm M1)) ∧ rimK N1 M1 Y C ⟨w k, hw k⟩ (a : ZMod (nn N1 Y)) (b : ZMod (mm M1)) := fun a b ha hb =>
        ⟨(okC_cast (by omega) (by omega)).2 (F k a b ha hb).1, (rimK_cast (by omega) (by omega)).2 (F k a b ha hb).2⟩
      obtain ⟨r, hr, z, n1, n2⟩ := fifth_col hs (hw k) (show i k + 1 < mm M1 by omega) q1 (show t + 1 < nn N1 Y by omega) (F k _ _ (Or.inl rfl) (Or.inl rfl)).2 (F k _ _ (Or.inr rfl) (Or.inl rfl)).2 (F k _ _ (Or.inl rfl) (Or.inr rfl)).2
      unfold Dom
      rw [PT4.Arith.pred_cast q1, PT4.Arith.succ_cast, PT4.Arith.succ_cast]
      exact ⟨⟨(g _ _ (Or.inl rfl) (Or.inl rfl)).1, (g _ _ (Or.inl rfl) (Or.inr rfl)).1, (g _ _ (Or.inr rfl) (Or.inl rfl)).1, (g _ _ (Or.inr rfl) (Or.inr rfl)).1⟩,
        ⟨(g _ _ (Or.inl rfl) (Or.inl rfl)).2, (g _ _ (Or.inl rfl) (Or.inr rfl)).2, (g _ _ (Or.inr rfl) (Or.inl rfl)).2, (g _ _ (Or.inr rfl) (Or.inr rfl)).2⟩,
        (r : ZMod (mm M1)), (okC_cast ht hr).2 (hs.g1.2.2 _ (hw k) t ht r hr z), (rimK_cast ht hr).2 z, PT4.Arith.cast_ne hr (by omega) n1, PT4.Arith.cast_ne hr (by omega) n2⟩
    exact ⟨_, _, _, _, _, _, D 0, D 1, D 2, apart_of (hi 0) (hi 1) (far 0 1 (by decide)), apart_of (hi 0) (hi 2) (far 0 2 (by decide)), apart_of (hi 1) (hi 2) (far 1 2 (by decide))⟩

/-- a real form that is 0 at the functions of the two sides and of the two rows at a cell is a multiple of the evaluation at the cell. HAND PROOF. Subtract the multiple with the same first coefficient. Two neighbouring sides have different directions (`side_nd`), so the other four coefficients are 0. -/
theorem cell_formC (hs : HostC N1 M1 Y C₁ C) (t : ZMod (nn N1 Y)) (r : ZMod (mm M1)) (D : Fin 5 → ℝ) (h : ∀ i, T (pt (col N1 Y t.val)) (pt (r.val : ℝ)) (cf hs i) = 0 → D ⬝ᵥ cf hs i = 0) (x : Fin 5 → ℝ) :
    D ⬝ᵥ x = D 0 * T (pt (col N1 Y t.val)) (pt (r.val : ℝ)) x := by
  have hn : 3 ≤ nn N1 Y := by simp only [nn]; omega
  have hm : 3 ≤ mm M1 := by simp only [mm]; omega
  have key : ∀ i, T (pt (col N1 Y t.val)) (pt (r.val : ℝ)) (cf hs i) = 0 → (D 1 - D 0 * col N1 Y t.val) * cf hs i 1 + (D 2 - D 0 * col N1 Y t.val ^ 2) * cf hs i 2 + (D 3 - D 0 * (r.val : ℝ)) * cf hs i 3 + (D 4 - D 0 * (r.val : ℝ) ^ 2) * cf hs i 4 = 0 := by
    intro i hi
    have a := h i hi
    simp only [dotProduct, Fin.sum_univ_five] at a
    simp only [T, pt] at hi
    linear_combination a - D 0 * hi
  have cv : ∀ i : ZMod (nn N1 Y), cf hs (.inl i) = ![side (nn N1 Y) (col N1 Y) i.val 0, side (nn N1 Y) (col N1 Y) i.val 1, side (nn N1 Y) (col N1 Y) i.val 2, 0, 0] := fun _ => rfl
  have cu : ∀ j : ZMod (mm M1), cf hs (.inr (.inl j)) = ![side (mm M1) row j.val 0, 0, 0, side (mm M1) row j.val 1, side (mm M1) row j.val 2] := fun _ => rfl
  have a1 := key (.inl (t - 1 : ZMod (nn N1 Y))) ((tabV hs (t - 1) t _).2.2 (Or.inr (by ring)))
  have a2 := key (.inl t) ((tabV hs t t _).2.2 (Or.inl rfl))
  have b1 := key (.inr (.inl (r - 1 : ZMod (mm M1)))) ((tabU hs (r - 1) r _).2.2 (Or.inr (by ring)))
  have b2 := key (.inr (.inl r)) ((tabU hs r r _).2.2 (Or.inl rfl))
  have dA := side_nd (inc_c hs) hn t
  have dB := side_nd (inc_r (M1 := M1)) hm r
  rw [cv] at a1 a2
  rw [cu] at b1 b2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero, zero_add] at a1 a2 b1 b2
  have e1 : D 1 - D 0 * col N1 Y t.val = 0 := (mul_eq_zero.1 (show _ * _ = (0 : ℝ) by linear_combination side (nn N1 Y) (col N1 Y) t.val 2 * a1 - side (nn N1 Y) (col N1 Y) (t - 1).val 2 * a2)).resolve_right dA
  have e2 : D 2 - D 0 * col N1 Y t.val ^ 2 = 0 := (mul_eq_zero.1 (show _ * _ = (0 : ℝ) by linear_combination -side (nn N1 Y) (col N1 Y) t.val 1 * a1 + side (nn N1 Y) (col N1 Y) (t - 1).val 1 * a2)).resolve_right dA
  have e3 : D 3 - D 0 * (r.val : ℝ) = 0 := (mul_eq_zero.1 (show _ * _ = (0 : ℝ) by linear_combination side (mm M1) row r.val 2 * b1 - side (mm M1) row (r - 1).val 2 * b2)).resolve_right dB
  have e4 : D 4 - D 0 * (r.val : ℝ) ^ 2 = 0 := (mul_eq_zero.1 (show _ * _ = (0 : ℝ) by linear_combination -side (mm M1) row r.val 1 * b1 + side (mm M1) row (r - 1).val 1 * b2)).resolve_right dB
  simp only [dotProduct, Fin.sum_univ_five, T, pt]
  linear_combination x 1 * e1 + x 2 * e2 + x 3 * e3 + x 4 * e4

/-! ## 5. Each class has an adapted realization -/

/-- THE LIFTED TABLE. An A-realization X0 of P(C) gives vectors W and forms FA over A with exactly the real functions and evaluations as residues and with all zeros of the table.
HAND PROOF. W i is a positive real multiple of Q X0 i. The form of the facet of an open cell gives a form that is 0 at the W of this facet. Its residue is d times the evaluation at the cell by `cell_formC`, with d > 0. Divide by d. -/
theorem liftC (hs : HostC N1 M1 Y C₁ C) {p : Name (nn N1 Y) (mm M1) C → Fin 4 → ℝ} (hp : IsP (nn N1 Y) (mm M1) (col N1 Y) row C p)
    {P Q : Matrix (Fin 5) (Fin 5) ℝ} (PQ' : P * Q = 1) (QP' : Q * P = 1) (hP : ∀ i, ∃ k : ℝ, 0 < k ∧ P *ᵥ cf hs i = k • hz (p i)) {L : Loc A} {X0 : Name (nn N1 Y) (mm M1) C → Fin 5 → A} (h : AReal L p X0) :
    ∃ (W : Name (nn N1 Y) (mm M1) C → Fin 5 → A) (k : Name (nn N1 Y) (mm M1) C → ℝ) (FA : ZMod (nn N1 Y) → ZMod (mm M1) → Fin 5 → A),
      (∀ v, 0 < k v ∧ W v = algebraMap ℝ A (k v) • (Q.map (algebraMap ℝ A) *ᵥ X0 v)) ∧ (∀ v, L.pv (W v) = cf hs v) ∧
      (∀ t r, okC N1 M1 Y C t r → ∀ x, T (pt (col N1 Y t.val)) (pt (r.val : ℝ)) x = L.pv (FA t r) ⬝ᵥ x) ∧
      ∀ t r, okC N1 M1 Y C t r → ∀ v, T (pt (col N1 Y t.val)) (pt (r.val : ℝ)) (cf hs v) = 0 → FA t r ⬝ᵥ W v = 0 := by
  classical
  choose ρ r0 hρ using hP
  have qz : ∀ v, Q *ᵥ hz (p v) = (ρ v)⁻¹ • cf hs v := fun v => by
    have := congrArg (fun x => Q *ᵥ x) (hρ v)
    simp only [Matrix.mulVec_mulVec, QP', Matrix.one_mulVec, Matrix.mulVec_smul] at this
    rw [this, smul_smul, inv_mul_cancel₀ (r0 v).ne', one_smul]
  choose σ hσ eσ using h.res
  let W : Name (nn N1 Y) (mm M1) C → Fin 5 → A := fun v => algebraMap ℝ A (ρ v * (σ v)⁻¹) • (Q.map (algebraMap ℝ A) *ᵥ X0 v)
  have W0 : ∀ v, L.pv (W v) = cf hs v := by
    intro v
    show L.pv (algebraMap ℝ A _ • _) = _
    rw [pv_smulR, pv_mulVec, eσ, Matrix.mulVec_smul, qz, smul_smul, smul_smul]
    have a := (r0 v).ne'; have b := (hσ v).ne'
    rw [show ρ v * (σ v)⁻¹ * σ v * (ρ v)⁻¹ = 1 by field_simp, one_smul]
  have form : ∀ t r, okC N1 M1 Y C t r → ∃ β : Fin 5 → A, (∀ x, T (pt (col N1 Y t.val)) (pt (r.val : ℝ)) x = L.pv β ⬝ᵥ x) ∧ ∀ v, T (pt (col N1 Y t.val)) (pt (r.val : ℝ)) (cf hs v) = 0 → β ⬝ᵥ W v = 0 := by
    intro t r o
    obtain ⟨α, h1, h2, h3⟩ := h.fac _ (hp.facet t.val (ZMod.val_lt t) r.val (ZMod.val_lt r) o)
    have h2 : ∀ v, L.pv α ⬝ᵥ hz (p v) = 0 ↔ T (pt (col N1 Y t.val)) (pt (r.val : ℝ)) (cf hs v) = 0 := fun v => by rw [← fun_T hs]; exact h2 v
    have h3 : ∀ v, T (pt (col N1 Y t.val)) (pt (r.val : ℝ)) (cf hs v) = 0 → α ⬝ᵥ X0 v = 0 := fun v hv => h3 v (by rw [← fun_T hs] at hv; exact hv)
    let β0 : Fin 5 → A := α ᵥ* P.map (algebraMap ℝ A)
    have b1 : ∀ v, L.pv β0 ⬝ᵥ cf hs v = ρ v * (L.pv α ⬝ᵥ hz (p v)) := by
      intro v
      rw [PT4.LocSch.pv_vecMul, ← Matrix.dotProduct_mulVec, hρ, dotProduct_smul, smul_eq_mul]
    have z : ∀ v, L.pv β0 ⬝ᵥ cf hs v = 0 ↔ T (pt (col N1 Y t.val)) (pt (r.val : ℝ)) (cf hs v) = 0 := fun v => by
      rw [b1, mul_eq_zero, or_iff_right (r0 v).ne']; exact h2 v
    have cc := cell_formC hs t r (L.pv β0) (fun v hv => (z v).2 hv)
    have hn : 4 ≤ nn N1 Y := by simp only [nn]; omega
    have d0 : 0 < L.pv β0 0 := by
      have tv := tabV hs (t + 1) t (r.val : ℝ)
      have ne : T (pt (col N1 Y t.val)) (pt (r.val : ℝ)) (cf hs (.inl (t + 1 : ZMod (nn N1 Y)))) ≠ 0 := fun e => by
        rcases tv.2.1 e with k | k
        · exact nz1 hn (by linear_combination -k)
        · exact nz2 hn (by linear_combination -k)
      have p1 : 0 ≤ L.pv β0 ⬝ᵥ cf hs (.inl (t + 1 : ZMod (nn N1 Y))) := by rw [b1]; exact mul_nonneg (r0 _).le (h1 _)
      have p2 : L.pv β0 ⬝ᵥ cf hs (.inl (t + 1 : ZMod (nn N1 Y))) ≠ 0 := fun e => ne ((z _).1 e)
      rw [cc] at p1 p2
      by_contra c
      exact p2 (le_antisymm (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 c) tv.1) p1)
    refine ⟨algebraMap ℝ A (L.pv β0 0)⁻¹ • β0, fun x => ?_, fun v hv => ?_⟩
    · rw [pv_smulR, smul_dotProduct, cc, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ d0.ne', one_mul]
    · show _ ⬝ᵥ (algebraMap ℝ A _ • _) = 0
      rw [smul_dotProduct, dotProduct_smul]
      have e : β0 ⬝ᵥ (Q.map (algebraMap ℝ A) *ᵥ X0 v) = α ⬝ᵥ X0 v := by
        show (α ᵥ* _) ⬝ᵥ _ = _
        rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, ← Matrix.map_mul, PQ', Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mulVec]
      rw [e, h3 v hv, smul_zero, smul_zero]
  choose! FA h1 h2 using form
  exact ⟨W, fun v => ρ v * (σ v)⁻¹, FA, fun v => ⟨mul_pos (r0 v) (inv_pos.2 (hσ v)), rfl⟩, W0, h1, h2⟩

/-- a list of integer cells in the rim of a cap in C gives a cap over A. HAND PROOF. The rim cells are open by (G1), and the coefficient λ of the residue is > 0. -/
theorem capA_C (hs : HostC N1 M1 Y C₁ C) {L : Loc A} {a : ZMod (nn N1 Y) → A × A} {b : ZMod (mm M1) → A × A} {Y' : Name (nn N1 Y) (mm M1) C → Fin 5 → A} (hY : ∀ v, L.pv (Y' v) = cf hs v)
    (hv : ∀ t r, okC N1 M1 Y C t r → ∀ v, T (pt (col N1 Y t.val)) (pt (r.val : ℝ)) (cf hs v) = 0 → tP (a t) (b r) ⬝ᵥ Y' v = 0) {ι : ℤ → ZMod (nn N1 Y)} (ic : ∀ k : ℤ, 0 ≤ k → k ≤ N1 + 100 → col N1 Y (ι k).val = k) {R : List (ℤ × ℤ)}
    (hR : ∀ a b : ℤ, (a, b) ∈ R → 0 ≤ a ∧ a ≤ N1 + 100 ∧ 0 ≤ b ∧ b ≤ M1 + 100) (h : RimC C R) :
    CapA L (fun k => (a (ι k)).1) (fun k => (a (ι k)).2) (fun k => (b (puIota' M1 k)).1) (fun k => (b (puIota' M1 k)).2) R := by
  obtain ⟨w, hw, hc⟩ := h
  refine ⟨(Y' (.inr (.inr ⟨w, hw⟩)) 0, Y' (.inr (.inr ⟨w, hw⟩)) 1, Y' (.inr (.inr ⟨w, hw⟩)) 2), (0, Y' (.inr (.inr ⟨w, hw⟩)) 3, Y' (.inr (.inr ⟨w, hw⟩)) 4), fun q hq => ?_, fun hz => ?_⟩
  · obtain ⟨a0, a1, b0, b1⟩ := hR q.1 q.2 hq
    have z : w.F (col N1 Y (ι q.1).val) ((puIota' M1 q.2).val : ℝ) = 0 := by rw [ic _ a0 a1, puIota'Val b0 b1]; exact hc q hq
    have o : okC N1 M1 Y C (ι q.1) (puIota' M1 q.2) := hs.g1.2.2 w hw _ (ZMod.val_lt _) _ (ZMod.val_lt _) z
    have := hv _ _ o (.inr (.inr ⟨w, hw⟩)) (by show T _ _ w.vec = 0; rw [T_vec]; exact z)
    rw [tP_dot] at this
    simp only [afA]
    linear_combination this
  · have e : L.π (Y' (.inr (.inr ⟨w, hw⟩)) 2) = w.la := congrFun (hY (.inr (.inr ⟨w, hw⟩))) 2
    exact (hs.caps w hw).1.1.ne' (e.symm.trans hz.2.1)

/-- PLANAR DATA FOR EACH A-REALIZATION. HAND PROOF. (3) of the heading: `liftC`, `redA`, `integer_pointsA`, and the inverse of the affine map of `aff_solveA`. -/
theorem planar_dataC (hs : HostC N1 M1 Y C₁ C) {p : Name (nn N1 Y) (mm M1) C → Fin 4 → ℝ} (hp : IsP (nn N1 Y) (mm M1) (col N1 Y) row C p)
    {P Q : Matrix (Fin 5) (Fin 5) ℝ} (PQ' : P * Q = 1) (QP' : Q * P = 1) (hP : ∀ i, ∃ k : ℝ, 0 < k ∧ P *ᵥ cf hs i = k • hz (p i)) {L : Loc A} {X0 : Name (nn N1 Y) (mm M1) C → Fin 5 → A} (h : AReal L p X0) :
    ∃ (a : ZMod (nn N1 Y) → A × A) (Y' : Name (nn N1 Y) (mm M1) C → Fin 5 → A), (∀ t, L.π (a t).1 = col N1 Y t.val) ∧ (∀ t, L.π (a t).2 = col N1 Y t.val ^ 2) ∧ (∀ t, ∀ k : ℕ, col N1 Y t.val = k → a t = ptA (k : A)) ∧
      (∀ v, L.pv (Y' v) = cf hs v) ∧ (∀ t r v, okC N1 M1 Y C t r → T (pt (col N1 Y t.val)) (pt (r.val : ℝ)) (cf hs v) = 0 → tP (a t) (ptA (r.val : A)) ⬝ᵥ Y' v = 0) ∧
      Eqv L (fun v => P.map (algebraMap ℝ A) *ᵥ Y' v) X0 := by
  have hn : 4 ≤ nn N1 Y := by simp only [nn]; omega
  have hm : 4 ≤ mm M1 := by simp only [mm]; omega
  obtain ⟨W, k, FA, hW, W0, F0, Fz⟩ := liftC hs hp PQ' QP' hP h
  have S : SideA L (fun t : ZMod (nn N1 Y) => cf hs (.inl t)) (fun r : ZMod (mm M1) => cf hs (.inr (.inl r))) (fun c : {w // w ∈ C} => cf hs (.inr (.inr c)))
      (fun t r => TL (pt (col N1 Y t.val)) (pt (r.val : ℝ))) (okC N1 M1 Y C) (rimK N1 M1 Y C) (fun t => W (.inl t)) (fun r => W (.inr (.inl r))) (fun c => W (.inr (.inr c))) FA :=
    { rv := fun i => W0 _
      ru := fun j => W0 _
      rw := fun c => W0 _
      rF := fun t r o x => F0 t r o x
      zv := fun t r o i hi => Fz t r o (.inl i) ((tabV hs i t _).2.2 hi)
      zu := fun t r o j hj => Fz t r o (.inr (.inl j)) ((tabU hs j r _).2.2 hj)
      zw := fun t r o c hc => Fz t r o (.inr (.inr c)) (((sideC hs).fw t r o c).2.2 hc) }
  obtain ⟨M, a, b, Mr, ar, br, hF⟩ := redA hn hm (sideC hs) (sideC' hs) S (p := fun t => pt (col N1 Y t.val)) (q := fun r => pt (r.val : ℝ)) (fun t r x => rfl)
    (fun i => ⟨rfl, rfl⟩) (fun j => ⟨rfl, rfl⟩) (fun i => side_two _) (fun j => side_two _)
    (i0 := ((nn N1 Y - 1 : ℕ) : ZMod (nn N1 Y))) (j0 := ((mm M1 - 1 : ℕ) : ZMod (mm M1)))
    (fun i k hi hk hik => side_np (inc_c hs) (by omega) i k hi hk hik) (fun i k hi hk hik => side_np (inc_r (M1 := M1)) (by omega) i k hi hk hik)
    (fun t => side_nd (inc_c hs) (by omega) t) (fun t => side_nd (inc_r (M1 := M1)) (by omega) t)
  let Y1 : Name (nn N1 Y) (mm M1) C → Fin 5 → A := fun v => M *ᵥ W v
  have Y1r : ∀ v, L.pv (Y1 v) = cf hs v := fun v => by
    show L.pv (M *ᵥ W v) = _
    rw [pv_mulVecA, Mr, Matrix.one_mulVec, W0]
  have Y1z : ∀ t r, okC N1 M1 Y C t r → ∀ v, T (pt (col N1 Y t.val)) (pt (r.val : ℝ)) (cf hs v) = 0 → tP (a t) (b r) ⬝ᵥ Y1 v = 0 := by
    intro t r o v hv
    obtain ⟨c, c1, e⟩ := hF t r o
    have z := Fz t r o v hv
    rw [e, smul_dotProduct, ← Matrix.dotProduct_mulVec, smul_eq_mul] at z
    exact (L.unit (by rw [c1]; exact one_ne_zero)).mul_right_eq_zero.1 z
  -- the integer columns
  have ex : ∀ k : ℤ, ∃ t : ℕ, t < nn N1 Y ∧ (0 ≤ k → k ≤ N1 + 100 → col N1 Y t = k) := fun k => by
    by_cases hk : 0 ≤ k ∧ k ≤ N1 + 100
    · obtain ⟨t, ht, e⟩ := col_surj hs.hY (x := (k : ℝ)) (Or.inr ⟨k.toNat, by omega, by
        have := Int.toNat_of_nonneg hk.1
        exact_mod_cast this.symm⟩)
      exact ⟨t, ht, fun _ _ => e⟩
    · exact ⟨0, by omega, fun a b => absurd ⟨a, b⟩ hk⟩
  choose id hid ide using ex
  let ι : ℤ → ZMod (nn N1 Y) := fun k => ((id k : ℕ) : ZMod (nn N1 Y))
  have ic : ∀ k : ℤ, 0 ≤ k → k ≤ N1 + 100 → col N1 Y (ι k).val = k := fun k h0 h1 => by
    show col N1 Y ((id k : ℕ) : ZMod (nn N1 Y)).val = k
    rw [PT4.Arith.vt (hid k)]; exact ide k h0 h1
  have cp : ∀ {R : List (ℤ × ℤ)}, (∀ a b : ℤ, (a, b) ∈ R → 0 ≤ a ∧ a ≤ N1 + 100 ∧ 0 ≤ b ∧ b ≤ M1 + 100) → RimC C R →
      CapA L (fun k => (a (ι k)).1) (fun k => (a (ι k)).2) (fun k => (b (puIota' M1 k)).1) (fun k => (b (puIota' M1 k)).2) R := fun hR hr => capA_C hs Y1r Y1z ic hR hr
  obtain ⟨⟨px, py, ux, uy, wx, wy, r1, eA⟩, ⟨qx, qy, ux', uy', wx', wy', r2, eB⟩⟩ := integer_pointsA (L := L) (N := (N1 : ℤ) + 100) (M := (M1 : ℤ) + 100) (by omega) (by omega)
    (X := fun k => (a (ι k)).1) (Y := fun k => (a (ι k)).2) (X' := fun k => (b (puIota' M1 k)).1) (Y' := fun k => (b (puIota' M1 k)).2)
    (fun k k0 k1 => by
      have e := ar (ι k)
      rw [ic k k0 k1] at e
      exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)
    (fun k k0 k1 => by
      have e := br (puIota' M1 k)
      rw [puIota'Val k0 k1] at e
      exact ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩)
    (fun i h1 h2 => by
      obtain ⟨j, j1, j2, hr⟩ := hs.capD i h1 h2
      exact ⟨j, j1, j2, cp (fun a b hab => by simp only [Int.rimD, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun i h1 h2 => by
      obtain ⟨j, j1, j2, hr⟩ := hs.capX i h1 h2
      exact ⟨j, j1, j2, cp (fun a b hab => by simp only [Int.rimX, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun j h1 h2 => by
      obtain ⟨i, i1, i2, hr⟩ := hs.capD' j h1 h2
      exact ⟨i, i1, i2, cp (fun a b hab => by simp only [Int.rimD', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun j h1 h2 => by
      obtain ⟨i, i1, i2, hr⟩ := hs.capX' j h1 h2
      exact ⟨i, i1, i2, cp (fun a b hab => by simp only [Int.rimX', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (c := (N1 : ℤ) + 40) (d := (N1 : ℤ) + 48) (c' := (M1 : ℤ) + 45) (c1 := (N1 : ℤ) + 47) (c1' := (M1 : ℤ) + 56)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (cp (fun a b hab => by simp only [Int.rimL1, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hs.capL1)
    (cp (fun a b hab => by simp only [Int.rimL2, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hs.capL2)
    (cp (fun a b hab => by simp only [Int.rimL3, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hs.capL3)
  choose a' ha' ra' ua' using fun t => aff_solveA r1 (a t)
  choose b' hb' rb' ub' using fun r => aff_solveA r2 (b r)
  have bE : ∀ r : ZMod (mm M1), b' r = ptA (r.val : A) := by
    intro r
    have lt := ZMod.val_lt r
    have e := eB (r.val : ℤ) (by positivity) (by simp only [mm] at lt; omega)
    have er : puIota' M1 (r.val : ℤ) = r := by
      show (((r.val : ℤ).toNat : ℕ) : ZMod (mm M1)) = r
      rw [Int.toNat_natCast]; exact ZMod.natCast_zmod_val r
    simp only [ParA, er, Int.cast_natCast] at e
    exact ub' r (ptA (r.val : A)) e.1 e.2
  have aE : ∀ t, ∀ k : ℕ, col N1 Y t.val = k → a' t = ptA (k : A) := by
    intro t k hk
    have k1 : k ≤ N1 + 100 := by
      rcases col_mem hs.hY (ZMod.val_lt t) with hX | ⟨k', hk', e'⟩
      · exact absurd hk (fun e => (hs.hY _ hX).2.2 k (by exact_mod_cast e))
      · rw [hk] at e'; have : k = k' := by exact_mod_cast e'
        omega
    have et : ι (k : ℤ) = t := by
      have q := ic (k : ℤ) (by positivity) (by exact_mod_cast k1)
      refine ZMod.val_injective _ (col_inj hs (ZMod.val_lt _) (ZMod.val_lt t) ?_)
      rw [q, hk]; simp
    have e := eA (k : ℤ) (by positivity) (by exact_mod_cast k1)
    simp only [ParA, et, Int.cast_natCast] at e
    exact ua' t (ptA (k : A)) e.1 e.2
  let H := Hm px py ux uy wx wy qx qy ux' uy' wx' wy'
  have Hr : H.map L.π = 1 := Hm_res r1 r2
  refine ⟨a', fun v => H *ᵥ Y1 v, fun t => ?_, fun t => ?_, aE, fun v => ?_, fun t r v o hv => ?_, ?_⟩
  · rw [(ra' t).1]; exact congrArg Prod.fst (ar t)
  · rw [(ra' t).2]; exact congrArg Prod.snd (ar t)
  · rw [pv_mulVecA, Hr, Matrix.one_mulVec, Y1r]
  · rw [← bE, Hm_dot (ha' t) (hb' r)]; exact Y1z t r o v hv
  · let P1 := P.map (algebraMap ℝ A)
    let Q1 := Q.map (algebraMap ℝ A)
    have PQA : P1 * Q1 = 1 := by show P.map _ * Q.map _ = 1; rw [← Matrix.map_mul, PQ', Matrix.map_one _ (map_zero _) (map_one _)]
    let Nm := P1 * H * M * Q1
    have Nu : IsUnit Nm.det := by
      have h1 : IsUnit H.det := det_unit L _ (by rw [Hr, Matrix.det_one]; exact one_ne_zero)
      have h2 : IsUnit M.det := det_unit L _ (by rw [Mr, Matrix.det_one]; exact one_ne_zero)
      have h3 : P1.det * Q1.det = 1 := by rw [← Matrix.det_mul, PQA, Matrix.det_one]
      have : Nm.det = H.det * M.det := by
        show (P1 * H * M * Q1).det = _
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_mul]; linear_combination (H.det * M.det) * h3
      rw [this]; exact h1.mul h2
    refine ⟨(glm Nm Nu).symm, fun v => algebraMap ℝ A (k v), fun v => ⟨by rw [AlgHom.commutes]; exact (hW v).1, ?_⟩⟩
    rw [LinearEquiv.symm_apply_eq, map_smul, glm_apply]
    show P1 *ᵥ (H *ᵥ (M *ᵥ W v)) = _
    rw [(hW v).2]
    simp only [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    congr 2
    simp only [Nm, Q1, Matrix.mul_assoc]

/-- (3): each A-realization of P(C) is equivalent to vectors adapted to a family with the condition. HAND PROOF. The family is the restriction of the points of `planar_dataC` to Y. -/
theorem ad_of_areal (hs : HostC N1 M1 Y C₁ C) {p : Name (nn N1 Y) (mm M1) C → Fin 4 → ℝ} (hp : IsP (nn N1 Y) (mm M1) (col N1 Y) row C p)
    {L : Loc A} {X : Name (nn N1 Y) (mm M1) C → Fin 5 → A} (hX : AReal L p X) : ∃ α, FamP N1 M1 C₁ L α ∧ ∃ G, Ad hs L α G ∧ Eqv L G X := by
  classical
  have hg : PT4.Arith.Good N1 Y := hs.hY
  obtain ⟨P, Q, PQ', QP', hP⟩ := chart5 hs hp
  obtain ⟨a, Z, a1, a2, a3, z1, z2, eq⟩ := planar_dataC hs hp PQ' QP' hP hX
  have ix : ∀ x : {x // x ∈ Y}, ∃ t, t < nn N1 Y ∧ col N1 Y t = x.1 := fun x => col_surj hg (Or.inl x.2)
  choose id id1 id2 using ix
  let α : {x // x ∈ Y} → A × A := fun x => a ((id x : ℕ) : ZMod (nn N1 Y))
  have pts : ∀ t < nn N1 Y, ext α (col N1 Y t) = a ((t : ℕ) : ZMod (nn N1 Y)) := fun t ht => by
    by_cases hY : col N1 Y t ∈ Y
    · rw [ext_mem α ⟨_, hY⟩]
      show a _ = a _
      rw [col_inj hs (id1 _) ht (id2 ⟨_, hY⟩)]
    · rcases col_mem hg ht with h | ⟨k, -, h⟩
      · exact absurd h hY
      · rw [ext_not α hY, a3 _ k (by rw [PT4.Arith.vt ht, h]), h, map_natCast]
  have zz : ∀ t < nn N1 Y, ∀ r < mm M1, ∀ v, Opn (col N1 Y) row C t r → fun_ (nn N1 Y) (mm M1) (col N1 Y) row C v (col N1 Y t) (row r) = 0 → evA (Z v) (ext α (col N1 Y t)) (row r) = 0 := fun t ht r hr v o i => by
    have := z2 _ _ v ((okC_cast ht hr).2 o) (by rw [PT4.Arith.vt ht, PT4.Arith.vr hr]; rw [fun_T hs] at i; exact i)
    rw [PT4.Arith.vr hr] at this
    rw [← tP_ev, pts t ht, row, map_natCast]; exact this
  refine ⟨α, ⟨fun x => ?_, fun w hw => ⟨Z (.inr (.inr ⟨w, hs.sub w hw⟩)), z1 _, ?_⟩⟩, Z, fun i => ⟨z1 _, fun t ht r hr o h => zz t ht r hr i o h⟩, ?_⟩
  · have b1 := a1 ((id x : ℕ) : ZMod (nn N1 Y)); have b2 := a2 ((id x : ℕ) : ZMod (nn N1 Y))
    rw [PT4.Arith.vt (id1 x), id2] at b1 b2
    exact ⟨b1, b2⟩
  · rintro _ ⟨t, ht, rfl⟩ _ ⟨r, hr, rfl⟩ h
    exact zz t ht r hr (.inr (.inr ⟨w, hs.sub w hw⟩)) (hs.g1.2.2 w (hs.sub w hw) t ht r hr h) h
  · exact (Eqv.equivalence L (Name (nn N1 Y) (mm M1) C) 5).trans (eqv_mat L PQ' Z) eq

end

end PT4.LocSys
