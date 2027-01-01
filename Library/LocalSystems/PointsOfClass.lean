/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalSystems.LocalCorrespondence
public import Library.LocalStructure.Naturality

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # The points of a class, and the proposition

HAND PROOF. The parts (5) and (6) of the proof in `LocalCorrespondence.lean`.

FIDELITY. See `LocalCorrespondence.lean`. The theorem `correspondence_of` is for each finite set C of caps with the properties of `HostC`. The proposition of the print is `local_correspondence` in `SystemCorrespondence.lean`. -/

open scoped Matrix
open Module PT4.Red PT4.Arith PT4.Cls PT4.LocSch PT4.PapLay

namespace PT4.LocSys

variable {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ C : Finset Ell}

section
variable {A : Type} [CommRing A] [Algebra ℝ A]

/-- the translation of the functions by c in the direction x -/
def trs (c : A) : (Fin 5 → A) →ₗ[A] (Fin 5 → A) where
  toFun v := ![v 0 + c * v 1 + c ^ 2 * v 2, v 1 + 2 * c * v 2, v 2, v 3, v 4]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' s v := by ext i; fin_cases i <;> simp <;> ring

/-- the formula of the translation -/
theorem trs_apply (c : A) (v : Fin 5 → A) : trs c v = ![v 0 + c * v 1 + c ^ 2 * v 2, v 1 + 2 * c * v 2, v 2, v 3, v 4] := rfl

/-- the translation by -c is inverse to that by c. HAND PROOF. Expand. -/
theorem trs_neg (c : A) (v : Fin 5 → A) : trs (-c) (trs c v) = v := by
  rw [trs_apply, trs_apply]; ext i; fin_cases i <;> simp <;> ring

/-- the translation by c is inverse to that by -c. HAND PROOF. Expand. -/
theorem trs_neg' (c : A) (v : Fin 5 → A) : trs c (trs (-c) v) = v := by
  rw [trs_apply, trs_apply]; ext i; fin_cases i <;> simp <;> ring

/-- the next column of an integer column k ≥ N₁ is k + 1. HAND PROOF. All numbers of Y are < N₁. -/
theorem next_int (hs : HostC N1 M1 Y C₁ C) {t k : ℕ} (ht : t < nn N1 Y) (h : col N1 Y t = k) (h1 : N1 ≤ k) (h2 : k + 1 ≤ N1 + 100) : t + 1 < nn N1 Y ∧ col N1 Y (t + 1) = ((k + 1 : ℕ) : ℝ) := by
  have hg : PT4.Arith.Good N1 Y := hs.hY
  obtain ⟨s, hs', es⟩ := col_surj hg (x := ((k + 1 : ℕ) : ℝ)) (Or.inr ⟨k + 1, h2, rfl⟩)
  have lt : col N1 Y t < col N1 Y s := by rw [h, es]; push_cast; linarith
  have ts : t < s := by
    by_contra q
    rcases (not_lt.1 q).eq_or_lt with e | e
    · rw [e] at lt; exact lt_irrefl _ lt
    · exact lt_asymm lt (col_mono hg e ht)
  have t1 : t + 1 < nn N1 Y := by omega
  refine ⟨t1, ?_⟩
  have a := col_mono hg (Nat.lt_succ_self t) t1
  have b : col N1 Y (t + 1) ≤ ((k + 1 : ℕ) : ℝ) := by
    rw [← es]
    rcases (Nat.succ_le_of_lt ts).eq_or_lt with e | e
    · rw [← e]
    · exact (col_mono hg e hs').le
  have a : (k : ℝ) < col N1 Y (t + 1) := by rw [← h]; exact a
  rcases col_mem hg t1 with q | ⟨m, -, q⟩
  · have := (hg _ q).2.1
    have : (N1 : ℝ) ≤ k := by exact_mod_cast h1
    linarith
  · rw [q] at a b ⊢
    have a' : k < m := by exact_mod_cast a
    have b' : m ≤ k + 1 := by exact_mod_cast b
    rw [show m = k + 1 by omega]

/-- the constant vector of a pair of integer columns k, k + 1 has the residue of the column side, and it is 0 at all open cells of the side. HAND PROOF. The points of integer columns are (k, k²). -/
theorem int_van (hs : HostC N1 M1 Y C₁ C) {L : Loc A} (α : {x // x ∈ Y} → A × A) {t k : ℕ} (t1 : t + 1 < nn N1 Y) (h : col N1 Y t = k) (h' : col N1 Y (t + 1) = ((k + 1 : ℕ) : ℝ)) :
    L.pv (vvA (k : A)) = cf hs (.inl ⟨t, by omega⟩) ∧ Van hs (ext α) (.inl ⟨t, by omega⟩) (vvA (k : A)) := by
  have nY : ∀ m : ℕ, (m : ℝ) ∉ Y := fun m hm => (hs.hY _ hm).2.2 m (by simp)
  have e : ∀ m : ℕ, ext α (m : ℝ) = ptA (m : A) := fun m => by rw [ext_not α (nY m), map_natCast]
  constructor
  · rw [cf_col]; simp only [t1, ite_true, h, h']
    ext i; fin_cases i <;> simp [Loc.pv, vvA]
  · intro t' _ r _ _ q
    have q : vfun (nn N1 Y) (col N1 Y) t (col N1 Y t') = 0 := q
    simp only [vfun, t1, ite_true, mul_eq_zero, sub_eq_zero] at q
    rcases q with q | q <;> rw [q]
    · rw [h, e]; simp only [evA, vvA, ptA, Matrix.cons_val]; ring
    · rw [h', e]; simp only [evA, vvA, ptA, Matrix.cons_val]; push_cast; ring

/-- the constant vector of a pair of rows has the residue of the row side, and it is 0 at all open cells of the side. HAND PROOF. The function has real coefficients and does not depend on x. -/
theorem row_van (hs : HostC N1 M1 Y C₁ C) {L : Loc A} (α : {x // x ∈ Y} → A × A) {r : ℕ} (r1 : r + 1 < mm M1) :
    L.pv (uuA (r : A)) = cf hs (.inr (.inl ⟨r, by omega⟩)) ∧ Van hs (ext α) (.inr (.inl ⟨r, by omega⟩)) (uuA (r : A)) := by
  have c : cf hs (.inr (.inl ⟨r, by omega⟩)) = ![(r : ℝ) * (r + 1), 0, 0, -((r : ℝ) + (r + 1)), 1] := ev_inj fun y s => by
    rw [cf_ev]; show vfun _ _ _ _ = _
    simp only [vfun, r1, ite_true, ev, Matrix.cons_val, row]; push_cast; ring
  constructor
  · rw [c]; ext i; fin_cases i <;> simp [Loc.pv, uuA]
  · intro t' _ r' _ _ q
    rw [← cf_ev hs, c] at q
    have := congrArg (algebraMap ℝ A) q
    simp only [ev, Matrix.cons_val, map_add, map_mul, map_neg, map_natCast, map_one, map_zero, map_pow] at this
    simp only [evA, uuA, Matrix.cons_val]; linear_combination this

/-- THE POINTS DEPEND ONLY ON THE CLASS: equivalent vectors adapted to α and α' give α = α'. HAND PROOF. (5) of the heading of `LocalCorrespondence.lean`. -/
theorem ad_inj (hs : HostC N1 M1 Y C₁ C) {L : Loc A} {α α' : {x // x ∈ Y} → A × A} (R : ∀ x, L.π (ext α x).1 = x ∧ L.π (ext α x).2 = x ^ 2) (R' : ∀ x, L.π (ext α' x).1 = x ∧ L.π (ext α' x).2 = x ^ 2)
    {G G' : Name (nn N1 Y) (mm M1) C → Fin 5 → A} (h : Ad hs L α G) (h' : Ad hs L α' G') (e : Eqv L G G') : α = α' := by
  have hg : PT4.Arith.Good N1 Y := hs.hY
  obtain ⟨g, u, hu⟩ := e
  -- g maps a vector for α to a unit multiple of the vector for α'
  have key : ∀ i {H H' : Fin 5 → A}, (L.pv H = cf hs i ∧ Van hs (ext α) i H) → (L.pv H' = cf hs i ∧ Van hs (ext α') i H') → ∃ l : A, 0 < L.π l ∧ g H = l • H' := by
    intro i H H' q q'
    obtain ⟨a, a0, ea⟩ := mulN hs R i q.1 (h i).1 q.2 (h i).2
    obtain ⟨b, b0, eb⟩ := mulN hs R' i (h' i).1 q'.1 (h' i).2 q'.2
    refine ⟨a * u i * b, by rw [map_mul, map_mul]; exact mul_pos (mul_pos a0 (hu i).1) b0, ?_⟩
    rw [ea, map_smul, (hu i).2, eb, smul_smul, smul_smul, mul_assoc]
  -- the rows
  have rows : ∀ r : ℕ, r ≤ 3 → ∃ l : A, g (uuA (r : A)) = l • uuA (r : A) := fun r hr => by
    have r1 : r + 1 < mm M1 := by simp only [mm]; omega
    obtain ⟨l, -, el⟩ := key _ (row_van hs (L := L) α r1) (row_van hs (L := L) α' r1)
    exact ⟨l, el⟩
  -- the integer columns N1, N1 + 1, ...
  have cols : ∀ j : ℕ, j ≤ 4 → ∃ t, t < nn N1 Y ∧ col N1 Y t = ((N1 + j : ℕ) : ℝ) := fun j hj => col_surj hg (Or.inr ⟨N1 + j, by omega, rfl⟩)
  have cc : ∀ j : ℕ, j ≤ 3 → ∃ l : A, g (vvA ((N1 + j : ℕ) : A)) = l • vvA ((N1 + j : ℕ) : A) := fun j hj => by
    obtain ⟨t, ht, et⟩ := cols j (by omega)
    obtain ⟨t1, et1⟩ := next_int hs ht et (by omega) (by omega)
    obtain ⟨l, -, el⟩ := key _ (int_van hs (L := L) α t1 et et1) (int_van hs (L := L) α' t1 et et1)
    exact ⟨l, el⟩
  let c : A := (N1 : A)
  let Φ : (Fin 5 → A) →ₗ[A] (Fin 5 → A) := trs c ∘ₗ g.toLinearMap ∘ₗ trs (-c)
  have tu : ∀ (d r : A), trs d (uuA r) = uuA r := fun d r => by rw [trs_apply]; ext i; fin_cases i <;> simp [uuA]
  have tv : ∀ j : ℕ, trs (-c) (vvA (j : A)) = vvA ((N1 + j : ℕ) : A) := fun j => by rw [trs_apply]; ext i; fin_cases i <;> simp [vvA, c] <;> ring
  have U : ∀ r : ℕ, r ≤ 3 → ∃ l : A, Φ (uuA (r : A)) = l • uuA (r : A) := fun r hr => by
    obtain ⟨l, el⟩ := rows r hr
    refine ⟨l, ?_⟩
    show trs c (g (trs (-c) (uuA (r : A)))) = _
    rw [tu, el, map_smul, tu]
  have V : ∀ j : ℕ, j ≤ 3 → ∃ l : A, Φ (vvA (j : A)) = l • vvA (j : A) := fun j hj => by
    obtain ⟨l, el⟩ := cc j hj
    refine ⟨l, ?_⟩
    show trs c (g (trs (-c) (vvA (j : A)))) = _
    rw [tv, el, map_smul, ← tv, trs_neg']
  obtain ⟨l0, U0⟩ := U 0 (by norm_num); obtain ⟨l1, U1⟩ := U 1 (by norm_num); obtain ⟨l2, U2⟩ := U 2 (by norm_num); obtain ⟨l3, U3⟩ := U 3 (by norm_num)
  obtain ⟨k0, W0⟩ := V 0 (by norm_num); obtain ⟨k1, W1⟩ := V 1 (by norm_num); obtain ⟨k2, W2⟩ := V 2 (by norm_num); obtain ⟨k3, W3⟩ := V 3 (by norm_num)
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat] at U0 U1 U2 U3 W0 W1 W2 W3
  obtain ⟨ν, all⟩ := eigA L Φ ![l0, l1, l2, l3] ![k0, k1, k2, k3] U0 U1 U2 U3 W0 W1 W2 W3
  have scal : ∀ c₀ c₁ : A, g ![c₀, c₁, 1, 0, 0] = ν • ![c₀, c₁, 1, 0, 0] := fun c₀ c₁ => by
    have e1 : trs c ![c₀, c₁, 1, 0, 0] = ![c₀ + c * c₁ + c ^ 2, -(-(c₁ + 2 * c)), 1, 0, 0] := by rw [trs_apply]; ext i; fin_cases i <;> simp
    have k := all (c₀ + c * c₁ + c ^ 2) (-(c₁ + 2 * c))
    rw [← e1] at k
    have k' : trs c (g (trs (-c) (trs c ![c₀, c₁, 1, 0, 0]))) = ν • trs c ![c₀, c₁, 1, 0, 0] := k
    rw [trs_neg] at k'
    have := congrArg (trs (-c)) k'
    rwa [trs_neg, map_smul, trs_neg] at this
  -- the lines of two neighbouring columns
  have lines : ∀ t, t + 1 < nn N1 Y → ∃ c₀ c₁ : A, L.π c₁ = -(col N1 Y t + col N1 Y (t + 1)) ∧ (c₀ + c₁ * (ext α (col N1 Y t)).1 + (ext α (col N1 Y t)).2 = 0 ∧ c₀ + c₁ * (ext α (col N1 Y (t + 1))).1 + (ext α (col N1 Y (t + 1))).2 = 0) ∧
      (c₀ + c₁ * (ext α' (col N1 Y t)).1 + (ext α' (col N1 Y t)).2 = 0 ∧ c₀ + c₁ * (ext α' (col N1 Y (t + 1))).1 + (ext α' (col N1 Y (t + 1))).2 = 0) := by
    intro t ht
    have ne := (col_mono hg (Nat.lt_succ_self t) ht).ne
    obtain ⟨c₀, c₁, r0, r1, e0, e1⟩ := line L (R (col N1 Y t)) (R (col N1 Y (t + 1))) ne
    obtain ⟨d₀, d₁, s0, s1, f0, f1⟩ := line L (R' (col N1 Y t)) (R' (col N1 Y (t + 1))) ne
    obtain ⟨l, l0, el⟩ := key _ (line_van hs L ht r0 r1 e0 e1) (line_van hs L ht s0 s1 f0 f1)
    rw [scal] at el
    have a0 := congrFun el 0; have a1 := congrFun el 1; have a2 := congrFun el 2
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val, mul_one] at a0 a1 a2
    rw [a2] at a0 a1
    have ul := L.unit l0.ne'
    have h0 := ul.mul_left_cancel a0
    have h1 := ul.mul_left_cancel a1
    exact ⟨c₀, c₁, r1, ⟨e0, e1⟩, by rw [h0, h1]; exact ⟨f0, f1⟩⟩
  funext x
  obtain ⟨t, ht, et⟩ := col_surj hg (Or.inl x.2)
  have x0 := (hg _ x.2).1
  have x1 := (hg _ x.2).2.1
  obtain ⟨s, hs', es⟩ := col_surj hg (x := ((0 : ℕ) : ℝ)) (Or.inr ⟨0, by omega, rfl⟩)
  obtain ⟨m, hm, em⟩ := cols 0 (by omega)
  have lt_of : ∀ {a b : ℕ}, a < nn N1 Y → b < nn N1 Y → col N1 Y a < col N1 Y b → a < b := fun {a b} ha hb q => by
    by_contra k
    rcases (not_lt.1 k).eq_or_lt with e | e
    · rw [e] at q; exact lt_irrefl _ q
    · exact lt_asymm q (col_mono hg e ha)
  have st := lt_of hs' ht (by rw [es, et]; exact_mod_cast x0)
  have tm := lt_of ht hm (by rw [et, em]; simpa using x1)
  obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  obtain ⟨c₀, c₁, r1, ⟨-, a1⟩, ⟨-, a2⟩⟩ := lines t' ht
  obtain ⟨d₀, d₁, s1, ⟨b1, -⟩, ⟨b2, -⟩⟩ := lines (t' + 1) (by omega)
  rw [et, ext_mem] at a1 a2 b1 b2
  have un : IsUnit (c₁ - d₁) := L.unit (by
    rw [map_sub, r1, s1]
    have := col_mono hg (show t' < t' + 1 + 1 by omega) (by omega)
    intro q; linarith)
  have p1 : (α x).1 = (α' x).1 := un.mul_left_cancel (by linear_combination a1 - a2 - b1 + b2)
  exact Prod.ext p1 (by linear_combination a1 - a2 - c₁ * p1)

end

/-! ## Naturality and the proposition -/

section
variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] {LA : Loc A} {LB : Loc B}

/-- a homomorphism commutes with the evaluation of functions. HAND PROOF. Expand. -/
theorem evA_map (φ : A →ₐ[ℝ] B) (H : Fin 5 → A) (a : A × A) (z : ℝ) : evA (fun k => φ (H k)) (φ a.1, φ a.2) z = φ (evA H a z) := by
  simp only [evA, map_add, map_mul, map_pow, AlgHom.commutes]

/-- the image of a family -/
def fmap (φ : A →ₐ[ℝ] B) (α : {x // x ∈ Y} → A × A) (x : {x // x ∈ Y}) : B × B := (φ (α x).1, φ (α x).2)

/-- the image of the extended family is the extension of the image. HAND PROOF. Outside Y the points are real. -/
theorem ext_map (φ : A →ₐ[ℝ] B) (α : {x // x ∈ Y} → A × A) (x : ℝ) : ext (fmap φ α) x = (φ (ext α x).1, φ (ext α x).2) := by
  by_cases h : x ∈ Y
  · rw [ext_mem (fmap φ α) ⟨x, h⟩, ext_mem α ⟨x, h⟩]; rfl
  · rw [ext_not _ h, ext_not _ h]; simp [ptA]

/-- the image of a family with the condition has the condition. HAND PROOF. Apply the homomorphism to the lifts. -/
theorem famP_map (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) {α : {x // x ∈ Y} → A × A} (h : FamP N1 M1 C₁ LA α) : FamP N1 M1 C₁ LB (fmap φ α) := by
  refine ⟨fun x => ⟨(hφ _).trans (h.1 x).1, (hφ _).trans (h.1 x).2⟩, fun w hw => ?_⟩
  obtain ⟨F, f1, f2⟩ := h.2 w hw
  exact ⟨fun k => φ (F k), by rw [pv_map φ hφ, f1], fun x hx z hz q => by rw [ext_map, evA_map, f2 x hx z hz q, map_zero]⟩

/-- the map of the families for a homomorphism -/
def famMap (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (α : Fam N1 M1 Y C₁ LA) : Fam N1 M1 Y C₁ LB := ⟨fmap φ α.1, famP_map φ hφ α.2⟩

/-- the image of adapted vectors is adapted to the image of the family. HAND PROOF. The homomorphism preserves the residues and the zeros. -/
theorem ad_map (hs : HostC N1 M1 Y C₁ C) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) {α : {x // x ∈ Y} → A × A} {G : Name (nn N1 Y) (mm M1) C → Fin 5 → A} (h : Ad hs LA α G) :
    Ad hs LB (fmap φ α) fun i k => φ (G i k) :=
  fun i => ⟨by rw [pv_map φ hφ, (h i).1], fun t ht r hr o q => by rw [ext_map, evA_map, (h i).2 t ht r hr o q, map_zero]⟩

end

/-- PROPOSITION, for a set C of caps with the properties of `HostC`. The classes of A-realizations of P(C) correspond bijectively and naturally to the families (α_x) for x ∈ Y of points α_x ∈ A² with the residues (x, x²) such that each cap in C₁ can be lifted.
HAND PROOF. See the heading of `LocalCorrespondence.lean`. FIDELITY. See there. The map F goes from the families to the classes; it sends a family to the class of the realization P G for vectors G adapted to it. -/
theorem correspondence_of (hs : HostC N1 M1 Y C₁ C) {p : Name (nn N1 Y) (mm M1) C → Fin 4 → ℝ} (hp : IsP (nn N1 Y) (mm M1) (col N1 Y) row C p) :
    ∃ F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Fam N1 M1 Y C₁ L → Def L p,
      (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (F A L)) ∧
      ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (α : Fam N1 M1 Y C₁ LA),
        F B LB (famMap φ hφ α) = dmap φ hφ p (F A LA α) := by
  classical
  obtain ⟨P, Q, PQ', QP', hP⟩ := chart5 hs hp
  have ex : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A) (α : Fam N1 M1 Y C₁ L), ∃ G, Ad hs L α.1 G := fun A _ _ L α => exists_ad hs L α.2
  choose G hG using ex
  have R : ∀ {A : Type} [CommRing A] [Algebra ℝ A] {L : Loc A} (α : Fam N1 M1 Y C₁ L) (x : ℝ), L.π (ext α.1 x).1 = x ∧ L.π (ext α.1 x).2 = x ^ 2 := fun α => ext_res α.2.1
  -- two systems of vectors of one family
  have uni : ∀ {A : Type} [CommRing A] [Algebra ℝ A] {L : Loc A} (α : Fam N1 M1 Y C₁ L) {G G' : Name (nn N1 Y) (mm M1) C → Fin 5 → A}, Ad hs L α.1 G → Ad hs L α.1 G' →
      Eqv L (fun i => P.map (algebraMap ℝ A) *ᵥ G i) fun i => P.map (algebraMap ℝ A) *ᵥ G' i := fun {A} _ _ {L} α G G' h h' => by
    choose u u0 eu using fun i => mulN hs (R α) i (h i).1 (h' i).1 (h i).2 (h' i).2
    exact ⟨LinearEquiv.refl A _, u, fun i => ⟨u0 i, by
      show P.map (algebraMap ℝ A) *ᵥ G i = u i • (P.map (algebraMap ℝ A) *ᵥ G' i)
      rw [eu i, Matrix.mulVec_smul]⟩⟩
  refine ⟨fun A _ _ L α => Quotient.mk _ ⟨fun i => P.map (algebraMap ℝ A) *ᵥ G A L α i, ad_areal hs hp PQ' hP (R α) (hG A L α)⟩, fun A _ _ L => ⟨fun α α' h => ?_, fun y => ?_⟩, fun A B _ _ _ _ LA LB φ hφ α => ?_⟩
  · have e : Eqv L _ _ := Quotient.exact h
    have E := Eqv.equivalence L (Name (nn N1 Y) (mm M1) C) 5
    exact Subtype.ext (ad_inj hs (R α) (R α') (hG A L α) (hG A L α') (E.trans (eqv_mat L PQ' _) (E.trans e (E.symm (eqv_mat L PQ' _)))))
  · obtain ⟨X, rfl⟩ := Quotient.exists_rep y
    obtain ⟨α, hα, G', ad, e⟩ := ad_of_areal hs hp X.2
    have E := Eqv.equivalence L (Name (nn N1 Y) (mm M1) C) 5
    exact ⟨⟨α, hα⟩, Quotient.sound (show Eqv L _ X.1 from E.trans (uni ⟨α, hα⟩ (hG A L ⟨α, hα⟩) ad) (E.trans (E.symm (eqv_mat L PQ' _)) e))⟩
  · refine Quotient.sound (show Eqv LB _ _ from ?_)
    have := uni (famMap φ hφ α) (hG B LB (famMap φ hφ α)) (ad_map hs φ hφ (hG A LA α))
    have e : (fun i k => φ ((P.map (algebraMap ℝ A) *ᵥ G A LA α i) k)) = fun i => P.map (algebraMap ℝ B) *ᵥ fun k => φ (G A LA α i k) := by
      funext i k; simp [Matrix.mulVec, dotProduct, map_sum, map_mul]
    show Eqv LB _ (fun i k => φ ((P.map (algebraMap ℝ A) *ᵥ G A LA α i) k))
    rw [e]; exact this

end PT4.LocSys
