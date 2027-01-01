/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GridForms.Model
public import Library.LocalSystems.PrintedCaps
public import Library.LocalSystems.PointsOfClass

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # The proposition on families of points, for the printed set C₀

HAND PROOF. `correspondence_of` proves the proposition for each finite set C of caps with the properties `HostC`. So these properties are to be shown for the union of the printed set C₀ and of C₁.
(G1), (G2), (G3), the rigid caps and the four vertices are in `PrintedCaps.lean`. A cap D'_x is λ (y - x')(y - x'') + (z - j)(z - j - 1)/2 with the columns x', x'' next to x, so its rim cells are in the columns x', x, x''. For each family the function on these three points is a combination of three functions, and `cdom_lift` gives a lift. The rim cells of the other caps are in integer columns, where α_k = (k, k²), so the cap itself, with constant coefficients, is a lift. The caps D, X, D', X' and the three level caps with integer centres are in the set, with the rows q + 15 + 3 (i mod 3) and q + 24 + 3 (i mod 4).
The set `PT4.PapLay.C0`, in which the blocks of the caps D'_x depend on the numbers of the columns, has the same properties. The theorem on isolated zeros uses the polytope of the printed set.

FIDELITY. `local_correspondence` is the printed proposition: `System` is an arithmetic system, `A5` the condition (A5), C is the union of the printed set C₀ (`PT4.PapForm.C0`) and of C₁, and there is no other condition. `exists_polytope` shows that P(C) exists. The families and the classes are those of `LocalCorrespondence.lean`. -/

open PT4.Red PT4.Arith PT4.Cls PT4.LocSch PT4.PapLay

namespace PT4.LocSys

section
variable {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ C : Finset Ell}

/-- the rim cells of a cap D'_x(j) are in the three columns with the numbers u - 1, u, u + 1, for each integer row j. HAND PROOF. For integers r the number (r - j)(r - j - 1) is ≥ 0, so at a zero (y - x')(y - x'') ≤ 0. -/
theorem rim_eC (hg : PT4.Arith.Good N1 Y) {u : ℕ} (h1 : 1 ≤ u) (u1 : u + 1 < nn N1 Y) (j : ℕ) {t r : ℕ} (ht : t < nn N1 Y) (h : (eC (col N1 Y (u - 1)) (col N1 Y u) (col N1 Y (u + 1)) j).F (col N1 Y t) (row r) = 0) :
    t = u - 1 ∨ t = u ∨ t = u + 1 := by
  have m := @col_mono N1 Y hg
  have k1 := sub_pos.2 (m (show u - 1 < u by omega) (by omega))
  have k2 := sub_pos.2 (m (show u < u + 1 by omega) u1)
  simp only [eC, Ell.F] at h
  have K := mul_pos k1 k2
  have ge : (0 : ℝ) ≤ (row r - j) * (row r - j - 1) := by
    simp only [row]
    rcases le_or_gt r j with q | q
    · have : (r : ℝ) ≤ j := by exact_mod_cast q
      nlinarith
    · have : (j : ℝ) + 1 ≤ r := by exact_mod_cast q
      nlinarith
  have e : (col N1 Y t - col N1 Y (u - 1)) * (col N1 Y t - col N1 Y (u + 1)) = -((col N1 Y u - col N1 Y (u - 1)) * (col N1 Y (u + 1) - col N1 Y u)) * (1 / 2 * ((row r - j) * (row r - j - 1))) := by
    field_simp at h; linear_combination h / 256
  have le : (col N1 Y t - col N1 Y (u - 1)) * (col N1 Y t - col N1 Y (u + 1)) ≤ 0 := by rw [e]; nlinarith [mul_nonneg K.le ge]
  by_contra no
  rcases lt_trichotomy t u with q | q | q
  · have a := sub_neg.2 (m (show t < u - 1 by omega) (by omega))
    have a' := sub_neg.2 (m (show t < u + 1 by omega) u1)
    linarith [mul_pos_of_neg_of_neg a a']
  · exact no (Or.inr (Or.inl q))
  · have a := sub_pos.2 (m (show u - 1 < t by omega) ht)
    have a' := sub_pos.2 (m (show u + 1 < t by omega) ht)
    linarith [mul_pos a a']

/-- each family lifts each cap D'_x(j) with an integer row j. HAND PROOF. `cdom_lift` at the three columns of `rim_eC`. -/
theorem lift_eC (hg : PT4.Arith.Good N1 Y) {u : ℕ} (h1 : 1 ≤ u) (u1 : u + 1 < nn N1 Y) (j : ℕ) {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A) (α : {x // x ∈ Y} → A × A) (R : ∀ x, L.π (ext α x).1 = x ∧ L.π (ext α x).2 = x ^ 2) :
    Lifts L (ColS N1 Y) (RowS M1) (ext α) (eC (col N1 Y (u - 1)) (col N1 Y u) (col N1 Y (u + 1)) j) := by
  obtain ⟨E, e1, e2⟩ := cdom_lift L (j : ℝ) (R (col N1 Y (u - 1))) (R (col N1 Y u)) (R (col N1 Y (u + 1))) (col_mono hg (by omega) (by omega)) (col_mono hg (Nat.lt_succ_self _) u1)
  refine ⟨E, e1, ?_⟩
  rintro _ ⟨t, ht, rfl⟩ _ ⟨r, hr, rfl⟩ h
  have h' := h
  rcases rim_eC hg h1 u1 j ht h with q | q | q <;> rw [q] at h' ⊢
  · exact (e2 _).1.trans (by rw [h', map_zero])
  · exact (e2 _).2.1.trans (by rw [h', map_zero])
  · exact (e2 _).2.2.trans (by rw [h', map_zero])

/-- each family lifts each cap of C₀ that is not a D'_x. HAND PROOF. Its rim cells are in integer columns (`rim_int`), so the constant coefficients are a lift. -/
theorem lift_int (hg : PT4.Arith.Good N1 Y) {c : Ix0} (hd : ∀ u s, c ≠ .cdom u s) {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A) (α : {x // x ∈ Y} → A × A) : Lifts L (ColS N1 Y) (RowS M1) (ext α) (cap0 N1 M1 Y c) := by
  refine ⟨fun k => algebraMap ℝ A ((cap0 N1 M1 Y c).vec k), pv_alg L _, ?_⟩
  rintro _ ⟨t, ht, rfl⟩ _ ⟨r, hr, rfl⟩ h
  have nY : col N1 Y t ∉ Y := fun hx => rim_int hg hd hx h
  rw [ext_not α nY, evA_alg, ev_cap, h, map_zero]

open PT4.Red.Int in
/-- THE PROPERTIES `HostC` FOR THE PRINTED SET. HAND PROOF. See the heading. -/
theorem host_printed (hs : System N1 M1 Y C₁) (h5 : A5 N1 M1 Y C₁) (hC : ∀ w, w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁) : HostC N1 M1 Y C₁ C := by
  have hg : PT4.Arith.Good N1 Y := hs.hY
  have mem := PT4.PapForm.mem_C0 (M1 := M1) hg hs.hN
  have inC : ∀ c : Ix0, c.Ok N1 M1 Y.card → PT4.PapForm.capP N1 M1 Y c ∈ C := fun c o => (hC _).2 (Or.inl ((mem _).2 ⟨c, o, rfl⟩))
  exact {
    hY := hg
    caps := p_caps hs hC
    sub := fun w hw => (hC w).2 (Or.inr hw)
    g1 := p_g1 hs hC
    g2 := p_g2 hs hC
    g3 := p_g3 hs hC
    four := fun p hp Z hZ => four_vertices_system hs h5 hC hp hZ
    lift := fun w hw => by
      rcases (hC w).1 hw with h | h
      · right
        intro A _ _ L α R
        obtain ⟨c, o, rfl⟩ := (mem w).1 h
        by_cases hd : ∃ u s, c = .cdom u s
        · obtain ⟨u, s, rfl⟩ := hd
          simp only [Ix0.Ok] at o
          exact lift_eC hg o.1 (by simp only [nn]; omega) _ L α R
        · have hd : ∀ u s, c ≠ .cdom u s := fun u s e => hd ⟨u, s, e⟩
          have e : PT4.PapForm.capP N1 M1 Y c = cap0 N1 M1 Y c := by
            cases c with
            | cdom u s => exact (hd u s rfl).elim
            | _ => rfl
          rw [e]; exact lift_int hg hd L α
      · exact Or.inl h
    capD := fun i h1 h2 => by
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
      have hP := PC_spec N1 M1 n
      obtain ⟨a, ha⟩ : ∃ a, a = PC N1 M1 n + 15 + 3 * (n % 3) := ⟨_, rfl⟩
      refine ⟨a, by omega, by omega, _, inC (.cD n) (by simp only [Ix0.Ok]; omega), ?_⟩
      simp only [rimD, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, PT4.PapForm.capP, cap0, ← ha, eD, Ell.F]
      push_cast
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    capX := fun i h1 h2 => by
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
      have hP := PC_spec N1 M1 n
      obtain ⟨a, ha⟩ : ∃ a, a = PC N1 M1 n + 24 + 3 * (n % 4) := ⟨_, rfl⟩
      refine ⟨a, by omega, by omega, _, inC (.cX n) (by simp only [Ix0.Ok]; omega), ?_⟩
      simp only [rimX, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, PT4.PapForm.capP, cap0, ← ha, eX, Ell.F]
      push_cast
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    capD' := fun i h1 h2 => by
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
      have hP := PR_spec N1 M1 n
      obtain ⟨a, ha⟩ : ∃ a, a = PR N1 M1 n + 15 + 3 * (n % 3) := ⟨_, rfl⟩
      refine ⟨a, by omega, by omega, _, inC (.rD n) (by simp only [Ix0.Ok]; omega), ?_⟩
      simp only [rimD', List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, PT4.PapForm.capP, cap0, ← ha, eD', Ell.F]
      push_cast
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    capX' := fun i h1 h2 => by
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ i)
      have hP := PR_spec N1 M1 n
      obtain ⟨a, ha⟩ : ∃ a, a = PR N1 M1 n + 24 + 3 * (n % 4) := ⟨_, rfl⟩
      refine ⟨a, by omega, by omega, _, inC (.rX n) (by simp only [Ix0.Ok]; omega), ?_⟩
      simp only [rimX', List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, PT4.PapForm.capP, cap0, ← ha, eX', Ell.F]
      push_cast
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    capL1 := by
      refine ⟨_, inC .L1 trivial, ?_⟩
      simp only [rimL1, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, PT4.PapForm.capP, cap0, Ell.F]
      push_cast
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    capL2 := by
      refine ⟨_, inC .L2 trivial, ?_⟩
      simp only [rimL2, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, PT4.PapForm.capP, cap0, Ell.F]
      push_cast
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
    capL3 := by
      refine ⟨_, inC .L3 trivial, ?_⟩
      simp only [rimL3, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, PT4.PapForm.capP, cap0, Ell.F]
      push_cast
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring }

/-- THE POLYTOPE EXISTS: for each arithmetic system with (A5) there is a polytope P(C) for the union C of the printed set C₀ and of C₁. So the lemma `four_vertices_system` and the proposition `local_correspondence` are about at least one polytope.
HAND PROOF. Lemma 8.1 (`PT4.PapForm.lemma_8_1`) with the evaluations at the open cells. Its conditions are (G2), the rigid caps with open rim cells, and that no cap is a multiple of another cap: a multiple of a cap has the same hole cells, and by (G1) the holes are not empty and disjoint. The names and the functions are the same in the two notations. -/
theorem exists_polytope (hs : System N1 M1 Y C₁) (h5 : A5 N1 M1 Y C₁) (hC : ∀ w, w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁) : ∃ p : Name (nn N1 Y) (mm M1) C → Fin 4 → ℝ, IsP (nn N1 Y) (mm M1) (col N1 Y) row C p := by
  have H := host_printed hs h5 hC
  have eC : (C : Set Ell) = PT4.PapForm.C0 N1 M1 Y ∪ (C₁ : Set Ell) := Set.ext hC
  have ve : ∀ y : PT4.PapForm.Nm (nn N1 Y) (mm M1) (C : Set Ell), PT4.PapForm.vec8 (nn N1 Y) (mm M1) (col N1 Y) row (C : Set Ell) y = cf H y := by rintro (t | r | w) <;> rfl
  have g2 := PT4.PapForm.g2 (dat_of hs) hs.A1
  rw [PT4.PapForm.CC, ← eC] at g2
  obtain ⟨p, ⟨h1, ⟨Θ, l, h2⟩, h3⟩, -, -⟩ := PT4.PapForm.lemma_8_1 (n := nn N1 Y) (m := mm M1) (x := col N1 Y) (z := row) (CC := (C : Set Ell)) (by simp only [nn]; omega) (by simp only [mm]; omega)
    (fun a b h h' => col_mono hs.hY h h') (fun a b h _ => row_mono h) C.finite_toSet (fun w hw => (H.caps w hw).1) g2
    (fun w hw w' hw' ne k e => by
      obtain ⟨t, ht, r, hr, neg⟩ := H.g1.1 w hw
      have v : w'.F (col N1 Y t) (row r) = k * w.F (col N1 Y t) (row r) := by
        rw [← ev_cap, ← ev_cap, e]; simp only [ev, Pi.smul_apply, smul_eq_mul]; ring
      have la : w'.la = k * w.la := congrFun e 2
      have k0 : 0 < k := by
        have a := (H.caps w hw).1.1; have b := (H.caps w' hw').1.1
        rw [la] at b; exact (pos_iff_pos_of_mul_pos b).2 a
      exact H.g1.2.1 w hw w' hw' ne t ht r hr ⟨neg, by rw [v]; exact mul_neg_of_pos_of_neg k0 neg⟩)
    {ψ | ∃ t r, t < nn N1 Y ∧ r < mm M1 ∧ Opn (col N1 Y) row C t r ∧ ψ = TL (pt (col N1 Y t)) (pt (row r))}
    (((Set.finite_lt_nat (nn N1 Y)).prod (Set.finite_lt_nat (mm M1))).image (fun q : ℕ × ℕ => TL (pt (col N1 Y q.1)) (pt (row q.2))) |>.subset (by
      rintro ψ ⟨t, r, ht, hr, -, rfl⟩; exact ⟨(t, r), ⟨ht, hr⟩, rfl⟩))
    (fun t r ht hr o => ⟨_, ⟨t, r, ht, hr, fun w hw => not_lt.1 (o w hw), rfl⟩, fun e => by rw [PT4.PapForm.fn_T]; rfl⟩)
    (by
      rintro ψ ⟨t, r, ht, hr, o, rfl⟩ y
      rw [ve]
      show 0 ≤ T _ _ (cf H y)
      exact (fun_nonneg H y ht hr o).trans_eq (fun_T H y _ _))
    (fun w hw e he => by
      obtain ⟨k, hk⟩ := (H.caps w hw).2 e fun t ht r hr z => by
        have := he _ ⟨t, r, ht, hr, H.g1.2.2 w hw t ht r hr z, rfl⟩ (by show T _ _ w.vec = 0; rw [T_vec]; exact z)
        rw [ev_T]; exact this
      refine ⟨k, ev_inj fun y s => ?_⟩
      rw [hk, ← ev_cap]; simp only [ev, Pi.smul_apply, smul_eq_mul]; ring)
  have hΘ : ∀ i : Name (nn N1 Y) (mm M1) C, Θ (cf H i) = l i • ((1 : ℝ), p i) := fun i => by rw [← ve i]; exact (h2 i).2
  refine ⟨p, h1, ⟨Θ, fun i => ⟨cf H i, cf_ev H i, l i, (h2 i).1, hΘ i⟩⟩, fun t ht r hr o => ?_⟩
  have o' : PT4.PapForm.OpenC (col N1 Y) row (C : Set Ell) ((t : ZMod (nn N1 Y))).val ((r : ZMod (mm M1))).val := by
    rw [PT4.Arith.vt ht, PT4.Arith.vr hr]; exact fun w hw => not_lt.2 (o w hw)
  obtain ⟨a, b⟩ := h3 (t : ZMod (nn N1 Y)) (r : ZMod (mm M1)) o'
  have tz : ∀ i : Name (nn N1 Y) (mm M1) C, fun_ (nn N1 Y) (mm M1) (col N1 Y) row C i (col N1 Y t) (row r) = T (pt (col N1 Y ((t : ZMod (nn N1 Y))).val)) (pt (((r : ZMod (mm M1))).val : ℝ)) (cf H i) := fun i => by
    rw [PT4.Arith.vt ht, PT4.Arith.vr hr]; exact fun_T H i _ _
  have e : {i : Name (nn N1 Y) (mm M1) C | fun_ (nn N1 Y) (mm M1) (col N1 Y) row C i (col N1 Y t) (row r) = 0} = {y | PT4.PapForm.Inc8 (col N1 Y) row (C : Set Ell) (t : ZMod (nn N1 Y)) (r : ZMod (mm M1)) y} := Set.ext fun i => by
    have := (a i).2
    rw [PT4.Arith.vt ht, PT4.Arith.vr hr, ve i] at this
    show fun_ _ _ _ _ _ i _ _ = 0 ↔ _
    rw [← cf_ev H]; exact this
  refine ⟨by rw [e]; exact b.1, fun u => ?_, fun Z' hZ' sub => ?_⟩
  · -- the side t + 1 is not 0 at the cell
    have n4 : 4 ≤ nn N1 Y := by simp only [nn]; omega
    have z : fun_ (nn N1 Y) (mm M1) (col N1 Y) row C (.inl ((t : ZMod (nn N1 Y)) + 1 : ZMod (nn N1 Y))) (col N1 Y t) (row r) = 0 := Set.eq_univ_iff_forall.1 u _
    rw [tz] at z
    rcases (tabV H ((t : ZMod (nn N1 Y)) + 1) (t : ZMod (nn N1 Y)) _).2.1 z with k | k
    · exact nz1 n4 (by linear_combination -k)
    · exact nz2 n4 (by linear_combination -k)
  · -- a form of a larger face is a multiple of the evaluation at the cell
    obtain ⟨β, c, -, hz⟩ := hZ'
    let Λ : Module.Dual ℝ (Fin 5 → ℝ) := (β • LinearMap.fst ℝ ℝ (Fin 4 → ℝ) + ∑ k, c k • ((LinearMap.proj k : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) ∘ₗ LinearMap.snd ℝ ℝ (Fin 4 → ℝ))) ∘ₗ Θ.toLinearMap
    have val : ∀ i : Name (nn N1 Y) (mm M1) C, Λ (cf H i) = l i * (β + ∑ k, c k * p i k) := fun i => by
      show (β • LinearMap.fst ℝ ℝ (Fin 4 → ℝ) + ∑ k, c k • ((LinearMap.proj k : (Fin 4 → ℝ) →ₗ[ℝ] ℝ) ∘ₗ LinearMap.snd ℝ ℝ (Fin 4 → ℝ))) (Θ (cf H i)) = _
      rw [hΘ]
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.proj_apply, Prod.smul_mk, Pi.smul_apply, smul_eq_mul]
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ => by ring
    have mem' : ∀ i, i ∈ Z' ↔ Λ (cf H i) = 0 := fun i => by rw [val, mul_eq_zero, or_iff_right (h2 i).1.ne', hz]; rfl
    have F := cell_formC H (t : ZMod (nn N1 Y)) (r : ZMod (mm M1)) (fun j => Λ (Pi.single j 1)) fun i hi => by
      rw [← PT4.LocSch.dual_vec]; exact (mem' i).1 (sub (by show fun_ _ _ _ _ _ i _ _ = 0; rw [tz]; exact hi))
    have F' : ∀ i : Name (nn N1 Y) (mm M1) C, Λ (cf H i) = Λ (Pi.single 0 1) * fun_ (nn N1 Y) (mm M1) (col N1 Y) row C i (col N1 Y t) (row r) := fun i => by rw [PT4.LocSch.dual_vec, F, tz]
    by_cases q : Λ (Pi.single 0 1) = 0
    · exact Or.inr (Set.eq_univ_iff_forall.2 fun i => (mem' i).2 (by rw [F', q, zero_mul]))
    · exact Or.inl (Set.ext fun i => by rw [mem', F', mul_eq_zero, or_iff_right q]; rfl)

/-- a cap with a list of rim cells, in the notation of `Layout` -/
theorem rimC_of {R : List (ℤ × ℤ)} (h : HasRim N1 M1 Y (fam C₁) R) : RimC (CC N1 M1 Y C₁) R := by
  obtain ⟨κ, h⟩ := h
  exact ⟨_, mem_CC.2 ⟨κ, rfl⟩, h⟩

/-- THE PROPERTIES `HostC` FOR THE SET WITH THE BLOCKS BY NUMBERS (`PT4.PapLay.C0`). HAND PROOF. See the heading; the integer caps are those of `layout0`. -/
theorem host_numbers (hs : System N1 M1 Y C₁) (h5 : A5 N1 M1 Y C₁) : HostC N1 M1 Y C₁ (CC N1 M1 Y C₁) := by
  classical
  have hg : PT4.Arith.Good N1 Y := hs.hY
  have La := layout0 (sys0 hs)
  have two : ∀ w, w ∈ CC N1 M1 Y C₁ → w ∈ PT4.PapLay.C0 N1 M1 Y ∨ w ∈ C₁ := fun w hw => Finset.mem_union.1 hw
  exact {
    hY := hg
    caps := fun w hw => (two w hw).elim (rigid0 hs w) fun h => ⟨hs.caps w h, hs.A3 w h⟩
    sub := fun w hw => Finset.mem_union.2 (Or.inr hw)
    g1 := g1 hs
    g2 := g2 hs
    g3 := g3 hs
    four := fun p hp Z hZ => four_vertices_numbers hs h5 hp hZ
    lift := fun w hw => by
      rcases two w hw with h | h
      · right
        intro A _ _ L α R
        obtain ⟨⟨c, o⟩, rfl⟩ := PT4.PapLay.mem_C0.1 h
        by_cases hd : ∃ u s, c = .cdom u s
        · obtain ⟨u, s, rfl⟩ := hd
          simp only [Ix0.Ok] at o
          exact lift_eC hg o.1 (by simp only [nn]; omega) _ L α R
        · exact lift_int hg (fun u s e => hd ⟨u, s, e⟩) L α
      · exact Or.inl h
    capD := fun i h1 h2 => by obtain ⟨j, j1, j2, h⟩ := La.capD i h1 h2; exact ⟨j, j1, j2, rimC_of h⟩
    capX := fun i h1 h2 => by obtain ⟨j, j1, j2, h⟩ := La.capX i h1 h2; exact ⟨j, j1, j2, rimC_of h⟩
    capD' := fun i h1 h2 => by obtain ⟨j, j1, j2, h⟩ := La.capD' i h1 h2; exact ⟨j, j1, j2, rimC_of h⟩
    capX' := fun i h1 h2 => by obtain ⟨j, j1, j2, h⟩ := La.capX' i h1 h2; exact ⟨j, j1, j2, rimC_of h⟩
    capL1 := rimC_of La.capL1
    capL2 := rimC_of La.capL2
    capL3 := rimC_of La.capL3 }

/-- PROPOSITION. Realizations of P(C) over A and families of points, for the printed set C₀ and each arithmetic system with (A5). C is the union of the printed set `PT4.PapForm.C0` and of C₁.
Printed words: "Let an arithmetic system with (A5) be given, and let P(C) be the polytope of Theorem [completion]. The classes of A-realizations of P(C) correspond bijectively and naturally to the families (α_x) for x ∈ Y of points α_x ∈ A² with the residues (x,x²) that satisfy the following condition, where α_k=(k,k²) for the integer columns k:
for each w ∈ C₁ there is a function F_w = f+g ∈ F_A with the residue w and with f(α_x)+g(z)=0 at all rim cells (x,z) of w."
HAND PROOF. `correspondence_of` with `host_printed`. FIDELITY. See the headings here and in `LocalCorrespondence.lean`. The map F goes from the families to the classes; it sends a family to the class of the realization P G for vectors G adapted to it. The set C is a finite set with exactly the elements of C₀ ∪ C₁; `exists_union` shows that it exists, and `exists_polytope` that P(C) exists. -/
theorem local_correspondence (hs : System N1 M1 Y C₁) (h5 : A5 N1 M1 Y C₁) (hC : ∀ w, w ∈ C ↔ w ∈ PT4.PapForm.C0 N1 M1 Y ∨ w ∈ C₁) {p : Name (nn N1 Y) (mm M1) C → Fin 4 → ℝ} (hp : IsP (nn N1 Y) (mm M1) (col N1 Y) row C p) :
    ∃ F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Fam N1 M1 Y C₁ L → Def L p,
      (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (F A L)) ∧
      ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (α : Fam N1 M1 Y C₁ LA),
        F B LB (famMap φ hφ α) = dmap φ hφ p (F A LA α) :=
  correspondence_of (host_printed hs h5 hC) hp

/-- The proposition for the set with the blocks by numbers (`PT4.PapLay.C0`): the classes of A-realizations of the polytope of this set and of C₁ correspond bijectively and naturally to the families of points. The theorem on isolated zeros uses the printed set.
HAND PROOF. `correspondence_of` with `host_numbers`. FIDELITY. This is not the printed proposition: the caps D'_x are at the rows given by the number of the column x. The printed one is `local_correspondence`. -/
theorem local_correspondence_numbers (hs : System N1 M1 Y C₁) (h5 : A5 N1 M1 Y C₁) {p : Name (nn N1 Y) (mm M1) (CC N1 M1 Y C₁) → Fin 4 → ℝ} (hp : IsP (nn N1 Y) (mm M1) (col N1 Y) row (CC N1 M1 Y C₁) p) :
    ∃ F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Fam N1 M1 Y C₁ L → Def L p,
      (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (F A L)) ∧
      ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (α : Fam N1 M1 Y C₁ LA),
        F B LB (famMap φ hφ α) = dmap φ hφ p (F A LA α) :=
  correspondence_of (host_numbers hs h5) hp

end

end PT4.LocSys
