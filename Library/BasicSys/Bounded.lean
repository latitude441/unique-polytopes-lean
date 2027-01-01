/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.BasicSys.All

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Each bounded basic set is the solution set of a system of elementary steps, by polynomial maps in both directions.
The steps are all sums and square rules that hold on S between names of M. The point y in S goes to the values of the names at y; a solution v is the evaluation at y(v) in S. y_i = (v(1/9 + d X_i) - v(1/9))/d with d = 2^-h.

Notes on the statements. `bounded_sys`: S = Basic E H, bounded in each coordinate; T is any set of coordinates with values in (0,1) on S. S may be empty.

=== STATEMENTS
* fwd, sol_iff, bounded_sys : Statement (1) of the unit. A basic set over Q in R^s (s a finite index set) is the set of all real points where finitely many polynomials with rational coefficients are 0 and finitely many are > 0. An elementary system on n names is a finite list of steps of two kinds: v_a + v_b = v_c + g with g an integer, and square steps (p, j, q): 2 (v_q + 3) = (v_p + 2)^2. A solution gives each name a real value strictly between 0 and 1 so that each step holds. "Good" means: each g is 0 or 1; each square step (p, j, q) also lists a name j, and v_j = 1 - v_p follows from the sums and the bounds 0 < v < 1; and at each solution v_p is within 1/1000 of 2/3. (1) Let S be a bounded basic set over Q, and T a set of coordinates whose values on S are in (0,1). Then there is a good elementary system whose solution set is in bijection with S, by polynomial maps with rational coefficients in both directions; the inverse map is affine: coordinate i is (v_a(i) - v_o)/d with a fixed rational d > 0; and each coordinate in T is itself the value of a name.
-/

/-! # Basic sys: bounded

An extract: this file holds only the declarations that the theorems of this repository use. -/

open MvPolynomial

namespace PT4.Ari

variable {s : Type*}

open scoped Classical

section

variable (S : Set (s → ℝ)) (M : Finset (MvPolynomial s ℚ))

/-- the polynomial of the name number i -/
noncomputable def pn (i : Fin M.card) : MvPolynomial s ℚ := (M.equivFin.symm i).1

theorem pn_mem (i : Fin M.card) : pn M i ∈ M := (M.equivFin.symm i).2

theorem pn_ex {p : MvPolynomial s ℚ} (h : p ∈ M) : ∃ i, pn M i = p := ⟨M.equivFin ⟨p, h⟩, by simp [pn]⟩

/-- the system of all steps that hold on S -/
noncomputable def mk : Sys where
  n := M.card
  lin := ((Finset.univ ×ˢ Finset.univ ×ˢ Finset.univ ×ˢ ({0, 1} : Finset ℤ)).filter fun r : Fin M.card × Fin M.card × Fin M.card × ℤ =>
    ∀ y ∈ S, ev y (pn M r.1) + ev y (pn M r.2.1) = ev y (pn M r.2.2.1) + (r.2.2.2 : ℝ)).toList
  sq := (Finset.univ.filter fun r : Fin M.card × Fin M.card × Fin M.card => SqOn S M (pn M r.1) (pn M r.2.1) (pn M r.2.2)).toList

theorem mem_lin {a b c : Fin M.card} {g : ℤ} : (a, b, c, g) ∈ (mk S M).lin ↔ (g = 0 ∨ g = 1) ∧ ∀ y ∈ S, ev y (pn M a) + ev y (pn M b) = ev y (pn M c) + (g : ℝ) := by
  refine Finset.mem_toList.trans (Finset.mem_filter.trans ?_); simp

theorem mem_sq {p m q : Fin M.card} : (p, m, q) ∈ (mk S M).sq ↔ SqOn S M (pn M p) (pn M m) (pn M q) := by
  refine Finset.mem_toList.trans (Finset.mem_filter.trans ?_); simp

/-- the values of the names as a function on polynomials -/
noncomputable def ex (v : Fin M.card → ℝ) (p : MvPolynomial s ℚ) : ℝ := if h : p ∈ M then v (M.equivFin ⟨p, h⟩) else 0

theorem ex_pn (v : Fin M.card → ℝ) (i : Fin M.card) : ex M v (pn M i) = v i := by
  unfold ex; rw [dite_eq_left (pn_mem M i)]; congr 1; simp [pn]

theorem sol_iff (v : Fin M.card → ℝ) : v ∈ (mk S M).Sol ↔ Resp S M (ex M v) := by
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun p hp => ?_, fun a ha b hb c hc g hg e => ?_, fun p hp m hm q hq e => ?_⟩
    · obtain ⟨i, rfl⟩ := pn_ex M hp; rw [ex_pn]; exact h1 i
    · obtain ⟨i, rfl⟩ := pn_ex M ha; obtain ⟨j, rfl⟩ := pn_ex M hb; obtain ⟨k, rfl⟩ := pn_ex M hc
      rw [ex_pn, ex_pn, ex_pn]; exact h2 (i, j, k, g) ((mem_lin S M).2 ⟨hg, e⟩)
    · obtain ⟨i, rfl⟩ := pn_ex M hp; obtain ⟨j, rfl⟩ := pn_ex M hm; obtain ⟨k, rfl⟩ := pn_ex M hq
      rw [ex_pn, ex_pn]; exact h3 (i, j, k) ((mem_sq S M).2 e)
  · intro R
    refine ⟨⟨fun i => ?_, fun ⟨a, b, c, g⟩ hr => ?_⟩, fun ⟨p, m, q⟩ hr => ?_⟩
    · have := R.rg _ (pn_mem M i); rwa [ex_pn M v i] at this
    · obtain ⟨hg, e⟩ := (mem_lin S M).1 hr
      have := R.ln _ (pn_mem M a) _ (pn_mem M b) _ (pn_mem M c) g hg e; rwa [ex_pn M v a, ex_pn M v b, ex_pn M v c] at this
    · have := R.sq _ (pn_mem M p) _ (pn_mem M m) _ (pn_mem M q) ((mem_sq S M).1 hr); rwa [ex_pn M v p, ex_pn M v q] at this

/-- a point of S satisfies all steps -/
theorem fwd (rg : ∀ p ∈ M, ∀ y ∈ S, 0 < ev y p ∧ ev y p < 1) {y : s → ℝ} (hy : y ∈ S) : (fun i => ev y (pn M i)) ∈ (mk S M).Sol :=
  ⟨⟨fun i => rg _ (pn_mem M i) y hy, fun ⟨_, _, _, _⟩ hr => ((mem_lin S M).1 hr).2 y hy⟩, fun ⟨_, _, _⟩ hr => (((mem_sq S M).1 hr).1 y hy).2⟩

end

/-- BOUNDED BASIC SETS. For a basic set S over Q that is bounded in each coordinate there are a system A, polynomials P_j over Q, names o and a_i and a rational number d > 0 such that y -> (P_j(y)) maps S
  into the solutions of A, v -> ((v(a_i) - v(o))/d) maps the solutions into S, and the two maps are inverse to each other. For the chosen coordinates i in T (0 < y_i < 1 on S) y_i is itself the value of a name. -/
theorem bounded_sys [Finite s] {E H : Finset (MvPolynomial s ℚ)} (hS : ∀ i, ∃ B : ℝ, ∀ y ∈ Basic E H, |y i| ≤ B) (T : Finset s) (hT : ∀ i ∈ T, ∀ y ∈ Basic E H, 0 < y i ∧ y i < 1) :
    ∃ A : Sys, A.Ok ∧ ∃ (P : Fin A.n → MvPolynomial s ℚ) (o : Fin A.n) (a c : s → Fin A.n) (d : ℚ), 0 < d ∧
      (∀ y ∈ Basic E H, (fun j => ev y (P j)) ∈ A.Sol) ∧
      (∀ v ∈ A.Sol, (fun i => (v (a i) - v o) / d) ∈ Basic E H ∧ ∀ j, ev (fun i => (v (a i) - v o) / d) (P j) = v j) ∧
      (∀ y ∈ Basic E H, ∀ i, (ev y (P (a i)) - ev y (P o)) / d = y i) ∧ ∀ i ∈ T, P (c i) = X i := by
  obtain ⟨h, M, DM, m1, m2, m3⟩ := names (fun i => by obtain ⟨B, hB⟩ := hS i; exact ⟨B, fun y hy => by rw [ev_X]; exact hB y hy⟩) T hT
  have dp : (0 : ℝ) < (dl h : ℝ) := dl_pos h
  obtain ⟨o, ho⟩ := pn_ex M (DM.z (nm_mem (le_refl 1) (by omega)))
  choose a ha using fun i => pn_ex M (m1 i (nm_mem (le_refl 1) (by omega)))
  choose c hc using fun i : s => show ∃ j, i ∈ T → pn M j = X i by
    by_cases hi : i ∈ T
    · obtain ⟨j, hj⟩ := pn_ex M (m2 i hi); exact ⟨j, fun _ => hj⟩
    · exact ⟨o, fun k => absurd k hi⟩
  have back : ∀ v ∈ (mk (Basic E H) M).Sol, (fun i => (v (a i) - v o) / dl h) = yv h (ex M v) := fun v hv => by
    have R := (sol_iff _ M v).1 hv
    funext i
    have e1 := ex_pn M v (a i); have e2 := ex_pn M v o
    rw [ha] at e1; rw [ho, R.cst DM.z le_rfl (by omega)] at e2
    unfold yv al; rw [e1, ← e2]; push_cast; rfl
  refine ⟨mk (Basic E H) M, ⟨fun ⟨p, q, r, g⟩ hr => ((mem_lin _ M).1 hr).1, fun v hv ⟨p, m, q⟩ hr => ?_, fun v hv ⟨p, m, q⟩ hr => ?_⟩, pn M, o, a, c, dl h, by exact_mod_cast dp,
    fun y hy => fwd _ M DM.rg hy, fun v hv => ?_, fun y _ i => ?_, fun i hi => hc i hi⟩
  · obtain ⟨_, a', ha', t, ht, e⟩ := (mem_sq _ M).1 hr
    obtain ⟨i, rfl⟩ := pn_ex M ha'; obtain ⟨j, rfl⟩ := pn_ex M ht
    have b1 := hv.2 (p, j, i, 1) ((mem_lin _ M).2 ⟨Or.inr rfl, fun y hy => by push_cast; exact (e y hy).1⟩)
    have b2 := hv.2 (i, m, j, 0) ((mem_lin _ M).2 ⟨Or.inl rfl, fun y hy => by push_cast; rw [add_zero]; exact (e y hy).2⟩)
    push_cast at b1 b2
    show v p + v m = 1
    linarith
  · have R := (sol_iff _ M v).1 hv
    have e := (((mem_sq _ M).1 hr).1 _ (m3 _ R)).1
    rw [← DM.fo _ R _ (pn_mem M p), ex_pn M v p] at e; exact e
  · have R := (sol_iff _ M v).1 hv
    rw [back v hv]
    exact ⟨m3 _ R, fun j => by rw [← DM.fo _ R _ (pn_mem M j), ex_pn M v j]⟩
  · rw [ha, ho, ev_nm, ev_nm, ev_zero, ev_mul, ev_C, ev_X]; field_simp; ring

end PT4.Ari
