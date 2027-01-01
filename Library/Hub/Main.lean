/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.HubSix.Model
public import Library.HubSix.Closure
public import Library.Hub.NMain

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof. The file proves that for each d >= 4 and each v >= d + 19 there is a projectively unique d-polytope with v vertices. This is stronger than the statement on the numbers of vertices in Theorem 1.1 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization", which has the bound 384 + (d - 4), and the polytopes are different from those of that proof.

The table. The names of the points are s_0, ..., s_14, A_k with 2k <= n + 1 and Z_k with 2k <= n (k >= 0); these are n + 17 names. The names of the forms are f_0, ..., f_20, L_k with k >= 1 and 2k + 2 <= n, M_k with k >= 3 and 2k + 1 <= n, Om, W (only for even n) and U (only for odd n). The table Inc says which points lie on which forms:
  the points s_j on f_0, ..., f_20:
  0: 0 4 5 6 7;  1: 5 7 10 11 13;  2: 1 4;  3: 4 5 6;  4: 0 1 2 3 4 5 9 10 12;  5: 0 1 4 6;  6: 0 1 13;  7: 2 3;  8: 2 3 13 14;  9: 2 3 8 13 14;  10: 2 3 8;  11: 2 6 7 8 9 12 14;  12: 2 3 6 7 12;  13: 6 7 8 9 11 14;  14: 13 14;  15: 5 6 7 10 11;  16: 8 9 10 11;  17: 8 9 10;  18: 3 10 13;  19: 3 9 10 11 12 13;  20: 7 9 11 12;
  the points A_k: all of them on f_0 and f_1; for the other forms, 5: 0 1;  6: 1 2;  7: 0 1;  8: 1;  9: 2;  10: 2 3;  12: 0;  14: 2;  18: 2 3;  19: 0 1;  20: 0;
  the points Z_k: all of them on f_2 and f_3; for the other forms, 5: 0;  6: 0 1;  7: 0 1;  8: 1;  9: 2;  10: 2 3;  11: 0 1;  12: 0;  13: 1 2;  14: 1 2;  15: 2 3;  16: 2 3;  17: 3 4;
  L_k: s_0, s_1, A_(k+1), A_(k+2), Z_k, Z_(k+1);  M_k: s_2, s_3, A_k, A_(k+1), Z_k, Z_(k+1);
  Om: s_1, s_2, s_4, s_5, s_9, s_10, also s_8 if n < 8, and Z_k for k = floor(n/2);
  W: s_0, s_2, s_3, A_(n/2), Z_(n/2);  U: s_0, s_1, s_2, A_((n+1)/2), Z_((n-1)/2).
A realization of the table for n (Real n x h) consists of vectors x_v of R^5 for the points and h_f of R^5 for the forms with h_f . x_v >= 0 for all names that are present, and h_f . x_v = 0 exactly if the table has the point v on the form f.

The polytope in homogeneous form (HPoly) of a list of vectors x_i of a real vector space E: the vectors span E, some linear form is positive at all of them, and for each i some linear form is 0 at x_i and positive at all other x_j. HPU: for each E' of the same dimension and each list x' such that for every form H on E that is >= 0 at all x_i there is a form H' on E' that is >= 0 at all x'_i with the same zeros, there are a linear isomorphism g and k_i > 0 with x'_i = k_i g(x_i).

sep. For n >= 6 and two different points v, w there is a form that contains v and does not contain w. This is read off from the table. For two points s_i, s_j, and for a point s_i and a chain point, a form f_a does it, by a finite check. For a point A_k and s_j: f_0 or f_1 contains all A_k and misses s_j unless j = 5 or 7; for j = 5, 7 take f_5 if k <= 1, L_1 if k = 2 and L_(k-2) if k >= 3. For A_k and A_m: f_12, f_8, f_9 for k = 0, 1, 2; for k >= 3, L_(k-2) if m is not k - 1, and L_(k-1) or, for the last k, U if m = k - 1. For A_k and Z_m take f_0, for Z_k and A_m take f_2. For Z_k and s_j: f_2 or f_3, and for j = 4 the form f_7 if k <= 1 and L_(k-1) if k >= 2. For Z_k and Z_m: f_12, f_8, f_9 for k = 0, 1, 2; for k >= 3, L_(k-1) if m is not k - 1, and L_k or, for the last k, Om if m = k - 1.

off. For each point v there is a form that does not contain it: apply sep to A_1 and v if v = A_0, and to A_0 and v if not.

span_top. The five vectors A_2, Z_1, A_1, Z_0, A_0 are linearly independent in each realization: the forms f_7, f_5, f_12, f_19, f_4 have a triangular pattern with them (the i-th form is positive at the i-th vector and 0 at all later ones). So they span R^5.

hpoly. Let x, h be a realization. The vectors span by span_top. The sum of all forms h_f is >= 0 at all points, and positive at each point by off. For a point v the sum of the forms that contain v is 0 at x_v, >= 0 at all points, and positive at each other point by sep. So the list is a polytope in the homogeneous form.

hpu. Let E' have dimension 5 and let x' satisfy the condition of HPU. Identify E' with R^5. Each h_f is >= 0 at all points, so there is a form h'_f at x' with the same signs and zeros. So x', h' is a realization of the same table. By the theorem 'unique' two realizations of the table for n >= 6 differ by a linear isomorphism and positive factors.

homog_all. For r = 0 the theorem 'model' gives a realization for each n >= 6, with n + 17 points in dimension 5. The step from r to r + 1 is the pyramid: x_i becomes (x_i, 0) and the new vector is (0, 1). It keeps HPoly and HPU, adds one vector and one dimension.

every_vertex_number_all_dim. Let d = 4 + r and v >= d + 19. Take n = v - 17 - r >= 6. homog_all gives n + 17 + r = v vectors in a space of dimension d + 1 with HPoly and HPU. The lemma affine_of_homog passes to an affine chart: a form that is positive at all vectors becomes the first coordinate, and the vectors become points of R^d that are the vertices of a projectively unique polytope.

=== STATEMENTS
* sep : Let n >= 6 and let v, w be two different point names that are present for n (s_i with i < 15, A_k with 2k <= n + 1, Z_k with 2k <= n). Then there is a form name f that is present for n such that the table Inc(n) has v on f and does not have w on f.
  Reader verdict: FAITHFUL
* off : Let n >= 6 and let v be a point name that is present for n. Then there is a form name f that is present for n such that the table Inc(n) does not have v on f.
  Reader verdict: FAITHFUL
* span_top : Let n >= 6 and let x, h be a realization of the table: for all form names f and point names v that are present for n, h_f . x_v >= 0, and h_f . x_v = 0 if and only if Inc(n) has v on f. Then the vectors x_v, v present for n, span R^5.
  Reader verdict: FAITHFUL
* hpoly : Let n >= 6 and let x, h be a realization of the table for n. Then the list of the n + 17 vectors x_v, v present for n, satisfies HPoly: the vectors span R^5, some linear form is positive at all of them, and for each v some linear form is 0 at x_v and positive at x_w for all w different from v.
  Reader verdict: FAITHFUL
* hpu : Let n >= 6 and let x, h be a realization of the table for n. Then the list of the vectors x_v, v present for n, satisfies HPU: for every real vector space E' of dimension 5 and every list x' in E' with the same names, if for each linear form H on R^5 that is >= 0 at all x_v there is a linear form H' on E' with H'(x'_v) >= 0, and H'(x'_v) = 0 if and only if H(x_v) = 0, for all v, then there are a linear isomorphism g from R^5 to E' and k_v > 0 with x'_v = k_v g(x_v) for all v.
  Reader verdict: FAITHFUL
* homog_all : For all natural numbers r and n with n >= 6 there are a finite index set with n + 17 + r elements, a real vector space E of dimension 4 + r + 1 and a list x of vectors of E over this index set that satisfies HPoly and HPU.
  Reader verdict: FAITHFUL
* every_vertex_number_all_dim : For every d >= 4 and every v >= d + 19 there is a list p of v points of R^d that is the list of the vertices of a d-dimensional convex polytope (the points span R^d affinely and are convexly independent) and is projectively unique: for each finite list w of points of R^d that is the vertex list of a d-dimensional polytope and each bijection of the vertices that is an isomorphism of the face lattices, a linear bijection g of R x R^d and k_i > 0 satisfy g(1, p_i) = k_i (1, w of the image of i) for all i.
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Module

namespace PT4

namespace HubS

open HubN

theorem sep {n : ℕ} (hn : 6 ≤ n) (v w : V) (hv : Ok n v) (hw : Ok n w) (ne : v ≠ w) : ∃ f, OkF n f ∧ Inc n f v = true ∧ Inc n f w = false := by
  rcases v with i | k | k <;> rcases w with j | m | m
  · have h : ∀ i < 15, ∀ j < 15, i ≠ j → ∃ a < 21, (tS a).contains i = true ∧ (tS a).contains j = false := by decide
    obtain ⟨a, ha, h1, h2⟩ := h i hv j hw (fun e => ne (by rw [e]))
    exact ⟨.f a, ha, h1, h2⟩
  · have h : ∀ i < 15, i ≠ 13 → ∃ a < 21, 2 ≤ a ∧ (tS a).contains i = true ∧ tA a = [] := by decide
    by_cases h13 : i = 13
    · subst h13
      by_cases h1 : m = 1
      · subst h1; exact ⟨.f 9, by ok, rfl, rfl⟩
      · exact ⟨.f 8, by ok, rfl, by simp [Inc, tA, h1]⟩
    · obtain ⟨a, ha, h0, h1, h2⟩ := h i hv h13
      exact ⟨.f a, ha, h1, by simp only [Inc]; rw [ite_eq_right (by omega), h2]; rfl⟩
  · have h : ∀ i < 15, ¬ (i = 8 ∨ i = 14) → ∃ a < 21, ¬ (a = 2 ∨ a = 3) ∧ (tS a).contains i = true ∧ tZ a = [] := by decide
    by_cases h8 : i = 8
    · subst h8
      by_cases h1 : m ≤ 1
      · exact ⟨.f 9, by ok, rfl, by simp [Inc, tZ]; omega⟩
      · exact ⟨.f 11, by ok, rfl, by simp [Inc, tZ]; omega⟩
    · by_cases h14 : i = 14
      · subst h14
        by_cases h1 : m = 1
        · subst h1; exact ⟨.f 9, by ok, rfl, rfl⟩
        · exact ⟨.f 8, by ok, rfl, by simp [Inc, tZ, h1]⟩
      · obtain ⟨a, ha, h0, h1, h2⟩ := h i hv (not_or.mpr ⟨h8, h14⟩)
        exact ⟨.f a, ha, h1, by simp only [Inc]; rw [ite_eq_right h0, h2]; rfl⟩
  · have h : ∀ j < 15, j ≠ 5 → j ≠ 7 → ∃ a ≤ 1, (tS a).contains j = false := by decide
    by_cases h5 : j = 5 ∨ j = 7
    · rcases Nat.lt_or_ge k 2 with hk | hk
      · refine ⟨.f 5, by ok, ?_, ?_⟩
        · interval_cases k <;> rfl
        · rcases h5 with rfl | rfl <;> rfl
      · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
        have hv' : 2 * (2 + t) ≤ n + 1 := hv
        rcases Nat.eq_zero_or_pos t with rfl | h0
        · refine ⟨.L 1, ⟨by omega, by omega⟩, by simp [Inc], ?_⟩
          rcases h5 with rfl | rfl <;> rfl
        · refine ⟨.L t, ⟨by omega, by omega⟩, by simp [Inc]; omega, ?_⟩
          rcases h5 with rfl | rfl <;> rfl
    · push Not at h5
      obtain ⟨a, ha, h1⟩ := h j hw h5.1 h5.2
      exact ⟨.f a, show a < 21 by omega, by simp only [Inc]; rw [ite_eq_left ha], h1⟩
  · have hv' : 2 * k ≤ n + 1 := hv
    have hw' : 2 * m ≤ n + 1 := hw
    have ne' : k ≠ m := fun e => ne (by rw [e])
    rcases Nat.lt_or_ge k 3 with hk | hk
    · interval_cases k
      · exact ⟨.f 12, by ok, rfl, by simp [Inc, tA]; omega⟩
      · exact ⟨.f 8, by ok, rfl, by simp [Inc, tA]; omega⟩
      · exact ⟨.f 9, by ok, rfl, by simp [Inc, tA]; omega⟩
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
      by_cases h4 : m = t + 2
      · by_cases h5 : 2 * t + 6 ≤ n
        · exact ⟨.L (t + 2), ⟨by omega, by omega⟩, by simp [Inc]; omega, by simp [Inc]; omega⟩
        · exact ⟨.U, show n % 2 = 1 by omega, by simp [Inc]; omega, by simp [Inc]; omega⟩
      · exact ⟨.L (t + 1), ⟨by omega, by omega⟩, by simp [Inc]; omega, by simp [Inc]; omega⟩
  · exact ⟨.f 0, by ok, rfl, rfl⟩
  · have h : ∀ j < 15, j ≠ 1 → j ≠ 4 → (tS 2).contains j = false := by decide
    by_cases h1 : j = 1
    · subst h1; exact ⟨.f 3, by ok, rfl, rfl⟩
    · by_cases h4 : j = 4
      · subst h4
        rcases Nat.lt_or_ge k 2 with hk | hk
        · refine ⟨.f 7, by ok, ?_, rfl⟩
          interval_cases k <;> rfl
        · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
          have hv' : 2 * (2 + t) ≤ n := hv
          exact ⟨.L (t + 1), ⟨by omega, by omega⟩, by simp [Inc]; omega, rfl⟩
      · exact ⟨.f 2, by ok, rfl, h j hw h1 h4⟩
  · exact ⟨.f 2, by ok, rfl, rfl⟩
  · have hv' : 2 * k ≤ n := hv
    have hw' : 2 * m ≤ n := hw
    have ne' : k ≠ m := fun e => ne (by rw [e])
    rcases Nat.lt_or_ge k 3 with hk | hk
    · interval_cases k
      · exact ⟨.f 12, by ok, rfl, by simp [Inc, tZ]; omega⟩
      · exact ⟨.f 8, by ok, rfl, by simp [Inc, tZ]; omega⟩
      · exact ⟨.f 9, by ok, rfl, by simp [Inc, tZ]; omega⟩
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hk
      by_cases h4 : m = t + 2
      · by_cases h5 : 3 + t = n / 2
        · exact ⟨.Om, trivial, by simp [Inc, h5], by simp [Inc]; omega⟩
        · exact ⟨.L (t + 3), ⟨by omega, by omega⟩, by simp [Inc]; omega, by simp [Inc]; omega⟩
      · exact ⟨.L (t + 2), ⟨by omega, by omega⟩, by simp [Inc]; omega, by simp [Inc]; omega⟩

theorem off {n : ℕ} (hn : 6 ≤ n) (v : V) (hv : Ok n v) : ∃ f, OkF n f ∧ Inc n f v = false := by
  by_cases h : v = .A 0
  · obtain ⟨f, h1, _, h3⟩ := sep hn (.A 1) v (by ok) hv (by rw [h]; simp)
    exact ⟨f, h1, h3⟩
  · obtain ⟨f, h1, _, h3⟩ := sep hn (.A 0) v (by ok) hv (fun e => h e.symm)
    exact ⟨f, h1, h3⟩

theorem span_top {n : ℕ} {x : V → E5} {h : F → E5} (R : Real n x h) (hn : 6 ≤ n) : Submodule.span ℝ (Set.range fun v : HubN.Vx n => x (toV v)) = ⊤ := by
  have hli : LinearIndependent ℝ ![x (.A 2), x (.Z 1), x (.A 1), x (.Z 0), x (.A 0)] := by
    refine Z.tri _ ![h (.f 7), h (.f 5), h (.f 12), h (.f 19), h (.f 4)] (fun i => ?_) (fun i j hij => ?_)
    · fin_cases i
      · exact (R.p (.f 7) (.A 2) (by ok) (by ok) rfl).ne'
      · exact (R.p (.f 5) (.Z 1) (by ok) (by ok) rfl).ne'
      · exact (R.p (.f 12) (.A 1) (by ok) (by ok) rfl).ne'
      · exact (R.p (.f 19) (.Z 0) (by ok) (by ok) rfl).ne'
      · exact (R.p (.f 4) (.A 0) (by ok) (by ok) rfl).ne'
    · fin_cases i <;> fin_cases j <;> first
        | exact absurd hij (by decide)
        | exact R.z (.f 7) _ (by ok) (by ok) rfl
        | exact R.z (.f 5) _ (by ok) (by ok) rfl
        | exact R.z (.f 12) _ (by ok) (by ok) rfl
        | exact R.z (.f 19) _ (by ok) (by ok) rfl
  have ht := hli.span_eq_top_of_card_eq_finrank (by simp)
  refine top_le_iff.mp (ht ▸ Submodule.span_mono ?_)
  rintro _ ⟨i, rfl⟩
  have g : ∀ v, Ok n v → x v ∈ Set.range fun v : HubN.Vx n => x (toV v) := by
    intro v hv
    obtain ⟨u, rfl⟩ := toV_surj v hv
    exact ⟨u, rfl⟩
  fin_cases i
  · exact g (.A 2) (by ok)
  · exact g (.Z 1) (by ok)
  · exact g (.A 1) (by ok)
  · exact g (.Z 0) (by ok)
  · exact g (.A 0) (by ok)

/-- a realization of the table is a homogeneous polytope with the given vertices -/
theorem hpoly {n : ℕ} (hn : 6 ≤ n) (x : V → E5) (h : F → E5) (R : Real n x h) : PU6.HPoly fun v : HubN.Vx n => x (toV v) := by
  classical
  refine ⟨span_top R hn, ⟨∑ f ∈ forms n, dl (h f), fun v => ?_⟩, fun v => ⟨∑ f ∈ (forms n).filter (fun f => Inc n f (toV v) = true), dl (h f), ?_, fun w hw => ?_⟩⟩
  · obtain ⟨f, h1, h2⟩ := off hn (toV v) (toV_ok v)
    rw [LinearMap.sum_apply]
    refine Finset.sum_pos' (fun f hf => by rw [dl_apply]; exact (R f _ ((mem_forms f).mp hf) (toV_ok v)).1) ⟨f, (mem_forms f).mpr h1, ?_⟩
    rw [dl_apply]; exact R.p f _ h1 (toV_ok v) h2
  · rw [LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun f hf => ?_
    rw [Finset.mem_filter] at hf
    rw [dl_apply]; exact R.z f _ ((mem_forms f).mp hf.1) (toV_ok v) hf.2
  · obtain ⟨f, h1, h2, h3⟩ := sep hn (toV v) (toV w) (toV_ok v) (toV_ok w) (fun e => hw (toV_inj e).symm)
    rw [LinearMap.sum_apply]
    refine Finset.sum_pos' (fun f hf => by rw [dl_apply]; exact (R f _ ((mem_forms f).mp (Finset.mem_filter.mp hf).1) (toV_ok w)).1)
      ⟨f, Finset.mem_filter.mpr ⟨(mem_forms f).mpr h1, h2⟩, ?_⟩
    rw [dl_apply]; exact R.p f _ h1 (toV_ok w) h3

/-- it is projectively unique in the homogeneous sense -/
theorem hpu {n : ℕ} (hn : 6 ≤ n) (x : V → E5) (h : F → E5) (R : Real n x h) : PU6.HPU fun v : HubN.Vx n => x (toV v) := by
  classical
  intro E' _ _ _ hd x' hF
  let e : E' ≃ₗ[ℝ] E5 := LinearEquiv.ofFinrankEq _ _ hd
  have key : ∀ f, ∃ u : E5, OkF n f → ∀ v : HubN.Vx n, 0 ≤ u ⬝ᵥ e (x' v) ∧ (u ⬝ᵥ e (x' v) = 0 ↔ Inc n f (toV v) = true) := by
    intro f
    by_cases hf : OkF n f
    · obtain ⟨H', h'⟩ := hF (dl (h f)) (fun v => by rw [dl_apply]; exact (R f _ hf (toV_ok v)).1)
      refine ⟨fun i => H' (e.symm (fun j => if i = j then 1 else 0)), fun _ v => ?_⟩
      have h1 := LinearMap.pi_apply_eq_sum_univ (H'.comp e.symm.toLinearMap) (e (x' v))
      have h2 : (fun i => H' (e.symm (fun j => if i = j then 1 else 0))) ⬝ᵥ e (x' v) = H' (x' v) := by
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, smul_eq_mul] at h1
        rw [h1]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [h2]
      refine ⟨(h' v).1, (h' v).2.trans ?_⟩
      rw [dl_apply]; exact (R f _ hf (toV_ok v)).2
    · exact ⟨0, fun h0 => absurd h0 hf⟩
  choose h' hh using key
  have R' : Real n (Function.extend toV (fun v => e (x' v)) 0) h' := by
    intro f v hf hv
    obtain ⟨u, rfl⟩ := toV_surj v hv
    rw [toV_inj.extend_apply]; exact hh f hf u
  obtain ⟨g, c, hc⟩ := unique R R' hn
  refine ⟨g.trans e.symm, fun v => c (toV v), fun v => ⟨(hc _ (toV_ok v)).1, ?_⟩⟩
  have h1 := (hc _ (toV_ok v)).2
  rw [toV_inj.extend_apply] at h1
  have h2 := congrArg e.symm h1
  simpa using h2

theorem homog_all (r n : ℕ) (hn : 6 ≤ n) : ∃ (ι E : Type) (_ : Fintype ι) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : FiniteDimensional ℝ E)
    (x : ι → E), Fintype.card ι = n + 17 + r ∧ finrank ℝ E = 4 + r + 1 ∧ PU6.HPoly x ∧ PU6.HPU x := by
  induction r with
  | zero =>
    obtain ⟨x, h, R⟩ := model n hn
    exact ⟨HubN.Vx n, E5, inferInstance, inferInstance, inferInstance, inferInstance, _, card_Vx _, by simp, hpoly hn x h R, hpu hn x h R⟩
  | succ r ih =>
    obtain ⟨ι, E, i1, i2, i3, i4, x, h1, h2, h3, h4⟩ := ih
    refine ⟨Option ι, E × ℝ, inferInstance, inferInstance, inferInstance, inferInstance, PU6.pyr x, ?_, ?_, PU6.HPoly_pyr x h3, PU6.HPU_pyr x h4⟩
    · rw [Fintype.card_option, h1]; ring
    · rw [Module.finrank_prod, Module.finrank_self, h2]; ring

/-- **Every dimension d >= 4 and every vertex number v >= d + 19**: a projectively unique d-polytope with v vertices. -/
theorem every_vertex_number_all_dim (d : ℕ) (hd : 4 ≤ d) (v : ℕ) (hv : d + 19 ≤ v) : ∃ p : Fin v → Fin d → ℝ, PU6.IsPolytope p ∧ PU6.ProjectivelyUnique p := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨ι, E, i1, i2, i3, i4, x, h1, h2, h3, h4⟩ := homog_all r (v - 17 - r) (by omega)
  let s : Fin v ≃ ι := (finCongr (by rw [h1]; omega)).trans (Fintype.equivFin ι).symm
  exact PU6.affine_of_homog h2 (x ∘ s) (PU6.HPoly_equiv x s h3) (PU6.HPU_equiv x s h4)

end HubS

end PT4
