/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.AsPrinted

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# The formulas (14.6), (14.7) and (14.8) as they are printed

These three formulas are steps in the proof of Theorem 14.3. This file states each of them in Lean, in the words of the paper and with the definitions of `AsPrinted.lean`, and proves them. (14.7) comes from `RatPU.partA_proved` in `Library/Rational/FormsRecovered.lean`.

CREDIT. The integer grid, the quadratic functions with a centre, the five special functions and the main steps of the reconstruction are due to A. S. Ziegler, *Infinitely many projectively unique polytopes in every dimension at least four*, preprint, version 1, 27 December 2026, doi:10.5281/zenodo.25697872, Sections 2 and 3. There the points of the grid are the vertices. Here, as in Section 14 of the paper, the functions are the vertices and the points of the grid are linear forms.

HAND PROOF. (`eq_14_6`) Let v_i be the vertices of P(G) and w_j those of Q. The isomorphism of the face lattices gives a bijection s of the vertices, and it maps the hull of the v_i with i in Z to the hull of the w_s(i) with i in Z, for each face with the vertex set Z (`iso_data`). For F in G let i(F) be the index of the vertex p F, and let q F = w_s(i(F)). This is the vertex of Q that corresponds to p F, since a vertex is a face. Now let e be in E(K). The form L = e o (the inverse of the linear bijection) has at (1, p F) the value e(F)/c with c > 0, so it is non-negative at all vertices of P(G). Hence the points of P(G) at which L is 0 are a face, and the vertices v_i with L(1, v_i) = 0 are its vertices. The corresponding set of the w_s(i) is the vertex set of a face of Q. So there is a linear form L' that is non-negative at all (1, w_j) and is 0 exactly at the vertices of this face. Put e' = L'. If e(F) = 0, then L is 0 at p F, so L' is 0 at q F. If e(F) > 0, then L is not 0 at p F, so L' is not 0 at q F, and it is positive there.
(`eq_14_7`) A function in E(K) is F -> F . x for a vector x in `RatPU.pts` (`mem_E`), and the basic functions are the vectors in `RatPU.sel`. By (14.6) the numbers e'(F') have the signs and the zeros of the numbers F . x. So `RatPU.partA_proved`, with W in place of its space V, gives a linear bijection g0 from R^5 to W such that e' is a positive multiple of g0(x) (`forms`). The map that takes a linear form F -> F . x to x is a linear bijection from the forms on the space F to R^5. The bijection g is this map followed by g0.
(`eq_14_8`) Let g0 be as before. The linear function y -> g0(y)(1') is 0 at the vectors of the four end forms, because the constant function 1 is 0 at them. These four vectors span the vectors with first coordinate 0. So g0(y)(1') = t y_0 with a number t, and t > 0 because 1' is positive at the form of a site. Hence the normalized form of the site (x, z) is G_0 + x G_1 + x^2 G_2 + z G_3 + z^2 G_4 with G_i = g0(b_i)/t, where b_0, ..., b_4 is the standard basis. The space R is spanned by G_1 and G_2, and T by G_3 and G_4, and the five vectors G_i are independent. So p_x = (x - x_0) G_1 + (x^2 - x_0^2) G_2 for the fixed site (x_0, z_0), since S(K) meets each column x. These vectors are in R, so the p_x exist, and they are the only ones. Then e_i = G_1 + (2i+1) G_2, and both equations hold with the number 2. The rows are similar.
The printed proof goes the other way: it gets (14.8) with an unknown number from the parallel chords, then shows that the number is 2, and then gets (14.7). `RatPU.chain` in `Library/Rational/OnePlane.lean` is the first of these steps in coordinates, and `RatPU.two` is the second one.

STATEMENTS. Each statement is a definition of type `Prop`, and the theorem with the small first letter proves it.
* `Eq_14_6` : Let K be admissible, let G be a set of functions as in Theorem 14.3, let P(G) be the polytope of that theorem, and let an isomorphism from its face lattice to that of a polytope Q be given. Let F' be the vector (1, y) of the vertex y of Q that corresponds to F. For each e in E(K) there is a linear form e' on R^5 with e'(F') = 0 if e(F) = 0 and e'(F') > 0 if e(F) > 0, for all F in G. The form e' is non-negative on Q and defines the face of Q that corresponds to the face of P(G) at which e is 0.
* `Eq_14_7` : If vectors F' and forms e' satisfy (14.6) for the basic functions, then there is a linear bijection g from the linear forms on the space F to the linear forms on R^5 such that e' is a positive multiple of g(e) for each e in E(K).
* `Eq_14_8` : Under the same condition, fix a site in S(K). Vectors p_x in R and q_z in T with e'_s = w + p_x + q_z for each site s = (x, z) in S(K) exist, where e'_s is the form of s with the value 1 at 1' and w is the form of the fixed site. For all such vectors there is a number k, not -1, with e_(i-1) + e_(i+1) = k e_i for 1 <= i <= m-2 and e_(i-2) + e_(i+2) = (k^2-2) e_i for 2 <= i <= m-3, where e_i = p_(i+1) - p_i. The same holds for the rows, with n and a number k'.
* `Eq_14_3_real`, at the end of the file: formula (14.3) for all real numbers a, b, A, B, L, as in print. `Eq_14_3` in `AsPrinted.lean` is the case of integers.
* `pg_exists` : the polytope P(G) of `Eq_14_6` exists. `E_linear` : each element of E(K) is a linear form, so the statements speak of all of E(K).

FIDELITY. An AI system wrote these statements from the printed text, and the same system wrote the proofs. It had read the Lean statements of `Library/Rational/` first. Differences from the print: in `Eq_14_6` the polytope P(G) is any polytope that has the bijections of Theorem 14.3, and the printed one, the convex hull of the points F/L(F), is one of them. `Eq_14_7` and `Eq_14_8` are for all vectors F' and forms e' with (14.6) for the basic functions, not only for those that come from a polytope Q; the paper says that its proof uses no more. In `Eq_14_8` the vectors p_x and q_z are given by the properties that the paper has for them, and the two sentences "k is not -1" and "k' is not -1" after the formula are included. Each of 10 planted changes of a sign, number, range or hypothesis stopped a proof. Separate AI readers of two model families compared `eq_14_6`, `eq_14_7` and `eq_14_8` with the print, without their names and without the proofs, among altered statements. Both said that they are the printed ones. No separate reader has compared `eq_14_3_real` with the print.
-/

namespace UniquePolytopes.AsPrinted.Section14

open Module (Dual)

/-! ## The statements -/

/-- what Theorem 14.3 asks of the finite set `𝓖` -/
structure Choice (m n : ℤ) (K : Finset (ℤ × ℤ)) (G : Finset Fn) : Prop where
  rational : ∀ F ∈ G, ∀ i, ∃ t : ℚ, F i = (t : ℝ)
  basic_sub : basic m n K ⊆ G
  extreme : ∀ F ∈ G, Extreme m n K F
  noTwo : NoTwoProportional (G : Set Fn)

/-- `P` is the polytope `P(𝓖)`: the linear bijection `e` from `𝓕` to `ℝ⁵` maps each function `F` in `𝓖` to a positive multiple
of the vector `(1, p F)`, and `p` is a bijection from `𝓖` to the vertices of `P` -/
structure IsPG (G : Finset Fn) (e : Fn ≃ₗ[ℝ] (Fin 5 → ℝ)) (P : Set (Fin 4 → ℝ)) (p : Fn → Fin 4 → ℝ) : Prop where
  polytope : IsPolytope P
  vertices : Set.BijOn p G (Vertices P)
  multiple : ∀ F ∈ G, ∃ c : ℝ, 0 < c ∧ e F = c • lift (p F)

/-- (14.6) for the functions `F` in the set `A`, with a vector `F'` in `ℝ⁵` for each `F` and a linear form `ε'` on `ℝ⁵` for each form `ε` in `E(𝓚)` -/
def Signs (m n : ℤ) (K : Finset (ℤ × ℤ)) (A : Set Fn) (F' : Fn → Fin 5 → ℝ) (ε' : Dual ℝ Fn → Dual ℝ (Fin 5 → ℝ)) : Prop :=
  ∀ ε : Dual ℝ Fn, (ε : Fn → ℝ) ∈ E m n K → ∀ F ∈ A, (ε F = 0 → ε' ε (F' F) = 0) ∧ (0 < ε F → 0 < ε' ε (F' F))

/-- Formula (14.6) with the sentences before it. `Q` is a polytope and `φ` an isomorphism from the face lattice of `P(𝓖)` to that of `Q`.
The point `q F` is the vertex of `Q` that corresponds to the vertex `p F`, and `F'` is its vector `(1, q F)`. The form `ε'` is non-negative on `Q`, and it
defines the face of `Q` that corresponds to the face of `P(𝓖)` at which `ε` is `0`. -/
def Eq_14_6 : Prop := ∀ (m n : ℤ) (K : Finset (ℤ × ℤ)), Admissible m n K → ∀ G : Finset Fn, Choice m n K G →
  ∀ (e : Fn ≃ₗ[ℝ] (Fin 5 → ℝ)) (P : Set (Fin 4 → ℝ)) (p : Fn → Fin 4 → ℝ), IsPG G e P p →
  ∀ Q : Set (Fin 4 → ℝ), IsPolytope Q → ∀ φ : FaceLattice P ≃o FaceLattice Q,
  ∃ q : Fn → Fin 4 → ℝ, Set.BijOn q G (Vertices Q) ∧
    (∀ F ∈ G, ∃ A : FaceLattice P, (A : Set (Fin 4 → ℝ)) = {p F} ∧ (φ A : Set (Fin 4 → ℝ)) = {q F}) ∧
    ∃ ε' : Dual ℝ Fn → Dual ℝ (Fin 5 → ℝ), Signs m n K G (fun F => lift (q F)) ε' ∧
      ∀ ε : Dual ℝ Fn, (ε : Fn → ℝ) ∈ E m n K → (∀ y ∈ Q, 0 ≤ ε' ε (lift y)) ∧
        ∃ A : FaceLattice P, (A : Set (Fin 4 → ℝ)) = {x | x ∈ P ∧ ε (e.symm (lift x)) = 0} ∧
          (φ A : Set (Fin 4 → ℝ)) = {y | y ∈ Q ∧ ε' ε (lift y) = 0}

/-- Formula (14.7). The vectors `F'` and the forms `ε'` are any that satisfy (14.6) for the basic functions. There is a linear bijection `g` from the space of
linear forms on `𝓕` to the space `W` of linear forms on `ℝ⁵` such that `ε'` is a positive multiple of `g ε` for each `ε` in `E(𝓚)`. -/
def Eq_14_7 : Prop := ∀ (m n : ℤ) (K : Finset (ℤ × ℤ)), Admissible m n K →
  ∀ (F' : Fn → Fin 5 → ℝ) (ε' : Dual ℝ Fn → Dual ℝ (Fin 5 → ℝ)), Signs m n K (basic m n K) F' ε' →
  ∃ g : Dual ℝ Fn ≃ₗ[ℝ] Dual ℝ (Fin 5 → ℝ), ∀ ε : Dual ℝ Fn, (ε : Fn → ℝ) ∈ E m n K → ∃ c : ℝ, 0 < c ∧ ε' ε = c • g ε

/-- the evaluation at a site, as a linear form on `𝓕` -/
def siteForm (s : ℤ × ℤ) : Dual ℝ Fn where
  toFun F := ev F s.1 s.2
  map_add' F G := by simp only [ev, Pi.add_apply]; ring
  map_smul' c F := by simp only [ev, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
/-- the end forms as linear forms on `𝓕` -/
def rhoMForm : Dual ℝ Fn where
  toFun := rhoM
  map_add' F G := by simp only [rhoM, ev, Pi.add_apply]; ring
  map_smul' c F := by simp only [rhoM, ev, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
def rhoPForm (m : ℤ) : Dual ℝ Fn where
  toFun := rhoP m
  map_add' F G := by simp only [rhoP, ev, Pi.add_apply]; ring
  map_smul' c F := by simp only [rhoP, ev, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
def sigMForm : Dual ℝ Fn where
  toFun := sigM
  map_add' F G := by simp only [sigM, ev, Pi.add_apply]; ring
  map_smul' c F := by simp only [sigM, ev, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
def sigPForm (n : ℤ) : Dual ℝ Fn where
  toFun := sigP n
  map_add' F G := by simp only [sigP, ev, Pi.add_apply]; ring
  map_smul' c F := by simp only [sigP, ev, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
/-- the constant function `1` -/
def oneFn : Fn := ![1, 0, 0, 0, 0]

/-- `ε'_s`: the form of the site `s`, with the factor for which its value at the vector `1'` is `1` -/
noncomputable def normSite (F' : Fn → Fin 5 → ℝ) (ε' : Dual ℝ Fn → Dual ℝ (Fin 5 → ℝ)) (s : ℤ × ℤ) : Dual ℝ (Fin 5 → ℝ) :=
  (ε' (siteForm s) (F' oneFn))⁻¹ • ε' (siteForm s)

/-- The vectors `p_x` and `q_z` of Step 3 of the proof of Theorem 14.3: `ω` is the form `ε'_{s₀}` of a fixed site, `p_x` is in `R = ⟨ρ₋', ρ₊'⟩`, `q_z` is in
`T = ⟨σ₋', σ₊'⟩`, and `ε'_s = ω + p_x + q_z` for each site `s = (x, z)` in `S(𝓚)`. -/
structure Split (m n : ℤ) (K : Finset (ℤ × ℤ)) (F' : Fn → Fin 5 → ℝ) (ε' : Dual ℝ Fn → Dual ℝ (Fin 5 → ℝ)) (s₀ : ℤ × ℤ)
    (p q : ℤ → Dual ℝ (Fin 5 → ℝ)) : Prop where
  inR : ∀ x, 0 ≤ x → x ≤ m → p x ∈ Submodule.span ℝ {ε' rhoMForm, ε' (rhoPForm m)}
  inT : ∀ z, 0 ≤ z → z ≤ n → q z ∈ Submodule.span ℝ {ε' sigMForm, ε' (sigPForm n)}
  site : ∀ s ∈ S m n K, normSite F' ε' s = normSite F' ε' s₀ + p s.1 + q s.2

/-- (14.8) for vectors `p_0, …, p_m` with the number `κ`; here `e_i = p_{i+1} - p_i` -/
def Recurrence (m : ℤ) (p : ℤ → Dual ℝ (Fin 5 → ℝ)) (κ : ℝ) : Prop :=
  let e := fun i => p (i + 1) - p i
  (∀ i, 1 ≤ i → i ≤ m - 2 → e (i - 1) + e (i + 1) = κ • e i) ∧ ∀ i, 2 ≤ i → i ≤ m - 3 → e (i - 2) + e (i + 2) = (κ ^ 2 - 2) • e i

/-- Formula (14.8) for the columns and for the rows, with the sentences `κ ≠ -1` and `κ' ≠ -1` after it. The vectors `p_x, q_z` of Step 3 exist, and
the formula holds for each choice of them. -/
def Eq_14_8 : Prop := ∀ (m n : ℤ) (K : Finset (ℤ × ℤ)), Admissible m n K →
  ∀ (F' : Fn → Fin 5 → ℝ) (ε' : Dual ℝ Fn → Dual ℝ (Fin 5 → ℝ)), Signs m n K (basic m n K) F' ε' → ∀ s₀ ∈ S m n K,
  (∃ p q, Split m n K F' ε' s₀ p q) ∧ ∀ p q, Split m n K F' ε' s₀ p q →
    (∃ κ : ℝ, κ ≠ -1 ∧ Recurrence m p κ) ∧ ∃ κ' : ℝ, κ' ≠ -1 ∧ Recurrence n q κ'

/-! ## The proofs -/

open RatPU (toR site Um Up Vm Vp pts sel dotF dotF_toR dotF_apply)

theorem siteForm_eq (s : ℤ × ℤ) : siteForm s = dotF (site s) := LinearMap.ext fun F => ev_site F s
theorem rhoMForm_eq : rhoMForm = dotF Um := LinearMap.ext rM
theorem rhoPForm_eq (m : ℤ) : rhoPForm m = dotF (Up m) := LinearMap.ext (rP m)
theorem sigMForm_eq : sigMForm = dotF Vm := LinearMap.ext sM
theorem sigPForm_eq (n : ℤ) : sigPForm n = dotF (Vp n) := LinearMap.ext (sP n)

/-- each function in `E(𝓚)` is a linear form, that of a vector in `pts` -/
theorem mem_E {m n : ℤ} {K : Finset (ℤ × ℤ)} {f : Fn → ℝ} : f ∈ E m n K ↔ ∃ x ∈ pts m n (S m n K), f = dotF x := by
  constructor
  · intro hf
    exact (E_all (P := fun f => ∃ x ∈ pts m n (S m n K), f = dotF x)).2 (fun x hx => ⟨x, hx, rfl⟩) f hf
  · rintro ⟨x, hx, rfl⟩
    exact (E_all (P := fun f => f ∈ E m n K)).1 (fun _ h => h) x hx

/-- the choice of linear forms in the statements leaves out no element of `E(𝓚)` -/
theorem E_linear {m n : ℤ} {K : Finset (ℤ × ℤ)} {f : Fn → ℝ} (hf : f ∈ E m n K) : ∃ ε : Dual ℝ Fn, (ε : Fn → ℝ) = f := by
  obtain ⟨x, -, rfl⟩ := mem_E.1 hf
  exact ⟨dotF x, rfl⟩

/-- `P(𝓖)` exists -/
theorem pg_exists {m n : ℤ} {K : Finset (ℤ × ℤ)} (h : Admissible m n K) {G : Finset Fn} (hG : Choice m n K G) : ∃ e P p, IsPG G e P p := by
  obtain ⟨e, P, h1, -, -, -, p, h2, h3⟩ := theorem_14_3 m n K h G hG.rational hG.basic_sub hG.extreme hG.noTwo
  exact ⟨e, P, p, h1, h2, h3⟩

/-- `RatPU.partA_proved` in the terms of this file -/
theorem forms {m n : ℤ} {K : Finset (ℤ × ℤ)} (h : Admissible m n K) {F' : Fn → Fin 5 → ℝ} {ε' : Dual ℝ Fn → Dual ℝ (Fin 5 → ℝ)}
    (hs : Signs m n K (basic m n K) F' ε') :
    ∃ g : (Fin 5 → ℝ) ≃ₗ[ℝ] Dual ℝ (Fin 5 → ℝ), ∀ x ∈ pts m n (S m n K), ∃ c : ℝ, 0 < c ∧ ε' (dotF x) = c • g (toR x) := by
  have hA := adm_of h
  obtain ⟨g, k, hk⟩ := RatPU.partA_proved m n K _ hA (Dual ℝ (Fin 5 → ℝ)) (by simp) (fun x => ε' (dotF x.1))
    (fun f => Module.Dual.eval ℝ (Fin 5 → ℝ) (F' (toR f.1))) (by
      rintro ⟨f, hf⟩ ⟨x, hx⟩
      have h1 := hs (dotF x) (mem_E.2 ⟨x, hx, rfl⟩) (toR f) (by rw [basic_eq]; exact ⟨f, hf, rfl⟩)
      rw [dotF_toR] at h1
      have h0 := RatPU.sel_nonneg hA hf x hx
      show 0 ≤ ε' (dotF x) (F' (toR f)) ∧ (ε' (dotF x) (F' (toR f)) = 0 ↔ f ⬝ᵥ x = 0)
      rcases h0.eq_or_lt with h2 | h2
      · have h3 := h1.1 (by rw [← h2]; simp)
        exact ⟨h3.ge, fun _ => h2.symm, fun _ => h3⟩
      · have h3 := h1.2 (by exact_mod_cast h2)
        exact ⟨h3.le, fun h => absurd h h3.ne', fun h => absurd h h2.ne'⟩)
  exact ⟨g, fun x hx => ⟨k ⟨x, hx⟩, hk ⟨x, hx⟩⟩⟩

theorem eq_14_7 : Eq_14_7 := by
  intro m n K h F' ε' hs
  obtain ⟨g, hg⟩ := forms h hs
  refine ⟨(dotProductEquiv ℝ (Fin 5)).symm.trans g, fun ε hε => ?_⟩
  obtain ⟨x, hx, e⟩ := mem_E.1 hε
  obtain rfl : ε = dotF x := LinearMap.ext fun F => congrFun e F
  obtain ⟨c, hc, h1⟩ := hg x hx
  refine ⟨c, hc, ?_⟩
  have h2 : (dotProductEquiv ℝ (Fin 5)).symm (dotF x) = toR x := by
    rw [LinearEquiv.symm_apply_eq]
    refine LinearMap.ext fun y => ?_
    rw [dotF_apply]
    simp [dotProduct_comm]
  rw [h1, LinearEquiv.trans_apply, h2]

/-- quadratic vectors satisfy (14.8) with the number `2` -/
theorem rec_of_quad {m : ℤ} {p : ℤ → Dual ℝ (Fin 5 → ℝ)} {u a b : Dual ℝ (Fin 5 → ℝ)}
    (h : ∀ x : ℤ, 0 ≤ x → x ≤ m → p x = u + (x : ℝ) • a + (x : ℝ) ^ 2 • b) : Recurrence m p 2 := by
  refine ⟨fun i h1 h2 => ?_, fun i h1 h2 => ?_⟩
  · dsimp only
    rw [h (i - 1 + 1) (by omega) (by omega), h (i - 1) (by omega) (by omega), h (i + 1 + 1) (by omega) (by omega), h (i + 1) (by omega) (by omega),
      h i (by omega) (by omega)]
    push_cast
    module
  · dsimp only
    rw [h (i - 2 + 1) (by omega) (by omega), h (i - 2) (by omega) (by omega), h (i + 2 + 1) (by omega) (by omega), h (i + 2) (by omega) (by omega),
      h (i + 1) (by omega) (by omega), h i (by omega) (by omega)]
    push_cast
    module

theorem one_basic (m n : ℤ) (K : Finset (ℤ × ℤ)) : oneFn ∈ basic m n K := Or.inl fun x z => by simp [ev, oneFn]

theorem cancel {c t r : ℝ} (ht : t ≠ 0) (a b : Dual ℝ (Fin 5 → ℝ)) : (c * t) • (t⁻¹ • a + r • (t⁻¹ • b)) = c • (a + r • b) := by
  rw [smul_comm r t⁻¹ b, ← smul_add, smul_smul, mul_assoc, mul_inv_cancel₀ ht, mul_one]

theorem eq_14_8 : Eq_14_8 := by
  intro m n K h F' ε' hs s₀ hs₀
  have hA := adm_of h
  have hm : (11 : ℝ) ≤ m := by exact_mod_cast h.hm
  have hn : (11 : ℝ) ≤ n := by exact_mod_cast h.hn
  obtain ⟨g, hg⟩ := forms h hs
  obtain ⟨c1, hc1, e1⟩ := hg _ RatPU.mUm
  obtain ⟨c2, hc2, e2⟩ := hg _ RatPU.mUp
  obtain ⟨c3, hc3, e3⟩ := hg _ RatPU.mVm
  obtain ⟨c4, hc4, e4⟩ := hg _ RatPU.mVp
  -- the values at the vector `1'`
  set t : Fin 5 → ℝ := fun i => g (Pi.single i 1) (F' oneFn) with ht
  have gv : ∀ y : Fin 5 → ℝ, g y = y 0 • g (Pi.single 0 1) + y 1 • g (Pi.single 1 1) + y 2 • g (Pi.single 2 1) + y 3 • g (Pi.single 3 1) + y 4 • g (Pi.single 4 1) := by
    intro y
    simp only [← map_smul, ← map_add]
    congr 1
    funext i
    fin_cases i <;> simp
  have tv : ∀ y : Fin 5 → ℝ, g y (F' oneFn) = y 0 * t 0 + y 1 * t 1 + y 2 * t 2 + y 3 * t 3 + y 4 * t 4 := fun y => by
    rw [gv y]; simp [ht]
  have zero : ∀ x ∈ pts m n (S m n K), dotF x oneFn = 0 → g (toR x) (F' oneFn) = 0 := fun x hx h0 => by
    obtain ⟨c, hc, h1⟩ := hg x hx
    have h2 := (hs (dotF x) (mem_E.2 ⟨x, hx, rfl⟩) oneFn (one_basic m n K)).1 h0
    rw [h1, LinearMap.smul_apply, smul_eq_mul] at h2
    exact (mul_eq_zero.1 h2).resolve_left hc.ne'
  have z1 := zero _ RatPU.mUm (by rw [← rhoMForm_eq]; simp [rhoMForm, rhoM, ev, oneFn])
  have z2 := zero _ RatPU.mUp (by rw [← rhoPForm_eq]; simp [rhoPForm, rhoP, ev, oneFn])
  have z3 := zero _ RatPU.mVm (by rw [← sigMForm_eq]; simp [sigMForm, sigM, ev, oneFn])
  have z4 := zero _ RatPU.mVp (by rw [← sigPForm_eq]; simp [sigPForm, sigP, ev, oneFn])
  rw [tv] at z1 z2 z3 z4
  simp [toR, Um, Up, Vm, Vp] at z1 z2 z3 z4
  have t2 : t 2 = 0 := (mul_eq_zero.1 (show t 2 * (2 * m + 2) = 0 by linarith)).resolve_right (by linarith)
  have t4 : t 4 = 0 := (mul_eq_zero.1 (show t 4 * (2 * n + 2) = 0 by linarith)).resolve_right (by linarith)
  have t1 : t 1 = 0 := by linarith
  have t3 : t 3 = 0 := by linarith
  have norm : ∀ s ∈ S m n K, 0 < t 0 ∧ normSite F' ε' s = (t 0)⁻¹ • g (toR (site s)) := fun s hsS => by
    have hx := RatPU.mS (m := m) (n := n) hsS
    obtain ⟨c, hc, h1⟩ := hg _ hx
    have h2 : g (toR (site s)) (F' oneFn) = t 0 := by rw [tv, t1, t2, t3, t4]; simp [toR, site]
    have h3 := (hs (dotF (site s)) (mem_E.2 ⟨_, hx, rfl⟩) oneFn (one_basic m n K)).2 (by rw [← siteForm_eq]; simp [siteForm, ev, oneFn])
    rw [h1, LinearMap.smul_apply, smul_eq_mul, h2] at h3
    refine ⟨(pos_iff_pos_of_mul_pos h3).1 hc, ?_⟩
    unfold normSite
    rw [siteForm_eq, h1, LinearMap.smul_apply, smul_eq_mul, h2, smul_smul, mul_inv, mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]
  have ht0 := (norm s₀ hs₀).1
  set G : Fin 5 → Dual ℝ (Fin 5 → ℝ) := fun i => (t 0)⁻¹ • g (Pi.single i 1) with hG
  have ns : ∀ s ∈ S m n K, normSite F' ε' s = G 0 + (s.1 : ℝ) • G 1 + (s.1 : ℝ) ^ 2 • G 2 + (s.2 : ℝ) • G 3 + (s.2 : ℝ) ^ 2 • G 4 := fun s hsS => by
    rw [(norm s hsS).2, gv]
    simp only [toR, site, hG, Matrix.cons_val]
    push_cast
    module
  -- the four end forms in the vectors `G i`
  have f1 : ε' rhoMForm = (c1 * t 0) • (G 2 - G 1) := by
    rw [rhoMForm_eq, e1, gv]; simp only [toR, Um, hG, Matrix.cons_val]; push_cast
    rw [smul_sub, smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ ht0.ne']; module
  have f2 : ε' (rhoPForm m) = (c2 * t 0) • (G 1 + (2 * m + 1 : ℝ) • G 2) := by
    rw [rhoPForm_eq, e2, gv]; simp only [toR, Up, hG, Matrix.cons_val]; push_cast
    rw [cancel ht0.ne']; module
  have f3 : ε' sigMForm = (c3 * t 0) • (G 4 - G 3) := by
    rw [sigMForm_eq, e3, gv]; simp only [toR, Vm, hG, Matrix.cons_val]; push_cast
    rw [smul_sub, smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ ht0.ne']; module
  have f4 : ε' (sigPForm n) = (c4 * t 0) • (G 3 + (2 * n + 1 : ℝ) • G 4) := by
    rw [sigPForm_eq, e4, gv]; simp only [toR, Vp, hG, Matrix.cons_val]; push_cast
    rw [cancel ht0.ne']; module
  have indG : ∀ c : Fin 5 → ℝ, c 0 • G 0 + c 1 • G 1 + c 2 • G 2 + c 3 • G 3 + c 4 • G 4 = 0 → c = 0 := fun c hc => by
    have : g ((t 0)⁻¹ • c) = 0 := by rw [map_smul, gv c, ← hc]; simp only [hG]; module
    have h1 := (LinearEquiv.map_eq_zero_iff g).1 this
    exact (smul_eq_zero.1 h1).resolve_left (inv_ne_zero ht0.ne')
  constructor
  · refine ⟨fun x => ((x : ℝ) - s₀.1) • G 1 + ((x : ℝ) ^ 2 - (s₀.1 : ℝ) ^ 2) • G 2, fun z => ((z : ℝ) - s₀.2) • G 3 + ((z : ℝ) ^ 2 - (s₀.2 : ℝ) ^ 2) • G 4, ?_, ?_, ?_⟩
    · intro x _ _
      rw [Submodule.mem_span_pair, f1, f2]
      have p1 : c1 * t 0 ≠ 0 := (mul_pos hc1 ht0).ne'
      have p2 : c2 * t 0 ≠ 0 := (mul_pos hc2 ht0).ne'
      have p3 : (2 * m + 2 : ℝ) ≠ 0 := by linarith
      generalize (x : ℝ) - s₀.1 = u
      generalize (x : ℝ) ^ 2 - (s₀.1 : ℝ) ^ 2 = v
      refine ⟨(c1 * t 0)⁻¹ * ((u + v) / (2 * m + 2) - u), (c2 * t 0)⁻¹ * ((u + v) / (2 * m + 2)), ?_⟩
      rw [smul_smul, smul_smul, mul_right_comm, inv_mul_cancel₀ p1, mul_right_comm, inv_mul_cancel₀ p2]
      have : v = (2 * m + 1) * ((u + v) / (2 * m + 2)) + ((u + v) / (2 * m + 2) - u) := by field_simp; ring
      generalize (u + v) / (2 * m + 2 : ℝ) = r at *
      rw [this]; module
    · intro x _ _
      rw [Submodule.mem_span_pair, f3, f4]
      have p1 : c3 * t 0 ≠ 0 := (mul_pos hc3 ht0).ne'
      have p2 : c4 * t 0 ≠ 0 := (mul_pos hc4 ht0).ne'
      have p3 : (2 * n + 2 : ℝ) ≠ 0 := by linarith
      generalize (x : ℝ) - s₀.2 = u
      generalize (x : ℝ) ^ 2 - (s₀.2 : ℝ) ^ 2 = v
      refine ⟨(c3 * t 0)⁻¹ * ((u + v) / (2 * n + 2) - u), (c4 * t 0)⁻¹ * ((u + v) / (2 * n + 2)), ?_⟩
      rw [smul_smul, smul_smul, mul_right_comm, inv_mul_cancel₀ p1, mul_right_comm, inv_mul_cancel₀ p2]
      have : v = (2 * n + 1) * ((u + v) / (2 * n + 2)) + ((u + v) / (2 * n + 2) - u) := by field_simp; ring
      generalize (u + v) / (2 * n + 2 : ℝ) = r at *
      rw [this]; module
    · intro s hsS
      rw [ns s hsS, ns s₀ hs₀]
      module
  · intro p q hpq
    have hp : ∀ x, 0 ≤ x → x ≤ m → ∃ a b : ℝ, p x = a • G 1 + b • G 2 := fun x h1 h2 => by
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 (hpq.inR x h1 h2)
      rw [f1, f2] at hab
      exact ⟨b * (c2 * t 0) - a * (c1 * t 0), a * (c1 * t 0) + b * (c2 * t 0) * (2 * m + 1), by rw [← hab]; module⟩
    have hq : ∀ x, 0 ≤ x → x ≤ n → ∃ a b : ℝ, q x = a • G 3 + b • G 4 := fun x h1 h2 => by
      obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 (hpq.inT x h1 h2)
      rw [f3, f4] at hab
      exact ⟨b * (c4 * t 0) - a * (c3 * t 0), a * (c3 * t 0) + b * (c4 * t 0) * (2 * n + 1), by rw [← hab]; module⟩
    have both : ∀ s ∈ S m n K, p s.1 = ((s.1 : ℝ) - s₀.1) • G 1 + ((s.1 : ℝ) ^ 2 - (s₀.1 : ℝ) ^ 2) • G 2 ∧
        q s.2 = ((s.2 : ℝ) - s₀.2) • G 3 + ((s.2 : ℝ) ^ 2 - (s₀.2 : ℝ) ^ 2) • G 4 := fun s hsS => by
      obtain ⟨b1, b2, b3, b4⟩ := hsS.1
      obtain ⟨a, b, h1⟩ := hp s.1 b1 b2
      obtain ⟨a', b', h2⟩ := hq s.2 b3 b4
      have h3 := hpq.site s hsS
      rw [ns s hsS, ns s₀ hs₀, h1, h2] at h3
      have h4 := indG ![0, (s.1 : ℝ) - s₀.1 - a, (s.1 : ℝ) ^ 2 - (s₀.1 : ℝ) ^ 2 - b, (s.2 : ℝ) - s₀.2 - a', (s.2 : ℝ) ^ 2 - (s₀.2 : ℝ) ^ 2 - b'] (by
        simp only [Matrix.cons_val]
        rw [← sub_eq_zero] at h3
        rw [← h3]; module)
      have k1 := congrFun h4 1
      have k2 := congrFun h4 2
      have k3 := congrFun h4 3
      have k4 := congrFun h4 4
      simp only [Matrix.cons_val, Pi.zero_apply] at k1 k2 k3 k4
      rw [h1, h2, sub_eq_zero.1 k1, sub_eq_zero.1 k2, sub_eq_zero.1 k3, sub_eq_zero.1 k4]
      exact ⟨rfl, rfl⟩
    refine ⟨⟨2, by norm_num, rec_of_quad (u := -((s₀.1 : ℝ) • G 1 + (s₀.1 : ℝ) ^ 2 • G 2)) (a := G 1) (b := G 2) fun x h1 h2 => ?_⟩,
      ⟨2, by norm_num, rec_of_quad (u := -((s₀.2 : ℝ) • G 3 + (s₀.2 : ℝ) ^ 2 • G 4)) (a := G 3) (b := G 4) fun z h1 h2 => ?_⟩⟩
    · obtain ⟨z, hz⟩ := hA.col x h1 h2
      rw [(both _ hz).1]; module
    · obtain ⟨x, hx⟩ := hA.row z h1 h2
      rw [(both _ hx).2]; module

/-- an isomorphism of the face lattices of two listed polytopes gives a bijection of the vertices -/
theorem iso_data {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {v : ι → Fin d → ℝ} {w : κ → Fin d → ℝ} (hv : ConvexIndependent ℝ v) (hw : ConvexIndependent ℝ w)
    (φ : FaceLattice (convexHull ℝ (Set.range v)) ≃o FaceLattice (convexHull ℝ (Set.range w))) :
    ∃ σ : ι ≃ κ, ∀ Z, PU8.IsFace v Z → PU8.IsFace w (σ '' Z) ∧ ∃ A : FaceLattice (convexHull ℝ (Set.range v)),
      (A : Set (Fin d → ℝ)) = convexHull ℝ (v '' Z) ∧ (φ A : Set (Fin d → ℝ)) = convexHull ℝ (w '' (σ '' Z)) := by
  let ψ := ((PU8.Lib.faceIso v hv).trans (((faceEquiv _).symm.trans φ).trans (faceEquiv _))).trans (PU8.Lib.faceIso w hw).symm
  obtain ⟨σ, hσ, himg⟩ := PU8.Lib.perm_of_iso hv hw ψ
  refine ⟨σ, fun Z hZ => ⟨(hσ Z).1 hZ, (faceEquiv _).symm (PU8.Lib.faceIso v hv ⟨Z, hZ⟩), rfl, ?_⟩⟩
  have e2 : PU8.Lib.faceIso w hw (ψ ⟨Z, hZ⟩) = faceEquiv _ (φ ((faceEquiv _).symm (PU8.Lib.faceIso v hv ⟨Z, hZ⟩))) :=
    OrderIso.apply_symm_apply _ _
  have e3 := (congrArg Subtype.val e2).symm
  rw [← himg ⟨Z, hZ⟩]
  exact e3

theorem exists_prop_of_imp {α : Type} [Nonempty α] {A : Prop} {B : α → Prop} (h : A → ∃ a, B a) : ∃ a, A → B a := by
  by_cases hA : A
  · obtain ⟨a, ha⟩ := h hA
    exact ⟨a, fun _ => ha⟩
  · exact ⟨Classical.arbitrary α, fun h' => absurd h' hA⟩

theorem eq_14_6 : Eq_14_6 := by
  intro m n K h G hG e P p hP Q hQ φ
  obtain ⟨⟨s, hs⟩, hP2⟩ := hP.polytope
  obtain ⟨⟨s', hs'⟩, hQ2⟩ := hQ
  obtain ⟨ι, fι, v, hv, rfl⟩ := PU8.Lib.exists_list (Q := P) ⟨⟨s, s.finite_toSet, hs⟩, hP2⟩
  obtain ⟨κ, fκ, w, hw, rfl⟩ := PU8.Lib.exists_list (Q := Q) ⟨⟨s', s'.finite_toSet, hs'⟩, hQ2⟩
  obtain ⟨σ, hσ⟩ := iso_data hv.2 hw.2 φ
  have hV := vertices_of_list v hv.2
  have hW := vertices_of_list w hw.2
  have hb := hP.vertices
  rw [hV] at hb
  have : Nonempty ι := by
    obtain ⟨j, -⟩ : p oneFn ∈ Set.range v := hb.mapsTo (hG.basic_sub (one_basic m n K))
    exact ⟨j⟩
  choose! i hi using fun F (hF : F ∈ G) => (hb.mapsTo (Finset.mem_coe.2 hF) : p F ∈ Set.range v)
  have back : ∀ j, ∃ F ∈ G, i F = j := fun j => by
    obtain ⟨F, hF, h1⟩ := hb.surjOn ⟨j, rfl⟩
    exact ⟨F, hF, hv.2.injective ((hi F hF).trans h1)⟩
  refine ⟨fun F => w (σ (i F)), ?_, fun F hF => ?_, ?_⟩
  · rw [hW]
    refine ⟨fun F _ => ⟨_, rfl⟩, fun F hF F₁ hF₁ h1 => hb.injOn hF hF₁ ?_, ?_⟩
    · rw [← hi F hF, ← hi F₁ hF₁, σ.injective (hw.2.injective h1)]
    · rintro _ ⟨j, rfl⟩
      obtain ⟨F, hF, h1⟩ := back (σ.symm j)
      exact ⟨F, hF, by simp only [h1, Equiv.apply_symm_apply]⟩
  · obtain ⟨-, A, h1, h2⟩ := hσ _ (PU8.Lib.singleton_face hv.2 (i F))
    exact ⟨A, by rw [h1, Set.image_singleton, convexHull_singleton, hi F hF], by rw [h2, Set.image_singleton, Set.image_singleton, convexHull_singleton]⟩
  · have key : ∀ ε : Dual ℝ Fn, (ε : Fn → ℝ) ∈ E m n K → ∃ l : Dual ℝ (Fin 5 → ℝ),
        (∀ F ∈ G, (ε F = 0 → l (lift (w (σ (i F)))) = 0) ∧ (0 < ε F → 0 < l (lift (w (σ (i F)))))) ∧
        (∀ y ∈ convexHull ℝ (Set.range w), 0 ≤ l (lift y)) ∧
        ∃ A : FaceLattice (convexHull ℝ (Set.range v)), (A : Set (Fin 4 → ℝ)) = {x | x ∈ convexHull ℝ (Set.range v) ∧ ε (e.symm (lift x)) = 0} ∧
          (φ A : Set (Fin 4 → ℝ)) = {y | y ∈ convexHull ℝ (Set.range w) ∧ l (lift y) = 0} := by
      intro ε hε
      let L : (ℝ × (Fin 4 → ℝ)) →ₗ[ℝ] ℝ := (ε.comp e.symm.toLinearMap).comp (consE 4).toLinearMap
      have hL : ∀ x, L (1, x) = ε (e.symm (lift x)) := fun x => rfl
      have val : ∀ F ∈ G, ∃ c : ℝ, 0 < c ∧ ε F = c * L (1, v (i F)) := fun F hF => by
        obtain ⟨c, hc, h1⟩ := hP.multiple F hF
        refine ⟨c, hc, ?_⟩
        have h2 : F = c • e.symm (lift (p F)) := by rw [← map_smul, ← h1, LinearEquiv.symm_apply_apply]
        rw [hL, hi F hF]
        conv_lhs => rw [h2]
        rw [map_smul, smul_eq_mul]
      have nn : ∀ j, 0 ≤ L (1, v j) := fun j => by
        obtain ⟨F, hF, rfl⟩ := back j
        obtain ⟨c, hc, h1⟩ := val F hF
        have h2 := (hG.extreme F hF).2.1 _ hε
        rw [h1] at h2
        exact nonneg_of_mul_nonneg_right h2 hc
      obtain ⟨hZ, A, h1, h2⟩ := hσ {j | L (1, v j) = 0} (PU8.Lib.isFace_iff.2 ⟨L, nn, rfl⟩)
      obtain ⟨L', n', h3⟩ := PU8.Lib.isFace_iff.1 hZ
      have h0 := PU8.Lib.hull_zero v L nn
      have h0' := PU8.Lib.hull_zero w L' n'
      have mem : ∀ j, L' (1, w (σ j)) = 0 ↔ L (1, v j) = 0 := fun j => by
        have : σ j ∈ σ '' {j | L (1, v j) = 0} ↔ σ j ∈ {j | L' (1, w j) = 0} := by rw [h3]
        rw [σ.injective.mem_set_image] at this
        exact this.symm
      refine ⟨L'.comp (consE 4).symm.toLinearMap, fun F hF => ?_, fun y hy => h0'.1 y hy, A, ?_, ?_⟩
      · obtain ⟨c, hc, h4⟩ := val F hF
        show (ε F = 0 → L' (1, w (σ (i F))) = 0) ∧ (0 < ε F → 0 < L' (1, w (σ (i F))))
        rw [h4]
        refine ⟨fun h5 => (mem _).2 ((mul_eq_zero.1 h5).resolve_left hc.ne'), fun h5 => (n' _).lt_of_ne' fun h6 => ?_⟩
        rw [(mem _).1 h6, mul_zero] at h5
        exact lt_irrefl _ h5
      · rw [h1, ← h0.2]; rfl
      · rw [h2, h3, ← h0'.2]; rfl
    choose ε' h1 using fun ε : Dual ℝ Fn => exists_prop_of_imp (key ε)
    exact ⟨ε', fun ε hε F hF => (h1 ε hε).1 F hF, fun ε hε => (h1 ε hε).2⟩

/-! ## Formula (14.3) for real coefficients -/

/-- Formula (14.3) with real numbers `a, b, A, B, L`. If `F` is the function `A(2x-a)² + B(2z-b)² - L`, then the values of `F` at the end forms `ρ₋, ρ₊, σ₋, σ₊` are
`4A(1+a)`, `4A(2m+1-a)`, `4B(1+b)`, `4B(2n+1-b)`. -/
def Eq_14_3_real : Prop := ∀ (m n : ℤ) (a b A B L : ℝ) (F : Fn), (∀ x z : ℝ, ev F x z = A * (2 * x - a) ^ 2 + B * (2 * z - b) ^ 2 - L) →
  rhoM F = 4 * A * (1 + a) ∧ rhoP m F = 4 * A * (2 * m + 1 - a) ∧ sigM F = 4 * B * (1 + b) ∧ sigP n F = 4 * B * (2 * n + 1 - b)

/-- Printed words: "The function A(2x-a)²+B(2z-b)²-L has at the end forms, in the same order, the values 4A(1+a), 4A(2m+1-a), 4B(1+b), 4B(2n+1-b)."
HAND PROOF. The end forms are the differences of F across the ends of the grid. In ρ₋(F) = F(-1,0) - F(0,0) the terms with z and L cancel, and A((-2-a)² - a²) = 4A(1+a) is left. In ρ₊(F) = F(m+1,0) - F(m,0) what is left is
A((2m+2-a)² - (2m-a)²) = 2A(4m+2-2a) = 4A(2m+1-a). For σ₋ and σ₊ exchange x and z, a and b, A and B, m and n.
FIDELITY. The print puts no condition on the numbers a, b, A, B, L, and here they are any real numbers. As in print, m and n are integers; the bound m, n ≥ 11 is not needed. The function is given by its values at all real points (x, z), and each choice of the
five numbers gives such an F, with the coefficients Aa²+Bb²-L, -4Aa, 4A, -4Bb, 4B. `eq_14_3` in `AsPrinted.lean` is the case in which the five numbers are integers. -/
theorem eq_14_3_real : Eq_14_3_real := by
  intro m n a b A B L F h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [rhoM, rhoP, sigM, sigP, h] <;> ring

end UniquePolytopes.AsPrinted.Section14
