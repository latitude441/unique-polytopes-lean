/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

## Hand proof

This is the printed proof of the first count at the beginning of Section 7: Theorem 1.2 with the exponent 1 in place of 4.

1. The family. For large N choose n prime to 5 with n close to N / log N. Put N' = N - (d - 4) and k = N' - 8n. Table 3.2 allows any set T of k cells among M(n) = n * floor((n - 46) / 2) cells, because k is of the size N and M(n) / k is of the size N / (2 log^2 N), which tends to infinity. By Theorem 3.4 each polytope P_{n,T} is projectively unique and has N' vertices (2n points v_t and u_r, 6n caps of the types X, X', D, D', and k caps O).

2. Eight vertices determine the projective map. Let two of these polytopes, for the sets T and T', be combinatorially equivalent. Then a projective map H carries the second one onto the first one. We claim that the images of v_0, v_1, v_2, v_3 and u_0, u_1, u_2, u_3 determine H. Let g, g' be two linear bijections of R^5 that give the same eight images. Then the map g^-1 g' keeps the lines of the eight vectors. The vectors of v_0, v_1, v_2 are a basis of the space V^0 of the vectors (s, y, 0), and v_3 = v_0 - p v_1 + p v_2 with p = 1 + 2 cos(2 pi / n), which is not 0. A linear map that keeps the lines of three basis vectors and of a vector with no zero coordinate is a scalar on their span. So g^-1 g' is a scalar on V^0, and in the same way it is a scalar on the space U^0 of the vectors (s, 0, z). Both spaces contain the vector (1, 0, 0), so the two scalars are equal. Since V^0 + U^0 = R^5, the map is a scalar on R^5, and H is determined.

3. The number of sets T' in one type. Fix one polytope P_{n,T} in each type. By 2 there are at most N^8 choices for H, because each of the eight images is one of at most N vertices of P_{n,T}. The inverse of H then gives the vertices of P_{n,T'}. The vertices determine T': the cap O(i, j) is the only possible vertex whose hole is exactly the one cell (i, j). So each type contains at most N^8 of the polytopes, and there are at least N^-8 * binomial(M(n), k) types.

4. Pyramids. By Lemma 2.1 a pyramid over a projectively unique polytope is projectively unique, and the pyramids over polytopes of different types have different types. We take d - 4 pyramids one after the other. Each one adds one dimension and one vertex.

5. The estimate. We have binomial(M, k) >= (M / k)^k. The logarithm of N^-8 (M(n) / k)^k is k (log N - 2 log log N - O(1)) - 8 log N, and k = N - O(N / log N). So it is (1 - o(1)) N log N, and it is at least (1 - ε) N log N for all large N.

## Fidelity statement

The printed statement (the first count, Section 7):

Let $d\ge4$ and $\varepsilon>0$. For all sufficiently large $N$ there are at least $N^{(1-\varepsilon)N}$ projectively unique
$d$-polytopes with exactly $N$ vertices, no two of them combinatorially equivalent.

The Lean statement and all differences:

- `thm_count_short` has the statement of `UniquePolytopes.thm_count`, word for word. The last line of this file checks this.
- The polytopes are given as a list `v 0, ..., v (K - 1)`. Each `v t` is the list of the N vertices of a polytope in `R^d`, and `K` is at least `N ^ ((1 - ε) N)`.
- `IsPolytope` says that the N points are the vertices of a polytope of full dimension d. So "exactly N vertices" is a part of it.
- `ProjectivelyUnique` is the labelled definition of Section 2: each isomorphism of face lattices is induced by a projective map.
- "No two of them combinatorially equivalent" is the last part: for `t ≠ t'` there is no isomorphism of the face lattices.
- "For all sufficiently large N" is `∃ N0, ∀ N ≥ N0`.
- AI reader verdict: SAME.

## Results used

Facts from other parts of the library: Theorem 3.4 on the polytopes P_{n,T}, the existence of the sets T, Lemma 2.1 on pyramids, and the fact that a combinatorial equivalence can be composed and inverted.
The proof in Lean uses explicit numbers in place of o(1) and O(1): it states one threshold for the losses in step 5.
-/

namespace ShortProofs.Count

open PU6 (IsPolytope ProjectivelyUnique CombEquiv)
open PT4.Cap (Cl th)
open PT4.Lnk (P Allowed Vx pr v)
open PT4.Cap.Cnt (ce_refl ce_symm ce_trans)

noncomputable section

set_option maxHeartbeats 1600000

private abbrev H := ℝ × (Fin 4 → ℝ)
private def o : H := (1, 0)
private def lift4 (p : Fin 4 → ℝ) : H := (1, p)
private def ray (g : H ≃ₗ[ℝ] H) (p : H) := ∃ a : ℝ, g p = a • p

-- The vector (1, v_i) of the vertex number i of a regular polygon.
private def tip (n i : ℕ) : ℝ × (Fin 2 → ℝ) := (1, v (i : ZMod n))

-- Three vertices are not on a line, so v_0, v_1, v_2 give a basis.
private lemma tips {n : ℕ} [NeZero n] (hn : 42 ≤ n) :
    LinearIndependent ℝ (fun i : Fin 3 => tip n i) := by
  apply linearIndependent_of_top_le_span_of_card_eq_finrank
  · by_contra h
    obtain ⟨f, hf, hs⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr (fun e => h e.ge))
    have hc := (PT4.Cap.level_pos (n := n) (by omega)).2.2.2.2.ne'
    have fx : ∀ x : ℝ × (Fin 2 → ℝ), f x = x.1 * f (1, 0) + x.2 0 * f (0, ![1, 0]) + x.2 1 * f (0, ![0, 1]) := by
      intro x
      have e : x = x.1 • ((1, 0) : ℝ × (Fin 2 → ℝ)) + x.2 0 • ((0, ![1, 0]) : ℝ × (Fin 2 → ℝ)) +
          x.2 1 • ((0, ![0, 1]) : ℝ × (Fin 2 → ℝ)) := by
        apply Prod.ext
        · simp
        · funext i; fin_cases i <;> simp
      conv_lhs => rw [e]
      simp only [map_add, map_smul, smul_eq_mul]
    have at_i : ∀ i : Fin 3, f (0, ![1, 0]) * Real.cos (PT4.Cap.ang ((i.val : ℕ) : ZMod n) + th n / 2) +
        f (0, ![0, 1]) * Real.sin (PT4.Cap.ang ((i.val : ℕ) : ZMod n) + th n / 2) = -(f (1, 0) * Real.cos (th n / 2)) := by
      intro i
      have h0 : f (tip n i) = 0 := hs (Submodule.subset_span ⟨i, rfl⟩)
      rw [fx] at h0
      simp only [tip, v, Matrix.cons_val_zero, Matrix.cons_val_one] at h0
      have k1 := div_mul_cancel₀ (Real.cos (PT4.Cap.ang ((i.val : ℕ) : ZMod n) + th n / 2)) hc
      have k2 := div_mul_cancel₀ (Real.sin (PT4.Cap.ang ((i.val : ℕ) : ZMod n) + th n / 2)) hc
      linear_combination Real.cos (th n / 2) * h0 - f (0, ![1, 0]) * k1 - f (0, ![0, 1]) * k2
    have ne := fun (i j : ℕ) (h : i < j) (h' : j < 42) => PT4.Lnk.Ker.small_ne (n := n) hn i j h h'
    obtain ⟨z0, z1⟩ := PT4.Cap.Ker.circle3 _ _ _ (ne 0 1 (by omega) (by omega)) (ne 0 2 (by omega) (by omega))
      (ne 1 2 (by omega) (by omega)) _ _ _ _ (at_i 0) (at_i 1) (at_i 2)
    have h1 := at_i 0
    rw [z0, z1] at h1
    have z2 : f (1, 0) = 0 := by
      have : f (1, 0) * Real.cos (th n / 2) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hc
    apply hf
    refine LinearMap.ext fun x => ?_
    rw [fx, z0, z1, z2, mul_zero, mul_zero, mul_zero, add_zero, add_zero]
    rfl
  · simp

-- The fourth vertex has no zero coordinate: v_3 = v_0 - p v_1 + p v_2 with p = 1 + 2 cos(2π/n).
private lemma fourth {n : ℕ} [NeZero n] (hn : 42 ≤ n) :
    0 < 1 + 2 * Real.cos (th n) ∧
    tip n 3 = tip n 0 - (1 + 2 * Real.cos (th n)) • tip n 1 + (1 + 2 * Real.cos (th n)) • tip n 2 := by
  have hp := (PT4.Cap.level_pos (n := n) (by omega)).2.2.2.1
  have e : ∀ k : ℕ, k < 42 → PT4.Cap.ang ((k : ℕ) : ZMod n) = k * th n :=
    fun k hk => PT4.Cap.Cnt.ang_small k (by omega)
  refine ⟨by linarith, ?_⟩
  let A := th n + th n / 2
  have a0 : PT4.Cap.ang ((0 : ℕ) : ZMod n) + th n / 2 = A - th n := by rw [e 0 (by omega)]; push_cast; ring
  have a1 : PT4.Cap.ang ((1 : ℕ) : ZMod n) + th n / 2 = A := by rw [e 1 (by omega)]; push_cast; ring
  have a2 : PT4.Cap.ang ((2 : ℕ) : ZMod n) + th n / 2 = A + th n := by rw [e 2 (by omega)]; push_cast; ring
  have a3 : PT4.Cap.ang ((3 : ℕ) : ZMod n) + th n / 2 = A + th n + th n := by rw [e 3 (by omega)]; push_cast; ring
  have q := Real.sin_sq_add_cos_sq (th n)
  apply Prod.ext
  · simp [tip]
  · refine funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · simp only [tip, v, a0, a1, a2, a3, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Real.cos_add, Real.sin_add, Real.cos_sub]
      linear_combination (-Real.cos A / Real.cos (th n / 2)) * q
    · simp only [tip, v, a0, a1, a2, a3, Prod.snd_add, Prod.snd_sub, Prod.smul_snd, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, Real.cos_add, Real.sin_add, Real.sin_sub]
      linear_combination (-Real.sin A / Real.cos (th n / 2)) * q

-- A linear map that keeps the four lines of a projective frame is a scalar on their span.
private lemma frame {n : ℕ} [NeZero n] (hn : 42 ≤ n) (g : H ≃ₗ[ℝ] H)
    (J : (ℝ × (Fin 2 → ℝ)) →ₗ[ℝ] H) (hJ : Function.Injective J)
    (hr : ∀ i : Fin 4, ray g (J (tip n i))) : ∃ a : ℝ, ∀ x, g (J x) = a • J x := by
  have li := tips hn
  obtain ⟨hp, h3⟩ := fourth hn
  set p := 1 + 2 * Real.cos (th n) with hpdef
  obtain ⟨a0, e0⟩ := hr 0
  obtain ⟨a1, e1⟩ := hr 1
  obtain ⟨a2, e2⟩ := hr 2
  obtain ⟨a3, e3⟩ := hr 3
  change g (J (tip n 0)) = a0 • J (tip n 0) at e0
  change g (J (tip n 1)) = a1 • J (tip n 1) at e1
  change g (J (tip n 2)) = a2 • J (tip n 2) at e2
  change g (J (tip n 3)) = a3 • J (tip n 3) at e3
  have rel : (a3 - a0) • tip n 0 + (p * (a1 - a3)) • tip n 1 + (p * (a3 - a2)) • tip n 2 = 0 := by
    apply hJ
    rw [h3] at e3
    simp only [map_add, map_sub, map_smul, e0, e1, e2] at e3
    simp only [map_add, map_smul, map_zero]
    calc
      _ = a3 • (J (tip n 0) - p • J (tip n 1) + p • J (tip n 2)) -
          (a0 • J (tip n 0) - p • a1 • J (tip n 1) + p • a2 • J (tip n 2)) := by module
      _ = 0 := by rw [e3, sub_self]
  have z := Fintype.linearIndependent_iff.mp li ![a3 - a0, p * (a1 - a3), p * (a3 - a2)]
    (by rw [Fin.sum_univ_three]; exact rel)
  have z0 : a3 - a0 = 0 := z 0
  have z1 : p * (a1 - a3) = 0 := z 1
  have z2 : p * (a3 - a2) = 0 := z 2
  have w1 := (mul_eq_zero.mp z1).resolve_left hp.ne'
  have w2 := (mul_eq_zero.mp z2).resolve_left hp.ne'
  obtain rfl : a1 = a0 := by linarith
  obtain rfl : a2 = a1 := by linarith
  let B := basisOfLinearIndependentOfCardEqFinrank li (by simp)
  have eq : g.toLinearMap ∘ₗ J = a2 • J := by
    refine B.ext fun i => ?_
    have hB : B i = tip n i := by simp [B]
    rw [hB]
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
  exact ⟨a2, fun x => LinearMap.congr_fun eq x⟩

private abbrev Eight := Fin 4 ⊕ Fin 4

private def mark {n : ℕ} (S : Finset (Cl n)) : Eight → Vx n S
  | .inl i => .inl (.inl ((i.val : ℕ) : ZMod n))
  | .inr i => .inl (.inr ((i.val : ℕ) : ZMod n))

-- The span of (1, V) and the span of (1, U).
private def spanV : (ℝ × (Fin 2 → ℝ)) →ₗ[ℝ] H :=
  { toFun := fun x => (x.1, pr x.2 0)
    map_add' := by
      intro x y
      apply Prod.ext
      · rfl
      · funext i; fin_cases i <;> simp [pr]
    map_smul' := by
      intro c x
      apply Prod.ext
      · rfl
      · funext i; fin_cases i <;> simp [pr] }

private def spanU : (ℝ × (Fin 2 → ℝ)) →ₗ[ℝ] H :=
  { toFun := fun x => (x.1, pr 0 x.2)
    map_add' := by
      intro x y
      apply Prod.ext
      · rfl
      · funext i; fin_cases i <;> simp [pr]
    map_smul' := by
      intro c x
      apply Prod.ext
      · rfl
      · funext i; fin_cases i <;> simp [pr] }

-- The scalars agree on the common line, and the two spans together are the whole space.
private lemma scalar {n : ℕ} [NeZero n] (hn : 42 ≤ n) (g : H ≃ₗ[ℝ] H)
    (left : ∀ i : Fin 4, ray g (lift4 (pr (v ((i.val : ℕ) : ZMod n)) 0)))
    (right : ∀ i : Fin 4, ray g (lift4 (pr 0 (v ((i.val : ℕ) : ZMod n))))) :
    ∃ a : ℝ, ∀ p, g p = a • p := by
  have injV : Function.Injective spanV := by
    intro x y h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine Prod.ext (show x.1 = y.1 from h1) ?_
    funext i
    fin_cases i
    · exact congrFun h2 0
    · exact congrFun h2 1
  have injU : Function.Injective spanU := by
    intro x y h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    refine Prod.ext (show x.1 = y.1 from h1) ?_
    funext i
    fin_cases i
    · exact congrFun h2 2
    · exact congrFun h2 3
  obtain ⟨a, ha⟩ := frame hn g spanV injV left
  obtain ⟨b, hb⟩ := frame hn g spanU injU right
  have eV : spanV (1, 0) = o := by
    apply Prod.ext
    · rfl
    · funext i; fin_cases i <;> rfl
  have eU : spanU (1, 0) = o := by
    apply Prod.ext
    · rfl
    · funext i; fin_cases i <;> rfl
  have ab : a = b := by
    have h1 := ha (1, 0)
    have h2 := hb (1, 0)
    rw [eV] at h1
    rw [eU] at h2
    simpa [o] using congrArg Prod.fst (h1.symm.trans h2)
  subst b
  refine ⟨a, fun p => ?_⟩
  have decomp : p = spanV (p.1, ![p.2 0, p.2 1]) + spanU (0, ![p.2 2, p.2 3]) := by
    apply Prod.ext
    · simp [spanV, spanU]
    · funext i; fin_cases i <;> simp [spanV, spanU, pr]
  rw [decomp, map_add, ha, hb, smul_add]

-- Optional cells are recognisable in the common set of possible vertices.
private lemma recover {n : ℕ} {A S T : Finset (Cl n)}
    (hinj : Function.Injective (P A)) (hs : S ⊆ A) (ht : T ⊆ A)
    (h : ∀ i, ∃ j, P S i = P T j) : S ⊆ T := by
  intro c hc
  let s : S := ⟨c, hc⟩
  let a : A := ⟨c, hs hc⟩
  obtain ⟨j, hj⟩ := h (.inr (.inr s))
  rcases j with j | (j | j)
  · have e : (Sum.inr (Sum.inr a) : Vx n A) = .inl j := by
      apply hinj
      cases j <;> exact hj
    cases e
  · have e : (Sum.inr (Sum.inr a) : Vx n A) = .inr (.inl j) := by apply hinj; exact hj
    cases e
  · let b : A := ⟨j.val, ht j.property⟩
    have e : (Sum.inr (Sum.inr a) : Vx n A) = .inr (.inr b) := by apply hinj; exact hj
    have ec : c = j.val := congrArg Subtype.val (Sum.inr.inj (Sum.inr.inj e))
    exact ec.symm ▸ j.property

private lemma same_points {I J : Type} {p : I → Fin 4 → ℝ} {q : J → Fin 4 → ℝ}
    (σ : I ≃ J) (g : H ≃ₗ[ℝ] H) (k : I → ℝ)
    (hg : ∀ i, 0 < k i ∧ g (lift4 (p i)) = k i • lift4 (q (σ i)))
    (sc : ∃ a : ℝ, ∀ x, g x = a • x) : ∀ i, p i = q (σ i) := by
  obtain ⟨a, ha⟩ := sc
  intro i
  have e := (hg i).2
  rw [ha] at e
  have ak : a = k i := by simpa [lift4] using congrArg Prod.fst e
  rw [ak] at e
  have eq := smul_right_injective _ (hg i).1.ne' e
  exact congrArg Prod.snd eq

private lemma multiplicity {n N k : ℕ} [NeZero n] (hn : 42 ≤ n)
    (h5 : n.Coprime 5) (hN : 8*n + k ≤ N) (A : Finset (Cl n)) (hA : Allowed A)
    (S : ↥(A.powersetCard k)) :
    Nat.card {T : ↥(A.powersetCard k) // CombEquiv (P S.val) (P T.val)} ≤ N^8 := by
  classical
  let D := ↥(A.powersetCard k)
  have sub : ∀ T : D, T.val ⊆ A := fun T => (Finset.mem_powersetCard.mp T.property).1
  have good : ∀ T : D, Allowed T.val := fun T c hc => hA c (sub T hc)
  have inj := (PT4.Lnk.theorem1 hn h5 A hA).1.2.injective
  obtain ⟨hp, _, hc⟩ := PT4.Lnk.theorem1 hn h5 S.val (good S)
  let F := {T : D // CombEquiv (P S.val) (P T.val)}
  have maps : ∀ T : F, ∃ σ : Vx n T.val.val ≃ Vx n S.val,
      PU6.IsCombIso (P T.val.val) (P S.val) σ := fun T => ce_symm T.property
  choose σ hσ using maps
  have uniqueCode : Function.Injective
      (fun T : F => fun i : Eight => σ T (mark T.val.val i)) := by
    intro T U e
    let ρ := (σ T).trans (σ U).symm
    have hρ : PU6.IsCombIso (P T.val.val) (P U.val.val) ρ :=
      PT4.G.comb_trans (hσ T) (PT4.G.comb_symm (hσ U))
    have fixed : ∀ i, ρ (mark T.val.val i) = mark U.val.val i := by
      intro i
      have he : σ T (mark T.val.val i) = σ U (mark U.val.val i) := congrFun e i
      exact (congrArg (σ U).symm he).trans ((σ U).symm_apply_apply _)
    have pu := (PT4.Lnk.theorem1 hn h5 _ (good T.val)).2.1
    have poly := (PT4.Lnk.theorem1 hn h5 _ (good U.val)).1
    obtain ⟨g, l, hg⟩ := pu _ _ poly ρ hρ
    have hr : ∀ i, ray g (lift4 (P T.val.val (mark T.val.val i))) := by
      intro i
      refine ⟨l (mark T.val.val i), ?_⟩
      have hi := (hg (mark T.val.val i)).2
      rw [fixed] at hi
      cases i <;> exact hi
    have sc := scalar hn g (fun i => hr (.inl i)) (fun i => hr (.inr i))
    have eq := same_points (p := P T.val.val) (q := P U.val.val) ρ g l hg sc
    apply Subtype.ext
    apply Subtype.ext
    apply le_antisymm
    · exact recover inj (sub T.val) (sub U.val) (fun i => ⟨_, eq i⟩)
    · apply recover inj (sub U.val) (sub T.val)
      intro j
      refine ⟨ρ.symm j, ?_⟩
      simpa using (eq (ρ.symm j)).symm
  rw [Nat.card_eq_fintype_card] at hc ⊢
  refine (Fintype.card_le_of_injective _ uniqueCode).trans ?_
  rw [Fintype.card_fun, hc, (Finset.mem_powersetCard.mp S.property).2]
  have h8 : Fintype.card Eight = 8 := by simp [Eight]
  rw [h8]
  exact Nat.pow_le_pow_left hN 8

private def Family (K M d : ℕ) : Prop :=
  ∃ w : Fin K → Fin M → Fin d → ℝ,
    (∀ i, IsPolytope (w i) ∧ ProjectivelyUnique (w i)) ∧
    ∀ i j, i ≠ j → ¬ CombEquiv (w i) (w j)

private lemma relabel {K M d : ℕ} (I : Fin K → Type) [∀ i, Fintype (I i)]
    (w : ∀ i, I i → Fin d → ℝ) (hc : ∀ i, Fintype.card (I i) = M)
    (hp : ∀ i, IsPolytope (w i) ∧ ProjectivelyUnique (w i))
    (hd : ∀ i j, i ≠ j → ¬ CombEquiv (w i) (w j)) : Family K M d := by
  let e (i : Fin K) : Fin M ≃ I i := (finCongr (hc i).symm).trans (Fintype.equivFin _).symm
  let u (i : Fin K) := fun x => w i (e i x)
  have he : ∀ i, PU6.IsCombIso (u i) (w i) (e i) :=
    fun i => PT4.G.face_rename (w i) (e i)
  refine ⟨u, fun i => ⟨PT4.G.poly_rename (hp i).1 (e i), ?_⟩, ?_⟩
  · intro J _ q hq σ hσ
    obtain ⟨g, l, hg⟩ := (hp i).2 J q hq ((e i).symm.trans σ)
      (PT4.G.comb_trans (PT4.G.comb_symm (he i)) hσ)
    refine ⟨g, fun x => l (e i x), fun x => ?_⟩
    simpa only [u, Equiv.trans_apply, Equiv.symm_apply_apply] using hg (e i x)
  · intro i j hij h
    have equiv : ∀ a, CombEquiv (u a) (w a) := fun a => ⟨e a, he a⟩
    exact hd i j hij (ce_trans (ce_symm (equiv i)) (ce_trans h (equiv j)))

private lemma pyramid {I : Type} {d : ℕ} (w : I → Fin d → ℝ) :
    PL.U1.IsPyramidOver w (PT4.G.pyr w) := by
  let L : (Fin d → ℝ) →ₗ[ℝ] (Fin (d+1) → ℝ) :=
    { toFun := fun x => Fin.snoc (α := fun _ => ℝ) x 0
      map_add' := by
        intro x y
        funext j
        refine Fin.lastCases ?_ (fun j => ?_) j <;> simp
      map_smul' := by
        intro c x
        funext j
        refine Fin.lastCases ?_ (fun j => ?_) j <;> simp }
  refine ⟨L.toAffineMap, ?_, fun _ => rfl, ?_⟩
  · intro x y h
    change (Fin.snoc (α := fun _ => ℝ) x 0 : Fin (d+1) → ℝ) =
      Fin.snoc (α := fun _ => ℝ) y 0 at h
    funext j
    simpa using congrFun h j.castSucc
  · rintro ⟨x, hx⟩
    change (Fin.snoc (α := fun _ => ℝ) x 0 : Fin (d+1) → ℝ) = PT4.G.pyr w none at hx
    have e := congrFun hx (Fin.last d)
    simp [PT4.G.pyr] at e

private lemma pyramids {K M d : ℕ} (h : Family K M d) (r : ℕ) :
    Family K (M+r) (d+r) := by
  induction r with
  | zero => exact h
  | succ r ih =>
    obtain ⟨w, hp, hd⟩ := ih
    refine relabel (fun _ : Fin K => Option (Fin (M+r))) (fun i => PT4.G.pyr (w i))
      (fun _ => by simp [Nat.add_assoc]) (fun i => ?_) ?_
    · exact PL.U1.lem_pyramid_a (hp i).1 (hp i).2 (pyramid (w i))
    · intro i j hij he
      exact hd i j hij (PL.U1.lem_pyramid_b (pyramid (w i)) (pyramid (w j)) he)

private lemma finite_count {n N k K : ℕ} (hn : 42 ≤ n)
    (h5 : n.Coprime 5) (hN : 8*n + k ≤ N)
    (hK : K * N^8 ≤ (n * ((n-46)/2)).choose k) : Family K (8*n+k) 4 := by
  classical
  let : NeZero n := ⟨by omega⟩
  obtain ⟨A, hA, hc⟩ := PT4.Lnk.exists_T (n := n) (n * ((n-46)/2)) le_rfl
  let D := ↥(A.powersetCard k)
  have good : ∀ T : D, Allowed T.val :=
    fun T c h => hA c ((Finset.mem_powersetCard.mp T.property).1 h)
  have hsize : K * N^8 ≤ Fintype.card D := by
    unfold D
    rw [Fintype.card_coe, Finset.card_powersetCard, hc]
    exact hK
  obtain ⟨f, hf⟩ := PT4.Cap.Cnt.classes (fun S T : D => CombEquiv (P S.val) (P T.val))
    (fun _ => ce_refl _) (fun _ _ h => ce_symm h) (fun _ _ _ h h' => ce_trans h h')
    (N^8) (pow_pos (by omega) _) (multiplicity hn h5 hN A hA) K hsize
  refine relabel (fun i => Vx n (f i).val) (fun i => P (f i).val) ?_ ?_ hf
  · intro i
    have h := (PT4.Lnk.theorem1 hn h5 _ (good (f i))).2.2
    rw [Nat.card_eq_fintype_card, (Finset.mem_powersetCard.mp (f i).property).2] at h
    exact h
  · intro i
    obtain ⟨hp, hu, _⟩ := PT4.Lnk.theorem1 hn h5 _ (good (f i))
    exact ⟨hp, hu⟩

-- Count a subset with a distinguished element in two ways.
private lemma marked_choose (M k : ℕ) :
    (M+1).choose (k+1) * (k+1) = (M+1) * M.choose k := by
  induction M generalizing k with
  | zero => cases k <;> simp [Nat.choose]
  | succ M ih =>
    cases k with
    | zero => simp
    | succ k =>
      conv_lhs => rw [Nat.choose_succ_succ]
      have he : (M+1) * (M+1).choose (k+1) =
          (M+1) * (M.choose k + M.choose (k+1)) := by rw [Nat.choose_succ_succ]
      linarith only [ih k, ih (k+1), he]

private lemma choose_lower (x : ℝ) (hx : 1 ≤ x) (M k : ℕ) (h : x * k ≤ M) :
    x ^ k ≤ (M.choose k : ℝ) := by
  induction k generalizing M with
  | zero => simp
  | succ k ih =>
    cases M with
    | zero =>
      push_cast at h
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    | succ M =>
      push_cast at h
      have h' := ih M (by linarith)
      have he : ((M+1).choose (k+1) : ℝ) * ((k : ℝ)+1) =
          ((M : ℝ)+1) * (M.choose k : ℝ) := by exact_mod_cast marked_choose M k
      have hx₀ : 0 < x := by linarith
      refine le_of_mul_le_mul_right ?_ (show 0 < (k : ℝ)+1 by positivity)
      rw [he, pow_succ, mul_assoc, mul_comm ((M : ℝ)+1)]
      exact mul_le_mul h' h (by positivity) (by positivity)

-- A concrete threshold for the logarithmic losses.
private lemma log_bound {N δ : ℝ} (hN : 0 < N) (hd : 0 < δ)
    (h : 6912 / δ^3 ≤ Real.log N) : 256 * (Real.log N)^2 ≤ N ^ δ := by
  rw [div_le_iff₀ (by positivity : 0 < δ^3)] at h
  have hl : 0 < Real.log N := pos_of_mul_pos_left (by linarith : 0 < Real.log N * δ^3)
    (by positivity)
  let y := Real.log N * δ / 3
  have hy : 0 ≤ y := by unfold y; positivity
  have he : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
  calc
    256 * (Real.log N)^2 ≤ y^3 := by
      unfold y
      linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (Real.log N))]
    _ ≤ (Real.exp y)^3 := pow_le_pow_left₀ hy he 3
    _ = N ^ δ := by
      rw [Real.rpow_def_of_pos hN, show Real.log N * δ = y + y + y by unfold y; ring,
        Real.exp_add, Real.exp_add]
      ring

private lemma parameters (r N : ℕ) (δ : ℝ) (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hN : 2 ≤ (N : ℝ)) (hl : (64 + 2*(r : ℝ)) / δ ≤ Real.log N)
    (hb : 256 * (Real.log N)^2 ≤ (N : ℝ)^δ) :
    ∃ n k : ℕ, 42 ≤ n ∧ n.Coprime 5 ∧ 8*n+k+r = N ∧
      (1-δ)*(N : ℝ) ≤ k ∧ 9 ≤ δ * (N : ℝ) ∧
      (N : ℝ)^(1-δ) * (k : ℝ) ≤ ((n * ((n-46)/2) : ℕ) : ℝ) := by
  let L := Real.log N
  have hL : 0 < L := Real.log_pos (by linarith)
  have hδL : 64 + 2*(r : ℝ) ≤ L * δ := (div_le_iff₀ hd).mp hl
  have hL1 : 1 ≤ L := by
    linarith only [hδL, Nat.cast_nonneg (α := ℝ) r, mul_le_mul_of_nonneg_left hd' hL.le]
  have hpow : (N : ℝ)^δ ≤ N := by
    calc
      _ ≤ (N : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = _ := Real.rpow_one _
  have hlarge : 256 * L ≤ (N : ℝ) := by
    have hh : 256 * L^2 ≤ (N : ℝ) := hb.trans hpow
    linarith only [hh, mul_le_mul_of_nonneg_left hL1 hL.le]
  let q := ⌊(N : ℝ) / (5*L)⌋₊
  let n := 5*q + 1
  have hq₁ : (q : ℝ) * (5*L) ≤ N :=
    (le_div_iff₀ (by positivity : 0 < 5*L)).mp (Nat.floor_le (by positivity))
  have hq₂ : (N : ℝ) < ((q : ℝ)+1) * (5*L) :=
    (div_lt_iff₀ (by positivity : 0 < 5*L)).mp (Nat.lt_floor_add_one _)
  have en : (n : ℝ) = 5*(q : ℝ) + 1 := by simp [n]
  have hu : (n : ℝ) * L ≤ 2 * (N : ℝ) := by rw [en]; linarith
  have hv : (N : ℝ) ≤ 2 * (n : ℝ) * L := by rw [en]; linarith
  have hn : 128 ≤ n := by
    have hn' : (128 : ℝ) ≤ n := le_of_mul_le_mul_right (by linarith) hL
    exact_mod_cast hn'
  have hsmall : 16 * (n : ℝ) ≤ δ * N := by
    refine le_of_mul_le_mul_right ?_ hL
    have hh : 32 ≤ L * δ := by linarith [Nat.cast_nonneg (α := ℝ) r]
    linarith only [hu, mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) N)]
  have hr : 64 + 2*(r : ℝ) ≤ δ * (N : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right (show L ≤ (N : ℝ) by linarith) hd.le]
  have hsum : 8 * (n : ℝ) + r ≤ δ * N := by linarith
  have hfit : 8*n + r ≤ N := by
    have h : 8 * (n : ℝ) + r ≤ N := hsum.trans (mul_le_of_le_one_left (by positivity) (by linarith))
    exact_mod_cast h
  let k := N - (8*n + r)
  have ek : 8*n+k+r = N := by unfold k; omega
  have ek' : 8 * (n : ℝ) + k + r = N := by exact_mod_cast ek
  have h5 : n.Coprime 5 := by
    refine ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr ?_).symm
    unfold n
    omega
  refine ⟨n, k, by omega, h5, ek,
    by linarith, by linarith [Nat.cast_nonneg (α := ℝ) r], ?_⟩
  let M := n * ((n-46)/2)
  have hM : (n : ℝ) * n ≤ 4 * (M : ℝ) := by
    have h : n * n ≤ 4 * M := by
      unfold M
      have h' := Nat.mul_le_mul_left n (show n ≤ 4*((n-46)/2) by omega)
      linarith
    exact_mod_cast h
  have hNN : (N : ℝ) * N ≤ (M : ℝ) * (N : ℝ)^δ := by
    calc
      _ ≤ (2 * (n : ℝ) * L) * (2 * (n : ℝ) * L) :=
        mul_le_mul hv hv (by positivity) (by positivity)
      _ ≤ (M : ℝ) * (256 * L^2) := by
        linarith only [mul_le_mul_of_nonneg_right hM (sq_nonneg L),
          mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (sq_nonneg L)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  have hN0 : 0 < (N : ℝ) := by linarith
  have hk : (k : ℝ) ≤ N := by exact_mod_cast (show k ≤ N by omega)
  refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hN0 δ)
  calc
    (N : ℝ)^(1-δ) * k * (N : ℝ)^δ = ((N : ℝ)^(1-δ) * (N : ℝ)^δ) * k := by ring
    _ = (N : ℝ) * k := by rw [← Real.rpow_add hN0, sub_add_cancel, Real.rpow_one]
    _ ≤ (N : ℝ) * N := mul_le_mul_of_nonneg_left hk hN0.le
    _ ≤ _ := hNN

private lemma budget {N k M : ℕ} {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/4)
    (hN : 2 ≤ (N : ℝ)) (hk : (1-δ)*(N : ℝ) ≤ k) (h9 : 9 ≤ δ * (N : ℝ))
    (hm : (N : ℝ)^(1-δ) * (k : ℝ) ≤ M) :
    ∃ K : ℕ, (N : ℝ)^((1-3*δ)*N) ≤ K ∧ K * N^8 ≤ M.choose k := by
  have hN1 : 1 ≤ (N : ℝ) := by linarith
  have hN0 : 0 < (N : ℝ) := by linarith
  let x := (N : ℝ)^((1-3*δ)*N)
  have hx : 1 ≤ x := Real.one_le_rpow hN1 (mul_nonneg (by linarith) hN0.le)
  let K := ⌊x⌋₊ + 1
  have eK : (K : ℝ) = (⌊x⌋₊ : ℝ) + 1 := by simp [K]
  have hu : (K : ℝ) ≤ x * N := by
    rw [eK]
    linarith only [Nat.floor_le (show 0 ≤ x by linarith), hx,
      mul_le_mul_of_nonneg_left hN (show 0 ≤ x by linarith)]
  have he : (1-3*δ)*(N : ℝ) + 9 ≤ (1-δ)*k := by
    linarith only [mul_le_mul_of_nonneg_left hk (show 0 ≤ 1-δ by linarith), h9,
      mul_nonneg (sq_nonneg δ) hN0.le]
  have h9' : (N : ℝ)^9 = (N : ℝ)^(9 : ℝ) := by simp
  have hc : (K : ℝ) * (N : ℝ)^8 ≤ (M.choose k : ℝ) := by
    calc
      _ ≤ x * N * (N : ℝ)^8 := mul_le_mul_of_nonneg_right hu (by positivity)
      _ = x * (N : ℝ)^9 := by ring
      _ = (N : ℝ)^((1-3*δ)*N + 9) := by unfold x; rw [h9', Real.rpow_add hN0]
      _ ≤ (N : ℝ)^((1-δ)*(k : ℝ)) := Real.rpow_le_rpow_of_exponent_le hN1 he
      _ = ((N : ℝ)^(1-δ))^k := by rw [Real.rpow_mul hN0.le, Real.rpow_natCast]
      _ ≤ _ := choose_lower ((N : ℝ)^(1-δ)) (Real.one_le_rpow hN1 (by linarith)) M k hm
  refine ⟨K, ?_, by exact_mod_cast hc⟩
  rw [eK]
  exact (Nat.lt_floor_add_one x).le

theorem thm_count_short (d : ℕ) (hd : 4 ≤ d) (ε : ℝ) (hε : 0 < ε) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
    ∃ (K : ℕ) (v : Fin K → Fin N → Fin d → ℝ), (N : ℝ) ^ ((1 - ε) * N) ≤ K ∧
      (∀ t, IsPolytope (v t) ∧ ProjectivelyUnique (v t)) ∧ ∀ t t', t ≠ t' → ¬ CombEquiv (v t) (v t') := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
  let δ := min (ε/3) (1/4)
  have hd₀ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hd₁ : δ ≤ 1/4 := min_le_right _ _
  have hd₂ : δ ≤ ε/3 := min_le_left _ _
  let B := max ((64 + 2*(r : ℝ)) / δ) (6912 / δ^3)
  obtain ⟨N₀, h₀⟩ := exists_nat_ge (Real.exp B)
  refine ⟨max 2 N₀, fun N hN => ?_⟩
  have hn : 2 ≤ (N : ℝ) := by exact_mod_cast (show 2 ≤ N by omega)
  have hn₀ : 0 < (N : ℝ) := by linarith
  have hl : B ≤ Real.log N :=
    (Real.le_log_iff_exp_le hn₀).mpr (h₀.trans (by exact_mod_cast (show N₀ ≤ N by omega)))
  have hb := log_bound hn₀ hd₀ ((le_max_right _ _).trans hl)
  obtain ⟨n, k, h42, h5, he, hk, h9, hm⟩ :=
    parameters r N δ hd₀ hd₁ hn ((le_max_left _ _).trans hl) hb
  obtain ⟨K, hK, hc⟩ := budget hd₀ hd₁ hn hk h9 hm
  have fam := pyramids (finite_count h42 h5 (show 8*n+k ≤ N by omega) hc) r
  rw [he] at fam
  obtain ⟨w, hw, hw'⟩ := fam
  refine ⟨K, w, le_trans ?_ hK, hw, hw'⟩
  exact Real.rpow_le_rpow_of_exponent_le (by linarith)
    (mul_le_mul_of_nonneg_right (by linarith) hn₀.le)

end

end ShortProofs.Count

/-! The statement is the accepted one. -/

example : type_of% @UniquePolytopes.thm_count := @ShortProofs.Count.thm_count_short
