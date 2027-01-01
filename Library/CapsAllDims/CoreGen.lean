/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.Defs
public import Library.CapsAllDims.Base
public import Library.Caps.CountCore

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. A homogeneous polytope (HPoly) is a family x_i of vectors of a real space E that spans E, lies in an open half space, and for which each x_i has a linear form that is 0 at x_i and positive at all other x_j. It is projectively unique in the homogeneous sense (HPU) if every family x'_i in a space of the same dimension, for which each form H >= 0 on the x_i has a form H' >= 0 on the x'_i with the same zeros, satisfies x'_i = k_i*g(x_i) with one linear bijection g and numbers k_i > 0. The space of the polytopes of dimension 2(m+1) is Sp(m+1) = (R^2)^(m+1) x R; a point has m+1 plane parts y_0, ..., y_m and a height h. A cell t is an (m+1)-tuple of residues modulo n, and its form is TT_t(y,h) = h - sum_l d(t_l).y_l, where d(s) is the unit vector with the angle 2*pi*s/n. The forced vectors bs are the vertices pv(l,j) of m+1 regular n-gons in the planes and the images, under the maps emb(l) from R^5, of eight families of caps for each pair of planes (0, l+1). A cell is in FVd if it is in no hole of a forced cap. It is in Fr if for each l the residue t_0 - 3*t_(l+1) is that of a number c with 52 <= c <= n - 5. Bx(q,c) is the box of the cells c + a with integer vectors a, |a_i| < 150(m+1)q.  InBx(q,c,w) says that TT_c(w) = -1, that the height of w is positive, that TT_t(w) <= 0 only for cells t in the box, and that every vector on which all the forms vanish that vanish at w is a multiple of w.

count_core. There are A fixed vectors x0 and, for each of M places i, S vectors zeta_i(1..S), all different. A form cen_i has the value -1 at all vectors of the place i, and it is >= 0 at the vectors of the other places and at the fixed vectors. Each choice f of one vector for each place gives a family x_f of A + M vectors, which is a homogeneous polytope and projectively unique. The frame hypothesis says: if two linear maps, the second one injective, agree up to positive factors at the vectors x0(fr q) of the frame, they agree up to one positive factor.
Proof. Collect all A + M*S vectors in one family X. Two members on one ray are equal: a member with a negative value of cen_i is a vector of the place i, and equal values -1 make the factors equal; for two fixed vectors use that the vectors of a homogeneous polytope lie on different rays (nonprop). Make each x_f affine (affine_of_homog'); this gives polytopes v_f in R^d with A + M vertices, which are projectively unique, and linear bijections between the two pictures. Fix f0. If v_(f0) is combinatorially equivalent to v_f, projective uniqueness gives an injective linear map G_f that maps each vector x_(f0)(r) to a positive multiple of a member tau_f(r) of X, and the image of tau_f is the set of the members of x_f. The restriction of tau_f to the frame determines f: if tau_f and tau_f' agree on the frame, the frame hypothesis gives G_f = r*G_f' with r > 0, so tau_f = tau_f' by the statement on rays; then the sets of members of x_f and x_f' are equal, so f = f'. Hence the class of f0 has at most (A + M*S)^F members, where F is the number of frame vectors. There are S^M choices f, and K*(A + M*S)^F <= S^M, so there are K choices in different classes (classes).

emb_inj, emb_dec. emb(l) is injective, since its coordinates can be read off. Each x in Sp(m+1) is the sum of the image, under one emb(l0), of its part (y_0, 0, h) and of the images of the parts (0, y_(l+1), 0) under the emb(l).
frame_even. For each l the maps G1 emb(l) and G2 emb(l) on R^5 agree up to the given factors at three vertices of the first polygon and three of the second one. In R^5 this gives one factor (one_scale), namely the factor of the vertex 0 of the polygon 0. This factor does not depend on l, so emb_dec gives the statement on the whole space.

strip_fv, fr_fvd. The holes of the forced caps contain only pair cells whose class t_0 - 3*t_l is outside the range 52, ..., n - 4. So a cell of Fr is in no hole.
bx_self: take a = 0.
adm_even. For vectors w_i in boxes that lie in Fr and are pairwise disjoint, the conditions of the structure AdmE hold: each w_i has a positive height and is negative at its centre; no cell is negative for two of them; the negative cells are in Fr; and the forms that vanish at w_i belong to cells of its box, which are valid, because another w_j is not negative there.
unit3: n is a prime >= 4, so n does not divide 3. Cr_pos: the constant is a power of a positive number. finrank_Sp: 2k + 1 coordinates. card_Bs: (m+1)n + 8mn = (9m+1)n labels. pick: a set with at least S members contains S different members.

core_even_of. Let k = m+1 >= 2. Assume (H6) that the forced vectors and any admissible further caps form a projectively unique homogeneous polytope, (H3) that each box contains many caps, and (H4) that there are M disjoint boxes in Fr. By (H3), C*S <= (2q+1)^(2k*k) <= C*|W_i|, so S <= |W_i| for the set W_i of caps in the box i, and pick gives S different ones. Now apply count_core with x0 = bs, A = (9m+1)n, cen_i the form of the centre of the box i, and the frame of three vertices for each polygon. The form cen_i is >= 0 at the caps of the other places, since the centre is not in their boxes, and at the forced vectors, since the centre is in no hole. The hypothesis on the frame is frame_even, and (H6) with adm_even gives the hypothesis on the choices.

=== STATEMENTS
* count_core : Let E be a finite-dimensional real vector space of dimension d + 1, I and Fm finite types with |I| = A > 0, x0 : I -> E, and M, S, K natural numbers. For each i < M let zeta_i be an injective map from {0..S-1} to E, and let cen_i be a linear form on E with cen_i(zeta_i(a)) = -1 for all a, cen_i(zeta_j(a)) >= 0 for all j different from i and all a, and cen_i(x0_j) >= 0 for all j. Suppose that for every choice f of one index a = f(i) for each i the family consisting of x0 and the vectors zeta_i(f(i)) is a homogeneous polytope (HPoly) and projectively unique in the homogeneous sense (HPU). Let fr : Fm -> I be such that for all linear maps G1, G2 from E to E, G2 injective, and all positive numbers C_q with G1(x0(fr q)) = C_q G2(x0(fr q)) for all q, there is one r > 0 with G1 = r G2. Suppose K (A + M S)^|Fm| <= S^M. Then there are K families of A + M points in R^d, each of them the vertex family of a d-polytope (affinely spanning and convexly independent) and projectively unique, and no two of them combinatorially equivalent.
  Reader verdict: FAITHFUL
* frame_even : Let n >= 7 and m >= 1, let W be a real vector space, and let G1, G2 be linear maps from Sp(m+1) = (R^2)^(m+1) x R to W, with G2 injective. For each l in {0..m} and i in {0,1,2} let C(l,i) be a real number with G1(pv(l,i)) = C(l,i) G2(pv(l,i)), where pv(l,i) is the vertex with the index i of the n-gon in the plane l. Then G1(x) = C(0,0) G2(x) for all x. (The numbers C need not be positive.)
  Reader verdict: FAITHFUL
* fr_fvd : Let t be a cell, that is, an (m+1)-tuple of residues modulo n, such that for each l < m there is a natural number c with 52 <= c, c + 5 <= n and t_0 - 3 t_(l+1) = c modulo n. Then for each l < m the pair cell (t_0, t_(l+1)) is in no hole of a cap of the eight forced families.
  Reader verdict: FAITHFUL
* bx_self : For natural numbers k >= 1 and q >= 1, any n and any k-tuple c of residues modulo n, the cell c is in the box with the centre c: there are integers a_i with |a_i| < 150 k q and c_i = c_i + a_i modulo n.
  Reader verdict: FAITHFUL
* unit3 : If n is a prime number and n >= 4, then 3 is a unit in the ring of residues modulo n.
  Reader verdict: FAITHFUL
* Cr_pos : For all natural numbers g, k, D the number Cr(g,k,D) = (((5 ((g + 2k)!)^2)^k)^k)^D is positive.
  Reader verdict: FAITHFUL
* finrank_Sp : The real vector space (R^2)^k x R has the dimension 2k + 1, for every natural number k.
  Reader verdict: FAITHFUL
* card_Bs : For n not 0 and every m, the set of the labels of the forced vectors (the pairs of one of m + 1 polygons and a residue modulo n, together with the triples of one of m pairs, one of 8 families and a residue modulo n) has (9m + 1) n elements.
  Reader verdict: FAITHFUL
* pick : Let P be a property of the elements of a type E, W a finite subset of E all of whose elements have P, and S <= |W|. Then there is an injective map zeta from {0..S-1} to E such that every zeta(a) has the property P.
  Reader verdict: FAITHFUL
* core_even_of : Let m >= 1 and k = m + 1. Assume three hypotheses. (H6) For all n that are not 0 and at least 55 with 3 a unit modulo n, and every admissible family w of further caps (AdmE), the forced vectors together with w are a homogeneous polytope and projectively unique in the homogeneous sense. (H3) For every prime n > (2k + 1)!, every q >= 1 with 6300 k^2 q <= n and every cell c there is a finite set W of vectors with (2q + 1)^(2k k) <= Cr(1,k,2k) |W| whose members are all caps in the box (q,c) (InBx). (H4) For every n >= 200, all q >= 1 and all M <= (floor(floor(n/16)/(300 k q)))^k there are M centres such that the box of each of them lies in the free region Fr and no cell is in two of the boxes. Then CoreP(k, 2k, 9m + 1, 0, 3k, Cr(1,k,2k), 2k) holds, that is: for every prime n with n >= 200 and n > (2k + 1)!, and all natural numbers q, M, S, K with q >= 1, 6300 k^2 q <= n, Cr(1,k,2k) S <= (2q + 1)^(2k k), M + 2 <= (floor(floor(n/16)/(300 k q)))^k and K ((9m + 1) n + 0 + M S)^(3k) <= S^M, there are K families of (9m + 1) n + 0 + M points in R^(2k), each the vertex family of a projectively unique 2k-polytope, no two of them combinatorially equivalent.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.Dim
open PT4.Cap

/-! ## 1. The counting scheme -/

namespace CoreG

/-- one configuration of fixed vectors and one of S vectors for each of M places: many classes -/
theorem count_core {d : ℕ} {E I Fm : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [Fintype I] [Fintype Fm] (hd : finrank ℝ E = d + 1)
    (x0 : I → E) (M S K A : ℕ) (hA : Fintype.card I = A) (hA0 : 0 < A) (ζ : Fin M → Fin S → E) (inj : ∀ i, Function.Injective (ζ i))
    (cen : Fin M → Dual ℝ E) (h1 : ∀ i a, cen i (ζ i a) = -1) (h2 : ∀ i j a, j ≠ i → 0 ≤ cen i (ζ j a)) (h0 : ∀ i j, 0 ≤ cen i (x0 j))
    (hP : ∀ f : Fin M → Fin S, PU6.HPoly (Sum.elim x0 fun i => ζ i (f i)) ∧ PU6.HPU (Sum.elim x0 fun i => ζ i (f i)))
    (fr : Fm → I) (frame : ∀ G1 G2 : E →ₗ[ℝ] E, Function.Injective G2 → ∀ C : Fm → ℝ, (∀ q, 0 < C q) → (∀ q, G1 (x0 (fr q)) = C q • G2 (x0 (fr q))) →
      ∃ r : ℝ, 0 < r ∧ ∀ x, G1 x = r • G2 x)
    (hK : K * (A + M * S) ^ Fintype.card Fm ≤ S ^ M) :
    ∃ v : Fin K → Fin (A + M) → Fin d → ℝ, (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ ∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t') := by
  classical
  let X : I ⊕ (Fin M × Fin S) → E := Sum.elim x0 fun p => ζ p.1 p.2
  let x : (Fin M → Fin S) → I ⊕ Fin M → E := fun f => Sum.elim x0 fun i => ζ i (f i)
  let em : (Fin M → Fin S) → I ⊕ Fin M → I ⊕ (Fin M × Fin S) := fun f => Sum.map id fun i => (i, f i)
  have hem : ∀ f r, x f r = X (em f r) := by rintro f (i | i) <;> rfl
  -- a vector that is negative at the centre i is a vector of the place i
  have neg : ∀ (e : I ⊕ (Fin M × Fin S)) i, cen i (X e) < 0 → ∃ a, e = .inr (i, a) := by
    rintro (j | ⟨j, a⟩) i h
    · exact absurd h (not_lt.2 (h0 i j))
    · by_cases hj : j = i
      · subst hj; exact ⟨a, rfl⟩
      · exact absurd h (not_lt.2 (h2 i j a hj))
  have hX : ∀ f0 : Fin M → Fin S, ∀ a b, ∀ s t : ℝ, 0 < s → 0 < t → s • X a = t • X b → a = b := by
    intro f0 a b s t hs ht h
    have half : ∀ (a b : I ⊕ (Fin M × Fin S)) (s t : ℝ), 0 < s → 0 < t → s • X a = t • X b → ∀ i y, a = .inr (i, y) → a = b := by
      rintro a b s t hs ht h i y rfl
      have e1 := congrArg (cen i) h
      rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, show cen i (X (.inr (i, y))) = -1 from h1 i y] at e1
      have h3 : cen i (X b) < 0 := by
        by_contra h4
        have := mul_nonneg ht.le (not_lt.1 h4)
        linarith
      obtain ⟨z, rfl⟩ := neg b i h3
      rw [show cen i (X (.inr (i, z))) = -1 from h1 i z] at e1
      have e2 : s = t := by linarith
      rw [e2] at h
      rw [inj i (smul_right_injective _ ht.ne' h : ζ i y = ζ i z)]
    rcases a with j | ⟨i, y⟩
    · rcases b with j' | ⟨i, y⟩
      · have := Cnt.nonprop (hP f0).1 (.inl j) (.inl j') s t hs ht h
        rw [Sum.inl.inj this]
      · exact (half _ _ t s ht hs h.symm i y rfl).symm
    · exact half _ _ s t hs ht h i y rfl
  have card1 : Fintype.card (I ⊕ Fin M) = A + M := by rw [Fintype.card_sum, hA, Fintype.card_fin]
  have card2 : Fintype.card (I ⊕ (Fin M × Fin S)) = A + M * S := by rw [Fintype.card_sum, hA, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  let e : Fin (A + M) ≃ I ⊕ Fin M := (finCongr card1.symm).trans (Fintype.equivFin _).symm
  choose v Θ t ht hQ hU using fun f => Cnt.affine_of_homog' hd (x f ∘ e) (PU6.HPoly_equiv (x f) e (hP f).1) (PU6.HPU_equiv (x f) e (hP f).2)
  -- the classes
  have cls : ∀ f0, Nat.card {f // PU6.CombEquiv (v f0) (v f)} ≤ (A + M * S) ^ Fintype.card Fm := by
    intro f0
    have tr : ∀ f : {f // PU6.CombEquiv (v f0) (v f)}, ∃ (G : E →ₗ[ℝ] E) (τ : I ⊕ Fin M → I ⊕ (Fin M × Fin S)) (ρ : I ⊕ Fin M → ℝ),
        Function.Injective G ∧ (∀ r, 0 < ρ r ∧ G (x f0 r) = ρ r • X (τ r)) ∧ (∀ i, ∃ r, τ r = em f.1 i) ∧ ∀ r, ∃ i, τ r = em f.1 i := by
      rintro ⟨f, σ, hσ⟩
      obtain ⟨g, kk, hg⟩ := hU f0 _ (v f) (hQ f) σ hσ
      refine ⟨((Θ f0).symm.trans (g.trans (Θ f))).toLinearMap, fun r => em f (e (σ (e.symm r))),
        fun r => t f0 (e.symm r) * kk (e.symm r) / t f (σ (e.symm r)), LinearEquiv.injective _, ?_, ?_, fun r => ⟨_, rfl⟩⟩
      · intro r
        have a1 := ht f0 (e.symm r)
        have a2 := ht f (σ (e.symm r))
        have a3 := hg (e.symm r)
        refine ⟨div_pos (mul_pos a1.1 a3.1) a2.1, ?_⟩
        have b1 : x f0 r = t f0 (e.symm r) • Θ f0 (1, v f0 (e.symm r)) := by rw [← a1.2]; simp
        have b2 : X (em f (e (σ (e.symm r)))) = t f (σ (e.symm r)) • Θ f (1, v f (σ (e.symm r))) := by rw [← a2.2, ← hem]; rfl
        rw [b2, b1, map_smul]
        show t f0 (e.symm r) • Θ f (g ((Θ f0).symm (Θ f0 (1, v f0 (e.symm r))))) = _
        rw [LinearEquiv.symm_apply_apply, a3.2, map_smul, smul_smul, smul_smul, div_mul_cancel₀ _ a2.1.ne']
      · intro i
        exact ⟨e (σ.symm (e.symm i)), by simp⟩
    choose G τ ρ g1 g2 g3 g4 using tr
    have injJ : Function.Injective (fun f : {f // PU6.CombEquiv (v f0) (v f)} => fun q => τ f (.inl (fr q))) := by
      intro f f' hff
      have hτ : τ f = τ f' := by
        obtain ⟨r, hr, key⟩ := frame (G f) (G f') (g1 f') (fun q => ρ f (.inl (fr q)) / ρ f' (.inl (fr q))) (fun q => div_pos (g2 f _).1 (g2 f' _).1) (fun q => by
          have a1 := (g2 f (.inl (fr q))).2
          have a2 := (g2 f' (.inl (fr q))).2
          have a3 : τ f (.inl (fr q)) = τ f' (.inl (fr q)) := congrFun hff q
          have a4 : x f0 (.inl (fr q)) = x0 (fr q) := rfl
          rw [a4] at a1 a2
          rw [a1, a2, a3, smul_smul, div_mul_cancel₀ _ (g2 f' _).1.ne'])
        funext q
        have a1 := key (x f0 q)
        rw [(g2 f _).2, (g2 f' _).2, smul_smul] at a1
        exact hX f0 _ _ _ _ (g2 f _).1 (mul_pos hr (g2 f' _).1) a1
      apply Subtype.ext
      funext i
      obtain ⟨r, hr⟩ := g3 f (.inr i)
      obtain ⟨i', hi'⟩ := g4 f' r
      rw [← hτ, hr] at hi'
      rcases i' with i' | i'
      · cases hi'
      · have h3 := Sum.inr.inj hi'
        obtain ⟨h4, h5⟩ := Prod.ext_iff.1 h3
        dsimp only at h4 h5
        subst h4; exact h5
    rw [Nat.card_eq_fintype_card]
    refine (Fintype.card_le_of_injective _ injJ).trans (le_of_eq ?_)
    rw [Fintype.card_fun, card2]
  obtain ⟨φ, hφ⟩ := Cnt.classes (fun f f' => PU6.CombEquiv (v f) (v f')) (fun f => Cnt.ce_refl _) (fun _ _ h => Cnt.ce_symm h)
    (fun _ _ _ h h' => Cnt.ce_trans h h') _ (pow_pos (by omega) _) cls K (by rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]; exact hK)
  exact ⟨fun t => v (φ t), fun t => ⟨hQ _, hU _⟩, hφ⟩

/-! ## 2. The frame -/

variable {m n : ℕ}

theorem emb_inj (l : Fin m) : Function.Injective (emb l) := by
  intro x y h
  have h0 := congrArg (fun z : Sp (m + 1) => z.1 0) h
  have h1 := congrArg (fun z : Sp (m + 1) => z.1 l.succ) h
  have h2 := congrArg (fun z : Sp (m + 1) => z.2) h
  rw [emb_zero, emb_zero] at h0
  rw [emb_succ, emb_succ] at h1
  rw [emb_snd, emb_snd] at h2
  funext i
  fin_cases i
  · exact congrFun h0 0
  · exact congrFun h0 1
  · exact congrFun h1 0
  · exact congrFun h1 1
  · exact h2

/-- the 4-spaces of the pairs span the space -/
theorem emb_dec (l0 : Fin m) (x : Sp (m + 1)) : x = emb l0 ![x.1 0 0, x.1 0 1, 0, 0, x.2] + ∑ l : Fin m, emb l ![0, 0, x.1 l.succ 0, x.1 l.succ 1, 0] := by
  have two : ∀ f : Fin 2 → ℝ, ![f 0, f 1] = f := fun f => by funext i; fin_cases i <;> rfl
  have z2 : (![0, 0] : Fin 2 → ℝ) = 0 := by funext i; fin_cases i <;> rfl
  refine Prod.ext (funext fun i => ?_) ?_
  · rw [Prod.fst_add, Pi.add_apply, Prod.fst_sum, Finset.sum_apply]
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [emb_zero, Finset.sum_eq_zero, add_zero]
      · exact (two _).symm
      · intro l _; rw [emb_zero]; exact z2
    · rw [Finset.sum_eq_single j, emb_succ]
      · have : (emb l0 ![x.1 0 0, x.1 0 1, 0, 0, x.2]).1 j.succ = 0 := by
          by_cases h : j = l0
          · subst h; rw [emb_succ]; exact z2
          · exact emb_ne l0 _ (Fin.succ_ne_zero j) fun e => h (Fin.succ_injective _ e)
        rw [this, zero_add]; exact (two _).symm
      · intro l _ hl; exact emb_ne l _ (Fin.succ_ne_zero j) fun e => hl (Fin.succ_injective _ e).symm
      · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Prod.snd_add, Prod.snd_sum, emb_snd, Finset.sum_eq_zero, add_zero]
    · rfl
    · intro l _; rfl

/-- two linear maps that agree up to factors at three vertices of each polygon agree up to one factor -/
theorem frame_even (hn : 7 ≤ n) (hm : 1 ≤ m) {W : Type} [AddCommGroup W] [Module ℝ W] (G1 G2 : Sp (m + 1) →ₗ[ℝ] W) (hB : Function.Injective G2) (C : Fin (m + 1) × Fin 3 → ℝ)
    (h : ∀ q, G1 (pv q.1 ((q.2 : ℕ) : ZMod n)) = C q • G2 (pv q.1 ((q.2 : ℕ) : ZMod n))) : ∀ x, G1 x = C (0, 0) • G2 x := by
  have key : ∀ (l : Fin m) (x : E5), G1 (emb l x) = C (0, 0) • G2 (emb l x) := by
    intro l
    refine Cnt.one_scale hn (fun j : Fin 0 => (j.elim0 : Cl n)) (G1.comp (emb l)) (G2.comp (emb l)) (hB.comp (emb_inj l)) (Sum.elim (fun i => C (0, i)) fun i => C (l.succ, i)) ?_
    rintro (i | i)
    · show G1 (emb l (VE ((i : ℕ) : ZMod n))) = C (0, i) • G2 (emb l (VE ((i : ℕ) : ZMod n)))
      rw [emb_VE]; exact h (0, i)
    · show G1 (emb l (UE ((i : ℕ) : ZMod n))) = C (l.succ, i) • G2 (emb l (UE ((i : ℕ) : ZMod n)))
      rw [emb_UE]; exact h (l.succ, i)
  intro x
  rw [emb_dec ⟨0, hm⟩ x]
  simp only [map_add, map_sum, smul_add, Finset.smul_sum, key]

/-! ## 3. Caps in disjoint boxes -/

/-- a cell with class in 52, .., n - 4 is in no hole of a forced cap -/
theorem strip_fv (s : Cl n) (c : ℕ) (h1 : 52 ≤ c) (h2 : c + 4 ≤ n) (h : s.1 - 3 * s.2 = (c : ZMod n)) : FV s := by
  have h1' : (52 : ℤ) ≤ c := by exact_mod_cast h1
  have h2' : (c : ℤ) + 4 ≤ n := by exact_mod_cast h2
  have hc : Comb.cls s = (((c : ℕ) : ℤ) : ZMod n) := by rw [Comb.cls, h]; simp
  rintro ⟨i, j⟩ ⟨e, he, hs⟩
  rw [hs, Gen.cls_fce] at hc
  have r := Comb.rng_hole i e he
  have := Comb.eq_of_cast hc (by linarith) (by linarith)
  linarith

theorem fr_fvd {t : Ce (m + 1) n} (h : Fr t) : FVd t := by
  intro l
  obtain ⟨c, h1, h2, h3⟩ := h l
  exact strip_fv _ c h1 (by omega) h3

/-- the centre is in the box -/
theorem bx_self {k : ℕ} (hk : 1 ≤ k) {q : ℕ} (hq : 1 ≤ q) (c : Ce k n) : Bx q c c := by
  refine ⟨fun _ => 0, fun i => ?_, fun i => by simp⟩
  have h1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℤ) ≤ q := by exact_mod_cast hq
  rw [abs_zero]; positivity

/-- one cap in each box: admissible -/
theorem adm_even {q : ℕ} {κ : Type} (c : κ → Ce (m + 1) n) (c1 : ∀ i t, Bx q (c i) t → Fr t) (c2 : ∀ i j t, Bx q (c i) t → Bx q (c j) t → i = j)
    (w : κ → Sp (m + 1)) (hw : ∀ i, InBx q (c i) (w i)) : AdmE n w := by
  refine ⟨fun a => (hw a).ht, fun a => ⟨c a, by rw [(hw a).ctr]; norm_num⟩, fun a b t h h' => c2 a b t ((hw a).box t h.le) ((hw b).box t h'.le),
    fun a t h => c1 a t ((hw a).box t h.le), fun a x h => (hw a).ker x fun t ht => ?_⟩
  have b1 := (hw a).box t ht.le
  refine h t ⟨fr_fvd (c1 a t b1), fun b => ?_⟩ ht
  by_contra hneg
  have hlt := not_le.1 hneg
  have := c2 a b t b1 ((hw b).box t hlt.le)
  subst this
  rw [ht] at hlt
  exact lt_irrefl _ hlt

theorem unit3 [Fact n.Prime] (hn : 4 ≤ n) : IsUnit (3 : ZMod n) := by
  have h : (3 : ZMod n) ≠ 0 := by
    intro h
    have h' : ((3 : ℕ) : ZMod n) = 0 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 3 n).1 h')
    omega
  exact h.isUnit

theorem Cr_pos (g k D : ℕ) : 0 < Cr g k D := by unfold Cr Cst; positivity

theorem finrank_Sp (k : ℕ) : finrank ℝ (Sp k) = 2 * k + 1 := by
  rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi_fintype]
  simp [mul_comm]

theorem card_Bs [NeZero n] : Fintype.card (Bs m n) = (9 * m + 1) * n := by
  simp only [Fintype.card_sum, Fintype.card_prod, ZMod.card, Fintype.card_fin]; ring

/-- S vectors of a finite set that has at least S members -/
theorem pick {E : Type} (P : E → Prop) (W : Finset E) (S : ℕ) (h : S ≤ W.card) (hW : ∀ w ∈ W, P w) : ∃ ζ : Fin S → E, Function.Injective ζ ∧ ∀ a, P (ζ a) := by
  obtain ⟨φ⟩ : Nonempty (Fin S ↪ W) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨fun a => (φ a : E), fun a b h => φ.injective (Subtype.ext h), fun a => hW _ (φ a).2⟩

end CoreG
open CoreG

/-! ## 4. The finite form for d = 2k -/

/-- `core_even` from the statements of the modules PT4DimEven, PT4DimMany, PT4DimPack -/
theorem core_even_of (m : ℕ) (hm : 1 ≤ m)
    (H6 : ∀ {n : ℕ} [NeZero n] {κ : Type}, 55 ≤ n → IsUnit (3 : ZMod n) → ∀ w : κ → Sp (m + 1), AdmE n w → PU6.HPoly (gd n w) ∧ PU6.HPU (gd n w))
    (H3 : ∀ {n : ℕ} [Fact n.Prime], (2 * (m + 1) + 1).factorial < n → ∀ q : ℕ, 1 ≤ q → 6300 * (m + 1) ^ 2 * q ≤ n → ∀ c : Ce (m + 1) n,
      ∃ W : Finset (Sp (m + 1)), (2 * q + 1) ^ (2 * (m + 1) * (m + 1)) ≤ Cr 1 (m + 1) (2 * (m + 1)) * W.card ∧ ∀ w ∈ W, InBx q c w)
    (H4 : ∀ {n : ℕ}, 200 ≤ n → ∀ q M : ℕ, 1 ≤ q → M ≤ (n / 16 / (300 * (m + 1) * q)) ^ (m + 1) →
      ∃ c : Fin M → Ce (m + 1) n, (∀ i t, Bx q (c i) t → Fr t) ∧ ∀ i j t, Bx q (c i) t → Bx q (c j) t → i = j) :
    CoreP (m + 1) (2 * (m + 1)) (9 * m + 1) 0 (3 * (m + 1)) (Cr 1 (m + 1) (2 * (m + 1))) (2 * (m + 1)) := by
  intro n _ hn hf q M S K hq hqn hS hM hK
  have : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  obtain ⟨c, c1, c2⟩ := H4 hn q M hq (by omega)
  choose W hW1 hW2 using fun i => H3 hf q hq hqn (c i)
  have hcard : ∀ i, S ≤ (W i).card := fun i => Nat.le_of_mul_le_mul_left (hS.trans (hW1 i)) (Cr_pos _ _ _)
  choose ζ inj hz using fun i => pick _ (W i) S (hcard i) (hW2 i)
  have self : ∀ i, Bx q (c i) (c i) := fun i => bx_self (by omega) hq _
  refine count_core (Fm := Fin (m + 1) × Fin 3) (finrank_Sp (m + 1)) (bs : Bs m n → Sp (m + 1)) M S K ((9 * m + 1) * n + 0) card_Bs (by positivity) ζ inj
    (fun i => TT (c i)) (fun i a => (hz i a).ctr) (fun i j a hj => ?_) (fun i j => bs_nonneg (by omega) hm _ (fr_fvd (c1 i _ (self i))) j)
    (fun f => H6 (by omega) (unit3 (by omega)) _ (adm_even c c1 c2 _ fun i => hz i (f i)))
    (fun q => .inl (q.1, ((q.2 : ℕ) : ZMod n))) (fun G1 G2 hG C hC h => ⟨C (0, 0), hC _, frame_even (n := n) (by omega) hm G1 G2 hG C h⟩) ?_
  · by_contra hneg
    exact hj (c2 i j _ (self i) ((hz j a).box _ (not_le.1 hneg).le)).symm
  · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm (m + 1) 3]; exact hK

end PT4.Dim

#print axioms PT4.Dim.core_even_of
