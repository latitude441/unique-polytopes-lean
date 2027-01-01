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

This is the short proof of Proposition 8.2.

Setting. P is a polytope as in Lemma 8.1 with (G2), (G3), (G4), and Q is a polytope with an isomorphism from the face lattice of P. The vectors of the vertices of Q have the names v_t, u_r and the names of the caps. For each open cell s let psi_s be a form of the facet of Q with the same name. It is 0 at the vertices of this facet and positive at the others.

(a) Let 1 <= r <= m - 2, A = <u_(r-2), u_(r-1)> and B = <u_r, u_(r+1)>. We show that A and B do not meet trivially. Suppose that they do.

1. Let i be one of the three indices of (G3) for r. The four cells (i, r-1), (i+1, r-1), (i, r+1), (i+1, r+1) are open and lie in the rim of one cap w. By (F2) for the two facets of the row r - 1 and for the two facets of the row r + 1,
 w = s v_i + (an element of A) = t v_i + (an element of B).
 If s = t, the two elements of A and B are equal, so they are 0, and w is a multiple of v_i, which is false. So s and t are different and v_i lies in A + B.

2. Let h_i be the form psi_(i, r-1), divided by its positive value at u_r. So h_i(u_r) = 1. Put q_i = h_i(u_(r+1)), and write v_i = b_i u_r + c_i u_(r+1) modulo A. All forms h_i are 0 on A, because their facets contain u_(r-2) and u_(r-1). For two different chosen indices i, j we have h_i(v_i) = 0 and h_j(v_i) > 0, because i and j are not neighbours. So
 0 < h_j(v_i) - h_i(v_i) = c_i (q_j - q_i).
 Exchange i and j: 0 < c_j (q_i - q_j). So c_i c_j < 0. Three real numbers cannot have pairwise opposite signs. This is a contradiction.

3. So the four vectors u_(r-2), ..., u_(r+1) are linearly dependent for 1 <= r <= m - 2. By (F1) three consecutive vectors u are independent. So the triples u_(r-2), u_(r-1), u_r and u_(r-1), u_r, u_(r+1) span the same space of dimension 3. By induction all triples span one space, and dim U = 3. In the same way dim V = 3.

4. The common line. Fix a row r. In the basis u_(r-1), u_r, u_(r+1) of U the restriction of psi_(t, r) to U is 0 at the first two vectors and positive at the third one. So the restrictions to U of the forms of two open cells of one row are positive multiples of each other. The same is true for V and for the columns. So for y in V and U the sign of psi_s(y) is constant along each row and each column, and by (G4) it is the same for all open cells s. If psi_s(y) = 0 for one open cell, it is 0 for all open cells. Then y = 0, because the forms of the rows r - 1, r, r + 1 separate the vectors of U. So psi_s is injective on the intersection of V and U, and this intersection has dimension at most 1. Since 3 + 3 = 6 > 5, it is a line <o>, and V + U = R^5. We choose o with psi_s(o) > 0 for all open cells s.

(b) Divide each psi_s by its value at o. Then the restriction to V depends only on the column t: call it alpha_t. The restriction to U depends only on the row r: call it beta_r. By (G2) each column and each row has an open cell, so all alpha_t and beta_r are defined. This is (4.1). The signs of alpha_t at the vectors v_i, and those of beta_r at the vectors u_j, give the convex polygons (5.1). For y = y_V + y_U the value psi_s(y) is alpha_t(y_V) + beta_r(y_U), and this is (5.2).

(c) Let two affine bijections be given, with (x_t, x_t^2) to alpha_t and (z_r, z_r^2) to beta_r. Write a(x) and b(z) for the images of (x, x^2) and (z, z^2). For y = y_V + y_U put
 (G y)(x, z) = a(x)(y_V) + b(z)(y_U).

5. G is well defined. Two decompositions of y differ by a multiple of o, and a(x)(o) = b(z)(o) = 1. So the sum does not change. G y is a polynomial of degree at most 2 in x plus one in z, so G is a linear map from R^5 to F, and (8.3) holds by (5.2).

6. G is injective. Let G y = 0. The polynomial a(x)(y_V) is constant with a value t, and b(z)(y_U) is constant with the value -t. The images of the two affine bijections are the full planes E_V and E_U. So y_V has the value t at all elements of E_V, and y_V = t o. In the same way y_U = -t o, and y = 0. Both spaces have dimension 5, so G is a bijection.

7. The named vertices. Let y be the vertex v_t, u_r or a rigid cap with an open rim, and let y0 be the function with the same name. The open cells s with y0(s) = 0 are those whose facet contains y, so (G y)(s) = psi_s(y) = 0 at these cells. By the proof of Lemma 8.1 or by rigidity, G y = k y0 for a real number k. A function that is 0 at all open cells is 0: it is a multiple of v_0 and of v_2. So there is an open cell s with y0(s) > 0. Then k y0(s) = psi_s(y) > 0, and k > 0.

## Fidelity statement

The printed statement (Proposition 8.2):

The following holds for $P$ and $Q$.

**(a)** $\dim V=\dim U=3$, and $V\cap U$ is a line $\langle o\rangle$.

**(b)** The statements (4.1), (5.1) and (5.2) hold here, with $n$ points $\alpha_t$ and $m$ points $\beta_r$.

**(c)** Suppose that there are affine bijections $\mathbb R^2\to E_V$ with $(x_t,x_t^2)\mapsto\alpha_t$ for all $t$ and $\mathbb R^2\to E_U$ with $(z_r,z_r^2)\mapsto\beta_r$ for all $r$. Then there is a linear bijection $G:\mathbb R^5\to\mathcal F$ with

$$(Gy)(s)=\psi_s(y)\qquad\text{for all }y\in\mathbb R^5\text{ and all open cells }s .\tag{8.3}$$

It maps each vertex $v_t$, $u_r$ of $Q$ to a positive multiple of the function with the same name. The same holds for each vertex of $Q$ that belongs to a rigid cap with an open rim.

The Lean statement and all differences:

- `prop_reduction_short` has the statement of `UniquePolytopes.prop_reduction`, word for word. The last line of this file checks this.
- The setting is written out: `p` is a polytope as in Lemma 8.1 (`IsModel`) with (G2), (G3), (G4), and `q` is a polytope with an isomorphism `σ` of the face lattices. `Xq q σ` is the list of the vectors (1, vertex) of Q with the names of P, and `V8`, `U8` are the spans V and U.
- Part (a) is the first group: both dimensions are 3, and the intersection is the line of a vector o that is not 0.
- Part (b) is the second to fourth group. Forms of the facets exist. For each choice of these forms there are positive factors, a vector o and forms alpha_t, beta_r with (4.1) (`Centre8`). For each such choice, (5.1) (`ConvexGon`) and (5.2) hold.
- Part (c) is the last group. The affine bijections are injective affine maps from the plane to the dual space whose image is the full plane E_V or E_U. The conclusion is (8.3), the claim for the vertices v_t and u_r, and the claim for each rigid cap whose rim cells are open.
- The Lean statement holds for each choice of o and of the forms, so it is not weaker than the printed one.
- AI reader verdict: SAME.

## Results used

Facts from other parts of the library: the facts (F1) and (F2) on the vertices of neighbouring facets, the transfer of the forms and of the conditions (G2), (G3), (G4) from P to Q, the fact that the signs of the forms alpha_t give the convex polygon (5.1), step 1 of the proof of Lemma 8.1, and the coefficients of an affine map on a parabola.
-/

namespace ShortProofs.Reduction

open Module PT4.Arith PT4.PapForm PaperU

set_option maxHeartbeats 2000000

section Rows

variable {n m : ℕ} {E κ : Type} [AddCommGroup E] [Module ℝ E]
  {V : ZMod n → E} {U : ZMod m → E} {W : κ → E}
  {F : ZMod n → ZMod m → Dual ℝ E} {ok : ZMod n → ZMod m → Prop}
  {rim : κ → ZMod n → ZMod m → Prop}

private theorem noThree (c q : Fin 3 → ℝ)
    (h : ∀ i j, i ≠ j → 0 < c i * (q j - q i)) : False := by
  have opp : ∀ i j, i ≠ j → c i * c j < 0 := by
    intro i j ne
    have pos := mul_pos (h i j ne) (h j i ne.symm)
    rw [show c i * (q j - q i) * (c j * (q i - q j)) =
        -(c i * c j * (q j - q i)^2) by ring] at pos
    by_contra nonneg
    have nn := mul_nonneg (le_of_not_gt nonneg) (sq_nonneg (q j - q i))
    linarith only [nn, pos]
  have a := opp 0 1 (by decide)
  have b := opp 0 2 (by decide)
  have d := opp 1 2 (by decide)
  have p := mul_pos_of_neg_of_neg a b
  rw [show c 0 * c 1 * (c 0 * c 2) = (c 0)^2 * (c 1 * c 2) by ring] at p
  exact (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (c 0)) d.le).not_gt p

private theorem extendTriple [FiniteDimensional ℝ E]
    (hn : 5 ≤ n) (hm : 5 ≤ m) (hd : finrank ℝ E = 5)
    (h : Tab V U W F ok rim) (j : ZMod m) (j0 : j ≠ 0) (j1 : j ≠ -1)
    (P : Submodule ℝ E) (p₀ : U (j - 2) ∈ P) (p₁ : U (j - 1) ∈ P)
    (p₂ : U j ∈ P) : U (j + 1) ∈ P := by
  by_contra outside
  have disj : ∀ a b c d : ℝ,
      a • U (j - 2) + b • U (j - 1) = c • U j + d • U (j + 1) →
      c • U j + d • U (j + 1) = 0 := by
    intro a b c d e
    have dp : d • U (j + 1) ∈ P := by
      rw [← add_sub_cancel_left (c • U j) (d • U (j + 1)), ← e]
      exact P.sub_mem (P.add_mem (P.smul_mem _ p₀) (P.smul_mem _ p₁)) (P.smul_mem _ p₂)
    have dz : d = 0 := by
      by_contra ne
      exact outside ((P.smul_mem_iff ne).mp dp)
    rw [dz, zero_smul, add_zero] at e ⊢
    have eq : a • U (j - 1 - 1) + b • U (j - 1) + (-c) • U (j - 1 + 1) = 0 := by
      rw [sub_sub, one_add_one_eq_two, sub_add_cancel, e, neg_smul, add_neg_cancel]
    have cz := (indU hm h (j - 1) eq).2.2
    rw [neg_eq_zero.mp cz, zero_smul]
  obtain ⟨i, w, apart, cells⟩ := h.dom j j0 j1
  have lo : ∀ k, ok (i k) (j - 1) := fun k => (cells k _ (.inl rfl) _ (.inl rfl)).1
  have pairs : ∀ k r, (r = j - 1 ∨ r = j + 1) →
      ∃ a b c : ℝ, W (w k) = a • V (i k) + (b • U (r - 1) + c • U r) := by
    intro k r hr
    obtain ⟨o, ro⟩ := cells k _ (.inl rfl) r hr
    obtain ⟨o', ro'⟩ := cells k _ (.inr rfl) r hr
    exact comb' hn hm hd h o o' (h.fw _ _ o _ ro) (h.fw _ _ o' _ ro')
  have expand : ∀ k, ∃ a b c d : ℝ, V (i k) =
      (a • U (j - 2) + b • U (j - 1)) + (c • U j + d • U (j + 1)) := by
    intro k
    obtain ⟨s, a, b, L⟩ := pairs k _ (.inl rfl)
    obtain ⟨t, c, d, R⟩ := pairs k _ (.inr rfl)
    rw [sub_sub, one_add_one_eq_two] at L
    rw [add_sub_cancel_right] at R
    have ne : t - s ≠ 0 := by
      intro z
      rw [sub_eq_zero.mp z] at R
      have eq := add_left_cancel (L.symm.trans R)
      rw [disj _ _ _ _ eq, add_zero] at R
      exact h.prV (w k) (i k) s R
    have eq : (t - s) • V (i k) =
        (a • U (j - 2) + b • U (j - 1)) + ((-c) • U j + (-d) • U (j + 1)) := by
      have rel := R.symm.trans L
      linear_combination (norm := module) rel
    have scaled := congrArg ((t - s)⁻¹ • ·) eq
    simp only [smul_add, smul_smul, inv_mul_cancel₀ ne, one_smul] at scaled
    exact ⟨_, _, _, _, scaled⟩
  choose a b c d e using expand
  obtain ⟨-, -, -, -, d5, d6, -⟩ := dif4 hm j
  let f := fun k => F (i k) (j - 1)
  have p : ∀ k, 0 < f k (U j) := fun k =>
    h.up (lo k) (by rw [sub_sub, one_add_one_eq_two]; exact d6) d5
  let H : Fin 3 → Dual ℝ E := fun k => (f k (U j))⁻¹ • f k
  let q := fun k => H k (U (j + 1))
  have ev : ∀ k l, H l (V (i k)) = c k + d k * q l := by
    intro k l
    have norm : H l (U j) = 1 := inv_mul_cancel₀ (p l).ne'
    have z₀ : H l (U (j - 2)) = 0 := by
      change (f l (U j))⁻¹ * F (i l) (j - 1) (U (j - 2)) = 0
      rw [h.u0 (lo l) (j := j - 2) (.inl (by ring)), mul_zero]
    have z₁ : H l (U (j - 1)) = 0 := by
      change (f l (U j))⁻¹ * F (i l) (j - 1) (U (j - 1)) = 0
      rw [h.u0 (lo l) (.inr rfl), mul_zero]
    rw [e k]
    simp only [map_add, map_smul, smul_eq_mul, norm, z₀, z₁, mul_zero, zero_add, mul_one, q]
  apply noThree d q
  intro k l kl
  have zero : H k (V (i k)) = 0 := by
    change (f k (U j))⁻¹ * F (i k) (j - 1) (V (i k)) = 0
    rw [h.v0 (lo k) (.inr rfl), mul_zero]
  obtain ⟨ne, -, far⟩ := apart k l kl
  have pos : 0 < H l (V (i k)) :=
    mul_pos (inv_pos.mpr (p l)) (h.vp (lo l) (i := i k) (fun eq => far (by rw [eq]; ring)) ne)
  rw [ev] at zero pos
  rw [mul_sub]
  linarith only [zero, pos]

private theorem axisRank [NeZero m] [FiniteDimensional ℝ E]
    (hn : 5 ≤ n) (hm : 5 ≤ m) (hd : finrank ℝ E = 5)
    (h : Tab V U W F ok rim) : finrank ℝ (Submodule.span ℝ (Set.range U)) = 3 := by
  let P := fun j : ZMod m => Submodule.span ℝ (Set.range ![U (j - 1), U j, U (j + 1)])
  have left : ∀ j, U (j - 1) ∈ P j := fun j => Submodule.subset_span ⟨0, rfl⟩
  have mid : ∀ j, U j ∈ P j := fun j => Submodule.subset_span ⟨1, rfl⟩
  have right : ∀ j, U (j + 1) ∈ P j := fun j => Submodule.subset_span ⟨2, rfl⟩
  have dim : ∀ j, finrank ℝ (P j) = 3 := span3_dim hm h
  have chain : ∀ k : ℕ, k + 1 < m → P (k : ZMod m) = P 0 := by
    intro k
    induction k with
    | zero => intro _; rw [Nat.cast_zero]
    | succ k ih =>
      intro hk
      let j : ZMod m := ↑(k + 1)
      have j0 : j ≠ 0 := PT4.Red.nz (k + 1) (by omega) (by omega)
      have j1 : j ≠ -1 := by
        intro e
        apply PT4.Red.nz (n := m) (k + 1 + 1) (by omega) (by omega)
        rw [Nat.cast_succ, show ((k + 1 : ℕ) : ZMod m) = -1 from e, neg_add_cancel]
      have e : P j = P (j - 1) := by
        refine Submodule.eq_of_le_of_finrank_eq ?_ ((dim j).trans (dim (j - 1)).symm)
        change Submodule.span ℝ (Set.range ![U (j - 1), U j, U (j + 1)]) ≤ P (j - 1)
        rw [Submodule.span_le]
        have a : U (j - 2) ∈ P (j - 1) := by
          simpa only [sub_sub, one_add_one_eq_two] using left (j - 1)
        have b := mid (j - 1)
        have c : U j ∈ P (j - 1) := by simpa only [sub_add_cancel] using right (j - 1)
        rintro _ ⟨s, rfl⟩
        fin_cases s
        exacts [b, c, extendTriple hn hm hd h j j0 j1 _ a b c]
      change P j = P 0
      rw [e, show j - 1 = (k : ZMod m) by simp [j]]
      exact ih (by omega)
  have full : Submodule.span ℝ (Set.range U) = P 0 := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have lt := ZMod.val_lt j
      by_cases hj : j.val + 1 < m
      · rw [← chain j.val hj, ZMod.natCast_zmod_val]
        exact mid j
      · have e : j + 1 = 0 := by
          rw [← ZMod.natCast_zmod_val j, ← Nat.cast_succ, show j.val.succ = m by omega,
            ZMod.natCast_self]
        rw [show j = 0 - 1 by rw [← e]; ring]
        exact left 0
    · change Submodule.span ℝ (Set.range ![U (0 - 1), U 0, U (0 + 1)]) ≤ _
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      fin_cases k
      exacts [Submodule.subset_span ⟨_, rfl⟩, Submodule.subset_span ⟨_, rfl⟩,
        Submodule.subset_span ⟨_, rfl⟩]
  rw [full]
  exact dim 0

private theorem coordinates [FiniteDimensional ℝ E] (hm : 5 ≤ m) (h : Tab V U W F ok rim)
    (dim : finrank ℝ (Submodule.span ℝ (Set.range U)) = 3)
    (r : ZMod m) {y : E} (hy : y ∈ Submodule.span ℝ (Set.range U)) :
    ∃ a b c : ℝ, y = a • U (r - 1) + b • U r + c • U (r + 1) := by
  have sub : Submodule.span ℝ (Set.range ![U (r - 1), U r, U (r + 1)]) ≤
      Submodule.span ℝ (Set.range U) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    fin_cases k
    exacts [Submodule.subset_span ⟨_, rfl⟩, Submodule.subset_span ⟨_, rfl⟩,
      Submodule.subset_span ⟨_, rfl⟩]
  rw [← Submodule.eq_of_le_of_finrank_eq sub ((span3_dim hm h r).trans dim.symm)] at hy
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hy
  rw [Fin.sum_univ_three] at hg
  exact ⟨g 0, g 1, g 2, hg.symm⟩

variable [FiniteDimensional ℝ E]

private theorem factorRow (hm : 5 ≤ m) (h : Tab V U W F ok rim)
    (dim : finrank ℝ (Submodule.span ℝ (Set.range U)) = 3)
    {y : E} (hy : y ∈ Submodule.span ℝ (Set.range U)) (r : ZMod m) :
    ∃ c : ℝ, ∀ t, ok t r → 0 < F t r (U (r + 1)) ∧ F t r y = c * F t r (U (r + 1)) := by
  obtain ⟨a, b, c, e⟩ := coordinates hm h dim r hy
  obtain ⟨d₁, d₂, -⟩ := dif4 hm r
  refine ⟨c, fun t ht => ⟨h.up ht d₁ d₂, ?_⟩⟩
  rw [e, map_add, map_add, map_smul, map_smul, map_smul, h.u0 ht (.inl rfl),
    h.u0 ht (.inr rfl), smul_zero, smul_zero, zero_add, zero_add, smul_eq_mul]

private theorem separateRows (hm : 5 ≤ m) (h : Tab V U W F ok rim)
    (dim : finrank ℝ (Submodule.span ℝ (Set.range U)) = 3)
    {y : E} (hy : y ∈ Submodule.span ℝ (Set.range U))
    (zero : ∀ t r, ok t r → F t r y = 0) : y = 0 := by
  let r : ZMod m := 0
  obtain ⟨a, b, c, e⟩ := coordinates hm h dim r hy
  obtain ⟨d1, d2, d3, -, d5, d6, -, -, d9, -⟩ := dif4 hm r
  obtain ⟨s, hs, -⟩ := h.row r 0 0
  obtain ⟨t, ht, -⟩ := h.row (r + 1) 0 0
  obtain ⟨u, hu, -⟩ := h.row (r - 1) 0 0
  have ec := zero s r hs
  rw [e, map_add, map_add, map_smul, map_smul, map_smul, h.u0 hs (.inl rfl),
    h.u0 hs (.inr rfl), smul_zero, smul_zero, zero_add, zero_add, smul_eq_mul] at ec
  rw [(mul_eq_zero.mp ec).resolve_right (h.up hs d1 d2).ne', zero_smul, add_zero] at e
  have ea := zero t _ ht
  rw [e, map_add, map_smul, map_smul, h.u0 ht (j := r) (.inl (by ring)), smul_zero,
    add_zero, smul_eq_mul] at ea
  have pa := h.up ht (j := r - 1) (by rw [add_sub_cancel_right]; exact d9) d3
  rw [(mul_eq_zero.mp ea).resolve_right pa.ne', zero_smul, zero_add] at e
  have eb := zero u _ hu
  rw [e, map_smul, smul_eq_mul] at eb
  have pb := h.up hu (j := r) (by rw [sub_sub, one_add_one_eq_two]; exact d6) d5
  rw [e, (mul_eq_zero.mp eb).resolve_right pb.ne', zero_smul]

private theorem rowSigns (hm : 5 ≤ m) (h : Tab V U W F ok rim)
    (dim : finrank ℝ (Submodule.span ℝ (Set.range U)) = 3)
    {y : E} (hy : y ∈ Submodule.span ℝ (Set.range U)) :
    ∃ s : ZMod m → SignType, ∀ t r, ok t r → SignType.sign (F t r y) = s r := by
  choose c hc using factorRow hm h dim hy
  refine ⟨fun r => SignType.sign (c r), fun t r o => ?_⟩
  obtain ⟨p, e⟩ := hc r t o
  rw [e, sign_mul, sign_pos p, mul_one]

private theorem normalizedRow (hm : 5 ≤ m) (h : Tab V U W F ok rim)
    (dim : finrank ℝ (Submodule.span ℝ (Set.range U)) = 3)
    {o : E} (ho : o ∈ Submodule.span ℝ (Set.range U))
    (pos : ∀ t r, ok t r → 0 < F t r o)
    (r : ZMod m) {s t : ZMod n} (hs : ok s r) (ht : ok t r)
    {y : E} (hy : y ∈ Submodule.span ℝ (Set.range U)) :
    (F s r o)⁻¹ * F s r y = (F t r o)⁻¹ * F t r y := by
  obtain ⟨a, ha⟩ := factorRow hm h dim ho r
  obtain ⟨b, hb⟩ := factorRow hm h dim hy r
  have ratio : ∀ u, ok u r → (F u r o)⁻¹ * F u r y = a⁻¹ * b := by
    intro u hu
    obtain ⟨p, e⟩ := ha u hu
    have nz : a ≠ 0 := by
      intro eq
      have pp := pos u r hu
      rw [e, eq, zero_mul] at pp
      exact lt_irrefl _ pp
    rw [e, (hb u hu).2]
    field_simp
  exact (ratio s hs).trans (ratio t ht).symm

private theorem commonLine (hn : 5 ≤ n) (hm : 5 ≤ m) (hd : finrank ℝ E = 5)
    (h : Tab V U W F ok rim)
    (h' : Tab U V W (fun r t => F t r) (fun r t => ok t r) (fun w r t => rim w t r))
    (conn : PT4.Red.Conn ok)
    (dv : finrank ℝ (Submodule.span ℝ (Set.range V)) = 3)
    (du : finrank ℝ (Submodule.span ℝ (Set.range U)) = 3) :
    ∃ o, o ∈ Submodule.span ℝ (Set.range V) ∧ o ∈ Submodule.span ℝ (Set.range U) ∧
      (∀ t r, ok t r → 0 < F t r o) ∧ o ≠ 0 ∧
      Submodule.span ℝ (Set.range V) ⊓ Submodule.span ℝ (Set.range U) = Submodule.span ℝ {o} ∧
      Submodule.span ℝ (Set.range V) ⊔ Submodule.span ℝ (Set.range U) = ⊤ := by
  let A := Submodule.span ℝ (Set.range V)
  let B := Submodule.span ℝ (Set.range U)
  let I : Submodule ℝ E := A ⊓ B
  obtain ⟨t₀, open₀, -⟩ := h.row 0 0 0
  let f := F t₀ 0
  have signs : ∀ y ∈ I, ∀ t r, ok t r → SignType.sign (F t r y) = SignType.sign (f y) := by
    intro y hy
    obtain ⟨a, ha⟩ := rowSigns hn h' dv hy.1
    obtain ⟨b, hb⟩ := rowSigns hm h du hy.2
    obtain ⟨s, sa, sb⟩ := conn a b fun t r op => (ha r t op).symm.trans (hb t r op)
    intro t r op
    exact ((ha r t op).trans (sa t)).trans ((hb t₀ 0 open₀).trans (sb 0)).symm
  have faithful : ∀ y ∈ I, f y = 0 → y = 0 := by
    intro y hy e
    refine separateRows hm h du hy.2 fun t r op => sign_eq_zero_iff.mp ?_
    rw [signs y hy t r op, e, sign_zero]
  have dims := Submodule.finrank_sup_add_finrank_inf_eq A B
  change finrank ℝ (A ⊔ B : Submodule ℝ E) + finrank ℝ I = finrank ℝ A + finrank ℝ B at dims
  have da : finrank ℝ A = 3 := dv
  have db : finrank ℝ B = 3 := du
  rw [da, db] at dims
  have bound : finrank ℝ (A ⊔ B : Submodule ℝ E) ≤ 5 := by
    rw [← hd]
    exact Submodule.finrank_le _
  have ne : I ≠ ⊥ := by
    intro e
    rw [e, finrank_bot] at dims
    omega
  obtain ⟨y, hy, ny⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ne
  have nz : f y ≠ 0 := fun z => ny (faithful y hy z)
  let o := (f y)⁻¹ • y
  have ho : o ∈ I := I.smul_mem _ hy
  have one : f o = 1 := by
    dsimp only [o]
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ nz]
  have on : o ≠ 0 := by
    intro e
    rw [e, map_zero] at one
    exact zero_ne_one one
  have line : I = Submodule.span ℝ {o} := by
    have sub : Submodule.span ℝ {o} ≤ I := by
      rw [Submodule.span_singleton_le_iff_mem]
      exact ho
    refine le_antisymm ?_ sub
    intro w hw
    have z := faithful (w - f w • o) (I.sub_mem hw (I.smul_mem _ ho))
      (by rw [map_sub, map_smul, one, smul_eq_mul, mul_one, sub_self])
    exact Submodule.mem_span_singleton.mpr ⟨f w, (sub_eq_zero.mp z).symm⟩
  refine ⟨o, ho.1, ho.2, ?_, on, line, ?_⟩
  · intro t r op
    apply sign_eq_one_iff.mp
    rw [signs o ho t r op, sign_pos (show 0 < f o by rw [one]; exact one_pos)]
  · apply Submodule.eq_top_of_finrank_eq
    rw [line, finrank_span_singleton on] at dims
    change finrank ℝ (A ⊔ B : Submodule ℝ E) = finrank ℝ E
    omega

end Rows

section Grid
variable {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set Ell}

private theorem rescale (hn : 5 ≤ n) (hm : 5 ≤ m) (g2 : G2 n m x z CC)
    (g3 : G3 n m x z CC) (g4 : G4 n m x z CC) {X : Nm n m CC → E5}
    (distinct : ∀ y y' (a : ℝ), X y = a • X y' → y = y')
    (dv : finrank ℝ (V8 X) = 3) (du : finrank ℝ (U8 X) = 3)
    (φ : ZMod n → ZMod m → Dual ℝ E5) (hφ : CellForms8 x z X φ) :
    ∃ (c : ZMod n → ZMod m → ℝ) (o : E5) (α : ZMod n → Dual ℝ (V8 X))
      (β : ZMod m → Dual ℝ (U8 X)), (∀ t r, 0 < c t r) ∧
      CellForms8 x z X (fun t r => c t r • φ t r) ∧
      Centre8 x z X (fun t r => c t r • φ t r) o α β := by
  classical
  obtain ⟨rows, cols⟩ := tabs hn hm g2 g3 distinct hφ
  obtain ⟨o, ov, ou, pos, -⟩ :=
    commonLine hn hm (show finrank ℝ E5 = 5 by simp [E5]) rows cols (conn_of g2 g4) dv du
  choose R hR using open_col g2
  choose T hT using open_row g2
  let c : ZMod n → ZMod m → ℝ := fun t r =>
    if OpenC x z CC t.val r.val then (φ t r o)⁻¹ else 1
  have cv : ∀ t r, OpenC x z CC t.val r.val → c t r = (φ t r o)⁻¹ :=
    fun t r op => ite_eq_left op
  have cp : ∀ t r, 0 < c t r := by
    intro t r
    by_cases op : OpenC x z CC t.val r.val
    · rw [cv t r op]
      exact inv_pos.mpr (pos t r op)
    · simp [c, op]
  let α := fun t => ((φ t (R t) o)⁻¹ • φ t (R t)) ∘ₗ (V8 X).subtype
  let β := fun r => ((φ (T r) r o)⁻¹ • φ (T r) r) ∘ₗ (U8 X).subtype
  refine ⟨c, o, α, β, cp, ?_, ⟨ov, ou, fun t => inv_mul_cancel₀ (pos _ _ (hR t)).ne',
    fun r => inv_mul_cancel₀ (pos _ _ (hT r)).ne', ?_, ?_⟩⟩
  · intro t r op y
    obtain ⟨zero, positive⟩ := hφ t r op y
    simp only [LinearMap.smul_apply, smul_eq_mul]
    exact ⟨fun hy => by rw [zero hy, mul_zero], fun hy => mul_pos (cp t r) (positive hy)⟩
  · intro t r op
    refine LinearMap.ext fun y => ?_
    change c t r * φ t r y = _
    rw [cv t r op]
    exact normalizedRow hn cols dv ov (fun r t => pos t r) t
      (s := r) (t := R t) op (hR t) y.2
  · intro t r op
    refine LinearMap.ext fun y => ?_
    change c t r * φ t r y = _
    rw [cv t r op]
    exact normalizedRow hm rows du ou pos r (s := t) (t := T r) op (hT r) y.2

private theorem polygonOfSigns {l : ℕ} {D : Type} [AddCommGroup D] [Module ℝ D]
    (hl : 5 ≤ l) (dim : finrank ℝ D = 3) (v : ZMod l → D)
    (o : D) (a : ZMod l → Dual ℝ D) (one : ∀ t, a t o = 1)
    (ev : ∀ t i, 0 ≤ a t (v i) ∧ (a t (v i) = 0 ↔ i = t - 1 ∨ i = t)) :
    ConvexGon o a := by
  have pol : Pol v o a := by
    refine ⟨dim, one, fun t i => (ev t i).1, fun t i => ?_⟩
    rw [(ev t i).2]
    constructor
    · rintro (e | e)
      · exact .inr (by rw [e]; ring)
      · exact .inl e.symm
    · rintro (e | e)
      · exact .inr e.symm
      · exact .inl (by rw [e]; ring)
  exact pol.convex hl

/-- Addition and the sum of the two polynomials have the same kernel. -/
private theorem parabolaSum (A B : Submodule ℝ E5) (o : E5) (oa : o ∈ A) (ob : o ∈ B)
    (line : A ⊓ B = Submodule.span ℝ {o}) (full : A ⊔ B = ⊤)
    (γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ A) (δ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ B)
    (im : Set.range γ = {a | a ⟨o, oa⟩ = 1}) (im' : Set.range δ = {b | b ⟨o, ob⟩ = 1}) :
    ∃ G : E5 ≃ₗ[ℝ] (Fin 5 → ℝ), ∀ (a : A) (b : B) (u v : ℝ),
      fn (G (a + b)) u v = γ (u, u ^ 2) a + δ (v, v ^ 2) b := by
  let S : (A × B) →ₗ[ℝ] E5 := A.subtype.coprod B.subtype
  have sum : ∀ p, S p = (p.1 : E5) + (p.2 : E5) := fun p => by simp [S]
  have sur : Function.Surjective S := by
    intro y
    have mem : y ∈ (A ⊔ B : Submodule ℝ E5) := by rw [full]; trivial
    obtain ⟨a, ha, b, hb, eq⟩ := Submodule.mem_sup.mp mem
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), (sum _).trans eq⟩
  let L : Fin 3 → Dual ℝ (A × B) := fun k =>
    LinearMap.proj k ∘ₗ (Lam γ ∘ₗ LinearMap.fst ℝ A B)
  let R : Fin 3 → Dual ℝ (A × B) := fun k =>
    LinearMap.proj k ∘ₗ (Lam δ ∘ₗ LinearMap.snd ℝ A B)
  let M : (A × B) →ₗ[ℝ] (Fin 5 → ℝ) :=
    LinearMap.pi ![L 0 + R 0, L 1, L 2, R 1, R 2]
  have coeff : ∀ (a : A) (b : B), M (a,b) =
      ![Lam γ a 0 + Lam δ b 0, Lam γ a 1, Lam γ a 2, Lam δ b 1, Lam δ b 2] := by
    intro a b
    funext k
    fin_cases k <;> rfl
  have kernels : ∀ p, S p = 0 ↔ M p = 0 := by
    rintro ⟨a, b⟩
    rw [sum, coeff]
    change (a : E5) + (b : E5) = 0 ↔ _
    constructor
    · intro hz
      have ab : (a : E5) = -(b : E5) := eq_neg_of_add_eq_zero_left hz
      have mem : (a : E5) ∈ Submodule.span ℝ {o} := by
        rw [← line]
        exact ⟨a.2, by rw [ab]; exact B.neg_mem b.2⟩
      obtain ⟨c, eq⟩ := Submodule.mem_span_singleton.mp mem
      have ea : a = c • (⟨o, oa⟩ : A) := Subtype.ext eq.symm
      have eb : b = (-c) • (⟨o, ob⟩ : B) := by
        apply Subtype.ext
        change (b : E5) = (-c) • o
        rw [neg_smul, eq, ab, neg_neg]
      obtain ⟨a₀, a₁, a₂⟩ := lam_o im
      obtain ⟨b₀, b₁, b₂⟩ := lam_o im'
      simp only [ea, eb, map_smul, Pi.smul_apply, smul_eq_mul, a₀, a₁, a₂, b₀, b₁, b₂]
      funext i
      fin_cases i <;> simp
    · intro hz
      have h₀ : Lam γ a 0 + Lam δ b 0 = 0 := congrFun hz 0
      have h₁ : Lam γ a 1 = 0 := congrFun hz 1
      have h₂ : Lam γ a 2 = 0 := congrFun hz 2
      have h₃ : Lam δ b 1 = 0 := congrFun hz 3
      have h₄ : Lam δ b 2 = 0 := congrFun hz 4
      have ea : (a : E5) = Lam γ a 0 • o :=
        congrArg Subtype.val (mult_o im rfl h₁ h₂)
      have eb : (b : E5) = Lam δ b 0 • o :=
        congrArg Subtype.val (mult_o im' rfl h₃ h₄)
      rw [ea, eb, ← add_smul, h₀, zero_smul]
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective S (LinearMap.range_eq_top.mpr sur)
  have splitS : ∀ y, S (s y) = y := fun y => LinearMap.congr_fun hs y
  let G₀ := M ∘ₗ s
  have inj : Function.Injective G₀ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    exact (splitS y).symm.trans ((kernels (s y)).mpr hy)
  let G : E5 ≃ₗ[ℝ] (Fin 5 → ℝ) := LinearEquiv.ofInjectiveOfFinrankEq G₀ inj (by simp [E5])
  have descend : ∀ p, G (S p) = M p := by
    intro p
    have zero := (kernels (s (S p) - p)).mp (by rw [map_sub, splitS, sub_self])
    rw [map_sub, sub_eq_zero] at zero
    exact zero
  refine ⟨G, fun a b u v => ?_⟩
  have sab : S (a,b) = (a : E5) + (b : E5) := sum _
  rw [← sab, descend, coeff, lam_val, lam_val]
  simp only [fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private theorem evalScale (k : ℝ) (e : Fin 5 → ℝ) (u v : ℝ) :
    fn (k • e) u v = k * fn e u v := by
  simp only [fn, Pi.smul_apply, smul_eq_mul]
  ring

private theorem openKernel (hn : 5 ≤ n) (hm : 5 ≤ m)
    (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b)
    (g2 : G2 n m x z CC) (e : Fin 5 → ℝ)
    (zero : ∀ (t : ZMod n) (r : ZMod m), OpenC x z CC t.val r.val →
      fn e (x t.val) (z r.val) = 0) : e = 0 := by
  obtain ⟨a, ha⟩ := ker_v hn hx hz g2 0 e fun s r op _ => zero s r op
  obtain ⟨b, hb⟩ := ker_v hn hx hz g2 2 e fun s r op _ => zero s r op
  obtain ⟨r, op⟩ := open_col g2 (0 : ZMod n)
  have off : ¬ Inc8 x z CC 0 r (.inl (2 : ZMod n)) := by
    change ¬ ((2 : ZMod n) = 0 - 1 ∨ (2 : ZMod n) = 0)
    rintro (h | h)
    · exact PT4.Red.nz3 (n := n) (by omega) (by linear_combination h)
    · exact PT4.Red.nz2 (n := n) (by omega) h
  have v := val8 hn hm hx hz 0 r op (.inl (2 : ZMod n))
  have z₀ := (val8 hn hm hx hz 0 r op (.inl (0 : ZMod n))).2.mpr (.inr rfl)
  have eq := congrArg (fun f => fn f (x (0 : ZMod n).val) (z r.val)) (hb.symm.trans ha)
  change fn (b • vec8 n m x z CC (.inl 2)) (x (0 : ZMod n).val) (z r.val) =
    fn (a • vec8 n m x z CC (.inl 0)) (x (0 : ZMod n).val) (z r.val) at eq
  rw [evalScale, evalScale, z₀, mul_zero] at eq
  have bz := (mul_eq_zero.mp eq).resolve_right (fun he => off (v.2.mp he))
  rw [hb, bz, zero_smul]

private theorem namedRay (hn : 5 ≤ n) (hm : 5 ≤ m)
    (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b)
    (hc : ∀ w ∈ CC, IsCap w) (g2 : G2 n m x z CC)
    {X : Nm n m CC → E5} {ψ : ZMod n → ZMod m → Dual ℝ E5} (hψ : CellForms8 x z X ψ)
    (G : E5 ≃ₗ[ℝ] (Fin 5 → ℝ))
    (grid : ∀ y, ∀ t r, OpenC x z CC t.val r.val → fn (G y) (x t.val) (z r.val) = ψ t r y)
    (y : Nm n m CC)
    (kernel : ∀ e, (∀ t r, OpenC x z CC t.val r.val → Inc8 x z CC t r y →
        fn e (x t.val) (z r.val) = 0) → ∃ k : ℝ, e = k • vec8 n m x z CC y) :
    ∃ k : ℝ, 0 < k ∧ G (X y) = k • vec8 n m x z CC y := by
  obtain ⟨k, eq⟩ := kernel (G (X y)) fun t r op inc =>
    (grid _ t r op).trans ((hψ _ _ op y).1 inc)
  have witness : ∃ (t : ZMod n) (r : ZMod m), OpenC x z CC t.val r.val ∧ ¬ Inc8 x z CC t r y := by
    by_contra no
    apply vec_ne0 (x := x) (z := z) hc y
    refine openKernel hn hm hx hz g2 _ fun t r op => (val8 hn hm hx hz t r op y).2.mpr ?_
    by_contra ni
    exact no ⟨t, r, op, ni⟩
  obtain ⟨t, r, op, ni⟩ := witness
  have pos := (hψ t r op y).2 ni
  rw [← grid _ t r op, eq] at pos
  rw [evalScale] at pos
  exact ⟨k, pos_of_mul_pos_left pos (val8 hn hm hx hz t r op y).1, eq⟩

theorem prop_reduction_short (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (hc : ∀ w ∈ CC, IsCap w)
    (g2 : G2 n m x z CC) (g3 : G3 n m x z CC) (g4 : G4 n m x z CC) {p : Nm n m CC → Fin 4 → ℝ} (hp : IsModel n m x z CC p)
    {κ : Type} (q : κ → Fin 4 → ℝ) (hq : PU6.IsPolytope q) (σ : Nm n m CC ≃ κ) (hσ : PU6.IsCombIso p q σ) :
    (finrank ℝ (V8 (Xq q σ)) = 3 ∧ finrank ℝ (U8 (Xq q σ)) = 3 ∧ ∃ o : E5, o ≠ 0 ∧ V8 (Xq q σ) ⊓ U8 (Xq q σ) = Submodule.span ℝ {o}) ∧
    (∃ ψ, CellForms8 x z (Xq q σ) ψ) ∧
    (∀ φ, CellForms8 x z (Xq q σ) φ → ∃ (c : ZMod n → ZMod m → ℝ) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ))),
      (∀ t r, 0 < c t r) ∧ CellForms8 x z (Xq q σ) (fun t r => c t r • φ t r) ∧ Centre8 x z (Xq q σ) (fun t r => c t r • φ t r) o α β) ∧
    ∀ (ψ : ZMod n → ZMod m → Dual ℝ E5) (_ : CellForms8 x z (Xq q σ) ψ) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ))) (C : Centre8 x z (Xq q σ) ψ o α β),
      V8 (Xq q σ) ⊓ U8 (Xq q σ) = Submodule.span ℝ {o} ∧
      (ConvexGon (⟨o, C.oV⟩ : V8 (Xq q σ)) α ∧ ConvexGon (⟨o, C.oU⟩ : U8 (Xq q σ)) β) ∧
      ((∀ w : E5, ∃ (y : V8 (Xq q σ)) (y' : U8 (Xq q σ)), w = y + y') ∧
        ∀ (y : V8 (Xq q σ)) (y' : U8 (Xq q σ)) t r, OpenC x z CC t.val r.val → ψ t r (y + y') = α t y + β r y') ∧
      ∀ (γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ (V8 (Xq q σ))) (_ : Function.Injective γ) (_ : Set.range γ = {a | a ⟨o, C.oV⟩ = 1}) (_ : ∀ t : ZMod n, γ (x t.val, x t.val ^ 2) = α t)
        (γ' : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ (U8 (Xq q σ))) (_ : Function.Injective γ') (_ : Set.range γ' = {b | b ⟨o, C.oU⟩ = 1}) (_ : ∀ r : ZMod m, γ' (z r.val, z r.val ^ 2) = β r),
        ∃ G : E5 ≃ₗ[ℝ] (Fin 5 → ℝ), (∀ y, ∀ t r, OpenC x z CC t.val r.val → fn (G y) (x t.val) (z r.val) = ψ t r y) ∧
          (∀ t : ZMod n, ∃ k : ℝ, 0 < k ∧ G (1, q (σ (.inl t))) = k • vec8 n m x z CC (.inl t)) ∧
          (∀ r : ZMod m, ∃ k : ℝ, 0 < k ∧ G (1, q (σ (.inr (.inl r)))) = k • vec8 n m x z CC (.inr (.inl r))) ∧
          ∀ w : CC, Rigid n m x z w.1 → (∀ t r, t < n → r < m → w.1.F (x t) (z r) = 0 → OpenC x z CC t r) → ∃ k : ℝ, 0 < k ∧ G (1, q (σ (.inr (.inr w)))) = k • vec8 n m x z CC (.inr (.inr w)) := by
  have hd : finrank ℝ E5 = 5 := by simp [E5]
  obtain ⟨φ, hφ⟩ := forms8 hp q σ hσ
  have distinct := names p hq σ
  obtain ⟨rows, cols⟩ := tabs hn hm g2 g3 distinct hφ
  have dv : finrank ℝ (V8 (Xq q σ)) = 3 := axisRank hm hn hd cols
  have du : finrank ℝ (U8 (Xq q σ)) = 3 := axisRank hn hm hd rows
  obtain ⟨o₀, -, -, -, nz, line₀, full⟩ :=
    commonLine hn hm hd rows cols (conn_of g2 g4) dv du
  change V8 (Xq q σ) ⊓ U8 (Xq q σ) = Submodule.span ℝ {o₀} at line₀
  change V8 (Xq q σ) ⊔ U8 (Xq q σ) = ⊤ at full
  refine ⟨⟨dv, du, o₀, nz, line₀⟩, ⟨φ, hφ⟩,
    rescale hn hm g2 g3 g4 distinct dv du, ?_⟩
  intro ψ hψ o α β C
  have on : o ≠ 0 := by
    intro e
    have a := C.a1 0
    rw [show (⟨o, C.oV⟩ : V8 (Xq q σ)) = 0 from Subtype.ext e, map_zero] at a
    exact zero_ne_one a
  have line : V8 (Xq q σ) ⊓ U8 (Xq q σ) = Submodule.span ℝ {o} := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨C.oV, C.oU⟩
    · rw [line₀, finrank_span_singleton on, finrank_span_singleton nz]
  have decomp : ∀ w : E5, ∃ (y : V8 (Xq q σ)) (y' : U8 (Xq q σ)), w = y + y' := by
    intro w
    have mem : w ∈ V8 (Xq q σ) ⊔ U8 (Xq q σ) := by rw [full]; trivial
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.mp mem
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, e.symm⟩
  have evalSum : ∀ (y : V8 (Xq q σ)) (y' : U8 (Xq q σ)) t r,
      OpenC x z CC t.val r.val → ψ t r (y + y') = α t y + β r y' := by
    intro y y' t r op
    rw [map_add, ← C.ra t r op, ← C.rb t r op]
    rfl
  refine ⟨line, ⟨?_, ?_⟩, ⟨decomp, evalSum⟩, ?_⟩
  · refine polygonOfSigns hn dv (vV q σ) _ α C.a1 ?_
    intro t i
    obtain ⟨r, op⟩ := open_col g2 t
    rw [← C.ra t r op]
    exact key0.mp (hψ t r op (.inl i))
  · refine polygonOfSigns hm du (uU q σ) _ β C.b1 ?_
    intro r i
    obtain ⟨t, op⟩ := open_row g2 r
    rw [← C.rb t r op]
    exact key0.mp (hψ t r op (.inr (.inl i)))
  · intro γ _ im points δ _ im' points'
    obtain ⟨G, formula⟩ := parabolaSum _ _ o C.oV C.oU line full γ δ im im'
    have grid : ∀ y, ∀ t r, OpenC x z CC t.val r.val →
        fn (G y) (x t.val) (z r.val) = ψ t r y := by
      intro y t r op
      obtain ⟨a, b, e⟩ := decomp y
      rw [e, formula, points, points', evalSum a b t r op]
    have ray := namedRay hn hm hx hz hc g2 hψ G grid
    refine ⟨G, grid, fun i => ray (.inl i) ?_, fun j => ray (.inr (.inl j)) ?_,
      fun w rig rim => ray (.inr (.inr w)) ?_⟩
    · intro e zero
      refine ker_v hn hx hz g2 i e fun s r op adj => zero s r op ?_
      rcases adj with h | h
      · exact .inr h.symm
      · exact .inl (by rw [h]; ring)
    · intro e zero
      refine ker_u hm hx hz g2 j e fun t s op adj => zero t s op ?_
      rcases adj with h | h
      · exact .inr h.symm
      · exact .inl (by rw [h]; ring)
    · intro e zero
      refine rig e fun t r ht hr h => ?_
      have et := ZMod.val_natCast_of_lt ht
      have er := ZMod.val_natCast_of_lt hr
      have op : OpenC x z CC (t : ZMod n).val (r : ZMod m).val := by
        rw [et, er]
        exact rim t r ht hr h
      have inc : Inc8 x z CC (t : ZMod n) (r : ZMod m) (.inr (.inr w)) := by
        change w.1.F (x (t : ZMod n).val) (z (r : ZMod m).val) = 0
        rw [et, er]
        exact h
      have ev := zero _ _ op inc
      rwa [et, er] at ev

end Grid
end ShortProofs.Reduction

/-! Lean checks here that this is the statement of the theorem of `Statements.lean`, word for word. -/

example : type_of% @UniquePolytopes.prop_reduction := @ShortProofs.Reduction.prop_reduction_short
