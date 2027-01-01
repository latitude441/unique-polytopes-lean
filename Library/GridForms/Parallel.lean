/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GridForms.SameCap

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Lemma 5.1 (lemma_5_1) and Lemmas 4.1 and 4.2 (lemma_4_2) of 'Projectively unique polytopes in every dimension at least four: their number and their fields of realization'.

Objects. Let n >= 42 be prime to 5 and let T be an allowed set of cells: the residue t - 5r of each cell of T is an odd number from 37 to n - 11. P = P_(n,T) is the polytope with the vertices v_i, u_j (i, j in Z/n) and the caps. A cell (t,r) is open if it is in the hole of no cap, that is, its function phi_(t,r) is not negative at any cap. Q is a polytope with the vertices q, and sigma an isomorphism of the face lattices from P to Q. Write V and U for the linear spans in R x R^4 of the vectors (1, q) of the images of all v_i and of all u_j. A family psi of linear forms is a family of cell forms (CellForms) if for each open cell (t,r) the form psi_(t,r) is 0 at the images of v_(t-1), v_t, u_(r-1), u_r and of the caps with (t,r) in the rim, and > 0 at the images of all other vertices. A choice of the centre (Centre42) is a vector o in V and in U with linear forms alpha_t on V and beta_r on U such that alpha_t(o) = beta_r(o) = 1, and psi_(t,r) restricts to alpha_t on V and to beta_r on U for each open cell.

1. chords. Let W have dimension 3, let all forms p, q, r, s, a, b on W have the value 1 at o, and let p(x) = q(x), r(x) = s(x) and a(x) not equal to b(x). Then o and x are independent, because a dependence would give a(x) = b(x). The forms that are 0 at o and x are a space of dimension 1, and q - p and s - r lie in it and are not 0. So s - r is a nonzero multiple of q - p, and the lines through p, q and through r, s are parallel.

2. dim3. V is the span of three independent vectors V_(-1), V_0, V_1, because every V_k is a combination of them.

3. side_parallel. Let i be a column. Two columns t, t' have different forms alpha when some vertex V_k is on one of them and not on the other. So alpha_(i-1), alpha_(i+2) are different, and so are the other three pairs; here n >= 10 is used. Take the domino cap D(i,j) with vertex W = y + z, y in V, z in U. At an open cell (t,r) its value is alpha_t(y) + beta_r(z). It is 0 at the cells (i-1,j), (i+2,j) in the row j, so alpha_(i-1)(y) = alpha_(i+2)(y); it is 0 at (i,j+1), (i+1,j+1), so alpha_i(y) = alpha_(i+1)(y). There is an open cell (t,j) of the row j that is not in the rim, and its value is not 0, so alpha_t(y) is not alpha_(i-1)(y). By 1 the line of alpha_(i-1), alpha_(i+2) is parallel to the line of alpha_i, alpha_(i+1). The cross cap X(i,j) has the rim cells (i-2,j), (i+2,j) and (i-1,j+1), (i+1,j+1), and gives in the same way the second pair of parallel lines.

4. open_iff, phi_zero_iff, cellForms_iff. The definition of an open cell by the signs of phi is the same as the definition by the lists of hole cells. At a cell that is not in the hole of a cap, phi is 0 at the cap exactly for the rim cells. So a family of cell forms is the same as a realization of the incidence table: for each open cell the form is >= 0 at all vertices and is 0 exactly at the vertices that the table gives.

5. forms_exist. For an open cell the vertices with the value 0 are the vertices of a face of P. The isomorphism sigma maps this face to a face of Q, whose valid affine function gives psi.

6. lemma_4_2. By 4 and 5 there are cell forms, and both factors satisfy the conditions Side (theorem sides). The theorem planes gives that each image of u_k is a combination of three consecutive ones, and the same for v_k; so dim V = dim U = 3. The theorem centre gives o in V and U with psi_(t,r)(o) > 0 at all open cells and V + U = R^5. On V the forms of one column are proportional, because each is 0 at two independent vertices of the column (col_prop); so psi_(t,r)/psi_(t,r)(o) on V depends on t only. This is alpha_t. In the same way beta_r is defined on U. The forms psi_(t,r)/psi_(t,r)(o) are again cell forms. The dimension formula gives dim of the meet of V and U = 3 + 3 - 5 = 1, and o is not 0, so the meet is the line of o.

7. lemma_5_1. For any choice of cell forms and centre, V + U = R^5 (centre) and dim V = dim U = 3. Apply 3 to V and then, with the two factors exchanged, to U.

=== STATEMENTS
* small : For n >= 10 and a natural number m with 0 < m < 10, the class of m in Z/n is not 0.
  Reader verdict: FAITHFUL
* dim3 : Let n >= 10, let V, U, F, ok satisfy the conditions Side for one factor in a real vector space E, and let every V_k be a real combination of V_(i-1), V_i, V_(i+1) for every i. Then the span of all V_k has dimension 3.
  Reader verdict: FAITHFUL
* open_iff : Let n >= 7 and let S be a finite set of cells. A cell s is open (phi_s is not negative at any cap of the set of caps of S) if and only if s is in the hole of no cap, where the holes are given by the lists of cells of the five kinds of caps.
  Reader verdict: FAITHFUL
* cellForms_iff : Let n >= 7, let S be a finite set of cells, x a family of vectors of R x R^4 indexed by the vertices of P_(n,S), and psi a family of linear forms indexed by the cells. Then psi is a family of cell forms for x (for each open cell (t,r): 0 at v_(t-1), v_t, u_(r-1), u_r and at each cap where phi_(t,r) is 0, and > 0 at every other vertex) if and only if for each cell in no hole and each vertex a: psi_s(x_a) >= 0, and psi_s(x_a) = 0 exactly when the table puts a on s.
  Reader verdict: FAITHFUL
* lemma_5_1 : Let n >= 42 be prime to 5, let S be an allowed finite set of cells, let q list the vertices of a 4-dimensional polytope in R^4, and let sigma be a bijection of the vertices that is an isomorphism of the face lattices from P_(n,S) to q. Let psi be any family of cell forms for the vectors (1, q(sigma(a))), and let o, alpha, beta be any choice as in Lemma 4.2 (o in V and U, alpha_t(o) = 1, beta_r(o) = 1, and psi_(t,r) restricts to alpha_t on V and to beta_r on U for every open cell). Then for every i in Z/n: alpha_(i-1) and alpha_(i+2) are different, alpha_i and alpha_(i+1) are different, and the affine lines through these two pairs in the dual space of V are parallel; alpha_(i-2) and alpha_(i+2) are different, alpha_(i-1) and alpha_(i+1) are different, and the lines through these two pairs are parallel. The same holds for beta. (The hypothesis that q is a polytope is stated but the proof does not use it.)
  Reader verdict: FAITHFUL
* lemma_4_2 : Let n >= 42 be prime to 5, let S be an allowed finite set of cells, let q be a family of points of R^4 and sigma a bijection from the vertices of P_(n,S) to the index set of q that carries faces to faces in both directions. Then there are cell forms psi for the vectors (1, q(sigma(a))), a vector o and forms alpha_t on V, beta_r on U as in Centre42 (o in V and U, alpha_t(o) = beta_r(o) = 1, restrictions of psi_(t,r) equal to alpha_t and beta_r at each open cell), and dim V = dim U = 3, the meet of V and U is the line spanned by o, and V + U is the whole space R x R^4. (It is not assumed that q is a polytope.)
  Reader verdict: FAITHFUL
-/

open Module
open scoped Affine

namespace PT4.PapForm
open PT4.Cap (Cl E5 Kind T T_apply cap shift InHole InBd cap_sign Dom Plus)
open PT4.Lnk PT4.Lnk.Res

/-! ## 1. One factor -/

/-- two chords with equal values of a form that is not constant are parallel -/
theorem chords {W : Type} [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W] (h3 : finrank ℝ W = 3) {o x : W} {p q r s a b : Dual ℝ W}
    (o1 : p o = 1) (o2 : q o = 1) (o3 : r o = 1) (o4 : s o = 1) (o5 : a o = 1) (o6 : b o = 1) (e1 : p x = q x) (e2 : r x = s x) (ne : a x ≠ b x)
    (pq : p ≠ q) (rs : r ≠ s) : line[ℝ, p, q] ∥ line[ℝ, r, s] := by
  have li : LinearIndependent ℝ ![o, x] := by
    rw [LinearIndependent.pair_iff]
    intro c d h
    have ha := congrArg a h
    have hb := congrArg b h
    simp only [map_add, map_smul, smul_eq_mul, o5, o6, map_zero, mul_one] at ha hb
    have hd : d * (a x - b x) = 0 := by linear_combination ha - hb
    have d0 : d = 0 := (mul_eq_zero.1 hd).resolve_right (sub_ne_zero.2 ne)
    exact ⟨by rw [d0] at ha; linarith, d0⟩
  have f1 := Subspace.finrank_add_finrank_dualAnnihilator_eq (Submodule.span ℝ (Set.range ![o, x]))
  rw [finrank_span_eq_card li, h3, Fintype.card_fin] at f1
  have mem : ∀ {f g : Dual ℝ W}, f o = 1 → g o = 1 → f x = g x → g - f ∈ (Submodule.span ℝ (Set.range ![o, x])).dualAnnihilator := by
    intro f g h1 h2 h3
    rw [Submodule.mem_dualAnnihilator]
    intro y hy
    have : Submodule.span ℝ (Set.range ![o, x]) ≤ LinearMap.ker (g - f) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      fin_cases k
      · show (g - f) o = 0
        rw [LinearMap.sub_apply, h1, h2, sub_self]
      · show (g - f) x = 0
        rw [LinearMap.sub_apply, h3, sub_self]
    exact this hy
  have fr : finrank ℝ (Submodule.span ℝ (Set.range ![o, x])).dualAnnihilator = 1 := Nat.add_left_cancel (n := 2) (by rw [f1])
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨q - p, mem o1 o2 e1⟩ : (Submodule.span ℝ (Set.range ![o, x])).dualAnnihilator)
    (fun h => sub_ne_zero.2 pq.symm (congrArg Subtype.val h))).1 fr ⟨s - r, mem o3 o4 e2⟩
  have hc' : s - r = c • (q - p) := (congrArg Subtype.val hc).symm
  have c0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, sub_eq_zero] at hc'
    exact rs hc'.symm
  rw [AffineSubspace.affineSpan_pair_parallel_iff_vectorSpan_eq, vectorSpan_pair_rev, vectorSpan_pair_rev]
  simp only [vsub_eq_sub, hc']
  exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 c c0) _).symm

section
variable {n : ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {V U : ZMod n → E} {F : ZMod n → ZMod n → Dual ℝ E} {ok : ZMod n → ZMod n → Prop}

theorem small (hn : 10 ≤ n) (m : ℕ) (h1 : 0 < m) (h2 : m < 10) : ((m : ℕ) : ZMod n) ≠ 0 := by
  intro h
  rw [CharP.cast_eq_zero_iff (ZMod n) n m] at h
  have := Nat.le_of_dvd h1 h
  omega

/-- the span of the vertices of one factor has dimension 3 -/
theorem dim3 [NeZero n] (hn : 10 ≤ n) (h : Side V U F ok) (pV : ∀ i k : ZMod n, ∃ a b c : ℝ, V k = a • V (i - 1) + b • V i + c • V (i + 1)) :
    finrank ℝ (Submodule.span ℝ (Set.range V)) = 3 := by
  have li : LinearIndependent ℝ ![V (0 - 1), V 0, V (0 + 1)] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    rw [Fin.sum_univ_three] at hg
    obtain ⟨a0, a1, a2⟩ := Centre.indep3 hn h 0 hg
    intro k
    fin_cases k
    · exact a0
    · exact a1
    · exact a2
  have e : Submodule.span ℝ (Set.range V) = Submodule.span ℝ (Set.range ![V (0 - 1), V 0, V (0 + 1)]) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      obtain ⟨a, b, c, e⟩ := pV 0 k
      show V k ∈ _
      rw [e]
      exact Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      fin_cases k
      · exact Submodule.subset_span ⟨_, rfl⟩
      · exact Submodule.subset_span ⟨_, rfl⟩
      · exact Submodule.subset_span ⟨_, rfl⟩
  rw [e, finrank_span_eq_card li, Fintype.card_fin]

/-- Lemma 5.1 for one factor -/
theorem side_parallel [NeZero n] (hn : 10 ≤ n) (h : Side V U F ok) (h3 : finrank ℝ (Submodule.span ℝ (Set.range V)) = 3)
    (sum : ∀ x : E, ∃ y ∈ Submodule.span ℝ (Set.range V), ∃ w ∈ Submodule.span ℝ (Set.range U), x = y + w)
    (o : Submodule.span ℝ (Set.range V)) (α : ZMod n → Dual ℝ (Submodule.span ℝ (Set.range V))) (β : ZMod n → Dual ℝ (Submodule.span ℝ (Set.range U)))
    (α1 : ∀ t, α t o = 1) (hα : ∀ t r, ok t r → ∀ y : Submodule.span ℝ (Set.range V), F t r (y : E) = α t y)
    (hβ : ∀ t r, ok t r → ∀ y : Submodule.span ℝ (Set.range U), F t r (y : E) = β r y) (i : ZMod n) :
    (α (i - 1) ≠ α (i + 2) ∧ α i ≠ α (i + 1) ∧ line[ℝ, α (i - 1), α (i + 2)] ∥ line[ℝ, α i, α (i + 1)]) ∧
    (α (i - 2) ≠ α (i + 2) ∧ α (i - 1) ≠ α (i + 1) ∧ line[ℝ, α (i - 2), α (i + 2)] ∥ line[ℝ, α (i - 1), α (i + 1)]) := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (Set.range V)) := FiniteDimensional.of_finrank_pos (by omega)
  have cok : ∀ t, ∃ r, ok t r := fun t => by obtain ⟨j, hj, _⟩ := h.dom1 t; exact ⟨_, hj.2.2.1⟩
  -- the forms at two columns differ, if a vertex is on one column and not on the other one
  have dif : ∀ t t' k : ZMod n, (t = k ∨ t = k + 1) → ¬ (t' = k ∨ t' = k + 1) → α t ≠ α t' := by
    intro t t' k h1 h2 e
    obtain ⟨r, hr⟩ := cok t
    obtain ⟨r', hr'⟩ := cok t'
    let y : Submodule.span ℝ (Set.range V) := ⟨V k, Submodule.subset_span ⟨k, rfl⟩⟩
    have e1 : α t y = 0 := by rw [← hα t r hr y]; exact (h.fv t r hr k).2.2 h1
    rw [e, ← hα t' r' hr' y] at e1
    exact h2 ((h.fv t' r' hr' k).2.1 e1)
  have s1 : (1 : ZMod n) ≠ 0 := by simpa using small hn 1 (by norm_num) (by norm_num)
  have s2 : (2 : ZMod n) ≠ 0 := by simpa using small hn 2 (by norm_num) (by norm_num)
  have s3 : (3 : ZMod n) ≠ 0 := by simpa using small hn 3 (by norm_num) (by norm_num)
  have s4 : (4 : ZMod n) ≠ 0 := by simpa using small hn 4 (by norm_num) (by norm_num)
  -- the values of a form at a vertex w = y + z
  have split : ∀ W : E, ∃ (y : Submodule.span ℝ (Set.range V)) (z : Submodule.span ℝ (Set.range U)), ∀ t r, ok t r → F t r W = α t y + β r z := by
    intro W
    obtain ⟨y, hy, z, hz, e⟩ := sum W
    exact ⟨⟨y, hy⟩, ⟨z, hz⟩, fun t r hr => by rw [e, map_add, hα t r hr ⟨y, hy⟩, hβ t r hr ⟨z, hz⟩]⟩
  have d1 : α (i - 1) ≠ α (i + 2) := dif _ _ (i - 1) (.inl rfl) (by rintro (e | e); exacts [s3 (by linear_combination e), s2 (by linear_combination e)])
  have d2 : α i ≠ α (i + 1) := dif _ _ (i - 1) (.inr (by ring)) (by rintro (e | e); exacts [s2 (by linear_combination e), s1 (by linear_combination e)])
  have d3 : α (i - 2) ≠ α (i + 2) := dif _ _ (i - 2) (.inl rfl) (by rintro (e | e); exacts [s4 (by linear_combination e), s3 (by linear_combination e)])
  have d4 : α (i - 1) ≠ α (i + 1) := dif _ _ (i - 1) (.inl rfl) (by rintro (e | e); exacts [s2 (by linear_combination e), s1 (by linear_combination e)])
  have hjj : ∀ j : ZMod n, ¬ (j = j + 1 ∨ j = j - 1) := by
    rintro j (e | e)
    · exact s1 (by linear_combination -e)
    · exact s1 (by linear_combination e)
  refine ⟨⟨d1, d2, ?_⟩, d3, d4, ?_⟩
  · obtain ⟨j, ⟨c1, c2, c3, c4, c5, c6⟩, W, hW⟩ := h.dom1 i
    obtain ⟨y, z, hs⟩ := split W
    have y1 := (hs _ _ c1).symm.trans ((hW _ _ c1).2.2 (.inl ⟨rfl, .inl rfl⟩))
    have y2 := (hs _ _ c2).symm.trans ((hW _ _ c2).2.2 (.inl ⟨rfl, .inr rfl⟩))
    have y3 := (hs _ _ c3).symm.trans ((hW _ _ c3).2.2 (.inr ⟨.inl rfl, .inl rfl⟩))
    have y4 := (hs _ _ c4).symm.trans ((hW _ _ c4).2.2 (.inr ⟨.inl rfl, .inr rfl⟩))
    obtain ⟨t, ht, t1, t2⟩ := h.avoid hn j (i - 1) (i + 2)
    refine chords (o := o) (x := y) (a := α t) (b := α (i - 1)) h3 (α1 _) (α1 _) (α1 _) (α1 _) (α1 _) (α1 _) (by linarith) (by linarith) (fun e => ?_) d1 d2
    have : F t j W = 0 := by rw [hs t j ht, e]; exact y1
    rcases (hW t j ht).2.1 this with ⟨_, a2 | a2⟩ | ⟨a2, _⟩
    exacts [t1 a2, t2 a2, hjj j a2]
  · obtain ⟨j, ⟨c1, c2, c3, c4, c5, c6⟩, W, hW⟩ := h.plus i
    obtain ⟨y, z, hs⟩ := split W
    have y1 := (hs _ _ c1).symm.trans ((hW _ _ c1).2.2 (.inl ⟨rfl, .inl rfl⟩))
    have y2 := (hs _ _ c2).symm.trans ((hW _ _ c2).2.2 (.inl ⟨rfl, .inr rfl⟩))
    have y3 := (hs _ _ c3).symm.trans ((hW _ _ c3).2.2 (.inr ⟨.inl rfl, .inl rfl⟩))
    have y4 := (hs _ _ c4).symm.trans ((hW _ _ c4).2.2 (.inr ⟨.inl rfl, .inr rfl⟩))
    obtain ⟨t, ht, t1, t2⟩ := h.avoid hn j (i - 2) (i + 2)
    refine chords (o := o) (x := y) (a := α t) (b := α (i - 2)) h3 (α1 _) (α1 _) (α1 _) (α1 _) (α1 _) (α1 _) (by linarith) (by linarith) (fun e => ?_) d3 d4
    have : F t j W = 0 := by rw [hs t j ht, e]; exact y1
    rcases (hW t j ht).2.1 this with ⟨_, a2 | a2⟩ | ⟨a2, _⟩
    exacts [t1 a2, t2 a2, hjj j a2]

end

/-! ## 2. The polytope Q -/

/-- R^5 as R x R^4; a point x of R^4 is the vector (1,x) -/
abbrev R5 : Type := ℝ × (Fin 4 → ℝ)

section
variable {n : ℕ} {S : Finset (Cl n)}

/-- the cell s is open: it is in no hole of a cap in C -/
def Open (S : Finset (Cl n)) (s : Cl n) : Prop := ∀ w ∈ CapSet S, ¬ phi s w < 0

theorem open_iff [NeZero n] (hn : 7 ≤ n) (s : Cl n) : Open S s ↔ Valid (fun s : S => (s : Cl n)) s := by
  constructor
  · intro h c hc
    exact h _ ((capSet_iff S _).2 ⟨c, rfl⟩) ((phi_neg_iff hn _ _ _).2 hc)
  · intro h w hw hp
    obtain ⟨c, rfl⟩ := (capSet_iff S w).1 hw
    exact h c ((phi_neg_iff hn _ _ _).1 hp)

/-- psi_s is, for each open cell s, the form of the facet of s of a polytope with the vertices x a (a = name of the vertex of P_{n,T}): it is 0 at v_(t-1), v_t, u_(r-1), u_r and at the caps with s in the rim, and positive at all other vertices -/
def CellForms (S : Finset (Cl n)) (x : Vx n S → R5) (ψ : Cl n → Dual ℝ R5) : Prop :=
  ∀ t r, Open S (t, r) →
    (∀ i, (t = i ∨ t = i + 1 → ψ (t, r) (x (.inl (.inl i))) = 0) ∧ (¬ (t = i ∨ t = i + 1) → 0 < ψ (t, r) (x (.inl (.inl i))))) ∧
    (∀ j, (r = j ∨ r = j + 1 → ψ (t, r) (x (.inl (.inr j))) = 0) ∧ (¬ (r = j ∨ r = j + 1) → 0 < ψ (t, r) (x (.inl (.inr j))))) ∧
    ∀ c : Cp n S, (phi (t, r) (P S (.inr c)) = 0 → ψ (t, r) (x (.inr c)) = 0) ∧ (phi (t, r) (P S (.inr c)) ≠ 0 → 0 < ψ (t, r) (x (.inr c)))

/-- the spaces V and U -/
abbrev VV (x : Vx n S → R5) : Submodule ℝ R5 := Submodule.span ℝ (Set.range fun i : ZMod n => x (.inl (.inl i)))
abbrev UU (x : Vx n S → R5) : Submodule ℝ R5 := Submodule.span ℝ (Set.range fun j : ZMod n => x (.inl (.inr j)))

/-- the choice of Lemma 4.2: a vector o of V and U and forms alpha_t on V, beta_r on U with alpha_t(o) = beta_r(o) = 1 that are the restrictions of the forms of the open cells -/
structure Centre42 (S : Finset (Cl n)) (x : Vx n S → R5) (ψ : Cl n → Dual ℝ R5) (o : R5) (α : ZMod n → Dual ℝ (VV x)) (β : ZMod n → Dual ℝ (UU x)) : Prop where
  oV : o ∈ VV x
  oU : o ∈ UU x
  a1 : ∀ t, α t ⟨o, oV⟩ = 1
  b1 : ∀ r, β r ⟨o, oU⟩ = 1
  ra : ∀ t r, Open S (t, r) → ψ (t, r) ∘ₗ (VV x).subtype = α t
  rb : ∀ t r, Open S (t, r) → ψ (t, r) ∘ₗ (UU x).subtype = β r

theorem phi_zero_iff [NeZero n] (hn : 7 ≤ n) (k : Kind) (c s : Cl n) (h : ¬ InHole k c s) : phi s (capPt k c) = 0 ↔ InBd k c s := by
  obtain ⟨h0, h0', e⟩ := cap_pt hn k c
  have hT : T s (cap k c) = h0 * phi s (capPt k c) := by
    rw [e, map_smul, smul_eq_mul, T_apply]
    simp only [phi, a, dotProduct, Fin.sum_univ_two, Th, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    ring
  obtain ⟨-, h2, h3⟩ := cap_sign hn k c s
  constructor
  · intro hp
    by_contra b
    have := h3 h b
    rw [hT, hp, mul_zero] at this
    exact lt_irrefl _ this
  · intro b
    have := h2 b
    rw [hT] at this
    exact (mul_eq_zero.1 this).resolve_left h0'.ne'

/-- the printed description of the forms is the table that this file uses -/
theorem cellForms_iff [NeZero n] (hn : 7 ≤ n) (x : Vx n S → R5) (ψ : Cl n → Dual ℝ R5) : CellForms S x ψ ↔ Rz (fun s : S => (s : Cl n)) x ψ := by
  have key : ∀ {v : ℝ} {p : Prop}, ((p → v = 0) ∧ (¬ p → 0 < v)) ↔ (0 ≤ v ∧ (v = 0 ↔ p)) := by
    intro v p
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hp : p
      · exact ⟨(h1 hp).ge, fun _ => hp, h1⟩
      · exact ⟨(h2 hp).le, fun e => absurd e (h2 hp).ne', h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2.2, fun hp => lt_of_le_of_ne h1 fun e => hp (h2.1 e.symm)⟩
  constructor
  · rintro h ⟨t, r⟩ hs a
    obtain ⟨h1, h2, h3⟩ := h t r ((open_iff hn _).2 hs)
    rcases a with (i | j) | c
    · exact key.1 (h1 i)
    · exact key.1 (h2 j)
    · have := key.1 (h3 c)
      rwa [show (phi (t, r) (P S (.inr c)) = 0) = (phi (t, r) (capPt (kd c) (ce (fun s : S => (s : Cl n)) c)) = 0) from rfl, phi_zero_iff hn _ _ _ (hs c)] at this
  · intro h t r hs
    have hs' := (open_iff hn _).1 hs
    refine ⟨fun i => key.2 (h (t, r) hs' (.inl (.inl i))), fun j => key.2 (h (t, r) hs' (.inl (.inr j))), fun c => key.2 ?_⟩
    rw [show (phi (t, r) (P S (.inr c)) = 0) = (phi (t, r) (capPt (kd c) (ce (fun s : S => (s : Cl n)) c)) = 0) from rfl, phi_zero_iff hn _ _ _ (hs' c)]
    exact h (t, r) hs' (.inr c)

/-- LEMMA 5.1, printed form: for EVERY polytope Q with the face lattice of P_{n,T} and every choice of the forms and of o as in Section 4 -/
theorem lemma_5_1 (hn : 42 ≤ n) (h5 : n.Coprime 5) (hS : Allowed S) {κ : Type} (q : κ → Fin 4 → ℝ) (_hq : PU6.IsPolytope q) (σ : Vx n S ≃ κ)
    (_hσ : PU6.IsCombIso (P S) q σ) (ψ : Cl n → Dual ℝ R5) (hψ : CellForms S (fun a => (1, q (σ a))) ψ) (o : R5)
    (α : ZMod n → Dual ℝ (VV (S := S) fun a => (1, q (σ a)))) (β : ZMod n → Dual ℝ (UU (S := S) fun a => (1, q (σ a))))
    (hc : Centre42 S (fun a => (1, q (σ a))) ψ o α β) :
    (∀ i, (α (i - 1) ≠ α (i + 2) ∧ α i ≠ α (i + 1) ∧ line[ℝ, α (i - 1), α (i + 2)] ∥ line[ℝ, α i, α (i + 1)]) ∧
      (α (i - 2) ≠ α (i + 2) ∧ α (i - 1) ≠ α (i + 1) ∧ line[ℝ, α (i - 2), α (i + 2)] ∥ line[ℝ, α (i - 1), α (i + 1)])) ∧
    ∀ i, (β (i - 1) ≠ β (i + 2) ∧ β i ≠ β (i + 1) ∧ line[ℝ, β (i - 1), β (i + 2)] ∥ line[ℝ, β i, β (i + 1)]) ∧
      (β (i - 2) ≠ β (i + 2) ∧ β (i - 1) ≠ β (i + 1) ∧ line[ℝ, β (i - 2), β (i + 2)] ∥ line[ℝ, β (i - 1), β (i + 1)]) := by
  have : NeZero n := ⟨by omega⟩
  have h10 : 10 ≤ n := by omega
  have hd : finrank ℝ R5 = 5 := by simp [R5]
  have H := (cellForms_iff (by omega) _ _).1 hψ
  obtain ⟨S1, S2⟩ := sides hn (unit5 h5) _ (good_of_allowed hS) _ ψ H
  have pU := planes h10 hd S1
  have pV := planes h10 hd S2
  obtain ⟨-, -, -, -, sum⟩ := centre h10 hd S1 S2 pU pV
  have ra : ∀ t r, Valid (fun s : S => (s : Cl n)) (t, r) → ∀ y : VV (S := S) fun a => (1, q (σ a)), ψ (t, r) y = α t y := fun t r h y => by
    rw [← hc.ra t r ((open_iff (by omega) _).2 h)]; rfl
  have rb : ∀ t r, Valid (fun s : S => (s : Cl n)) (t, r) → ∀ y : UU (S := S) fun a => (1, q (σ a)), ψ (t, r) y = β r y := fun t r h y => by
    rw [← hc.rb t r ((open_iff (by omega) _).2 h)]; rfl
  exact ⟨fun i => side_parallel h10 S1 (dim3 h10 S1 pV) sum ⟨o, hc.oV⟩ α β hc.a1 ra rb i,
    fun i => side_parallel h10 S2 (dim3 h10 S2 pU) (fun y => by obtain ⟨a, ha, b, hb, e⟩ := sum y; exact ⟨b, hb, a, ha, by rw [e, add_comm]⟩)
      ⟨o, hc.oU⟩ β α hc.b1 (fun t r h y => rb r t h y) (fun t r h y => ra r t h y) i⟩

/-- the forms of the facets of Q that correspond to the facets of the open cells exist, by the isomorphism of the face lattices -/
theorem forms_exist (hn : 42 ≤ n) {κ : Type} (q : κ → Fin 4 → ℝ) (σ : Vx n S ≃ κ) (hσ : PU6.IsCombIso (P S) q σ) : ∃ ψ, CellForms S (fun a => (1, q (σ a))) ψ := by
  have : NeZero n := ⟨by omega⟩
  have h7 : 7 ≤ n := by omega
  have key : ∀ s : Cl n, ∃ ψ : Dual ℝ R5, Valid (fun s : S => (s : Cl n)) s → ∀ a, 0 ≤ ψ (1, q (σ a)) ∧ (ψ (1, q (σ a)) = 0 ↔ Inc (fun s : S => (s : Cl n)) s a) := by
    intro s
    by_cases hs : Valid (fun s : S => (s : Cl n)) s
    · have hf : PU6.IsFace (P S) {a | Inc (fun s : S => (s : Cl n)) s a} := by
        refine ⟨1, ![-Real.cos (PT4.Cap.ang s.1), -Real.sin (PT4.Cap.ang s.1), -Real.cos (PT4.Cap.ang s.2), -Real.sin (PT4.Cap.ang s.2)], ?_⟩
        have e : ∀ a, ∃ h : ℝ, 0 < h ∧ T s (vx (fun s : S => (s : Cl n)) a) = h * (1 + ∑ k, (![-Real.cos (PT4.Cap.ang s.1), -Real.sin (PT4.Cap.ang s.1), -Real.cos (PT4.Cap.ang s.2), -Real.sin (PT4.Cap.ang s.2)] : Fin 4 → ℝ) k * P S a k) := by
          intro a
          obtain ⟨h, h0, e⟩ := vx_pt h7 (fun s : S => (s : Cl n)) a
          refine ⟨h, h0, ?_⟩
          rw [e, map_smul, smul_eq_mul, T_apply]
          simp only [P, Fin.sum_univ_four, Th, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          ring
        have m := fun a => Ker.model h7 (fun s : S => (s : Cl n)) s hs a
        constructor
        · intro a
          obtain ⟨h, h0, e⟩ := e a
          have := (m a).1
          rw [e] at this
          exact nonneg_of_mul_nonneg_right this h0
        · ext a
          obtain ⟨h, h0, e⟩ := e a
          have := (m a).2
          rw [e, mul_eq_zero, or_iff_right h0.ne'] at this
          exact this.symm
      obtain ⟨b, a, h1, h2⟩ := (hσ _).1 hf
      let L : Dual ℝ R5 := b • LinearMap.fst ℝ ℝ (Fin 4 → ℝ) + ∑ k, a k • (LinearMap.proj k ∘ₗ LinearMap.snd ℝ ℝ (Fin 4 → ℝ))
      have hL : ∀ y, L (1, y) = b + ∑ k, a k * y k := by intro y; simp [L, LinearMap.sum_apply]
      refine ⟨L, fun _ c => ?_⟩
      rw [hL]
      refine ⟨h1 _, ?_⟩
      have : σ c ∈ σ '' {a | Inc (fun s : S => (s : Cl n)) s a} ↔ σ c ∈ {i | b + ∑ k, a k * q i k = 0} := by rw [h2]
      rw [Set.mem_image_equiv, Equiv.symm_apply_apply] at this
      exact this.symm
    · exact ⟨0, fun h => absurd h hs⟩
  choose ψ hψ using key
  exact ⟨ψ, (cellForms_iff h7 _ _).2 fun s hs a => hψ s hs a⟩

/-- LEMMAS 4.1 and 4.2: the forms of Q can be chosen so that o, alpha, beta as in `Centre42` exist; dim V = dim U = 3, V meet U is the line of o, V + U = R^5. So the hypotheses of `lemma_5_1` are met for every Q -/
theorem lemma_4_2 (hn : 42 ≤ n) (h5 : n.Coprime 5) (hS : Allowed S) {κ : Type} (q : κ → Fin 4 → ℝ) (σ : Vx n S ≃ κ) (hσ : PU6.IsCombIso (P S) q σ) :
    ∃ (ψ : Cl n → Dual ℝ R5) (o : R5) (α : ZMod n → Dual ℝ (VV (S := S) fun a => (1, q (σ a)))) (β : ZMod n → Dual ℝ (UU (S := S) fun a => (1, q (σ a)))),
      CellForms S (fun a => (1, q (σ a))) ψ ∧ Centre42 S (fun a => (1, q (σ a))) ψ o α β ∧ finrank ℝ (VV (S := S) fun a => (1, q (σ a))) = 3 ∧
      finrank ℝ (UU (S := S) fun a => (1, q (σ a))) = 3 ∧ VV (S := S) (fun a => (1, q (σ a))) ⊓ UU (S := S) (fun a => (1, q (σ a))) = Submodule.span ℝ {o} ∧
      VV (S := S) (fun a => (1, q (σ a))) ⊔ UU (S := S) (fun a => (1, q (σ a))) = ⊤ := by
  have : NeZero n := ⟨by omega⟩
  have h10 : 10 ≤ n := by omega
  have h7 : 7 ≤ n := by omega
  have hd : finrank ℝ R5 = 5 := by simp [R5]
  obtain ⟨ψ, hψ⟩ := forms_exist hn q σ hσ
  have H := (cellForms_iff h7 _ _).1 hψ
  obtain ⟨S1, S2⟩ := sides hn (unit5 h5) _ (good_of_allowed hS) _ ψ H
  have pU := planes h10 hd S1
  have pV := planes h10 hd S2
  obtain ⟨o, o1, o2, o3, sum⟩ := centre h10 hd S1 S2 pU pV
  have cok : ∀ t, ∃ r, Valid (fun s : S => (s : Cl n)) (t, r) := fun t => by obtain ⟨j, hj, _⟩ := S1.dom1 t; exact ⟨_, hj.2.2.1⟩
  have rok : ∀ r, ∃ t, Valid (fun s : S => (s : Cl n)) (t, r) := fun r => by obtain ⟨j, hj, _⟩ := S2.dom1 r; exact ⟨_, hj.2.2.1⟩
  choose ρ hρ using cok
  choose τ hτ using rok
  have cV : ∀ t r, Valid (fun s : S => (s : Cl n)) (t, r) → ∀ y ∈ VV (S := S) fun a => (1, q (σ a)), (ψ (t, r) o)⁻¹ * ψ (t, r) y = (ψ (t, ρ t) o)⁻¹ * ψ (t, ρ t) y := by
    intro t r h y hy
    have a := PT4.Cap.col_prop S1.fv pV o1 t r (ρ t) h (hρ t) hy
    have b := (o3 _ _ (hρ t)).ne'
    have c := (o3 _ _ h).ne'
    field_simp; linarith
  have cU : ∀ t r, Valid (fun s : S => (s : Cl n)) (t, r) → ∀ y ∈ UU (S := S) fun a => (1, q (σ a)), (ψ (t, r) o)⁻¹ * ψ (t, r) y = (ψ (τ r, r) o)⁻¹ * ψ (τ r, r) y := by
    intro t r h y hy
    have a : ψ (t, r) y * ψ (τ r, r) o = ψ (τ r, r) y * ψ (t, r) o :=
      PT4.Cap.col_prop (F := fun r t => ψ (t, r)) (ok := fun r t => Valid (fun s : S => (s : Cl n)) (t, r)) S2.fv pU o2 r t (τ r) h (hτ r) hy
    have b := (o3 _ _ (hτ r)).ne'
    have c := (o3 _ _ h).ne'
    field_simp; linarith
  have o0 : o ≠ 0 := by
    rintro rfl
    have := o3 0 (ρ 0) (hρ 0)
    rw [map_zero] at this
    exact lt_irrefl _ this
  have top : VV (S := S) (fun a => (1, q (σ a))) ⊔ UU (S := S) (fun a => (1, q (σ a))) = ⊤ := by
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy, z, hz, e⟩ := sum x
    rw [e]
    exact Submodule.add_mem_sup hy hz
  have dV : finrank ℝ (VV (S := S) fun a => (1, q (σ a))) = 3 := dim3 h10 S1 pV
  have dU : finrank ℝ (UU (S := S) fun a => (1, q (σ a))) = 3 := dim3 h10 S2 pU
  refine ⟨fun s => (ψ s o)⁻¹ • ψ s, o, fun t => ((ψ (t, ρ t) o)⁻¹ • ψ (t, ρ t)) ∘ₗ Submodule.subtype _, fun r => ((ψ (τ r, r) o)⁻¹ • ψ (τ r, r)) ∘ₗ Submodule.subtype _, ?_,
    ⟨o1, o2, fun t => inv_mul_cancel₀ (o3 _ _ (hρ t)).ne', fun r => inv_mul_cancel₀ (o3 _ _ (hτ r)).ne', fun t r h => ?_, fun t r h => ?_⟩, dV, dU, ?_, top⟩
  · refine (cellForms_iff h7 _ _).2 fun s hs a => ?_
    have p : 0 < (ψ s o)⁻¹ := inv_pos.2 (o3 s.1 s.2 hs)
    obtain ⟨h1, h2⟩ := H s hs a
    exact ⟨mul_nonneg p.le h1, by rw [← h2]; exact mul_eq_zero.trans (or_iff_right p.ne')⟩
  · ext y
    exact cV t r ((open_iff h7 _).1 h) y y.2
  · ext y
    exact cU t r ((open_iff h7 _).1 h) y y.2
  · symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]
      exact ⟨o1, o2⟩
    · have := Submodule.finrank_sup_add_finrank_inf_eq (VV (S := S) fun a => (1, q (σ a))) (UU (S := S) fun a => (1, q (σ a)))
      rw [top, finrank_top, dV, dU, hd] at this
      rw [finrank_span_singleton o0]
      omega

end

end PT4.PapForm

#print axioms PT4.PapForm.lemma_4_2

#print axioms PT4.PapForm.lemma_5_1
