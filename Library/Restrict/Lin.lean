/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Restriction.Defs
public import Library.Restrict.Core

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
The words: d = dimension, V = vertices, facets = maximal proper faces; the entry (i,Z) is 0 if the vertex i is on the facet Z, and > 0 if not.

(5) [Lin: flag, tri; Main: exists_chart, chart_face] Let K be a face of rank r + 1. A flag of faces of K gives vertices j_0, .., j_r in K and facets Z_0, .., Z_r with j_l on Z_k for l < k, j_k not on Z_k. So for every M as in (2) the forms sum_Z phi_Z, phi_(Z_1), .., phi_(Z_r) have a triangular table on x(j_0), .., x(j_r) and are coordinates on the span of K. sum_Z phi_Z is > 0 at each x i. So i -> (M(i,Z_k) / sum_Z M(i,Z))_(k = 1..r) is a polytope of dimension r whose faces are those of v inside K. For K = V it is a realization w(M) of v, and M is a slack matrix of w(M); if M is over L then w(M) is over L.
(8) [Lin: potential, forest_const; Slack: slack_unique, exists_expo, nrm] Let T be a spanning forest of the graph on vertices and facets with an edge for each entry that is not 0. There are monomials in the entries (exponents in Z, found along T) such that scaling the rows and columns by them gives 1 on T. Two slack matrices of w differ by factors of rows and columns; if both are 1 on T then the product of the two factors is 1 along T, so at all places of the graph: they are equal. No assumption that the graph is connected.

In this file: `flag` and `tri` of step (5), `potential` and `forest_const` of step (8), and elementary facts on regular functions, basic sets, and minors (rank at most r if and only if all minors of size r + 1 are 0: r + 1 independent rows have r + 1 independent columns).

=== STATEMENTS
* tri : n vectors and n forms with a triangular table in a space of dimension n: the vectors are a basis and the forms separate points.
* flag : In a face of rank r there are r vertices and r members of a cutting family of faces with a triangular zero pattern. `SpanForest T G`: T is a subgraph of G without cycles, and the same pairs of nodes are joined by a path;
* exists_forest : Each graph has one.
* potential : On a forest with finitely many nodes each antisymmetric function on the edges is a difference of values at the nodes.
* forest_const : a function that is constant along the edges of a spanning forest is constant along the edges of the graph. Regular functions over Q are closed under products, inverses without zeros and integer powers without zeros; they are continuous (`reg_continuous`) and have values in L at points over L (`reg_field`). A finite intersection of basic sets is a basic set.
* rank_le_iff : a real matrix has rank at most r if and only if all minors of size r+1 are 0.
* reg_field : The values at points over L are in L
-/

/-! # Restrict: lin

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module MvPolynomial

namespace PT4.GConv

/-! ## 1. Triangular systems -/
/-- n vectors and n forms with a triangular table, in a space of dimension n: the vectors span, and the forms separate the vectors -/
theorem tri {U : Type} [AddCommGroup U] [Module ℝ U] [FiniteDimensional ℝ U] {n : ℕ} (hn : finrank ℝ U = n) (u : Fin n → U) (g : Fin n → Dual ℝ U)
    (h0 : ∀ k l, l < k → g k (u l) = 0) (h1 : ∀ k, g k (u k) ≠ 0) :
    LinearIndependent ℝ u ∧ Submodule.span ℝ (Set.range u) = ⊤ ∧ ∀ y, (∀ k, g k y = 0) → y = 0 := by
  classical
  let M : Matrix (Fin n) (Fin n) ℝ := fun k l => g k (u l)
  have hM : M.det ≠ 0 := by
    rw [Matrix.det_of_isUpperTriangular (M := M) (fun k l h => h0 k l h)]
    exact Finset.prod_ne_zero_iff.2 fun k _ => h1 k
  have key : ∀ c : Fin n → ℝ, (∀ k, g k (∑ l, c l • u l) = 0) → c = 0 := fun c hc => by
    apply Matrix.eq_zero_of_mulVec_eq_zero hM
    funext k
    have := hc k
    rw [map_sum] at this
    simp only [map_smul, smul_eq_mul] at this
    show ∑ l, M k l * c l = 0
    rw [← this]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have li : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    exact congrFun (key c fun k => by rw [hc, map_zero])
  have sp : Submodule.span ℝ (Set.range u) = ⊤ := li.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hn])
  refine ⟨li, sp, fun y hy => ?_⟩
  have : y ∈ Submodule.span ℝ (Set.range u) := by rw [sp]; trivial
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 this
  rw [key c hy]; simp

/-! ## 2. Flags -/
/-- in each face K a flag gives rank K vertices and as many members of the family with a triangular zero pattern -/
theorem flag {V F E : Type} [Finite V] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {p : V → E} {Zf : F → Set V}
    (hs : ∀ G, Vf p G → ∀ j, j ∉ G → ∃ z, G ⊆ Zf z ∧ j ∉ Zf z) (h0 : Vf p ∅) {K : Set V} (hK : Vf p K) :
    ∃ (j : Fin (rk p K) → V) (z : Fin (rk p K) → F), (∀ k, j k ∈ K) ∧ (∀ k l, l < k → j l ∈ Zf (z k)) ∧ ∀ k, j k ∉ Zf (z k) := by
  suffices H : ∀ n ≤ rk p K, ∃ G, Vf p G ∧ G ⊆ K ∧ rk p G = n ∧ ∃ (j : Fin n → V) (z : Fin n → F), (∀ k, j k ∈ G) ∧ (∀ k l, l < k → j l ∈ Zf (z k)) ∧ ∀ k, j k ∉ Zf (z k) by
    obtain ⟨G, -, h1, -, j, z, a, b, c⟩ := H _ le_rfl
    exact ⟨j, z, fun k => h1 (a k), b, c⟩
  intro n
  induction n with
  | zero => exact fun _ => ⟨∅, h0, Set.empty_subset _, rk_empty p, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩
  | succ n ih =>
    intro hn
    obtain ⟨G, hG, h1, h2, j, z, a, b, c⟩ := ih (by omega)
    have hs' : G ⊂ K := lt_of_le_of_ne h1 fun q => by rw [q] at h2; omega
    obtain ⟨H, hH, g1, g2, g3⟩ := cover hG _ K rfl hK hs'
    obtain ⟨i, hi, hiG⟩ := Set.exists_of_ssubset g1
    obtain ⟨y, hy, hiy⟩ := hs G hG i hiG
    refine ⟨H, hH, g2, by omega, Fin.snoc j i, Fin.snoc z y, fun k => ?_, fun k l hl => ?_, fun k => ?_⟩
    · refine Fin.lastCases ?_ (fun k => ?_) k
      · simpa using hi
      · simpa using g1.1 (a k)
    · have hl' : l ≠ Fin.last n := fun q => by rw [q] at hl; exact absurd (Fin.le_last k) (not_le.2 hl)
      obtain ⟨l, rfl⟩ := Fin.exists_castSucc_eq.2 hl'
      revert hl
      refine Fin.lastCases ?_ (fun k => ?_) k
      · intro _; simpa using hy (a l)
      · intro hl; simpa using b k l (by simpa using hl)
    · refine Fin.lastCases ?_ (fun k => ?_) k
      · simpa using hiy
      · simpa using c k

/-! ## 3. Spanning forests -/
/-- T is a spanning forest of G -/
def SpanForest {W : Type} (T G : SimpleGraph W) : Prop := T ≤ G ∧ T.IsAcyclic ∧ T.Reachable = G.Reachable

theorem exists_forest {W : Type} (G : SimpleGraph W) : ∃ T, SpanForest T G := by
  obtain ⟨T, h1, h2, h3⟩ := G.exists_isAcyclic_reachable_eq_le
  exact ⟨T, h1, h2, h3⟩

/-- on a forest each antisymmetric function on the edges is a difference of values at the vertices -/
theorem potential {W A : Type} [Finite W] [AddCommGroup A] (c : W → W → A) (hc : ∀ a b, c b a = - c a b) :
    ∀ (n : ℕ) (T : SimpleGraph W), T.edgeSet.ncard = n → T.IsAcyclic → ∃ q : W → A, ∀ a b, T.Adj a b → q b = q a + c a b := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro T hn hT
  by_cases h : ∃ u v, T.Adj u v
  · obtain ⟨u, v, huv⟩ := h
    have hb := (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hT) huv
    rw [SimpleGraph.isBridge_iff] at hb
    set T' := T.deleteEdges {s(u, v)} with hT'
    have hle : T' ≤ T := SimpleGraph.deleteEdges_le _
    have hlt : T'.edgeSet ⊂ T.edgeSet := by
      refine ⟨SimpleGraph.edgeSet_mono hle, fun q => ?_⟩
      have := q ((SimpleGraph.mem_edgeSet T).2 huv)
      rw [hT', SimpleGraph.edgeSet_deleteEdges] at this
      exact this.2 rfl
    obtain ⟨q, hq⟩ := ih T'.edgeSet.ncard (by rw [← hn]; exact Set.ncard_lt_ncard hlt (Set.toFinite _)) T' rfl (hT.anti hle)
    let r := q u + c u v - q v
    refine ⟨fun a => if T'.Reachable v a then q a + r else q a, fun a b hab => ?_⟩
    have hu : ¬ T'.Reachable v u := fun h => hb h.symm
    by_cases e : s(a, b) = s(u, v)
    · rcases Sym2.eq_iff.1 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [SimpleGraph.Reachable.refl, ite_true, hu, ite_false, r]; abel
      · simp only [SimpleGraph.Reachable.refl, ite_true, hu, ite_false, r]; rw [hc]; abel
    · have hab' : T'.Adj a b := by rw [hT', SimpleGraph.deleteEdges_adj]; exact ⟨hab, e⟩
      have : T'.Reachable v a ↔ T'.Reachable v b := ⟨fun h => h.trans hab'.reachable, fun h => h.trans hab'.symm.reachable⟩
      by_cases h : T'.Reachable v b
      · simp only [this.2 h, h, ite_true]; rw [hq a b hab']; abel
      · simp only [h, mt this.1 h, ite_false]; exact hq a b hab'
  · push Not at h
    exact ⟨0, fun a b hab => absurd hab (h a b)⟩

/-- a function that is constant along the edges of a spanning forest is constant along the edges of the graph -/
theorem forest_const {W α : Type} {T G : SimpleGraph W} (h : SpanForest T G) (q : W → α) (hq : ∀ a b, T.Adj a b → q a = q b) {a b : W} (hab : G.Adj a b) : q a = q b := by
  have h1 : T.Reachable a b := by rw [h.2.2]; exact hab.reachable
  have h2 : ∀ {a b : W}, T.Walk a b → q a = q b := fun p => by
    induction p with
    | nil => rfl
    | cons h' _ ih => exact (hq _ _ h').trans ih
  exact h1.elim h2

open PT4.G (Reg Basic)

section reg

variable {X ν : Type} {co : X → ν → ℝ} {f g : X → ℝ}

theorem reg_poly (p : MvPolynomial ν ℚ) : Reg co fun x => aeval (co x) p := ⟨p, 1, fun x => by simp⟩

theorem reg_mul (hf : Reg co f) (hg : Reg co g) : Reg co fun x => f x * g x := by
  obtain ⟨p, q, h⟩ := hf
  obtain ⟨p', q', h'⟩ := hg
  refine ⟨p * p', q * q', fun x => ⟨?_, ?_⟩⟩
  · rw [map_mul]; exact mul_ne_zero (h x).1 (h' x).1
  · show f x * g x = _
    rw [(h x).2, (h' x).2, map_mul, map_mul, div_mul_div_comm]

theorem reg_inv (hf : Reg co f) (h0 : ∀ x, f x ≠ 0) : Reg co fun x => (f x)⁻¹ := by
  obtain ⟨p, q, h⟩ := hf
  refine ⟨q, p, fun x => ⟨fun e => h0 x ?_, ?_⟩⟩
  · rw [(h x).2, e, zero_div]
  · show (f x)⁻¹ = _
    rw [(h x).2, inv_div]

theorem reg_pow (hf : Reg co f) (n : ℕ) : Reg co fun x => f x ^ n := by
  induction n with
  | zero => simpa using reg_poly (co := co) 1
  | succ n ih => simpa only [pow_succ] using reg_mul ih hf

theorem reg_zpow (hf : Reg co f) (h0 : ∀ x, f x ≠ 0) (n : ℤ) : Reg co fun x => f x ^ n := by
  cases n with
  | ofNat n => simpa using reg_pow hf n
  | negSucc n => simpa only [zpow_negSucc] using reg_inv (reg_pow hf (n + 1)) fun x => pow_ne_zero _ (h0 x)

theorem reg_prod {κ : Type} (s : Finset κ) (F : κ → X → ℝ) (h : ∀ k, Reg co (F k)) : Reg co fun x => ∏ k ∈ s, F k x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using reg_poly (co := co) 1
  | insert a s ha ih => simpa only [Finset.prod_insert ha] using reg_mul (h a) ih

theorem reg_continuous [TopologicalSpace X] (hco : Continuous co) (hf : Reg co f) : Continuous f := by
  obtain ⟨p, q, h⟩ := hf
  have hp : ∀ p : MvPolynomial ν ℚ, Continuous fun x => aeval (co x) p := fun p => by
    have e : (fun x => aeval (co x) p) = fun x => eval (co x) (map (algebraMap ℚ ℝ) p) := by
      funext x; rw [eval_map, aeval_def]
    rw [e]; exact (MvPolynomial.continuous_eval _).comp hco
  have e : f = fun x => aeval (co x) p / aeval (co x) q := funext fun x => (h x).2
  rw [e]; exact (hp p).div (hp q) fun x => (h x).1

/-- the values at points over L are in L -/
theorem reg_field (hf : Reg co f) (L : Subfield ℝ) {x : X} (hx : ∀ n, co x n ∈ L) : f x ∈ L := by
  obtain ⟨p, q, h⟩ := hf
  have hp : ∀ p : MvPolynomial ν ℚ, aeval (co x) p ∈ L := fun p => by
    induction p using MvPolynomial.induction_on with
    | C a => rw [aeval_C, eq_ratCast]; exact SubfieldClass.ratCast_mem L a
    | add p q h1 h2 => rw [map_add]; exact add_mem h1 h2
    | mul_X p n h1 => rw [map_mul, aeval_X]; exact mul_mem h1 (hx n)
  rw [(h x).2]; exact div_mem (hp p) (hp q)

end reg

theorem basic_eq {ν : Type} (f : MvPolynomial ν ℚ) : Basic {x : ν → ℝ | aeval x f = 0} := ⟨{f}, ∅, by ext x; simp⟩

theorem basic_pos {ν : Type} (f : MvPolynomial ν ℚ) : Basic {x : ν → ℝ | 0 < aeval x f} := ⟨∅, {f}, by ext x; simp⟩

theorem basic_all {ν κ : Type} [Finite κ] {S : κ → Set (ν → ℝ)} (h : ∀ k, Basic (S k)) : Basic {x | ∀ k, x ∈ S k} := by
  classical
  have := Fintype.ofFinite κ
  choose E P h using h
  refine ⟨Finset.univ.biUnion E, Finset.univ.biUnion P, ?_⟩
  ext x
  have : ∀ k, x ∈ S k ↔ (∀ f ∈ E k, aeval x f = 0) ∧ ∀ f ∈ P k, 0 < aeval x f := fun k => by rw [h k]; rfl
  simp only [Set.mem_ofPred_eq, this, Finset.mem_biUnion, Finset.mem_univ, true_and, forall_exists_index]
  exact ⟨fun H => ⟨fun f k hf => (H k).1 f hf, fun f k hf => (H k).2 f hf⟩, fun H k => ⟨fun f hf => H.1 f k hf, fun f hf => H.2 f k hf⟩⟩

theorem basic_and {ν : Type} {S S' : Set (ν → ℝ)} (h : Basic S) (h' : Basic S') : Basic {x | x ∈ S ∧ x ∈ S'} := by
  have := basic_all (S := fun b : Bool => if b then S else S') (fun b => by cases b <;> simpa)
  convert this using 1
  ext x; simp [and_comm]

/-! ## 5. Rank and minors -/
theorem sel {ι E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {n : ℕ} (x : ι → E) (h : n ≤ finrank ℝ (Submodule.span ℝ (Set.range x))) :
    ∃ f : Fin n → ι, LinearIndependent ℝ fun k => x (f k) := by
  obtain ⟨g, g1, -, g3⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range x)
  choose f hf using g1
  refine ⟨fun k => f (Fin.castLE h k), ?_⟩
  have : (fun k : Fin n => x (f (Fin.castLE h k))) = g ∘ Fin.castLE h := funext fun k => hf _
  rw [this]; exact g3.comp _ (Fin.castLE_injective h)

/-- rank at most r = all minors of size r + 1 are 0 -/
theorem rank_le_iff {V F : Type} [Fintype V] [Fintype F] (M : Matrix V F ℝ) (r : ℕ) :
    M.rank ≤ r ↔ ∀ (a : Fin (r + 1) → V) (b : Fin (r + 1) → F), (M.submatrix a b).det = 0 := by
  classical
  constructor
  · intro h a b
    by_contra hd
    -- the r + 1 rows a of M are independent
    have h1 : LinearIndependent ℝ fun k => M.row (a k) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have : c = 0 := by
        apply Matrix.eq_zero_of_vecMul_eq_zero hd
        funext l
        have := congrFun hc (b l)
        simpa [Matrix.vecMul, dotProduct, Finset.sum_apply] using this
      exact congrFun this
    have h2 := finrank_span_eq_card h1
    have h3 : Submodule.span ℝ (Set.range fun k => M.row (a k)) ≤ Submodule.span ℝ (Set.range M.row) :=
      Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨a k, rfl⟩)
    have h4 := Submodule.finrank_mono h3
    rw [Matrix.rank_eq_finrank_span_row] at h
    rw [Fintype.card_fin] at h2
    omega
  · intro h
    by_contra hr
    push Not at hr
    rw [Matrix.rank_eq_finrank_span_row] at hr
    obtain ⟨a, ha⟩ := sel M.row hr
    have h1 : (M.submatrix a id).rank = r + 1 := by
      have : LinearIndependent ℝ (M.submatrix a id).row := ha
      rw [this.rank_matrix, Fintype.card_fin]
    rw [Matrix.rank_eq_finrank_span_cols] at h1
    obtain ⟨b, hb⟩ := sel (M.submatrix a id).col h1.ge
    obtain ⟨c, hc, hc'⟩ := Matrix.exists_mulVec_eq_zero_iff.2 (h a b)
    apply hc
    have := Fintype.linearIndependent_iff.1 hb c (by
      funext k
      have := congrFun hc' k
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at this
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [← this]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _)
    exact funext this

end PT4.GConv
