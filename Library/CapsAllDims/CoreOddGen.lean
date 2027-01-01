/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.CoreGen

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. Let k = m + 1 with m >= 1; the dimension is d = 2k + 1. Sp k = (R^2)^k x R, and the vectors live in Sp k x R, a space of dimension 2k + 2 = d + 1. A cell is t in (Z/n)^k. The form of a signed cell is TO_(t,+)(x, r) = TT_t(x) and TO_(t,-)(x, r) = TT_t(x) + r. The two apexes are (0, 1) and (ctrS, -1), with ctrS = (0, 1) in Sp k. The forced vectors of the even dimension 2k are used with the last coordinate 0. The box Bx q c consists of the cells c + a with integers |a_i| < 150 k q. A vector w is a general cap in the box with centre c (InBxO q c w) if TT_c(w.1) = -1, 2 (height of w.1) + w.2 > 0, w.2 > 0, every signed cell with a value <= 0 at w has its cell in the box, and w is determined up to a factor by the signed cells at which it is 0. AdmO is the list of conditions for an admissible family of general caps: the positive height, a cell with a negative value, no signed cell is negative at two caps, the cells with a negative value are in the free region Fr, each cap is determined up to a factor by the valid signed cells at which it is 0, and there are two linking caps with independent components in plane 0.
HPoly and HPU are the homogeneous forms of 'the vectors are the vertices of a polytope' and 'the polytope is projectively unique'. CoreP(k, D, B, a, f, C, d) says: for each prime n >= 200 with (D + 1)! < n and all q >= 1, M, S, K with 6300 k^2 q <= n, C S <= (2q + 1)^(D k), M + 2 <= (floor(floor(n/16) / (300 k q)))^k and K (B n + a + M S)^f <= S^M there are K projectively unique d-polytopes with B n + a + M vertices each, pairwise not combinatorially equivalent.

frame_odd. Let G1, G2 be linear maps on Sp k x R, G2 injective. Suppose that G1 = C_q G2 at three vertices (0, 1, 2) of each polygon and G1 = D_b G2 at the two apexes. On Sp k x 0 the lemma frame_even gives G1 = C G2 with C = C_(0,0). The apexes are e = (0, 1) and (ctrS, 0) - e. So G1(e) = D_+ G2(e) and C G2(ctrS, 0) - D_+ G2(e) = D_- (G2(ctrS, 0) - G2(e)). As G2 is injective, (C - D_-) (ctrS, 0) + (D_- - D_+) e = 0. So D_- = C and D_+ = D_-. Every vector is (x, 0) + r e, so G1 = C G2 everywhere.

adm_odd. Let the boxes with the centres c_i be in the free region and pairwise disjoint, and let w_i be a general cap in the box c_i. A signed cell with TO(w_i) = 0 is in the box i. So it is in the free region, thus in no hole of a forced cap, and it is >= 0 at every w_j: if it were negative at w_j, it would be in the box j too, so j = i, which contradicts the value 0. So the cells at which w_i is 0 are valid. Now the conditions of AdmO follow: the height and the determination by the zero cells from InBxO, the negative cell is c_i with the sign + (value -1), and the disjointness of the boxes gives the third condition. Two caps a and b for which each sign alone determines the cap on its zero cells are linking caps, and their components in plane 0 are independent by assumption.

core_odd_of. The four hypotheses H7, H3, H4, H5 are statements that other modules prove. Let n, q, M, S, K satisfy the conditions of CoreP. n is prime and at least 200, so it is odd and 3 is invertible.
Take M + 2 pairwise disjoint boxes in the free region (H4). Name two of them the linking boxes and the other M the free boxes. By H5 each centre c has a linking cap b(c) in its box, with independent plane-0 components for different centres. By H3 the box of each free centre contains a set W_i of caps with (2q+1)^((2k+1) k) <= C |W_i|. Since C S <= (2q+1)^((2k+1) k) and C > 0, W_i has at least S elements; choose S of them, z_i(1), ..., z_i(S).
For a function f from the M free boxes to {1, ..., S} let w_f consist of the two linking caps and z_i(f(i)) in box i. The two linking centres are different, since their boxes are disjoint. By adm_odd the family w_f is admissible, and by H7 the vectors 'apexes, forced vectors, w_f' are the vertices of a projectively unique polytope. The number of the vectors is 2 + (9m + 1) n + 2 + M, because there are (m + 1) n polygon vertices and 8 m n forced caps.
The counting lemma count_core gives K pairwise inequivalent polytopes. It needs: a form for each free box i with the value -1 at all z_i(s) and values >= 0 at all other vectors. This is the form of the centre c_i with the sign +: it is -1 by the normalization; it is 0 and 1 at the apexes; it is >= 0 at the forced vectors because c_i is in the free region (bs_nonneg); it is >= 0 at the caps of the other boxes because c_i is not in these boxes. The counting lemma also needs a frame of 3(m+1) + 2 fixed vectors with the property of frame_odd, and the inequality K (B n + a + M S)^f <= S^M with f = 3(m+1) + 2.

=== STATEMENTS
* core_odd_of : Let m >= 1 and k = m + 1. Assume four statements. (H7) For all n >= 55 with 3 invertible modulo n and every family w of vectors of Sp(k) x R that is admissible for odd dimension (AdmO), the list go(n, w) of the two apexes, the forced vectors (with last coordinate 0) and the w_a satisfies HPoly and HPU (homogeneous form of: the vertices of a polytope, projectively unique). (H3) For every prime n > (2k + 2)!, every q >= 1 with 6300 k^2 q <= n and every cell c in (Z/n)^k there is a finite set W of vectors with (2q + 1)^((2k+1) k) <= Cr(2, k, 2k+1) |W| such that each w in W is a general cap in the box with centre c (InBxO q c w). (H4) For every n >= 200, every q >= 1 and every M <= (floor(floor(n/16) / (300 k q)))^k there are M centres c_i in (Z/n)^k whose boxes (Bx q) are contained in the free region Fr and are pairwise disjoint. (H5) For every odd n >= 64 and every q >= 1 there is a function b from the cells to the vectors such that for each c: b(c) is a general cap in the box with centre c; each x in Sp(k) with TT_t(x) = 0 for all t with TO_(t,+)(b(c)) = 0 is a multiple of the first component of b(c); each x with TT_t(x) = 0 for all t with TO_(t,-)(b(c)) = 0 is a multiple of b(c).1 + b(c).2 ctrS; and for c different from c', r times the plane-0 component of b(c) equals s times the plane-0 component of b(c') only for r = s = 0. Then CoreP(k, 2k+1, 9m+1, 4, 3k+2, Cr(2, k, 2k+1), 2k+1) holds: for each prime n >= 200 with (2k + 2)! < n and all natural numbers q >= 1, M, S, K with 6300 k^2 q <= n, Cr(2, k, 2k+1) S <= (2q+1)^((2k+1) k), M + 2 <= (floor(floor(n/16) / (300 k q)))^k and K ((9m+1) n + 4 + M S)^(3k+2) <= S^M there are K families of (9m+1) n + 4 + M points of R^(2k+1), each of them the list of the vertices of a projectively unique polytope of dimension 2k+1, pairwise not combinatorially equivalent. The theorem is conditional: (H7), (H3), (H4), (H5) are its hypotheses. Cr(g, k, D) = (((5 ((g + 2k)!)^2)^k)^k)^D.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.Dim
open PT4.Cap

namespace CoreG
variable {m n : ℕ}

/-- the frame for odd d: three vertices of each polygon and the two apexes -/
theorem frame_odd (hn : 7 ≤ n) (hm : 1 ≤ m) {W : Type} [AddCommGroup W] [Module ℝ W] (G1 G2 : (Sp (m + 1) × ℝ) →ₗ[ℝ] W) (hB : Function.Injective G2) (C : Fin (m + 1) × Fin 3 → ℝ) (D : Bool → ℝ)
    (h : ∀ q, G1 (pv q.1 ((q.2 : ℕ) : ZMod n), 0) = C q • G2 (pv q.1 ((q.2 : ℕ) : ZMod n), 0)) (h' : ∀ b, G1 (ap (m + 1) b) = D b • G2 (ap (m + 1) b)) : ∀ x, G1 x = C (0, 0) • G2 x := by
  have k1 := frame_even hn hm (G1.comp (LinearMap.inl ℝ (Sp (m + 1)) ℝ)) (G2.comp (LinearMap.inl ℝ (Sp (m + 1)) ℝ)) (hB.comp LinearMap.inl_injective) C h
  have k1' : ∀ x : Sp (m + 1), G1 (x, 0) = C (0, 0) • G2 (x, 0) := k1
  have a1 : G1 ((0 : Sp (m + 1)), (1 : ℝ)) = D false • G2 (0, 1) := h' false
  have a2 : G1 (ctrS (m + 1), (-1 : ℝ)) = D true • G2 (ctrS (m + 1), -1) := h' true
  have e1 : ((ctrS (m + 1), (-1 : ℝ)) : Sp (m + 1) × ℝ) = (ctrS (m + 1), 0) - (0, 1) := by ext <;> simp
  rw [e1, map_sub, map_sub, k1', a1] at a2
  have a3 : G2 ((C (0, 0) - D true) • ((ctrS (m + 1), 0) : Sp (m + 1) × ℝ) + (D true - D false) • ((0, 1) : Sp (m + 1) × ℝ)) = G2 0 := by
    rw [map_add, map_smul, map_smul, map_zero]
    have := sub_eq_zero.2 a2
    rw [← this]; module
  have a4 := hB a3
  have b1 := congrArg (fun z : Sp (m + 1) × ℝ => z.1.2) a4
  have b2 := congrArg (fun z : Sp (m + 1) × ℝ => z.2) a4
  simp [ctrS] at b1 b2
  have b3 : D false = C (0, 0) := by linarith
  rw [b3] at a1
  rintro ⟨x, r⟩
  have e2 : ((x, r) : Sp (m + 1) × ℝ) = (x, 0) + r • (0, 1) := by ext <;> simp
  rw [e2, map_add, map_add, map_smul, map_smul, k1', a1, smul_add, smul_comm]

/-- one cap in each box, two of them linking caps: admissible -/
theorem adm_odd {q : ℕ} {κ : Type} (c : κ → Ce (m + 1) n) (c1 : ∀ i t, Bx q (c i) t → Fr t) (c2 : ∀ i j t, Bx q (c i) t → Bx q (c j) t → i = j)
    (w : κ → Sp (m + 1) × ℝ) (hw : ∀ i, InBxO q (c i) (w i)) (a b : κ)
    (hl : ∀ i, i = a ∨ i = b → (∀ x : Sp (m + 1), (∀ t : Ce (m + 1) n, TO (t, false) (w i) = 0 → TT t x = 0) → ∃ r : ℝ, x = r • (w i).1) ∧
      ∀ x : Sp (m + 1), (∀ t : Ce (m + 1) n, TO (t, true) (w i) = 0 → TT t x = 0) → ∃ r : ℝ, x = r • ((w i).1 + (w i).2 • ctrS (m + 1)))
    (hab : ∀ r s : ℝ, r • (w a).1.1 = s • (w b).1.1 → r = 0 ∧ s = 0) : AdmO n w := by
  have val : ∀ i (s : Ce (m + 1) n × Bool), TO s (w i) = 0 → Vlo w s := by
    intro i s hs
    have b1 := (hw i).box s hs.le
    refine ⟨fr_fvd (c1 i s.1 b1), fun j => ?_⟩
    by_contra hneg
    have hlt := not_le.1 hneg
    have := c2 i j s.1 b1 ((hw j).box s hlt.le)
    subst this
    rw [hs] at hlt
    exact lt_irrefl _ hlt
  have lk : ∀ i, i = a ∨ i = b → Lk n w i := fun i hi =>
    ⟨(hw i).up.ne', fun x h => (hl i hi).1 x fun t ht => h t (val i _ ht) ht, fun x h => (hl i hi).2 x fun t ht => h t (val i _ ht) ht⟩
  exact ⟨fun i => (hw i).ht, fun i => ⟨(c i, false), by rw [TO_false, (hw i).ctr]; norm_num⟩, fun i j s h h' => c2 i j s.1 ((hw i).box s h.le) ((hw j).box s h'.le),
    fun i s h => c1 i s.1 ((hw i).box s h.le), fun i x h => (hw i).ker x fun s hs => h s (val i s hs) hs, a, b, lk a (.inl rfl), lk b (.inr rfl), hab⟩

end CoreG
open CoreG

/-- `core_odd` from the statements of the modules PT4DimOdd, PT4DimManyO, PT4DimPack, PT4DimLink -/
theorem core_odd_of (m : ℕ) (hm : 1 ≤ m)
    (H7 : ∀ {n : ℕ} [NeZero n] {κ : Type}, 55 ≤ n → IsUnit (3 : ZMod n) → ∀ w : κ → Sp (m + 1) × ℝ, AdmO n w → PU6.HPoly (go n w) ∧ PU6.HPU (go n w))
    (H3 : ∀ {n : ℕ} [Fact n.Prime], (2 * (m + 1) + 2).factorial < n → ∀ q : ℕ, 1 ≤ q → 6300 * (m + 1) ^ 2 * q ≤ n → ∀ c : Ce (m + 1) n,
      ∃ W : Finset (Sp (m + 1) × ℝ), (2 * q + 1) ^ ((2 * (m + 1) + 1) * (m + 1)) ≤ Cr 2 (m + 1) (2 * (m + 1) + 1) * W.card ∧ ∀ w ∈ W, InBxO q c w)
    (H4 : ∀ {n : ℕ}, 200 ≤ n → ∀ q M : ℕ, 1 ≤ q → M ≤ (n / 16 / (300 * (m + 1) * q)) ^ (m + 1) →
      ∃ c : Fin M → Ce (m + 1) n, (∀ i t, Bx q (c i) t → Fr t) ∧ ∀ i j t, Bx q (c i) t → Bx q (c j) t → i = j)
    (H5 : ∀ {n : ℕ} [NeZero n], 64 ≤ n → Odd n → ∀ q : ℕ, 1 ≤ q → ∃ b : Ce (m + 1) n → Sp (m + 1) × ℝ, (∀ c, InBxO q c (b c) ∧
      (∀ x : Sp (m + 1), (∀ t : Ce (m + 1) n, TO (t, false) (b c) = 0 → TT t x = 0) → ∃ r : ℝ, x = r • (b c).1) ∧
      ∀ x : Sp (m + 1), (∀ t : Ce (m + 1) n, TO (t, true) (b c) = 0 → TT t x = 0) → ∃ r : ℝ, x = r • ((b c).1 + (b c).2 • ctrS (m + 1))) ∧
      ∀ c c' : Ce (m + 1) n, c ≠ c' → ∀ r s : ℝ, r • (b c).1.1 = s • (b c').1.1 → r = 0 ∧ s = 0) :
    CoreP (m + 1) (2 * (m + 1) + 1) (9 * m + 1) 4 (3 * (m + 1) + 2) (Cr 2 (m + 1) (2 * (m + 1) + 1)) (2 * (m + 1) + 1) := by
  intro n _ hn hf q M S K hq hqn hS hM hK
  have : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  have hodd : Odd n := (Fact.out : n.Prime).odd_of_ne_two (by omega)
  obtain ⟨c0, d1, d2⟩ := H4 hn q (M + 2) hq hM
  obtain ⟨b, hb, hb'⟩ := H5 (n := n) (by omega) hodd q hq
  let e : Bool ⊕ Fin M ≃ Fin (M + 2) := Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, Fintype.card_bool, Fintype.card_fin, add_comm])
  let c : Bool ⊕ Fin M → Ce (m + 1) n := fun i => c0 (e i)
  have c1 : ∀ i t, Bx q (c i) t → Fr t := fun i t h => d1 _ t h
  have c2 : ∀ i j t, Bx q (c i) t → Bx q (c j) t → i = j := fun i j t h h' => e.injective (d2 _ _ t h h')
  choose W hW1 hW2 using fun i : Fin M => H3 hf q hq hqn (c (.inr i))
  have hcard : ∀ i, S ≤ (W i).card := fun i => Nat.le_of_mul_le_mul_left (hS.trans (hW1 i)) (Cr_pos _ _ _)
  choose ζ inj hz using fun i => pick _ (W i) S (hcard i) (hW2 i)
  have self : ∀ i, Bx q (c i) (c i) := fun i => bx_self (by omega) hq _
  have pos : ∀ (i j : Bool ⊕ Fin M) (w : Sp (m + 1) × ℝ), InBxO q (c j) w → j ≠ i → 0 ≤ TO (c i, false) w := by
    intro i j w hw hj
    by_contra hneg
    exact hj (c2 i j _ (self i) (hw.box _ (not_le.1 hneg).le)).symm
  let w : (Fin M → Fin S) → Bool ⊕ Fin M → Sp (m + 1) × ℝ := fun f => Sum.elim (fun β => b (c (.inl β))) fun i => ζ i (f i)
  have hw : ∀ f i, InBxO q (c i) (w f i) := by
    rintro f (β | i)
    · exact (hb _).1
    · exact hz i (f i)
  have hA : ∀ f, AdmO n (w f) := by
    intro f
    refine adm_odd c c1 c2 (w f) (hw f) (.inl false) (.inl true) ?_ (hb' _ _ ?_)
    · rintro i (rfl | rfl)
      · exact (hb _).2
      · exact (hb _).2
    · intro h
      have h1 := self (.inl false)
      have := c2 (.inl false) (.inl true) _ h1 (h ▸ self (.inl true))
      cases this
  let x0 : (Bool ⊕ Bs m n) ⊕ Bool → Sp (m + 1) × ℝ := Sum.elim (Sum.elim (ap (m + 1)) fun a => (bs a, 0)) fun β => b (c (.inl β))
  have hx : ∀ f : Fin M → Fin S, (Sum.elim x0 fun i => ζ i (f i)) = go n (w f) ∘ Equiv.sumAssoc (Bool ⊕ Bs m n) Bool (Fin M) := by
    intro f; funext r
    rcases r with (r | β) | i <;> rfl
  have hfr : finrank ℝ (Sp (m + 1) × ℝ) = 2 * (m + 1) + 1 + 1 := by rw [Module.finrank_prod, CoreG.finrank_Sp, Module.finrank_self]
  refine count_core (Fm := (Fin (m + 1) × Fin 3) ⊕ Bool) hfr x0 M S K ((9 * m + 1) * n + 4) ?_ (by positivity) ζ inj
    (fun i => TO (c (.inr i), false)) (fun i a => by rw [TO_false]; exact (hz i a).ctr) (fun i j a hj => pos _ (.inr j) _ (hz j a) fun h => hj (Sum.inr.inj h)) ?_
    (fun f => ?_) (Sum.elim (fun q => .inl (.inr (.inl (q.1, ((q.2 : ℕ) : ZMod n))))) fun β => .inl (.inl β))
    (fun G1 G2 hG C hC h => ⟨C (.inl (0, 0)), hC _, frame_odd (n := n) (by omega) hm G1 G2 hG (fun q => C (.inl q)) (fun β => C (.inr β)) (fun q => h (.inl q)) fun β => h (.inr β)⟩) ?_
  · rw [Fintype.card_sum, Fintype.card_sum, card_Bs, Fintype.card_bool]; ring
  · rintro i ((β | a) | β)
    · show 0 ≤ TO (c (.inr i), false) (ap (m + 1) β)
      rw [TO_false]
      cases β
      · show 0 ≤ TT (c (.inr i)) 0
        rw [map_zero]
      · show 0 ≤ TT (c (.inr i)) (ctrS (m + 1))
        rw [TT_ctr]; norm_num
    · show 0 ≤ TO (c (.inr i), false) (bs a, 0)
      rw [TO_false]
      exact bs_nonneg (by omega) hm _ (fr_fvd (c1 _ _ (self _))) a
    · exact pos (.inr i) (.inl β) _ (hb _).1 (by simp)
  · rw [hx f]
    have h := H7 (by omega) (unit3 (by omega)) (w f) (hA f)
    exact ⟨PU6.HPoly_equiv _ _ h.1, PU6.HPU_equiv _ _ h.2⟩
  · rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, mul_comm (m + 1) 3]; exact hK

end PT4.Dim

#print axioms PT4.Dim.core_odd_of
