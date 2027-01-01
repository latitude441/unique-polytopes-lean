/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.Many
public import Library.CapsAllDims.BoxOdd

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. n is prime and k >= 1. A cell is a tuple t in (Z/n)^k. The space consists of the vectors w = ((y,h),a) with y in (R^2)^k and h, a real. TT_t(y,h) = h - sum over i of d(t_i)(y_i), with d(t)(y) = cos(2 pi t/n)*y_1 + sin(2 pi t/n)*y_2. TO_(t,false)(w) = TT_t(y,h) and TO_(t,true)(w) = TT_t(y,h) + a. The box with the centre c and the parameter q consists of the cells c + a with integer tuples a, |a_i| < 150*k*q. A vector w is a general cap in this box (InBxO) if TT_c(y,h) = -1, 2h + a > 0, a > 0, every pair (t, sign) with TO_(t,sign)(w) <= 0 has t in the box, and every vector that is 0 at all TO_(t,sign) with TO_(t,sign)(w) = 0 is a multiple of w.
An offset system consists of integers e(l,b,i) for l, i = 1, ..., k and a sign b, and of integers e'(i), all of absolute value at most q. There are (2q+1)^(2k*k)*(2q+1)^k = (2q+1)^((2k+1)k) of them (card_offs, card_off1). To an offset system belong 2k+1 cells: the cells c +- 100kq*(unit vector of l) + e(l,b,.) with the sign false, for the 2k pairs (l,b), and the cell c + e' with the sign true.

These cells are in the box (pc_box, last_box): for the last cell |e'(i)| <= q < 150kq.

many_odd. By box_odd (Library.CapsAllDims.BoxOdd), every offset system e has a vector f(e) with these properties: f(e) is a general cap in the box; it is 0 at the 2k+1 cells of e; every vector that is 0 at these 2k+1 cells is a multiple of f(e); and d(t_i)(f(e)_i) > 0 for every cell t of the box and every i. Let W be the set of all values f(e).
We bound the number of the offset systems with one given value f(e0). By few_odd (Library.CapsAllDims.Few), applied to f(e0) and its 2k+1 cells, there is a set D of at most Cst(2,k) residues such that every coordinate of every cell of the box on which f(e0) is 0 is in D. If f(e) = f(e0), then all 2k+1 cells of e are such cells. So e gives a function from the 2k+1 places to D^k. This function determines e: the cells determine the integer offsets, since these have absolute value at most q and 2q < n (small_n, pc_inj, off_inj). So at most (|D|^k)^(2k+1) <= (Cst(2,k)^k)^(2k+1) = Cr(2,k,2k+1) offset systems have the value f(e0). Hence (2q+1)^((2k+1)k) <= Cr(2,k,2k+1)*|W|.

=== STATEMENTS
* many_odd : Let n be prime, k >= 1 with (2k+2)! < n, q >= 1 with 6300*k^2*q <= n, and let c be a cell in (Z/n)^k. Then there is a finite set W of vectors w = ((y,h),a) in ((R^2)^k x R) x R with (2q+1)^((2k+1)k) <= Cr*|W|, where Cr = (Cst^k)^(2k+1) and Cst = (5*((2+2k)!)^2)^k, such that every w in W is a general cap for odd dimension with the centre c in the box of q: TT_c(y,h) = -1; 2h + a > 0; a > 0; for every cell t and sign b with TO_(t,b)(w) <= 0 there are integers a_i with |a_i| < 150*k*q and t_i = c_i + a_i modulo n for all i; and every x such that TO_(t,b)(x) = 0 for all (t,b) with TO_(t,b)(w) = 0 is a real multiple of w. The value -1 is taken for the sign false.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.Dim
open PT4.Cap

namespace ManyG

/-- the offsets of one cell -/
def off1 (k q : ℕ) : Finset (Fin k → ℤ) := Fintype.piFinset fun _ => I q
theorem mem_off1 {k q : ℕ} (e : Fin k → ℤ) : e ∈ off1 k q ↔ ∀ i, |e i| ≤ q := by simp only [off1, Fintype.mem_piFinset, mem_I]
theorem card_off1 (k q : ℕ) : (off1 k q).card = (2 * q + 1) ^ k := by
  simp only [off1, Fintype.card_piFinset, Finset.prod_const, card_I, Finset.card_univ, Fintype.card_fin]

/-- the 2k + 1 cells: the last cell with the sign -, the 2k cells of Lemma 4 with the sign + -/
def pO {k n : ℕ} (q : ℕ) (c : Ce k n) (e : Of k × (Fin k → ℤ)) : Option (Fin k × Bool) → Ce k n × Bool
  | none => (fun i => c i + (e.2 i : ZMod n), true)
  | some a => (pc q c e.1 a.1 a.2, false)

theorem last_box {k n q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) (c : Ce k n) (e : Fin k → ℤ) (he : ∀ i, |e i| ≤ q) : Bx q c fun i => c i + (e i : ZMod n) := by
  refine ⟨e, fun i => (he i).trans_lt ?_, fun i => rfl⟩
  have h1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℤ) ≤ q := by exact_mod_cast hq
  nlinarith

theorem pO_box {k n q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) (c : Ce k n) (e : Of k × (Fin k → ℤ)) (he : Small q e.1) (he' : ∀ i, |e.2 i| ≤ q) (o : Option (Fin k × Bool)) :
    Bx q c (pO q c e o).1 := by
  rcases o with _ | a
  · exact last_box hk hq c e.2 he'
  · exact pc_box hk hq c e.1 he a.1 a.2

end ManyG

open ManyG

variable {k n : ℕ}

/-- (C3') module PT4DimManyO, from (C1'), (C2'). -/
theorem many_odd [Fact n.Prime] (hk : 1 ≤ k) (hn : (2 * k + 2).factorial < n) (q : ℕ) (hq : 1 ≤ q) (hqn : 6300 * k ^ 2 * q ≤ n) (c : Ce k n) :
    ∃ W : Finset (Sp k × ℝ), (2 * q + 1) ^ ((2 * k + 1) * k) ≤ Cr 2 k (2 * k + 1) * W.card ∧ ∀ w ∈ W, InBxO q c w := by
  classical
  have : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  have ex : ∀ e : Of k × (Fin k → ℤ), ∃ w : Sp k × ℝ, Small q e.1 → (∀ i, |e.2 i| ≤ q) → InBxO q c w ∧ (∀ o, TO (pO q c e o) w = 0) ∧
      (∀ x : Sp k × ℝ, (∀ o, TO (pO q c e o) x = 0) → ∃ r : ℝ, x = r • w) ∧ ∀ t : Ce k n, Bx q c t → ∀ i, 0 < dt (t i) (w.1.1 i) := by
    intro e
    by_cases he : Small q e.1 ∧ ∀ i, |e.2 i| ≤ q
    · obtain ⟨w, h1, h2, h3, h4, h5⟩ := box_odd (n := n) hk q hq hqn c e.1 he.1 e.2 he.2
      refine ⟨w, fun _ _ => ⟨h1, ?_, fun x hx => h4 x (fun l b => hx (some (l, b))) (hx none), h5⟩⟩
      rintro (_ | a)
      · exact h3
      · exact h2 a.1 a.2
    · exact ⟨0, fun h h' => absurd ⟨h, h'⟩ he⟩
  choose f hf using ex
  let ε : Fin (2 * k + 1) ≃ Option (Fin k × Bool) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, mul_comm])
  have hmem : ∀ e : Of k × (Fin k → ℤ), e ∈ offs k q ×ˢ off1 k q ↔ Small q e.1 ∧ ∀ i, |e.2 i| ≤ q := by
    intro e
    rw [Finset.mem_product, mem_offs, mem_off1]
  have hcard : (offs k q ×ˢ off1 k q).card = (2 * q + 1) ^ ((2 * k + 1) * k) := by
    rw [Finset.card_product, card_offs, card_off1, ← pow_add]
    congr 1
    ring
  refine ⟨(offs k q ×ˢ off1 k q).image f, ?_, fun w hw => ?_⟩
  · rw [← hcard]
    refine Finset.card_le_mul_card_image (f := f) (offs k q ×ˢ off1 k q) _ fun w hw => ?_
    obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨_, z, ker, pos⟩ := hf e0 ((hmem e0).1 he0).1 ((hmem e0).1 he0).2
    obtain ⟨D, hD, hD'⟩ := few_odd hn (f e0) (Bx q c) pos (fun a => pO q c e0 (ε a)) (fun a => z _) fun x hx => ker x fun o => by
      have h := hx (ε.symm o)
      simpa using h
    calc ((offs k q ×ˢ off1 k q).filter fun e => f e = f e0).card
        ≤ (Fintype.piFinset fun _ : Option (Fin k × Bool) => Fintype.piFinset fun _ : Fin k => D).card := by
          refine Finset.card_le_card_of_injOn (fun e o => (pO q c e o).1) (fun e he => ?_) (fun e he e' he' h => ?_)
          · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
            have h3 := (hmem e).1 h1
            refine Fintype.mem_piFinset.2 fun o => Fintype.mem_piFinset.2 fun i => hD' _ (pO_box hk hq c e h3.1 h3.2 o) ?_ i
            rw [← h2]
            exact (hf e h3.1 h3.2).2.1 o
          · have s1 := (hmem e).1 (Finset.mem_filter.1 he).1
            have s2 := (hmem e').1 (Finset.mem_filter.1 he').1
            have hsn := small_n hk hq hqn
            refine Prod.ext (pc_inj hsn c e.1 e'.1 s1.1 s2.1 fun l b i => congrFun (congrFun h (some (l, b))) i) (funext fun i => ?_)
            have h4 : c i + (e.2 i : ZMod n) = c i + (e'.2 i : ZMod n) := congrFun (congrFun h none) i
            exact off_inj hsn (c i) 0 _ _ (s1.2 i) (s2.2 i) (by simpa using h4)
      _ = (D.card ^ k) ^ (2 * k + 1) := by
          simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
          rw [mul_comm k 2]
      _ ≤ Cr 2 k (2 * k + 1) := Nat.pow_le_pow_left (Nat.pow_le_pow_left hD k) _
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hw
    exact (hf e ((hmem e).1 he).1 ((hmem e).1 he).2).1

end PT4.Dim

#print axioms PT4.Dim.many_odd
