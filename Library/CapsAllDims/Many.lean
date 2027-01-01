/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.Few
public import Library.CapsAllDims.Box

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. k >= 1 is the number of planes. A cell is a k-tuple t of residues modulo n, and TT_t(y,h) = h - sum_l d(t_l).y_l is its form on Sp(k) = (R^2)^k x R, where d(s) is the unit vector with the angle 2*pi*s/n. Bx(q,c) is the box of the cells c + a with integers |a_i| < 150kq. InBx(q,c,w) says that w is a cap in this box: TT_c(w) = -1, the height is positive, TT_t(w) <= 0 only for cells of the box, and w is determined up to a factor by its zero cells. A family of offsets e gives an integer e(l,b,i) for each place l < k, each sign b and each coordinate i < k; it is small if all |e(l,b,i)| <= q. The 2k cells pc(q,c,e,l,b) are c + (plus or minus 100kq in the coordinate l) + e(l,b,.).

off_inj. If u + (b + x) = u + (b + y) modulo n, then n divides x - y. As |x - y| <= 2q < n, x = y.
small_n. 2q < 6300*q <= 6300*k^2*q <= n.
mem_I, card_I, mem_offs, card_offs. I(q) is the set of the integers from -q to q; it has 2q + 1 members. The set offs(k,q) of all small families of offsets is a product of k*2*k copies of I(q), so it has (2q+1)^(2k*k) members.
pc_box. The offset vector of the cell pc(q,c,e,l,b) has the entries e(l,b,i), plus or minus 100kq added for i = l. So each entry has absolute value at most 100kq + q < 150kq.
pc_inj. The coordinates of the cells determine the offsets by off_inj, since 2q < n.

many_even. For each small family e there is a cap w = f(e) in the box whose zero cells contain the 2k cells of e, which is determined up to a factor by these 2k zeros, and for which all the numbers d(t_i).w_i are positive for t in the box (box_even). Let W be the set of all the caps f(e) for small e. We bound the number of the families e that give one cap w0 = f(e0). By few_even there is a set D of at most Cst(1,k) residues that contains all coordinates of all cells t of the box with TT_t(w0) = 0; this uses that n is a prime number larger than (2k+1)!. If f(e) = w0, the 2k cells of e are such cells, by pc_box and the choice of f(e). So all their coordinates are in D. By pc_inj the 2k cells determine e. Hence at most (|D|^k)^(2k) <= Cr(1,k,2k) families give w0. So (2q+1)^(2k*k) = |offs(k,q)| <= Cr(1,k,2k)*|W|.

=== STATEMENTS
* off_inj : Let n, q be natural numbers with 2q < n, u a residue modulo n, and b, x, y integers with |x| <= q and |y| <= q. If u + (b + x) = u + (b + y) modulo n, then x = y.
  Reader verdict: FAITHFUL
* small_n : If k >= 1, q >= 1 and 6300 k^2 q <= n, then 2q < n.
  Reader verdict: FAITHFUL
* mem_I : For a natural number q and an integer x: x is in I(q), the interval of the integers from -q to q, if and only if |x| <= q.
  Reader verdict: FAITHFUL
* card_I : The set I(q) of the integers from -q to q has 2q + 1 elements.
  Reader verdict: FAITHFUL
* mem_offs : A family e of integers e(l,b,i) (l and i in {0..k-1}, b a Boolean value) is in the finite set offs(k,q) if and only if |e(l,b,i)| <= q for all l, b, i.
  Reader verdict: FAITHFUL
* card_offs : The set offs(k,q) has (2q + 1)^(2 k k) elements.
  Reader verdict: FAITHFUL
* pc_box : Let k >= 1, q >= 1, let c be a k-tuple of residues modulo n, and let e be a family of offsets with all |e(l,b,i)| <= q. Then for every l and b the cell pc(q,c,e,l,b), with the coordinates c_i + e(l,b,i) for i different from l and c_l + 100kq + e(l,b,l) (b true) or c_l - 100kq + e(l,b,l) (b false), is in the box Bx(q,c): it is c + a for integers a_i with |a_i| < 150 k q.
  Reader verdict: FAITHFUL
* pc_inj : Let 2q < n, let c be a k-tuple of residues modulo n, and let e and e' be two families of offsets, all of absolute value at most q. If pc(q,c,e,l,b) and pc(q,c,e',l,b) have the same coordinates for all l and b, then e = e'.
  Reader verdict: FAITHFUL
* many_even : Let k >= 1, let n be a prime number with n > (2k + 1)!, let q >= 1 with 6300 k^2 q <= n, and let c be a k-tuple of residues modulo n. Then there is a finite set W of vectors of (R^2)^k x R such that (2q + 1)^(2 k k) <= Cr(1,k,2k) |W| and every w in W satisfies InBx(q,c,w): TT_c(w) = -1, the height of w is positive, every cell t with TT_t(w) <= 0 is in the box Bx(q,c), and every vector x with TT_t(x) = 0 for all cells t with TT_t(w) = 0 is a real multiple of w. Here Cr(1,k,2k) = (((5 ((1 + 2k)!)^2)^k)^k)^(2k).
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.Dim
open PT4.Cap

namespace ManyG

/-- two small offsets of one residue are equal -/
theorem off_inj {n q : ℕ} (h2 : 2 * q < n) (u : ZMod n) (b x y : ℤ) (hx : |x| ≤ q) (hy : |y| ≤ q)
    (h : u + ((b + x : ℤ) : ZMod n) = u + ((b + y : ℤ) : ZMod n)) : x = y := by
  have h1 : (n : ℤ) ∣ x - y := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have h3 := add_left_cancel h
    push_cast at h3 ⊢
    linear_combination h3
  have h4 : |x - y| < n := by
    have h3 : |x - y| ≤ |x| + |y| := abs_sub x y
    have h5 : (2 : ℤ) * q < n := by exact_mod_cast h2
    linarith
  have := Int.eq_zero_of_abs_lt_dvd h1 h4
  linarith

theorem small_n {k n q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) (hqn : 6300 * k ^ 2 * q ≤ n) : 2 * q < n := by
  have h1 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ hk
  have h2 : 6300 * 1 * q ≤ 6300 * k ^ 2 * q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
  omega

/-- the integer offsets from -q to q -/
def I (q : ℕ) : Finset ℤ := Finset.Icc (-(q : ℤ)) q
theorem mem_I (q : ℕ) (x : ℤ) : x ∈ I q ↔ |x| ≤ q := by rw [I, Finset.mem_Icc, abs_le]
theorem card_I (q : ℕ) : (I q).card = 2 * q + 1 := by
  rw [I, Int.card_Icc]
  omega

/-- the families of offsets of the 2k cells -/
def offs (k q : ℕ) : Finset (Of k) := Fintype.piFinset fun _ => Fintype.piFinset fun _ => Fintype.piFinset fun _ => I q
theorem mem_offs {k q : ℕ} (e : Of k) : e ∈ offs k q ↔ Small q e := by
  simp only [offs, Fintype.mem_piFinset, mem_I, Small]
theorem card_offs (k q : ℕ) : (offs k q).card = (2 * q + 1) ^ (2 * k * k) := by
  simp only [offs, Fintype.card_piFinset, Finset.prod_const, card_I, Finset.card_univ, Fintype.card_fin, Fintype.card_bool]
  rw [← pow_mul, ← pow_mul]
  congr 1
  ring

/-- the 2k cells are in the box -/
theorem pc_box {k n q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) (c : Ce k n) (e : Of k) (he : Small q e) (l : Fin k) (b : Bool) : Bx q c (pc q c e l b) := by
  refine ⟨fun i => (if i = l then (if b then 100 * (k : ℤ) * q else -(100 * (k : ℤ) * q)) else 0) + e l b i, fun i => ?_, fun i => rfl⟩
  have h1 : (1 : ℤ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℤ) ≤ q := by exact_mod_cast hq
  have h3 : (q : ℤ) ≤ k * q := by nlinarith
  have h4 := abs_le.mp (he l b i)
  have h5 : 100 * (k : ℤ) * q = 100 * (k * q) := by ring
  have h6 : 150 * (k : ℤ) * q = 150 * (k * q) := by ring
  beta_reduce
  rw [h5, h6, abs_lt]
  split_ifs <;> constructor <;> linarith

/-- the cells determine the offsets -/
theorem pc_inj {k n q : ℕ} (h2 : 2 * q < n) (c : Ce k n) (e e' : Of k) (he : Small q e) (he' : Small q e') (h : ∀ l b i, pc q c e l b i = pc q c e' l b i) :
    e = e' := by
  funext l b i
  exact off_inj h2 _ _ _ _ (he l b i) (he' l b i) (h l b i)

end ManyG

open ManyG

variable {k n : ℕ}

/-- (C3) module PT4DimMany. Text, Lemma 6, from (C1), (C2). -/
theorem many_even [Fact n.Prime] (hk : 1 ≤ k) (hn : (2 * k + 1).factorial < n) (q : ℕ) (hq : 1 ≤ q) (hqn : 6300 * k ^ 2 * q ≤ n) (c : Ce k n) :
    ∃ W : Finset (Sp k), (2 * q + 1) ^ (2 * k * k) ≤ Cr 1 k (2 * k) * W.card ∧ ∀ w ∈ W, InBx q c w := by
  classical
  have : NeZero n := ⟨(Fact.out : n.Prime).ne_zero⟩
  have ex : ∀ e : Of k, ∃ w : Sp k, Small q e → InBx q c w ∧ (∀ l b, TT (pc q c e l b) w = 0) ∧
      (∀ x : Sp k, (∀ l b, TT (pc q c e l b) x = 0) → ∃ r : ℝ, x = r • w) ∧ ∀ t : Ce k n, Bx q c t → ∀ i, 0 < dt (t i) (w.1 i) := by
    intro e
    by_cases he : Small q e
    · obtain ⟨w, h1, h2, h3, h4, _⟩ := box_even (n := n) hk q hq hqn c e he
      exact ⟨w, fun _ => ⟨h1, h2, h3, h4⟩⟩
    · exact ⟨0, fun h => absurd h he⟩
  choose f hf using ex
  let ε : Fin (2 * k) ≃ Fin k × Bool := Fintype.equivOfCardEq (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool, mul_comm])
  refine ⟨(offs k q).image f, ?_, fun w hw => ?_⟩
  · rw [← card_offs]
    refine Finset.card_le_mul_card_image (f := f) (offs k q) _ fun w hw => ?_
    obtain ⟨e0, he0, rfl⟩ := Finset.mem_image.1 hw
    obtain ⟨_, z, ker, pos⟩ := hf e0 ((mem_offs e0).1 he0)
    obtain ⟨D, hD, hD'⟩ := few_even hn (f e0) (Bx q c) pos (fun a => pc q c e0 (ε a).1 (ε a).2) (fun a => z _ _) fun x hx => ker x fun l b => by
      have h := hx (ε.symm (l, b))
      simpa using h
    calc ((offs k q).filter fun e => f e = f e0).card ≤ (Fintype.piFinset fun _ : Fin k × Bool => Fintype.piFinset fun _ : Fin k => D).card := by
          refine Finset.card_le_card_of_injOn (fun e a => pc q c e a.1 a.2) (fun e he => ?_) (fun e he e' he' h => ?_)
          · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 he
            have h3 := (mem_offs e).1 h1
            refine Fintype.mem_piFinset.2 fun a => Fintype.mem_piFinset.2 fun i => hD' _ (pc_box hk hq c e h3 _ _) ?_ i
            rw [← h2]
            exact (hf e h3).2.1 _ _
          · refine pc_inj (small_n hk hq hqn) c e e' ((mem_offs e).1 (Finset.mem_filter.1 he).1) ((mem_offs e').1 (Finset.mem_filter.1 he').1) fun l b i => ?_
            exact congrFun (congrFun h (l, b)) i
      _ = (D.card ^ k) ^ (2 * k) := by
          simp only [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
          rw [mul_comm k 2]
      _ ≤ Cr 1 k (2 * k) := Nat.pow_le_pow_left (Nat.pow_le_pow_left hD k) _
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.1 hw
    exact (hf e ((mem_offs e).1 he)).1

end PT4.Dim

#print axioms PT4.Dim.many_even
