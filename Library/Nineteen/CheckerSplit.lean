/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Nineteen.Checker

@[expose] public section

/-!
Library.Nineteen.CheckerSplit: one evaluation of `check` as several smaller ones.
HAND PROOF. `run` applies `n` interval steps to a state and hands the last state to a function `k`. By induction on `n` this is `k` of the last state
(`run_nat`), and `n₁ + n₂` steps are `n₁` steps followed by `n₂` steps (`run_add`). So a check of a split node follows from the state after its steps and
from the checks of its two branches (`check_split`), and a check of a leaf with a linear certificate follows from the state after its first steps and the
check of a leaf with the other steps (`check_fark`).
FIDELITY. No new notion except `T.eqb`, the equality of two states as a truth value (`T.eqb_ok`), and `st`, one step of `run`. Each part is small enough for
kernels with a bound on the length of one evaluation.
-/

namespace PT4
namespace R19

/-- equality of two states, for the kernel -/
noncomputable def T.eqb (t : T) : T → Bool :=
  @T.rec (fun _ => T → Bool) (fun u => @T.rec (fun _ => Bool) true (fun _ _ _ _ _ _ => false) u)
    (fun a b _ _ iL iR u => @T.rec (fun _ => Bool) false (fun a' b' L' R' _ _ => bc (Nat.beq a a') (bc (Nat.beq b b') (bc (iL L') (iR R') false) false) false) u) t

theorem T.eqb_ok : ∀ {t u : T}, t.eqb u = true → t = u
  | .nil, .nil, _ => rfl
  | .nil, .nd _ _ _ _, h => absurd (show false = true from h) (by simp)
  | .nd _ _ _ _, .nil, h => absurd (show false = true from h) (by simp)
  | .nd a b L R, .nd a' b' L' R', h => by
    change bc (Nat.beq a a') (bc (Nat.beq b b') (bc (L.eqb L') (R.eqb R') false) false) false = true at h
    cases h1 : Nat.beq a a' with
    | false => rw [h1] at h; exact absurd h (by simp)
    | true =>
      cases h2 : Nat.beq b b' with
      | false => rw [h1, h2] at h; exact absurd h (by simp)
      | true =>
        cases h3 : L.eqb L' with
        | false => rw [h1, h2, h3] at h; exact absurd h (by simp)
        | true =>
          rw [h1, h2, h3] at h
          rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, T.eqb_ok h3, T.eqb_ok (show R.eqb R' = true from h)]

theorem T.set1_nat {β : Type} : ∀ (t : T) (p : P) (n : Nat) (k : T → β), t.set1 p n k = k (t.set1 p n id)
  | .nil, _, _, _ => rfl
  | .nd _ _ _ _, .h, _, _ => rfl
  | .nd a b L R, .l p, n, k => by
    show L.set1 p n (fun L => k (.nd a b L R)) = k (L.set1 p n fun L => T.nd a b L R)
    rw [T.set1_nat L p n fun L => k (.nd a b L R), T.set1_nat L p n fun L => T.nd a b L R]
  | .nd a b L R, .r p, n, k => by
    show R.set1 p n (fun R => k (.nd a b L R)) = k (R.set1 p n fun R => T.nd a b L R)
    rw [T.set1_nat R p n fun R => k (.nd a b L R), T.set1_nat R p n fun R => T.nd a b L R]

theorem T.set2_nat {β : Type} : ∀ (t : T) (p : P) (n : Nat) (k : T → β), t.set2 p n k = k (t.set2 p n id)
  | .nil, _, _, _ => rfl
  | .nd _ _ _ _, .h, _, _ => rfl
  | .nd a b L R, .l p, n, k => by
    show L.set2 p n (fun L => k (.nd a b L R)) = k (L.set2 p n fun L => T.nd a b L R)
    rw [T.set2_nat L p n fun L => k (.nd a b L R), T.set2_nat L p n fun L => T.nd a b L R]
  | .nd a b L R, .r p, n, k => by
    show R.set2 p n (fun R => k (.nd a b L R)) = k (R.set2 p n fun R => T.nd a b L R)
    rw [T.set2_nat R p n fun R => k (.nd a b L R), T.set2_nat R p n fun R => T.nd a b L R]

theorem RT.ap_nat {β γ : Type} (g : β → γ) (F : Nat → P → P → P → β) (d : β) : ∀ (r : RT) (i : Nat),
    g (r.ap F d i) = r.ap (fun k z x y => g (F k z x y)) (g d) i
  | .nil, _ => rfl
  | .nd k z x y L R, i => by
    show g (bc (Nat.beq i 1) (F k z x y) (force (Nat.div i 2) fun j => bc (Nat.beq (Nat.mod i 2) 0) (L.ap F d j) (R.ap F d j))) =
      bc (Nat.beq i 1) (g (F k z x y)) (force (Nat.div i 2) fun j => bc (Nat.beq (Nat.mod i 2) 0) (L.ap (fun k z x y => g (F k z x y)) (g d) j)
        (R.ap (fun k z x y => g (F k z x y)) (g d) j))
    rw [force_eq, force_eq, ← RT.ap_nat g F d L, ← RT.ap_nat g F d R]
    cases Nat.beq i 1 <;> cases Nat.beq (Nat.mod i 2) 0 <;> rfl

theorem stS_nat {β : Type} (t : T) (k : T → β) (q : Nat) (z x y : P) : stS t k q z x y = k (stS t id q z x y) := by
  unfold stS
  simp only [force_eq]
  cases Nat.beq q 0 <;> cases Nat.beq q 1 <;> cases Nat.beq q 2 <;> cases Nat.beq q 3 <;> cases Nat.beq q 4 <;>
    simp only [bc_t, bc_f] <;> first | exact T.set1_nat _ _ _ k | exact T.set2_nat _ _ _ k

theorem stP_nat {β : Type} (S : Nat) (t : T) (k : T → β) (q : Nat) (z x y : P) : stP S t k q z x y = k (stP S t id q z x y) := by
  unfold stP
  simp only [force_eq]
  cases Nat.beq q 0 <;> cases Nat.beq q 1 <;> cases Nat.beq q 2 <;> cases Nat.beq q 3 <;> cases Nat.beq q 4 <;>
    simp only [bc_t, bc_f] <;> first | exact T.set1_nat _ _ _ k | exact T.set2_nat _ _ _ k

/-- one step of `run` -/
noncomputable def st (S : Nat) (r : RT) (c : Nat) (t : T) : T :=
  r.ap (fun K z x y => bc (Nat.beq K 0) (stS t id (Nat.mod (Nat.mod c 65536) 8) z x y) (bc (Nat.beq K 1) (stP S t id (Nat.mod (Nat.mod c 65536) 8) z x y) t)) t
    (Nat.div (Nat.mod c 65536) 8)

theorem run_succ {β : Type} (S : Nat) (r : RT) (k : T → β) (n c : Nat) (t : T) : run S r k (n + 1) c t = run S r k n (Nat.div c 65536) (st S r c t) := by
  show (force (Nat.mod c 65536) fun e => force (Nat.div c 65536) fun c' => force (Nat.mod e 8) fun q => r.ap (fun K z x y => bc (Nat.beq K 0) (stS t (run S r k n c') q z x y)
    (bc (Nat.beq K 1) (stP S t (run S r k n c') q z x y) (run S r k n c' t))) (run S r k n c' t) (Nat.div e 8)) = _
  simp only [force_eq]
  unfold st
  rw [RT.ap_nat (run S r k n (Nat.div c 65536))]
  congr 1
  funext K z x y
  rw [stS_nat t (run S r k n (Nat.div c 65536)), stP_nat S t (run S r k n (Nat.div c 65536))]
  cases Nat.beq K 0 <;> cases Nat.beq K 1 <;> rfl

theorem run_nat {β : Type} (S : Nat) (r : RT) (k : T → β) : ∀ (n c : Nat) (t : T), run S r k n c t = k (run S r id n c t)
  | 0, _, _ => rfl
  | n + 1, c, t => by rw [run_succ, run_succ, run_nat S r k n]

theorem run_add {β : Type} (S : Nat) (r : RT) (k : T → β) (m : Nat) : ∀ (n c : Nat) (t : T),
    run S r k (n + m) c t = run S r k m (c / 65536 ^ n) (run S r id n c t)
  | 0, c, t => by rw [Nat.zero_add, Nat.pow_zero, Nat.div_one]; rfl
  | n + 1, c, t => by
    rw [show n + 1 + m = n + m + 1 by omega, run_succ, run_succ, run_add S r k m n, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
    rfl

/-- A split node: `t'` is the state after the steps, `tA` and `tB` are the states of the two branches. -/
theorem check_split {S : Nat} {r : RT} {Z : T} {Bs : List T} {Q : List (P × Nat × Nat)} {n c : Nat} {j : P} {m : Nat} {A B : Cert} {t : T} (t' tA tB : T)
    (h : (run S r id n c t).eqb t' = true) (hm : Nat.beq m 0 = false) (hA : (t'.set2 j m id).eqb tA = true) (hB : (t'.set1 j m id).eqb tB = true)
    (a : check S r Z Bs Q A tA = true) (b : check S r Z Bs Q B tB = true) : check S r Z Bs Q (.split n c j m A B) t = true := by
  show run S r (fun t => nz m (bc (t.set2 j m (check S r Z Bs Q A)) (t.set1 j m (check S r Z Bs Q B)) false)) n c t = true
  rw [run_nat, T.eqb_ok h, T.set2_nat, T.set1_nat, T.eqb_ok hA, T.eqb_ok hB, a, b, nz, hm]
  rfl

/-- A leaf with a linear certificate: the first `n₁` steps give the state `t'`. -/
theorem check_fark {S : Nat} {r : RT} {Z : T} {Bs : List T} {Q : List (P × Nat × Nat)} {n c n' c' : Nat} {t : T} (n₁ n₂ c₂ : Nat) (t' : T)
    (hn : Nat.beq (n₁ + n₂) n = true) (hc : Nat.beq (c / 65536 ^ n₁) c₂ = true)
    (h : (run S r id n₁ c t).eqb t' = true) (e : check S r Z Bs Q (.fark n₂ c₂ n' c') t' = true) : check S r Z Bs Q (.fark n c n' c') t = true := by
  show run S r (fun t => rows S r t n' c' Z 0 0) n c t = true
  rw [← Nat.eq_of_beq_eq_true hn, run_add, Nat.eq_of_beq_eq_true hc, T.eqb_ok h]
  exact e

end R19
end PT4
