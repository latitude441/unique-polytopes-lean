/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public meta import Lean.Elab.Term
public import Mathlib

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. H is a data type for polynomials with integer coefficients in the variables r_0, r_1, r_2, ...: a constant c a, or h a b, which stands for a + r_0 b. In h a b the first part a contains only the variables r_1, r_2, ... with the numbers shifted by one, and b contains all variables. The value ev r p at a sequence r of real numbers is: ev r (c a) = a, and ev r (h a b) = ev r' a + r_0 ev r b, where r' is the sequence r_1, r_2, .... The file defines add, smul (by an integer), mul, comb (a sum of products), prod (a product), isZ (all coefficients are 0) and eqb p q (isZ of p - q), and it proves that they are correct for the values. The functions compute with integers only, so the equality of two explicit polynomials can be tested by evaluation. The file also has a reader for polynomials in prefix notation; it gives terms of H and proves nothing.

ev_add. First, adding a constant k (addC) changes the value by k, by induction. Then use induction on p. For two constants or one constant this is addC. For h a b and h a' b' the sum is h (a + a') (b + b'), and the value is (ev a + ev a') + r_0 (ev b + ev b').

ev_smul. Induction on p, since k (a + r_0 b) = k a + r_0 (k b).

ev_mul. The function mp f q multiplies q by a polynomial a that does not contain r_0, if f multiplies by a: mp f (h a' b') = h (f a') (mp f b'), and by induction its value is ev a times ev q (`ev_mp`). The product is mul (c a) q = a q (with 0 if a = 0) and mul (h a b) q = mp (mul a) q + h 0 (mul b q). Its value is ev a ev q + r_0 ev b ev q = ev (h a b) ev q.

ev_isZ. If all coefficients are 0, the value is 0, by induction.

ev_comb, ev_prod. Induction on the list with ev_add and ev_mul. The empty sum is 0 and the empty product is 1.

ev_eqb. If eqb p q is true, then p + (-1) q has only the coefficients 0. So 0 = ev p - ev q by ev_isZ, ev_add and ev_smul.

=== STATEMENTS
* ev_add : For every sequence r of real numbers and all p, q in H: ev r (add p q) = ev r p + ev r q.
  Reader verdict: FAITHFUL
* ev_smul : For every integer k, every sequence r of real numbers and every p in H: ev r (smul k p) = k ev r p.
  Reader verdict: FAITHFUL
* ev_mul : For every sequence r of real numbers and all p, q in H: ev r (mul p q) = (ev r p)(ev r q).
  Reader verdict: FAITHFUL
* ev_isZ : For every sequence r of real numbers and every p in H: if isZ p is true (all integer constants in p are 0), then ev r p = 0.
  Reader verdict: FAITHFUL
* ev_comb : For every sequence r of real numbers and every list of pairs (p_i, q_i) of elements of H: ev r (comb of the list) is the sum of the products (ev r p_i)(ev r q_i).
  Reader verdict: FAITHFUL
* ev_prod : For every sequence r of real numbers and every list of elements p_i of H: ev r (prod of the list) is the product of the values ev r p_i, and 1 for the empty list.
  Reader verdict: FAITHFUL
* ev_eqb : For all p, q in H: if eqb p q is true, then ev r p = ev r q for every sequence r of real numbers. (The converse is not stated.)
  Reader verdict: FAITHFUL
-/

/-! An extract: this file holds only the declarations that the theorems of `UniquePolytopes/` use. -/

open Lean Elab Term Meta

namespace PT4

namespace T21

inductive H | c (a : Int) | h (a b : H)

namespace H

noncomputable def ev : (ℕ → ℝ) → H → ℝ
  | _, c a => (a : ℝ)
  | r, h a b => ev (fun i => r (i + 1)) a + r 0 * ev r b

def addC (k : Int) : H → H
  | c a => c (a + k)
  | h a b => h (addC k a) b

def add : H → H → H
  | c a, q => addC a q
  | h a b, c k => h (addC k a) b
  | h a b, h a' b' => h (add a a') (add b b')

def smul (k : Int) : H → H
  | c a => c (k * a)
  | h a b => h (smul k a) (smul k b)

def mp (f : H → H) : H → H
  | c a => h (f (c a)) (c 0)
  | h a b => h (f a) (mp f b)

def isZi : Int → Bool
  | .ofNat 0 => true
  | _ => false

theorem isZi_eq {a : Int} (e : isZi a = true) : a = 0 := by
  unfold isZi at e; split at e
  · rfl
  · exact absurd e (by decide)

def mul : H → H → H
  | c a, q => cond (isZi a) (c 0) (smul a q)
  | h a b, q => add (mp (mul a) q) (h (c 0) (mul b q))

def isZ : H → Bool
  | c a => decide (a = 0)
  | h a b => isZ a && isZ b

theorem ev_addC (k : Int) (r : ℕ → ℝ) (p : H) : ev r (addC k p) = ev r p + k := by
  induction p generalizing r with
  | c a => simp [addC, ev]
  | h a b iha _ => simp only [addC, ev, iha]; ring

theorem ev_add (r : ℕ → ℝ) (p q : H) : ev r (add p q) = ev r p + ev r q := by
  induction p generalizing r q with
  | c a => rw [add, ev_addC, ev]; ring
  | h a b iha ihb =>
    cases q with
    | c k => simp only [add, ev, ev_addC]; ring
    | h a' b' => simp only [add, ev, iha, ihb]; ring

theorem ev_smul (k : Int) (r : ℕ → ℝ) (p : H) : ev r (smul k p) = k * ev r p := by
  induction p generalizing r with
  | c a => simp [smul, ev]
  | h a b iha ihb => simp only [smul, ev, iha, ihb]; ring

theorem ev_mp (f : H → H) (t : ℝ) (r : ℕ → ℝ) (hf : ∀ q, ev (fun i => r (i + 1)) (f q) = t * ev (fun i => r (i + 1)) q) (q : H) :
    ev r (mp f q) = t * ev r q := by
  induction q with
  | c a => simp [mp, ev, hf]
  | h a b _ ihb => simp only [mp, ev, hf, ihb]; ring

theorem ev_mul (r : ℕ → ℝ) (p q : H) : ev r (mul p q) = ev r p * ev r q := by
  induction p generalizing r q with
  | c a =>
    rw [mul]
    cases e : isZi a with
    | true => simp [ev, isZi_eq e]
    | false => simp [ev, ev_smul]
  | h a b iha ihb =>
    rw [mul, ev_add, ev_mp _ _ r (iha _)]
    simp only [ev, ihb]; push_cast; ring

theorem ev_isZ (r : ℕ → ℝ) (p : H) (hp : isZ p = true) : ev r p = 0 := by
  induction p generalizing r with
  | c a => simp only [isZ, decide_eq_true_eq] at hp; simp [ev, hp]
  | h a b iha ihb => simp only [isZ, Bool.and_eq_true] at hp; simp [ev, iha _ hp.1, ihb _ hp.2]

/-- the sum of cofactor times polynomial -/
def comb : List (H × H) → H
  | [] => c 0
  | t :: l => add (mul t.1 t.2) (comb l)

theorem ev_comb (r : ℕ → ℝ) (l : List (H × H)) : ev r (comb l) = (l.map fun t => ev r t.1 * ev r t.2).sum := by
  induction l with
  | nil => simp [comb, ev]
  | cons t l ih => simp [comb, ev_add, ev_mul, ih]

/-- the product -/
def prod : List H → H
  | [] => c 1
  | p :: l => mul p (prod l)

theorem ev_prod (r : ℕ → ℝ) (l : List H) : ev r (prod l) = (l.map (ev r)).prod := by
  induction l with
  | nil => simp [prod, ev]
  | cons t l ih => simp [prod, ev_mul, ih]

/-- equality as polynomials -/
def eqb (p q : H) : Bool := isZ (add p (smul (-1) q))

theorem ev_eqb {p q : H} (e : eqb p q = true) (r : ℕ → ℝ) : ev r p = ev r q := by
  have := ev_isZ r _ e
  rw [ev_add, ev_smul] at this; push_cast at this; linarith

end H

/-! ## Input of data: `H% "..."` reads a term in prefix form: a number, or a point and two terms. -/
public meta section

partial def parseH (s : Array String) (i : Nat) : TermElabM (Expr × Nat) := do
  let t := s[i]!
  if t == "." then
    let (a, j) ← parseH s (i + 1)
    let (b, k) ← parseH s j
    return (mkApp2 (mkConst ``H.h) a b, k)
  else
    match t.toInt? with
    | some (.ofNat n) => return (mkApp (mkConst ``H.c) (mkApp (mkConst ``Int.ofNat) (mkRawNatLit n)), i + 1)
    | some (.negSucc n) => return (mkApp (mkConst ``H.c) (mkApp (mkConst ``Int.negSucc) (mkRawNatLit n)), i + 1)
    | none => throwError "bad token {t}"

def words (s : String) : Array String := ((s.splitOn " ").filter (· ≠ "")).toArray

/-- one polynomial -/
elab "H%" s:str : term => return (← parseH (words s.getString) 0).1

def mkHList (l : List Expr) : Expr := l.foldr (fun a b => mkApp3 (mkConst ``List.cons [.zero]) (mkConst ``H) a b) (mkApp (mkConst ``List.nil [.zero]) (mkConst ``H))

partial def parseMany (w : Array String) (i : Nat) (acc : Array Expr) : TermElabM (Array Expr) := do
  if i < w.size then
    let (a, j) ← parseH w i
    parseMany w j (acc.push a)
  else return acc

/-- a list of polynomials -/
elab "HL%" s:str : term => return mkHList (← parseMany (words s.getString) 0 #[]).toList

end

end T21

end PT4
