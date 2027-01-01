/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsFour.Defs
public import Library.DimSix.Main

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

This file holds definitions and four evaluation formulas. It proves no theorem about polytopes.

Objects. Put th = 2*pi/n, and for a residue t modulo n let ang(t) = val(t)*th with val(t) in {0, ..., n-1} (for n = 0 the formula th = 2*pi/0 has the value 0, by the convention for division by zero).
Space and cells. Sp(k) = (R^2)^k x R has the points (y, h) with y = (y_0, ..., y_{k-1}) and a height h; it has the homogeneous coordinates of R^(2k). A cell is a k-tuple t = (t_0, ..., t_{k-1}) of residues modulo n.
Forms. dt(t)(y) = cos(ang t)*y_0 + sin(ang t)*y_1 on R^2. The form of a cell is TT_t(y, h) = h - sum_l dt(t_l)(y_l).
Vectors. ctrS = (0, 1) is the common centre. pv(l, j) has the vector (cos(ang j + th/2), sin(ang j + th/2)) in the plane l, 0 in the other planes and the height cos(th/2); it is the vertex j of the polygon l. The linear map emb(l) puts the space R^5 of a pair of polygons into Sp(m+1): the coordinates 0, 1 go to the plane 0, the coordinates 2, 3 go to the plane l+1, and the last coordinate is the height.
Forced vectors. bs lists the polygon vertices pv(l, j) and, for each pair (0, l+1), the images of the caps of the eight forced families. FVd(t) says that the cell t is in no hole of a pair cap. Fr(t), the free region, says that for each l there is a natural number c with 52 <= c, c + 5 <= n and t_0 - 3*t_{l+1} = c modulo n.
Pairs. V4, g4, I4 and pr give the names, the vectors, the table and the names inside bs for one pair of polygons.
Even dimension 2k. Vd and gd are the names and the vectors of all vertices, namely the forced vectors and the further caps w. Vl(t) says that FVd(t) holds and TT_t(w_a) >= 0 for every further cap. The structure AdmE lists the conditions on the further caps: positive height; each cap is negative at some cell; no cell is negative for two different caps; each cell where a cap is negative is in the free region; and a vector on which all valid cell forms vanish that vanish at w_a is a real multiple of w_a.
Odd dimension 2k+1. One more real coordinate z is added. A signed cell is a pair of a cell and a Boolean value. Its form is TO_(t,false)(x, z) = TT_t(x) and TO_(t,true)(x, z) = TT_t(x) + z. The two apexes are (0, 1) and (ctrS, -1). Vo, go, Vlo and AdmO are the analogues of Vd, gd, Vl and AdmE; the height is 2*h + z. AdmO has one more condition: there are two linking caps (Lk) for which the plane parts of the vectors are linearly independent, in the form that r*y_a = s*y_b implies r = s = 0.
Boxes. Bx(q, c) is the set of the cells c + a with integers a_i and |a_i| < 150*k*q. InBx and InBxO say that a vector has the value -1 at the centre c, a positive height, non-positive values only at cells of the box, and is determined up to a factor by its zero cells. In the odd case the coordinate z is also positive.
Count. Cst, Cr are explicit constants. CoreP(k, D, B, a, f, C, d) is a proposition: for each prime n >= 200 with n > (D+1)! and all q, M, S, K with the printed inequalities, there are K pairwise combinatorially different, projectively unique d-polytopes with B*n + a + M vertices each. The file only states this proposition; it does not prove it.

Proofs. dt_apply: dt is defined as cos(ang t) times the first coordinate form plus sin(ang t) times the second one, so evaluation gives the formula. TT_apply: TT_t is the height form minus the sum over l of dt(t_l) after the projection to the plane l, so evaluation gives the formula. TO_false and TO_true: TO is TT_t after the projection to Sp(k), plus the last coordinate if the sign is true, plus 0 if it is false.

=== STATEMENTS
* dt_apply : For every natural number n, every residue t modulo n and every y in R^2 (coordinates y_0, y_1), dt(t)(y) = cos(ang t)*y_0 + sin(ang t)*y_1, where ang t = val(t)*2*pi/n. There is no hypothesis on n.
  Reader verdict: FAITHFUL
* TT_apply : For all natural numbers k, n, every cell t = (t_l), l < k, of residues modulo n, and every x = (y, h) in (R^2)^k x R, TT_t(x) = h - sum over l < k of dt(t_l)(y_l).
  Reader verdict: FAITHFUL
* TO_false : For all natural numbers k, n, every cell t in (Z/n)^k and every x = (x_1, z) in Sp(k) x R, the form of the signed cell (t, false) has the value TO_(t,false)(x) = TT_t(x_1).
  Reader verdict: FAITHFUL
* TO_true : For all natural numbers k, n, every cell t in (Z/n)^k and every x = (x_1, z) in Sp(k) x R, the form of the signed cell (t, true) has the value TO_(t,true)(x) = TT_t(x_1) + z.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.Dim
open PT4.Cap

/-! ## 1. Space, cells, forms -/

/-- homogeneous coordinates of R^(2k): k planes and the height -/
abbrev Sp (k : ℕ) : Type := (Fin k → Fin 2 → ℝ) × ℝ
/-- cells of the free sum of k regular n-gons -/
abbrev Ce (k n : ℕ) : Type := Fin k → ZMod n

/-- the linear form d(t th) . y of one plane -/
noncomputable def dt {n : ℕ} (t : ZMod n) : Dual ℝ (Fin 2 → ℝ) :=
  Real.cos (ang t) • (LinearMap.proj 0 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) + Real.sin (ang t) • (LinearMap.proj 1 : (Fin 2 → ℝ) →ₗ[ℝ] ℝ)
theorem dt_apply {n : ℕ} (t : ZMod n) (y : Fin 2 → ℝ) : dt t y = Real.cos (ang t) * y 0 + Real.sin (ang t) * y 1 := by simp [dt]

/-- the form of a cell: h - sum of d(t_l th) . y_l -/
noncomputable def TT {k n : ℕ} (t : Ce k n) : Dual ℝ (Sp k) :=
  LinearMap.snd ℝ (Fin k → Fin 2 → ℝ) ℝ - ∑ l, (dt (t l)).comp ((LinearMap.proj l : (Fin k → Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)).comp (LinearMap.fst ℝ (Fin k → Fin 2 → ℝ) ℝ))
theorem TT_apply {k n : ℕ} (t : Ce k n) (x : Sp k) : TT t x = x.2 - ∑ l, dt (t l) (x.1 l) := by simp [TT]

/-- the common centre -/
def ctrS (k : ℕ) : Sp k := (0, 1)
/-- the vertex j of the polygon l -/
noncomputable def pv {k n : ℕ} (l : Fin k) (j : ZMod n) : Sp k :=
  (Pi.single l ![Real.cos (ang j + th n / 2), Real.sin (ang j + th n / 2)], Real.cos (th n / 2))
/-- the 4-space of the pair (0, l.succ) -/
def emb {m : ℕ} (l : Fin m) : E5 →ₗ[ℝ] Sp (m + 1) where
  toFun x := (Pi.single 0 ![x 0, x 1] + Pi.single l.succ ![x 2, x 3], x 4)
  map_add' x y := by
    refine Prod.ext (funext fun i => funext fun j => ?_) rfl
    by_cases h0 : i = 0
    · subst h0; fin_cases j <;> simp [Pi.single_apply, (Fin.succ_ne_zero l).symm]
    · by_cases h1 : i = l.succ
      · subst h1; fin_cases j <;> simp [Pi.single_apply, Fin.succ_ne_zero l]
      · simp [Pi.single_apply, h0, h1]
  map_smul' c x := by
    refine Prod.ext (funext fun i => funext fun j => ?_) rfl
    by_cases h0 : i = 0
    · subst h0; fin_cases j <;> simp [Pi.single_apply, (Fin.succ_ne_zero l).symm]
    · by_cases h1 : i = l.succ
      · subst h1; fin_cases j <;> simp [Pi.single_apply, Fin.succ_ne_zero l]
      · simp [Pi.single_apply, h0, h1]

/-! ## 2. The forced vectors, valid cells, the free region -/

/-- labels of the forced vectors: polygon vertices (l, j) and pair caps (l, (family, row)) -/
abbrev Bs (m n : ℕ) : Type := (Fin (m + 1) × ZMod n) ⊕ (Fin m × (Fin 8 × ZMod n))
/-- the forced vectors -/
noncomputable def bs {m n : ℕ} : Bs m n → Sp (m + 1)
  | .inl a => pv a.1 a.2
  | .inr b => emb b.1 (cap (fam b.2.1).1 (fce b.2))
/-- the cell is in no hole of a pair cap -/
def FVd {m n : ℕ} (t : Ce (m + 1) n) : Prop := ∀ l : Fin m, FV (t 0, t l.succ)
/-- the free region: all classes t_0 - 3 t_l are in 52, .., n - 5 -/
def Fr {m n : ℕ} (t : Ce (m + 1) n) : Prop := ∀ l : Fin m, ∃ c : ℕ, 52 ≤ c ∧ c + 5 ≤ n ∧ t 0 - 3 * t l.succ = (c : ZMod n)

/-! ## 3. One pair: the table of dimension 4 without general caps -/

abbrev V4 (n : ℕ) : Type := (ZMod n ⊕ ZMod n) ⊕ (Fin 8 × ZMod n)
noncomputable def g4 (n : ℕ) : V4 n → E5
  | .inl (.inl i) => VE i
  | .inl (.inr j) => UE j
  | .inr a => cap (fam a.1).1 (fce a)
/-- the table of a pair: the vector a is on the cell s -/
def I4 {n : ℕ} (s : Cl n) : V4 n → Prop
  | .inl (.inl i) => s.1 = i ∨ s.1 = i + 1
  | .inl (.inr j) => s.2 = j ∨ s.2 = j + 1
  | .inr a => InBd (fam a.1).1 (fce a) s
/-- the labels of the pair (0, l.succ) among the forced vectors -/
def pr {m n : ℕ} (l : Fin m) : V4 n → Bs m n
  | .inl (.inl i) => .inl (0, i)
  | .inl (.inr j) => .inl (l.succ, j)
  | .inr a => .inr (l, a)

/-! ## 4. Even dimension 2k: vertices, valid cells, admissible general caps -/

abbrev Vd (m n : ℕ) (κ : Type) : Type := Bs m n ⊕ κ
noncomputable def gd (n : ℕ) {m : ℕ} {κ : Type} (w : κ → Sp (m + 1)) : Vd m n κ → Sp (m + 1) := Sum.elim bs w
def Vl {m n : ℕ} {κ : Type} (w : κ → Sp (m + 1)) (t : Ce (m + 1) n) : Prop := FVd t ∧ ∀ a, 0 ≤ TT t (w a)

/-- admissible general caps: (A1), (A2), (A3) of the text -/
structure AdmE (n : ℕ) {m : ℕ} {κ : Type} (w : κ → Sp (m + 1)) : Prop where
  ht : ∀ a, 0 < (w a).2
  ne : ∀ a, ∃ t : Ce (m + 1) n, TT t (w a) < 0
  dj : ∀ a b (t : Ce (m + 1) n), TT t (w a) < 0 → TT t (w b) < 0 → a = b
  fr : ∀ a (t : Ce (m + 1) n), TT t (w a) < 0 → Fr t
  ker : ∀ a (x : Sp (m + 1)), (∀ t : Ce (m + 1) n, Vl w t → TT t (w a) = 0 → TT t x = 0) → ∃ c : ℝ, x = c • w a

/-! ## 5. Odd dimension 2k + 1: one more summand, a segment -/

/-- the form of a cell with a sign: `false` is +, `true` is - -/
noncomputable def TO {k n : ℕ} (s : Ce k n × Bool) : Dual ℝ (Sp k × ℝ) :=
  (TT s.1).comp (LinearMap.fst ℝ (Sp k) ℝ) + (if s.2 then LinearMap.snd ℝ (Sp k) ℝ else 0)
theorem TO_false {k n : ℕ} (t : Ce k n) (x : Sp k × ℝ) : TO (t, false) x = TT t x.1 := by simp [TO]
theorem TO_true {k n : ℕ} (t : Ce k n) (x : Sp k × ℝ) : TO (t, true) x = TT t x.1 + x.2 := by simp [TO]
/-- the two apexes -/
def ap (k : ℕ) : Bool → Sp k × ℝ
  | false => (0, 1)
  | true => (ctrS k, -1)
abbrev Vo (m n : ℕ) (κ : Type) : Type := (Bool ⊕ Bs m n) ⊕ κ
noncomputable def go (n : ℕ) {m : ℕ} {κ : Type} (w : κ → Sp (m + 1) × ℝ) : Vo m n κ → Sp (m + 1) × ℝ :=
  Sum.elim (Sum.elim (ap (m + 1)) fun a => (bs a, 0)) w
def Vlo {m n : ℕ} {κ : Type} (w : κ → Sp (m + 1) × ℝ) (s : Ce (m + 1) n × Bool) : Prop := FVd s.1 ∧ ∀ a, 0 ≤ TO s (w a)

/-- a linking cap: on the valid cells of each sign it is determined by its level set -/
def Lk (n : ℕ) {m : ℕ} {κ : Type} (w : κ → Sp (m + 1) × ℝ) (a : κ) : Prop :=
  (w a).2 ≠ 0 ∧
  (∀ x : Sp (m + 1), (∀ t : Ce (m + 1) n, Vlo w (t, false) → TO (t, false) (w a) = 0 → TT t x = 0) → ∃ c : ℝ, x = c • (w a).1) ∧
  (∀ x : Sp (m + 1), (∀ t : Ce (m + 1) n, Vlo w (t, true) → TO (t, true) (w a) = 0 → TT t x = 0) → ∃ c : ℝ, x = c • ((w a).1 + (w a).2 • ctrS (m + 1)))

/-- admissible general caps for odd d: (A1) to (A4) of the text -/
structure AdmO (n : ℕ) {m : ℕ} {κ : Type} (w : κ → Sp (m + 1) × ℝ) : Prop where
  ht : ∀ a, 0 < 2 * (w a).1.2 + (w a).2
  ne : ∀ a, ∃ s : Ce (m + 1) n × Bool, TO s (w a) < 0
  dj : ∀ a b (s : Ce (m + 1) n × Bool), TO s (w a) < 0 → TO s (w b) < 0 → a = b
  fr : ∀ a (s : Ce (m + 1) n × Bool), TO s (w a) < 0 → Fr s.1
  ker : ∀ a (x : Sp (m + 1) × ℝ), (∀ s : Ce (m + 1) n × Bool, Vlo w s → TO s (w a) = 0 → TO s x = 0) → ∃ c : ℝ, x = c • w a
  lk : ∃ a b : κ, Lk n w a ∧ Lk n w b ∧ ∀ r s : ℝ, r • (w a).1.1 = s • (w b).1.1 → r = 0 ∧ s = 0

/-! ## 6. Boxes and caps in a box -/

/-- the box with centre c and half side 150 k q -/
def Bx {k n : ℕ} (q : ℕ) (c t : Ce k n) : Prop := ∃ a : Fin k → ℤ, (∀ i, |a i| < 150 * k * q) ∧ ∀ i, t i = c i + (a i : ZMod n)
/-- offsets of the 2k cells, one integer vector for each place and each sign -/
abbrev Of (k : ℕ) : Type := Fin k → Bool → Fin k → ℤ
def Small {k : ℕ} (q : ℕ) (e : Of k) : Prop := ∀ l b i, |e l b i| ≤ q
/-- the cells c +- 100 k q e_l + offset -/
def pc {k n : ℕ} (q : ℕ) (c : Ce k n) (e : Of k) (l : Fin k) (b : Bool) : Ce k n :=
  fun i => c i + (((if i = l then (if b then 100 * (k : ℤ) * q else -(100 * (k : ℤ) * q)) else 0) + e l b i : ℤ) : ZMod n)

/-- the vector is a general cap (even d) with centre c inside the box, normalized by the value -1 at the centre -/
structure InBx {k n : ℕ} (q : ℕ) (c : Ce k n) (w : Sp k) : Prop where
  ctr : TT c w = -1
  ht : 0 < w.2
  box : ∀ t : Ce k n, TT t w ≤ 0 → Bx q c t
  ker : ∀ x : Sp k, (∀ t : Ce k n, TT t w = 0 → TT t x = 0) → ∃ r : ℝ, x = r • w
/-- the same for odd d; the value -1 is taken at the centre with the sign + -/
structure InBxO {k n : ℕ} (q : ℕ) (c : Ce k n) (w : Sp k × ℝ) : Prop where
  ctr : TT c w.1 = -1
  ht : 0 < 2 * w.1.2 + w.2
  up : 0 < w.2
  box : ∀ s : Ce k n × Bool, TO s w ≤ 0 → Bx q c s.1
  ker : ∀ x : Sp k × ℝ, (∀ s : Ce k n × Bool, TO s w = 0 → TO s x = 0) → ∃ r : ℝ, x = r • w

/-! ## 7. Constants of the count -/

/-- a bound for the number of residues of one place on one ray, g = number of constant columns (1 for even d, 2 for odd d) -/
def Cst (g k : ℕ) : ℕ := (5 * (g + 2 * k).factorial ^ 2) ^ k
/-- D = number of cells of a general cap (2k or 2k+1): at most this number of tuples give one ray -/
def Cr (g k D : ℕ) : ℕ := (Cst g k ^ k) ^ D

/-- the explicit finite form of the count in dimension d: k polygons, D cells for each cap, B n + a fixed vertices, frame of f vertices, constant C -/
def CoreP (k D B a f C d : ℕ) : Prop := ∀ {n : ℕ} [Fact n.Prime] (_ : 200 ≤ n) (_ : (D + 1).factorial < n) (q M S K : ℕ) (_ : 1 ≤ q) (_ : 6300 * k ^ 2 * q ≤ n)
    (_ : C * S ≤ (2 * q + 1) ^ (D * k)) (_ : M + 2 ≤ (n / 16 / (300 * k * q)) ^ k) (_ : K * (B * n + a + M * S) ^ f ≤ S ^ M),
    ∃ v : Fin K → Fin (B * n + a + M) → Fin d → ℝ, (∀ t, PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ ∀ t t', t ≠ t' → ¬ PU6.CombEquiv (v t) (v t')

end PT4.Dim
