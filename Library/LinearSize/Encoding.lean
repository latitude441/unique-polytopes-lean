/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LinearSize.Programs
public import Library.LocalStructure.Helpers

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
A PROGRAM AS A SYSTEM OF STEPS OF LINEAR SIZE. For each program P (`Library/LinearSize/Programs.lean`) there is a system `sys P` of sums and square steps (`ES` of `Library/LocalStructure/Helpers.lean`) whose solutions are in bijection with the set of P, by a map that keeps the fields, and with 52 + 13 n + A + O + Z + 25 M names and 52 + 12 n + 2 A + 2 O + Z + 26 M sums and square steps (A, M, O, Z the numbers of steps +, *, = 1 and of conditions > 0).
HAND PROOF. Put d = 1/2048, s = 1/(1 + sum x_i^2), U_i = d s x_i, Sg = d s. Then 0 < s <= 1, |s x_i| <= 1/2, sum (s x_i)^2 = s - s^2, so |U_i| <= 1/4096, 0 < Sg <= 1/2048.
 Names: constants 1/12, 1/6, 1/3, 7/12, 2/3 and 2^-1, .., 2^-12 (forced by sums); X_i = 1/3 + U_i, S = 1/3 + Sg, zs = Sg (so Sg > 0).
 SQUARE GADGET on a name a = 1/2 + F: by sums m = 2/3 - a, 2m, 4m, 8m - 1, 5m, 13m - 2, and the square step 14 + w = (3/2)((2 + a)^2 + (-2 + m)^2) gives w = 5/12 + 13F + 3F^2; then t = w + m13 = 7/12 + 3F^2 and r = t - 1/2 = 1/12 + 3F^2.
 Squares of F = U_i (each variable), Sg, Sg - 1/4096, 1/4096, and for each product step U_a + U_b and Sg + U_c.
 SPHERE: sum U_i^2 + (Sg - 1/4096)^2 = (1/4096)^2, i.e. sum u_i^2 + s^2 = s for u = s x: running sums acc_0 = r of Sg - 1/4096, acc_(i+1) = acc_i + r_i - 1/12, and acc_n = r of 1/4096.
 STEP x_a + x_b = x_c: X_a + X_b = Q = X_c + 1/3. STEP x_a = 1: X_a + 1/12 = E = S + 1/12. CONDITION x_a > 0: Z + 1/3 = X_a, so Z = U_a must be in (0,1). STEP x_a x_b = x_c: u_a u_b = s u_c, i.e. r(U_a + U_b) + r(Sg) + r(U_c) = r(Sg + U_c) + r(U_a) + r(U_b), by two chains of sums that end in one name q.
 Conversely each solution v of the system is the image of x = U/Sg (U_i = v(X_i) - 1/3, Sg = v(S) - 1/3 > 0): the sums and square steps force every name (ext_of), and the last sums give the steps of P and the sphere, so s(x) = 2048 Sg.
FIDELITY. `sys P` is an ES in the sense of `Library/LocalStructure/Helpers.lean`. `vals x` lists the names of the point x. `sys_ok`, `vals_sl`, `vals_nr`, `vals_inj`, `sl_vals`, `vals_field` are exactly the hypotheses of `lay_engine` and the field clause; `card_Nm`, `card_SmR` count names, sums and square steps.

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
For a program P with n variables, A sums, M products, O ones and Z signs the file defines a system `sys P` of sums a + b = c + g, with integers g, and square steps, in finitely many unknowns, of the form that `Library/Universal/Lay.lean` takes. (`ext_of`) Each list of values that satisfies the sums and the square steps is the list `ev P U Sg` of explicit values of U and Sg, where U_i = v(X_i) - 1/3 and Sg = v(S) - 1/3.
-/

/-! # Linear size: encoding

An extract: this file holds only the declarations that the theorems of this repository use. -/

open PT4.Gf
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace PT4.Sz

inductive Cn | z1 | z2 | z4 | k | z8
  deriving DecidableEq

inductive Bn | S | zs | as | aG | aH | E0 | E1
  deriving DecidableEq

inductive Vn | X | a | W
  deriving DecidableEq

inductive Gn | m | m2 | m4 | m8 | m5 | m13 | w | t | r
  deriving DecidableEq

inductive Mn | P1 | a1 | P2 | a2 | p | pp | q
  deriving DecidableEq

inductive Sp | s | G | H
  deriving DecidableEq

inductive Cs | a | b | c | d | e | f
  deriving DecidableEq

inductive Bs | zs | as | aG | aH | e0a | e0b | e1a | e1b
  deriving DecidableEq

inductive Gs | b1 | b2 | b3 | b4 | b5 | b6 | b7 | b8
  deriving DecidableEq

inductive Ms | P1 | a1 | P2 | a2 | c1 | c2 | c3 | c4
  deriving DecidableEq

instance : Fintype Cn := ⟨{.z1, .z2, .z4, .k, .z8}, fun t => by cases t <;> decide⟩

instance : Fintype Bn := ⟨{.S, .zs, .as, .aG, .aH, .E0, .E1}, fun t => by cases t <;> decide⟩

instance : Fintype Vn := ⟨{.X, .a, .W}, fun t => by cases t <;> decide⟩

instance : Fintype Gn := ⟨{.m, .m2, .m4, .m8, .m5, .m13, .w, .t, .r}, fun t => by cases t <;> decide⟩

instance : Fintype Mn := ⟨{.P1, .a1, .P2, .a2, .p, .pp, .q}, fun t => by cases t <;> decide⟩

instance : Fintype Sp := ⟨{.s, .G, .H}, fun t => by cases t <;> decide⟩

instance : Fintype Cs := ⟨{.a, .b, .c, .d, .e, .f}, fun t => by cases t <;> decide⟩

instance : Fintype Bs := ⟨{.zs, .as, .aG, .aH, .e0a, .e0b, .e1a, .e1b}, fun t => by cases t <;> decide⟩

instance : Fintype Gs := ⟨{.b1, .b2, .b3, .b4, .b5, .b6, .b7, .b8}, fun t => by cases t <;> decide⟩

instance : Fintype Ms := ⟨{.P1, .a1, .P2, .a2, .c1, .c2, .c3, .c4}, fun t => by cases t <;> decide⟩

theorem card_Cn : Fintype.card Cn = 5 := rfl

theorem card_Bn : Fintype.card Bn = 7 := rfl

theorem card_Vn : Fintype.card Vn = 3 := rfl

theorem card_Gn : Fintype.card Gn = 9 := rfl

theorem card_Mn : Fintype.card Mn = 7 := rfl

theorem card_Sp : Fintype.card Sp = 3 := rfl

theorem card_Cs : Fintype.card Cs = 6 := rfl

theorem card_Bs : Fintype.card Bs = 8 := rfl

theorem card_Gs : Fintype.card Gs = 8 := rfl

theorem card_Ms : Fintype.card Ms = 8 := rfl

/-- the squares: one for each variable, three more, two for each product step -/
abbrev SqI (P : Prog) := Fin P.n ⊕ Sp ⊕ Fin P.mul.length × Bool

/-- the names -/
abbrev Nm (P : Prog) := Cn ⊕ Fin 12 ⊕ Bn ⊕ Fin P.n × Vn ⊕ SqI P × Gn ⊕ Fin (P.n + 1) ⊕ Fin P.add.length ⊕ Fin P.one.length ⊕ Fin P.pos.length ⊕ Fin P.mul.length × Mn

/-- the sums -/
abbrev Sm (P : Prog) := Cs ⊕ Fin 11 ⊕ Bs ⊕ Fin P.n ⊕ SqI P × Gs ⊕ Fin P.n × Bool ⊕ Fin P.add.length × Bool ⊕ Fin P.one.length × Bool ⊕ Fin P.pos.length ⊕ Fin P.mul.length × Ms

section

variable {P : Prog}
@[match_pattern] abbrev cN (c : Cn) : Nm P := .inl c

@[match_pattern] abbrev hN (i : Fin 12) : Nm P := .inr (.inl i)

@[match_pattern] abbrev bN (b : Bn) : Nm P := .inr (.inr (.inl b))

@[match_pattern] abbrev vN (i : Fin P.n) (t : Vn) : Nm P := .inr (.inr (.inr (.inl (i, t))))

@[match_pattern] abbrev gN (q : SqI P) (t : Gn) : Nm P := .inr (.inr (.inr (.inr (.inl (q, t)))))

@[match_pattern] abbrev aN (i : Fin (P.n + 1)) : Nm P := .inr (.inr (.inr (.inr (.inr (.inl i)))))

@[match_pattern] abbrev qN (j : Fin P.add.length) : Nm P := .inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))

@[match_pattern] abbrev eN (j : Fin P.one.length) : Nm P := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j)))))))

@[match_pattern] abbrev zN (j : Fin P.pos.length) : Nm P := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))))

@[match_pattern] abbrev mN (j : Fin P.mul.length) (t : Mn) : Nm P := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (j, t)))))))))

@[match_pattern] abbrev cS (c : Cs) : Sm P := .inl c

@[match_pattern] abbrev hS (i : Fin 11) : Sm P := .inr (.inl i)

@[match_pattern] abbrev bS (b : Bs) : Sm P := .inr (.inr (.inl b))

@[match_pattern] abbrev vS (i : Fin P.n) : Sm P := .inr (.inr (.inr (.inl i)))

@[match_pattern] abbrev gS (q : SqI P) (t : Gs) : Sm P := .inr (.inr (.inr (.inr (.inl (q, t)))))

@[match_pattern] abbrev aS (i : Fin P.n) (b : Bool) : Sm P := .inr (.inr (.inr (.inr (.inr (.inl (i, b))))))

@[match_pattern] abbrev qS (j : Fin P.add.length) (b : Bool) : Sm P := .inr (.inr (.inr (.inr (.inr (.inr (.inl (j, b)))))))

@[match_pattern] abbrev eS (j : Fin P.one.length) (b : Bool) : Sm P := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (j, b))))))))

@[match_pattern] abbrev zS (j : Fin P.pos.length) : Sm P := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl j))))))))

@[match_pattern] abbrev mS (j : Fin P.mul.length) (t : Ms) : Sm P := .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (j, t)))))))))

end

variable (P : Prog)
/-- the name that is squared -/
def inp : SqI P → Nm P
  | .inl i => vN i .a
  | .inr (.inl .s) => bN .as
  | .inr (.inl .G) => bN .aG
  | .inr (.inl .H) => bN .aH
  | .inr (.inr (j, false)) => mN j .a1
  | .inr (.inr (j, true)) => mN j .a2

/-- the four parts of a sum: (a, b, c, g) is a + b = c + g -/
def sm : Sm P → Nm P × Nm P × Nm P × ℤ
  | cS .a => (cN .z1, cN .z1, cN .z2, 0)
  | cS .b => (cN .z2, cN .z2, cN .z4, 0)
  | cS .c => (cN .z4, cN .z2, hN 0, 0)
  | cS .d => (hN 0, cN .z1, cN .k, 0)
  | cS .e => (cN .k, hN 0, cN .z1, 1)
  | cS .f => (cN .z4, cN .z4, cN .z8, 0)
  | hS i => (hN i.succ, hN i.succ, hN i.castSucc, 0)
  | bS .zs => (bN .zs, cN .z4, bN .S, 0)
  | bS .as => (bN .S, cN .z2, bN .as, 0)
  | bS .aG => (bN .aG, hN 11, bN .as, 0)
  | bS .aH => (hN 0, hN 11, bN .aH, 0)
  | bS .e0a => (gN (.inr (.inl .G)) .r, cN .z1, bN .E0, 0)
  | bS .e0b => (aN 0, cN .z1, bN .E0, 0)
  | bS .e1a => (aN (Fin.last P.n), cN .z1, bN .E1, 0)
  | bS .e1b => (gN (.inr (.inl .H)) .r, cN .z1, bN .E1, 0)
  | vS i => (vN i .X, cN .z2, vN i .a, 0)
  | gS q .b1 => (gN q .m, inp P q, cN .z8, 0)
  | gS q .b2 => (gN q .m, gN q .m, gN q .m2, 0)
  | gS q .b3 => (gN q .m2, gN q .m2, gN q .m4, 0)
  | gS q .b4 => (gN q .m4, gN q .m4, gN q .m8, 1)
  | gS q .b5 => (gN q .m, gN q .m4, gN q .m5, 0)
  | gS q .b6 => (gN q .m5, gN q .m8, gN q .m13, 1)
  | gS q .b7 => (gN q .w, gN q .m13, gN q .t, 0)
  | gS q .b8 => (gN q .r, hN 0, gN q .t, 0)
  | aS i false => (aN i.castSucc, gN (.inl i) .r, vN i .W, 0)
  | aS i true => (aN i.succ, cN .z1, vN i .W, 0)
  | qS j false => (vN (P.add.get j).1 .X, vN (P.add.get j).2.1 .X, qN j, 0)
  | qS j true => (vN (P.add.get j).2.2 .X, cN .z4, qN j, 0)
  | eS j false => (vN (P.one.get j) .X, cN .z1, eN j, 0)
  | eS j true => (bN .S, cN .z1, eN j, 0)
  | zS j => (zN j, cN .z4, vN (P.pos.get j) .X, 0)
  | mS j .P1 => (vN (P.mul.get j).1 .X, vN (P.mul.get j).2.1 .X, mN j .P1, 0)
  | mS j .a1 => (mN j .a1, cN .z2, mN j .P1, 0)
  | mS j .P2 => (bN .S, vN (P.mul.get j).2.2 .X, mN j .P2, 0)
  | mS j .a2 => (mN j .a2, cN .z2, mN j .P2, 0)
  | mS j .c1 => (gN (.inr (.inr (j, false))) .r, gN (.inr (.inl .s)) .r, mN j .p, 0)
  | mS j .c2 => (mN j .p, gN (.inl (P.mul.get j).2.2) .r, mN j .q, 0)
  | mS j .c3 => (gN (.inr (.inr (j, true))) .r, gN (.inl (P.mul.get j).1) .r, mN j .pp, 0)
  | mS j .c4 => (mN j .pp, gN (.inl (P.mul.get j).2.1) .r, mN j .q, 0)

/-- THE SYSTEM OF THE PROGRAM -/
def sys : ES (Nm P) (Sm P) (SqI P) where
  a := fun k => (sm P k).1
  b := fun k => (sm P k).2.1
  c := fun k => (sm P k).2.2.1
  g := fun k => (sm P k).2.2.2
  u := inp P
  m := fun q => gN q .m
  w := fun q => gN q .w

/-! ## The values -/

/-- the number that is squared, from the scaled values U (variables) and Sg (scale) -/
noncomputable def Fq (U : Fin P.n → ℝ) (Sg : ℝ) : SqI P → ℝ
  | .inl i => U i
  | .inr (.inl .s) => Sg
  | .inr (.inl .G) => Sg - 1 / 4096
  | .inr (.inl .H) => 1 / 4096
  | .inr (.inr (j, false)) => U (P.mul.get j).1 + U (P.mul.get j).2.1
  | .inr (.inr (j, true)) => Sg + U (P.mul.get j).2.2

/-- the names of a square gadget -/
noncomputable def gv (F : ℝ) : Gn → ℝ
  | .m => 1 / 6 - F
  | .m2 => 1 / 3 - 2 * F
  | .m4 => 2 / 3 - 4 * F
  | .m8 => 1 / 3 - 8 * F
  | .m5 => 5 / 6 - 5 * F
  | .m13 => 1 / 6 - 13 * F
  | .w => 5 / 12 + 13 * F + 3 * F ^ 2
  | .t => 7 / 12 + 3 * F ^ 2
  | .r => 1 / 12 + 3 * F ^ 2

noncomputable def cv : Cn → ℝ
  | .z1 => 1 / 12
  | .z2 => 1 / 6
  | .z4 => 1 / 3
  | .k => 7 / 12
  | .z8 => 2 / 3

variable {P}
noncomputable def Fz (U : Fin P.n → ℝ) (j : ℕ) : ℝ := if h : j < P.n then U ⟨j, h⟩ else 0

/-- the running sums of the sphere -/
noncomputable def accv (U : Fin P.n → ℝ) (Sg : ℝ) (k : ℕ) : ℝ := 1 / 12 + 3 * (Sg - 1 / 4096) ^ 2 + ∑ j ∈ Finset.range k, 3 * Fz U j ^ 2

variable (P)
/-- the values of all names -/
noncomputable def ev (U : Fin P.n → ℝ) (Sg : ℝ) : Nm P → ℝ
  | cN c => cv c
  | hN i => (1 / 2) ^ ((i : ℕ) + 1)
  | bN .S => 1 / 3 + Sg
  | bN .zs => Sg
  | bN .as => 1 / 2 + Sg
  | bN .aG => 1 / 2 + (Sg - 1 / 4096)
  | bN .aH => 1 / 2 + 1 / 4096
  | bN .E0 => 1 / 6 + 3 * (Sg - 1 / 4096) ^ 2
  | bN .E1 => accv U Sg P.n + 1 / 12
  | vN i .X => 1 / 3 + U i
  | vN i .a => 1 / 2 + U i
  | vN i .W => accv U Sg i + 1 / 12 + 3 * U i ^ 2
  | gN q t => gv (Fq P U Sg q) t
  | aN i => accv U Sg i
  | qN j => 2 / 3 + (U (P.add.get j).1 + U (P.add.get j).2.1)
  | eN j => 1 / 3 + U (P.one.get j) + 1 / 12
  | zN j => U (P.pos.get j)
  | mN j .P1 => 2 / 3 + (U (P.mul.get j).1 + U (P.mul.get j).2.1)
  | mN j .a1 => 1 / 2 + (U (P.mul.get j).1 + U (P.mul.get j).2.1)
  | mN j .P2 => 2 / 3 + (Sg + U (P.mul.get j).2.2)
  | mN j .a2 => 1 / 2 + (Sg + U (P.mul.get j).2.2)
  | mN j .p => gv (Fq P U Sg (.inr (.inr (j, false)))) .r + gv (Fq P U Sg (.inr (.inl .s))) .r
  | mN j .pp => gv (Fq P U Sg (.inr (.inr (j, true)))) .r + gv (Fq P U Sg (.inl (P.mul.get j).1)) .r
  | mN j .q => gv (Fq P U Sg (.inr (.inr (j, false)))) .r + gv (Fq P U Sg (.inr (.inl .s))) .r + gv (Fq P U Sg (.inl (P.mul.get j).2.2)) .r

variable {P}
theorem ev_inp (U : Fin P.n → ℝ) (Sg : ℝ) (q : SqI P) : ev P U Sg (inp P q) = 1 / 2 + Fq P U Sg q := by
  rcases q with i | s | ⟨j, b⟩
  · rfl
  · cases s <;> rfl
  · cases b <;> rfl

theorem accv_zero (U : Fin P.n → ℝ) (Sg : ℝ) : accv U Sg 0 = 1 / 12 + 3 * (Sg - 1 / 4096) ^ 2 := by simp [accv]

theorem accv_succ (U : Fin P.n → ℝ) (Sg : ℝ) (i : Fin P.n) : accv U Sg ((i : ℕ) + 1) = accv U Sg i + 3 * U i ^ 2 := by
  simp only [accv, Finset.sum_range_succ, Fz, dif_pos i.isLt]; ring

theorem sum_Fz (U : Fin P.n → ℝ) : ∑ j ∈ Finset.range P.n, Fz U j ^ 2 = ∑ i : Fin P.n, U i ^ 2 := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => Fz U j ^ 2) P.n]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fz, dif_pos i.isLt]

/-! ## The sums force the names -/

/-- the sums hold -/
def Ln (v : Nm P → ℝ) : Prop := ∀ k, v ((sys P).a k) + v ((sys P).b k) = v ((sys P).c k) + (sys P).g k

theorem consts {v : Nm P → ℝ} (h : Ln v) : (∀ c, v (cN c) = cv c) ∧ ∀ i : Fin 12, v (hN i) = (1 / 2) ^ ((i : ℕ) + 1) := by
  have a1 := h (cS .a); have a2 := h (cS .b); have a3 := h (cS .c); have a4 := h (cS .d); have a5 := h (cS .e); have a6 := h (cS .f)
  simp only [sys, sm] at a1 a2 a3 a4 a5 a6
  push_cast at a1 a2 a3 a4 a5 a6
  have C : ∀ c, v (cN c) = cv c := by intro c; cases c <;> simp only [cv] <;> linarith
  refine ⟨C, fun i => ?_⟩
  induction i using Fin.induction with
  | zero => simp only [Fin.val_zero]; norm_num; linarith
  | succ i ih =>
    have := h (hS i)
    simp only [sys, sm] at this
    push_cast at this
    rw [ih] at this
    simp only [Fin.val_succ, Fin.val_castSucc] at this ⊢
    rw [pow_succ]; linarith

theorem h11 {v : Nm P → ℝ} (h : Ln v) : v (hN 11) = 1 / 4096 := by
  have e := (consts h).2 11
  have n : ((11 : Fin 12) : ℕ) = 11 := rfl
  rw [n] at e; norm_num at e; exact e

theorem h0 {v : Nm P → ℝ} (h : Ln v) : v (hN 0) = 1 / 2 := by
  have e := (consts h).2 0
  simp only [Fin.val_zero] at e; norm_num at e; exact e

/-- the scaled values of a list of names -/
noncomputable def Uo (v : Nm P → ℝ) (i : Fin P.n) : ℝ := v (vN i .X) - 1 / 3

noncomputable def So (v : Nm P → ℝ) : ℝ := v (bN .S) - 1 / 3

theorem inp_of {v : Nm P → ℝ} (h : Ln v) (q : SqI P) : v (inp P q) = 1 / 2 + Fq P (Uo v) (So v) q := by
  obtain ⟨C, -⟩ := consts h
  have w11 := h11 h; have w0 := h0 h
  have z2 := C .z2
  simp only [cv] at z2
  rcases q with i | s | ⟨j, b⟩
  · have e := h (vS i); simp only [sys, sm] at e; push_cast at e
    simp only [inp, Fq, Uo]; linarith
  · have e1 := h (bS .as); have e2 := h (bS .aG); have e3 := h (bS .aH)
    simp only [sys, sm] at e1 e2 e3; push_cast at e1 e2 e3
    cases s <;> simp only [inp, Fq, So] <;> linarith
  · have e1 := h (mS j .P1); have e2 := h (mS j .a1); have e3 := h (mS j .P2); have e4 := h (mS j .a2)
    simp only [sys, sm] at e1 e2 e3 e4; push_cast at e1 e2 e3 e4
    cases b <;> simp only [inp, Fq, Uo, So] <;> linarith

/-- the square steps hold -/
def Sqs (v : Nm P → ℝ) : Prop := ∀ r, 14 + v ((sys P).w r) = 3 / 2 * ((2 + v ((sys P).u r)) ^ 2 + (-2 + v ((sys P).m r)) ^ 2)

theorem gad_of {v : Nm P → ℝ} (h : Ln v) (hs : Sqs v) (q : SqI P) (t : Gn) : v (gN q t) = gv (Fq P (Uo v) (So v) q) t := by
  obtain ⟨C, -⟩ := consts h
  have w0 := h0 h
  have z8 := C .z8
  simp only [cv] at z8
  have ip := inp_of h q
  set F := Fq P (Uo v) (So v) q
  have b1 := h (gS q .b1); have b2 := h (gS q .b2); have b3 := h (gS q .b3); have b4 := h (gS q .b4)
  have b5 := h (gS q .b5); have b6 := h (gS q .b6); have b7 := h (gS q .b7); have b8 := h (gS q .b8)
  have sq := hs q
  simp only [sys, sm] at b1 b2 b3 b4 b5 b6 b7 b8 sq
  push_cast at b1 b2 b3 b4 b5 b6 b7 b8
  rw [ip] at b1 sq
  have hm : v (gN q .m) = 1 / 6 - F := by linarith
  have hw : v (gN q .w) = 5 / 12 + 13 * F + 3 * F ^ 2 := by rw [hm] at sq; linear_combination sq
  cases t <;> simp only [gv] <;> linarith

theorem acc_of {v : Nm P → ℝ} (h : Ln v) (hs : Sqs v) (i : Fin (P.n + 1)) : v (aN i) = accv (Uo v) (So v) i := by
  obtain ⟨C, -⟩ := consts h
  have z1 := C .z1
  simp only [cv] at z1
  induction i using Fin.induction with
  | zero =>
    have e1 := h (bS .e0a); have e2 := h (bS .e0b)
    simp only [sys, sm] at e1 e2; push_cast at e1 e2
    rw [gad_of h hs] at e1
    simp only [gv, Fq] at e1
    rw [Fin.val_zero, accv_zero]; linarith
  | succ i ih =>
    have e1 := h (aS i false); have e2 := h (aS i true)
    simp only [sys, sm] at e1 e2; push_cast at e1 e2
    rw [gad_of h hs] at e1
    simp only [gv, Fq] at e1
    rw [ih, Fin.val_castSucc] at e1
    rw [Fin.val_succ, accv_succ]; linarith

/-- THE SUMS AND SQUARE STEPS FORCE ALL NAMES -/
theorem ext_of {v : Nm P → ℝ} (h : Ln v) (hs : Sqs v) : v = ev P (Uo v) (So v) := by
  obtain ⟨C, H⟩ := consts h
  have w0 := h0 h; have w11 := h11 h
  have z1 := C .z1; have z2 := C .z2; have z4 := C .z4
  simp only [cv] at z1 z2 z4
  have G := gad_of h hs
  have A := acc_of h hs
  have I := inp_of h
  funext nm
  rcases nm with c | i | b | ⟨i, t⟩ | ⟨q, t⟩ | i | j | j | j | ⟨j, t⟩
  · exact C c
  · exact H i
  · cases b
    · simp only [ev, So]; ring
    · have e := h (bS .zs); simp only [sys, sm] at e; push_cast at e; simp only [ev, So]; linarith
    · have e := I (.inr (.inl .s)); simp only [inp, Fq] at e; simp only [ev]; exact e
    · have e := I (.inr (.inl .G)); simp only [inp, Fq] at e; simp only [ev]; exact e
    · have e := I (.inr (.inl .H)); simp only [inp, Fq] at e; simp only [ev]; exact e
    · have e := h (bS .e0a); simp only [sys, sm] at e; push_cast at e; rw [G] at e; simp only [gv, Fq] at e
      simp only [ev]; linarith
    · have e := h (bS .e1a); simp only [sys, sm] at e; push_cast at e; rw [A] at e; simp only [Fin.val_last] at e
      simp only [ev]; linarith
  · cases t
    · simp only [ev, Uo]; ring
    · have e := I (.inl i); simp only [inp, Fq] at e; simp only [ev]; exact e
    · have e1 := h (aS i false); simp only [sys, sm] at e1; push_cast at e1
      rw [G, A] at e1; simp only [gv, Fq, Fin.val_castSucc] at e1
      simp only [ev]; linarith
  · exact G q t
  · exact A i
  · have e := h (qS j false); simp only [sys, sm] at e; push_cast at e; simp only [ev, Uo]; linarith
  · have e := h (eS j false); simp only [sys, sm] at e; push_cast at e; simp only [ev, Uo]; linarith
  · have e := h (zS j); simp only [sys, sm] at e; push_cast at e; simp only [ev, Uo]; linarith
  · have e1 := h (mS j .P1); have e2 := h (mS j .P2); have e3 := h (mS j .c1); have e4 := h (mS j .c2); have e5 := h (mS j .c3)
    have i1 := I (.inr (.inr (j, false))); have i2 := I (.inr (.inr (j, true)))
    simp only [sys, sm] at e1 e2 e3 e4 e5; push_cast at e1 e2 e3 e4 e5
    simp only [inp, Fq] at i1 i2
    rw [G, G] at e3 e5; rw [G] at e4
    cases t <;> simp only [ev] <;> first | linarith | (simp only [Uo, So] at *; linarith)

end PT4.Sz
