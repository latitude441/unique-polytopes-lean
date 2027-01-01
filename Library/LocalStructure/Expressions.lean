/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalStructure.AllTestRings

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
EACH POLYNOMIAL OVER Q WITHOUT CONSTANT TERM AS A SYSTEM OF SUMS AND PRODUCTS OVER EVERY ℝ-ALGEBRA. An expression `Ex n` is built from the variables, 0, +, ·, - and the division by k + 1. For each expression e the system `sys e`
(equations x_a + x_b = x_c, x_p x_q = x_r of `Qs` of `Library/LocalStructure/SquareSystems.lean`) on the variables and the inner names of e has, for every commutative ℝ-algebra A and every x in A^n, exactly one solution over x, and its output name has the value e(x) (`sys_iff`).
Each polynomial g over Q is c + e with c = g(0) and an expression e (`toEx`). For a family of expressions, `fs` adds the equations "output = 0" (out + out = out).
HAND PROOF. Induction on e. A sum or a product name is forced by its equation. -e: a name z with z + z = z (so z = 0) and y with e + y = z (so y = -e). e/(k+1): names c_0, .., c_k and z with z + z = z, c_j + c_0 = c_(j+1) and c_k + z = e; so c_j = (j+1) c_0 and
(k+1) c_0 = e, and c_0 = e/(k+1) because k + 1 is a unit in an ℝ-algebra. Conversely the values xt e x satisfy all equations. Polynomials: induction on g (constants, sums, p · X_i); c · X_i with c = m/d rational is (m times) (X_i/d), and m times is a chain of sums and -.
FIDELITY. `Qs`, `Qs.Pt` are those of `Library/LocalStructure/SquareSystems.lean` word for word. `sys_iff`: (sys e).Pt (x, w) ↔ w = xt e x, for every A (no hypothesis on A besides CommRing and Algebra ℝ). `pev g x` is the value of g at x (coefficients mapped ℚ → ℝ, then aeval).
`toEx`: pev g x = g(0) + ev e x for every A and x. `fs_iff`: the solutions of the family system are the x with ev (es j) x = 0 for all j, with their unique inner names.

Note. The text is that of the whole argument. The file holds only the facts that are used in this repository, so a name in the text can have no declaration here.

=== STATEMENTS
An expression is built from variables, 0, sums, products, negatives and divisions by k + 1. (`toEx`) Each polynomial g over Q is g(0) plus the value of an expression, at each point of each commutative R-algebra A. (`sys_iff`) Each expression e has a finite system of equations x_a + x_b = x_c and x_p x_q = x_r in its variables and more names; over each point y of A^n this system has exactly one solution, and its output name has the value e(y). (`fs_iff`) For a finite list of expressions there is a finite system of this kind whose solutions over A are the points y where all the expressions have the value 0, each with exactly one choice of the other names.
-/

/-! # Local structure: expressions

An extract: this file holds only the declarations that the theorems of this repository use. -/

open MvPolynomial PT4.LocSch PT4.LocSb
set_option linter.unusedSectionVars false
namespace PT4.LocShp

/-- expressions: variables, 0, sums, products, negatives, division by k + 1 -/
inductive Ex (n : ℕ) where
  | var : Fin n → Ex n
  | zero : Ex n
  | add : Ex n → Ex n → Ex n
  | mul : Ex n → Ex n → Ex n
  | neg : Ex n → Ex n
  | dvd : ℕ → Ex n → Ex n

variable {n : ℕ}
/-- the inner names -/
def T : Ex n → Type
  | .var _ => Empty
  | .zero => Unit
  | .add e f => T e ⊕ (T f ⊕ Unit)
  | .mul e f => T e ⊕ (T f ⊕ Unit)
  | .neg e => T e ⊕ Bool
  | .dvd k e => T e ⊕ (Fin (k + 1) ⊕ Unit)

/-- the sums -/
def KT : Ex n → Type
  | .var _ => Empty
  | .zero => Unit
  | .add e f => KT e ⊕ (KT f ⊕ Unit)
  | .mul e f => KT e ⊕ (KT f ⊕ Empty)
  | .neg e => KT e ⊕ (Unit ⊕ Unit)
  | .dvd k e => KT e ⊕ (Fin k ⊕ (Unit ⊕ Unit))

/-- the products -/
def PT : Ex n → Type
  | .var _ => Empty
  | .zero => Empty
  | .add e f => PT e ⊕ (PT f ⊕ Empty)
  | .mul e f => PT e ⊕ (PT f ⊕ Unit)
  | .neg e => PT e ⊕ (Empty ⊕ Empty)
  | .dvd _ e => PT e ⊕ (Empty ⊕ (Empty ⊕ Empty))

def tF : (e : Ex n) → Fintype (T e)
  | .var _ => inferInstanceAs (Fintype Empty)
  | .zero => inferInstanceAs (Fintype Unit)
  | .add e f => letI := tF e; letI := tF f; inferInstanceAs (Fintype (T e ⊕ (T f ⊕ Unit)))
  | .mul e f => letI := tF e; letI := tF f; inferInstanceAs (Fintype (T e ⊕ (T f ⊕ Unit)))
  | .neg e => letI := tF e; inferInstanceAs (Fintype (T e ⊕ Bool))
  | .dvd k e => letI := tF e; inferInstanceAs (Fintype (T e ⊕ (Fin (k + 1) ⊕ Unit)))

def tD : (e : Ex n) → DecidableEq (T e)
  | .var _ => inferInstanceAs (DecidableEq Empty)
  | .zero => inferInstanceAs (DecidableEq Unit)
  | .add e f => letI := tD e; letI := tD f; inferInstanceAs (DecidableEq (T e ⊕ (T f ⊕ Unit)))
  | .mul e f => letI := tD e; letI := tD f; inferInstanceAs (DecidableEq (T e ⊕ (T f ⊕ Unit)))
  | .neg e => letI := tD e; inferInstanceAs (DecidableEq (T e ⊕ Bool))
  | .dvd k e => letI := tD e; inferInstanceAs (DecidableEq (T e ⊕ (Fin (k + 1) ⊕ Unit)))

def kF : (e : Ex n) → Fintype (KT e)
  | .var _ => inferInstanceAs (Fintype Empty)
  | .zero => inferInstanceAs (Fintype Unit)
  | .add e f => letI := kF e; letI := kF f; inferInstanceAs (Fintype (KT e ⊕ (KT f ⊕ Unit)))
  | .mul e f => letI := kF e; letI := kF f; inferInstanceAs (Fintype (KT e ⊕ (KT f ⊕ Empty)))
  | .neg e => letI := kF e; inferInstanceAs (Fintype (KT e ⊕ (Unit ⊕ Unit)))
  | .dvd k e => letI := kF e; inferInstanceAs (Fintype (KT e ⊕ (Fin k ⊕ (Unit ⊕ Unit))))

def kD : (e : Ex n) → DecidableEq (KT e)
  | .var _ => inferInstanceAs (DecidableEq Empty)
  | .zero => inferInstanceAs (DecidableEq Unit)
  | .add e f => letI := kD e; letI := kD f; inferInstanceAs (DecidableEq (KT e ⊕ (KT f ⊕ Unit)))
  | .mul e f => letI := kD e; letI := kD f; inferInstanceAs (DecidableEq (KT e ⊕ (KT f ⊕ Empty)))
  | .neg e => letI := kD e; inferInstanceAs (DecidableEq (KT e ⊕ (Unit ⊕ Unit)))
  | .dvd k e => letI := kD e; inferInstanceAs (DecidableEq (KT e ⊕ (Fin k ⊕ (Unit ⊕ Unit))))

def pF : (e : Ex n) → Fintype (PT e)
  | .var _ => inferInstanceAs (Fintype Empty)
  | .zero => inferInstanceAs (Fintype Empty)
  | .add e f => letI := pF e; letI := pF f; inferInstanceAs (Fintype (PT e ⊕ (PT f ⊕ Empty)))
  | .mul e f => letI := pF e; letI := pF f; inferInstanceAs (Fintype (PT e ⊕ (PT f ⊕ Unit)))
  | .neg e => letI := pF e; inferInstanceAs (Fintype (PT e ⊕ (Empty ⊕ Empty)))
  | .dvd _ e => letI := pF e; inferInstanceAs (Fintype (PT e ⊕ (Empty ⊕ (Empty ⊕ Empty))))

def pD : (e : Ex n) → DecidableEq (PT e)
  | .var _ => inferInstanceAs (DecidableEq Empty)
  | .zero => inferInstanceAs (DecidableEq Empty)
  | .add e f => letI := pD e; letI := pD f; inferInstanceAs (DecidableEq (PT e ⊕ (PT f ⊕ Empty)))
  | .mul e f => letI := pD e; letI := pD f; inferInstanceAs (DecidableEq (PT e ⊕ (PT f ⊕ Unit)))
  | .neg e => letI := pD e; inferInstanceAs (DecidableEq (PT e ⊕ (Empty ⊕ Empty)))
  | .dvd _ e => letI := pD e; inferInstanceAs (DecidableEq (PT e ⊕ (Empty ⊕ (Empty ⊕ Empty))))

instance (e : Ex n) : Fintype (T e) := tF e

instance (e : Ex n) : DecidableEq (T e) := tD e

instance (e : Ex n) : Fintype (KT e) := kF e

instance (e : Ex n) : DecidableEq (KT e) := kD e

instance (e : Ex n) : Fintype (PT e) := pF e

instance (e : Ex n) : DecidableEq (PT e) := pD e

section

variable {I J K P K' P' : Type}
def qmap (ι : I → J) (S : Qs I K P) : Qs J K P := ⟨ι ∘ S.a, ι ∘ S.b, ι ∘ S.c, ι ∘ S.p, ι ∘ S.q, ι ∘ S.r⟩

def qapp (S : Qs I K P) (S' : Qs I K' P') : Qs I (K ⊕ K') (P ⊕ P') :=
  ⟨Sum.elim S.a S'.a, Sum.elim S.b S'.b, Sum.elim S.c S'.c, Sum.elim S.p S'.p, Sum.elim S.q S'.q, Sum.elim S.r S'.r⟩

def qsum (a b c : I) : Qs I Unit Empty := ⟨fun _ => a, fun _ => b, fun _ => c, Empty.elim, Empty.elim, Empty.elim⟩

def qprod (p q r : I) : Qs I Empty Unit := ⟨Empty.elim, Empty.elim, Empty.elim, fun _ => p, fun _ => q, fun _ => r⟩

def qnil : Qs I Empty Empty := ⟨Empty.elim, Empty.elim, Empty.elim, Empty.elim, Empty.elim, Empty.elim⟩

def qsig {R : Type} {Kf Pf : R → Type} (S : ∀ j, Qs I (Kf j) (Pf j)) : Qs I (Σ j, Kf j) (Σ j, Pf j) :=
  ⟨fun k => (S k.1).a k.2, fun k => (S k.1).b k.2, fun k => (S k.1).c k.2, fun k => (S k.1).p k.2, fun k => (S k.1).q k.2, fun k => (S k.1).r k.2⟩

/-- the chain c_j + c_0 = c_(j+1) -/
def chain (k : ℕ) : Qs (Fin (k + 1)) (Fin k) Empty := ⟨Fin.castSucc, fun _ => 0, Fin.succ, Empty.elim, Empty.elim, Empty.elim⟩

variable {A : Type} [CommRing A]
theorem pt_map (ι : I → J) (S : Qs I K P) (z : J → A) : (qmap ι S).Pt z ↔ S.Pt (z ∘ ι) := ⟨fun h => ⟨h.s, h.t⟩, fun h => ⟨h.s, h.t⟩⟩

theorem pt_app (S : Qs I K P) (S' : Qs I K' P') (z : I → A) : (qapp S S').Pt z ↔ S.Pt z ∧ S'.Pt z := by
  constructor
  · intro h; exact ⟨⟨fun k => h.s (.inl k), fun k => h.t (.inl k)⟩, ⟨fun k => h.s (.inr k), fun k => h.t (.inr k)⟩⟩
  · rintro ⟨h, h'⟩
    refine ⟨fun k => ?_, fun k => ?_⟩
    · cases k with
      | inl k => exact h.s k
      | inr k => exact h'.s k
    · cases k with
      | inl k => exact h.t k
      | inr k => exact h'.t k

theorem pt_sum (a b c : I) (z : I → A) : (qsum a b c).Pt z ↔ z a + z b = z c := ⟨fun h => h.s (), fun h => ⟨fun _ => h, fun k => k.elim⟩⟩

theorem pt_prod (p q r : I) (z : I → A) : (qprod p q r).Pt z ↔ z p * z q = z r := ⟨fun h => h.t (), fun h => ⟨fun k => k.elim, fun _ => h⟩⟩

theorem pt_nil (z : I → A) : (qnil : Qs I Empty Empty).Pt z := ⟨fun k => k.elim, fun k => k.elim⟩

theorem pt_sig {R : Type} {Kf Pf : R → Type} (S : ∀ j, Qs I (Kf j) (Pf j)) (z : I → A) : (qsig S).Pt z ↔ ∀ j, (S j).Pt z :=
  ⟨fun h j => ⟨fun k => h.s ⟨j, k⟩, fun k => h.t ⟨j, k⟩⟩, fun h => ⟨fun k => (h k.1).s k.2, fun k => (h k.1).t k.2⟩⟩

theorem pt_chain {k : ℕ} (u : Fin (k + 1) → A) : (chain k).Pt u ↔ ∀ j : Fin k, u j.castSucc + u 0 = u j.succ :=
  ⟨fun h => h.s, fun h => ⟨h, fun k => k.elim⟩⟩

theorem chain_iff {k : ℕ} (u : Fin (k + 1) → A) : (∀ j : Fin k, u j.castSucc + u 0 = u j.succ) ↔ ∀ j : Fin (k + 1), u j = (((j : ℕ) : A) + 1) * u 0 := by
  constructor
  · intro h j
    induction j using Fin.induction with
    | zero => simp
    | succ j ih => rw [← h j, ih, Fin.val_succ, Fin.val_castSucc]; push_cast; ring
  · intro h j
    rw [h j.castSucc, h j.succ, Fin.val_succ, Fin.val_castSucc]; push_cast; ring

end

section

variable {A : Type} [CommRing A] [Algebra ℝ A]
/-- the value of an expression -/
noncomputable def ev : Ex n → (Fin n → A) → A
  | .var i, y => y i
  | .zero, _ => 0
  | .add e f, y => ev e y + ev f y
  | .mul e f, y => ev e y * ev f y
  | .neg e, y => -ev e y
  | .dvd k e, y => algebraMap ℝ A (1 / ((k : ℝ) + 1)) * ev e y

/-- the values of the inner names -/
noncomputable def xt : (e : Ex n) → (Fin n → A) → T e → A
  | .var _, _, t => Empty.elim t
  | .zero, _, _ => 0
  | .add e f, y, t => Sum.elim (xt e y) (Sum.elim (xt f y) fun _ => ev e y + ev f y) t
  | .mul e f, y, t => Sum.elim (xt e y) (Sum.elim (xt f y) fun _ => ev e y * ev f y) t
  | .neg e, y, t => Sum.elim (xt e y) (fun b => cond b (-ev e y) 0) t
  | .dvd k e, y, t => Sum.elim (xt e y) (Sum.elim (fun j : Fin (k + 1) => (((j : ℕ) : A) + 1) * ev (.dvd k e) y) fun _ => 0) t

end

/-- the output name -/
def out : (e : Ex n) → Fin n ⊕ T e
  | .var i => Sum.inl i
  | .zero => Sum.inr ()
  | .add _ _ => Sum.inr (Sum.inr (Sum.inr ()))
  | .mul _ _ => Sum.inr (Sum.inr (Sum.inr ()))
  | .neg _ => Sum.inr (Sum.inr true)
  | .dvd _ _ => Sum.inr (Sum.inr (Sum.inl 0))

/-- the two embeddings of the names of a part -/
def e1 {U V : Type} : Fin n ⊕ U → Fin n ⊕ (U ⊕ V) := Sum.map id Sum.inl

def e2 {U V W : Type} : Fin n ⊕ V → Fin n ⊕ (U ⊕ (V ⊕ W)) := Sum.map id fun t => Sum.inr (Sum.inl t)

/-- THE SYSTEM OF AN EXPRESSION -/
def sys : (e : Ex n) → Qs (Fin n ⊕ T e) (KT e) (PT e)
  | .var _ => qnil
  | .zero => qsum (Sum.inr ()) (Sum.inr ()) (Sum.inr ())
  | .add e f => qapp (qmap (e1 (V := T f ⊕ Unit)) (sys e)) (qapp (qmap (e2 (U := T e) (W := Unit)) (sys f))
      (qsum (e1 (V := T f ⊕ Unit) (out e)) (e2 (U := T e) (W := Unit) (out f)) (Sum.inr (Sum.inr (Sum.inr ())))))
  | .mul e f => qapp (qmap (e1 (V := T f ⊕ Unit)) (sys e)) (qapp (qmap (e2 (U := T e) (W := Unit)) (sys f))
      (qprod (e1 (V := T f ⊕ Unit) (out e)) (e2 (U := T e) (W := Unit) (out f)) (Sum.inr (Sum.inr (Sum.inr ())))))
  | .neg e => qapp (qmap (e1 (V := Bool)) (sys e)) (qapp (qsum (Sum.inr (Sum.inr false)) (Sum.inr (Sum.inr false)) (Sum.inr (Sum.inr false)))
      (qsum (e1 (V := Bool) (out e)) (Sum.inr (Sum.inr true)) (Sum.inr (Sum.inr false))))
  | .dvd k e => qapp (qmap (e1 (V := Fin (k + 1) ⊕ Unit)) (sys e)) (qapp (qmap (fun j => Sum.inr (Sum.inr (Sum.inl j))) (chain k))
      (qapp (qsum (Sum.inr (Sum.inr (Sum.inr ()))) (Sum.inr (Sum.inr (Sum.inr ()))) (Sum.inr (Sum.inr (Sum.inr ()))))
        (qsum (Sum.inr (Sum.inr (Sum.inl (Fin.last k)))) (Sum.inr (Sum.inr (Sum.inr ()))) (e1 (V := Fin (k + 1) ⊕ Unit) (out e)))))

section

variable {A : Type} [CommRing A] [Algebra ℝ A]
theorem inv_k (k : ℕ) : algebraMap ℝ A (1 / ((k : ℝ) + 1)) * ((k : A) + 1) = 1 := by
  have : ((k : A) + 1) = algebraMap ℝ A ((k : ℝ) + 1) := by simp
  rw [this, ← map_mul, one_div, inv_mul_cancel₀ (by positivity), map_one]

/-- the output has the value of the expression -/
theorem vo (e : Ex n) (y : Fin n → A) : Sum.elim y (xt e y) (out e) = ev e y := by
  cases e with
  | var i => rfl
  | zero => rfl
  | add e f => rfl
  | mul e f => rfl
  | neg e => rfl
  | dvd k e =>
    show ((((0 : Fin (k + 1)) : ℕ) : A) + 1) * ev (Ex.dvd k e) y = ev (Ex.dvd k e) y
    simp

theorem vo'' (e : Ex n) {z : Fin n ⊕ T e → A} (h : ∀ t, z (Sum.inr t) = xt e (fun i => z (Sum.inl i)) t) : z (out e) = ev e (fun i => z (Sum.inl i)) := by
  have hz : z = Sum.elim (fun i => z (Sum.inl i)) (xt e (fun i => z (Sum.inl i))) := by
    funext o
    cases o with
    | inl i => rfl
    | inr t => exact h t
  calc z (out e) = Sum.elim (fun i => z (Sum.inl i)) (xt e (fun i => z (Sum.inl i))) (out e) := congrFun hz (out e)
    _ = ev e (fun i => z (Sum.inl i)) := vo e _

end

section

variable {A : Type} [CommRing A]
theorem pt_zero (z : Fin n ⊕ T (.zero : Ex n) → A) : (sys (.zero : Ex n)).Pt z ↔ z (Sum.inr ()) + z (Sum.inr ()) = z (Sum.inr ()) := pt_sum _ _ _ z

theorem pt_add (e f : Ex n) (z : Fin n ⊕ T (.add e f) → A) : (sys (.add e f)).Pt z ↔
    (sys e).Pt (z ∘ e1) ∧ (sys f).Pt (z ∘ e2) ∧ z (e1 (out e)) + z (e2 (out f)) = z (Sum.inr (Sum.inr (Sum.inr ()))) :=
  (pt_app _ _ z).trans (and_congr (pt_map _ _ z) ((pt_app _ _ z).trans (and_congr (pt_map _ _ z) (pt_sum _ _ _ z))))

theorem pt_mul (e f : Ex n) (z : Fin n ⊕ T (.mul e f) → A) : (sys (.mul e f)).Pt z ↔
    (sys e).Pt (z ∘ e1) ∧ (sys f).Pt (z ∘ e2) ∧ z (e1 (out e)) * z (e2 (out f)) = z (Sum.inr (Sum.inr (Sum.inr ()))) :=
  (pt_app _ _ z).trans (and_congr (pt_map _ _ z) ((pt_app _ _ z).trans (and_congr (pt_map _ _ z) (pt_prod _ _ _ z))))

theorem pt_neg (e : Ex n) (z : Fin n ⊕ T (.neg e) → A) : (sys (.neg e)).Pt z ↔
    (sys e).Pt (z ∘ e1) ∧ z (Sum.inr (Sum.inr false)) + z (Sum.inr (Sum.inr false)) = z (Sum.inr (Sum.inr false)) ∧
      z (e1 (out e)) + z (Sum.inr (Sum.inr true)) = z (Sum.inr (Sum.inr false)) :=
  (pt_app _ _ z).trans (and_congr (pt_map _ _ z) ((pt_app _ _ z).trans (and_congr (pt_sum _ _ _ z) (pt_sum _ _ _ z))))

theorem pt_dvd (k : ℕ) (e : Ex n) (z : Fin n ⊕ T (.dvd k e) → A) : (sys (.dvd k e)).Pt z ↔
    (sys e).Pt (z ∘ e1) ∧ (∀ j : Fin k, z (Sum.inr (Sum.inr (Sum.inl j.castSucc))) + z (Sum.inr (Sum.inr (Sum.inl 0))) = z (Sum.inr (Sum.inr (Sum.inl j.succ)))) ∧
      z (Sum.inr (Sum.inr (Sum.inr ()))) + z (Sum.inr (Sum.inr (Sum.inr ()))) = z (Sum.inr (Sum.inr (Sum.inr ()))) ∧
      z (Sum.inr (Sum.inr (Sum.inl (Fin.last k)))) + z (Sum.inr (Sum.inr (Sum.inr ()))) = z (e1 (out e)) :=
  (pt_app _ _ z).trans (and_congr (pt_map _ _ z) ((pt_app _ _ z).trans (and_congr ((pt_map _ _ z).trans (pt_chain _))
    ((pt_app _ _ z).trans (and_congr (pt_sum _ _ _ z) (pt_sum _ _ _ z))))))

end

section

variable {A : Type} [CommRing A] [Algebra ℝ A]
/-- THE SOLUTIONS OF THE SYSTEM OF AN EXPRESSION: over each x exactly the values xt e x, over every ℝ-algebra A -/
theorem sys_iff : ∀ (e : Ex n) (z : Fin n ⊕ T e → A), (sys e).Pt z ↔ ∀ t, z (Sum.inr t) = xt e (fun i => z (Sum.inl i)) t := by
  intro e
  induction e with
  | var i => intro z; exact ⟨fun _ t => Empty.elim t, fun _ => pt_nil _⟩
  | zero =>
    intro z
    rw [pt_zero]
    constructor
    · intro h t; cases t; exact add_eq_right.1 h
    · intro h
      have h0 : z (Sum.inr ()) = 0 := h ()
      linear_combination h0
  | add e f ihe ihf =>
    intro z
    rw [pt_add, ihe, ihf]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have q1 : z (e1 (out e)) = ev e (fun i => z (Sum.inl i)) := vo'' e h1
      have q2 : z (e2 (out f)) = ev f (fun i => z (Sum.inl i)) := vo'' f h2
      rintro (t | t | ⟨⟩)
      · exact h1 t
      · exact h2 t
      · show z (Sum.inr (Sum.inr (Sum.inr ()))) = ev e (fun i => z (Sum.inl i)) + ev f (fun i => z (Sum.inl i))
        linear_combination q1 + q2 - h3
    · intro h
      refine ⟨fun t => h (Sum.inl t), fun t => h (Sum.inr (Sum.inl t)), ?_⟩
      have q1 : z (e1 (out e)) = ev e (fun i => z (Sum.inl i)) := vo'' e (z := z ∘ e1) (fun t => h (Sum.inl t))
      have q2 : z (e2 (out f)) = ev f (fun i => z (Sum.inl i)) := vo'' f (z := z ∘ e2) (fun t => h (Sum.inr (Sum.inl t)))
      have q3 : z (Sum.inr (Sum.inr (Sum.inr ()))) = ev e (fun i => z (Sum.inl i)) + ev f (fun i => z (Sum.inl i)) := h (Sum.inr (Sum.inr ()))
      linear_combination q1 + q2 - q3
  | mul e f ihe ihf =>
    intro z
    rw [pt_mul, ihe, ihf]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have q1 : z (e1 (out e)) = ev e (fun i => z (Sum.inl i)) := vo'' e h1
      have q2 : z (e2 (out f)) = ev f (fun i => z (Sum.inl i)) := vo'' f h2
      rintro (t | t | ⟨⟩)
      · exact h1 t
      · exact h2 t
      · show z (Sum.inr (Sum.inr (Sum.inr ()))) = ev e (fun i => z (Sum.inl i)) * ev f (fun i => z (Sum.inl i))
        rw [← q1, ← q2, h3]
    · intro h
      refine ⟨fun t => h (Sum.inl t), fun t => h (Sum.inr (Sum.inl t)), ?_⟩
      have q1 : z (e1 (out e)) = ev e (fun i => z (Sum.inl i)) := vo'' e (z := z ∘ e1) (fun t => h (Sum.inl t))
      have q2 : z (e2 (out f)) = ev f (fun i => z (Sum.inl i)) := vo'' f (z := z ∘ e2) (fun t => h (Sum.inr (Sum.inl t)))
      have q3 : z (Sum.inr (Sum.inr (Sum.inr ()))) = ev e (fun i => z (Sum.inl i)) * ev f (fun i => z (Sum.inl i)) := h (Sum.inr (Sum.inr ()))
      rw [q1, q2, q3]
  | neg e ihe =>
    intro z
    rw [pt_neg, ihe]
    constructor
    · rintro ⟨h1, h2, h3⟩
      have q1 : z (e1 (out e)) = ev e (fun i => z (Sum.inl i)) := vo'' e h1
      have z0 := add_eq_right.1 h2
      rintro (t | b)
      · exact h1 t
      · cases b
        · exact z0
        · show z (Sum.inr (Sum.inr true)) = -ev e (fun i => z (Sum.inl i))
          linear_combination h3 + z0 - q1
    · intro h
      have q1 : z (e1 (out e)) = ev e (fun i => z (Sum.inl i)) := vo'' e (z := z ∘ e1) (fun t => h (Sum.inl t))
      have a0 : z (Sum.inr (Sum.inr false)) = 0 := h (Sum.inr false)
      have a1 : z (Sum.inr (Sum.inr true)) = -ev e (fun i => z (Sum.inl i)) := h (Sum.inr true)
      refine ⟨fun t => h (Sum.inl t), ?_, ?_⟩
      · linear_combination a0
      · linear_combination q1 + a1 - a0
  | dvd k e ihe =>
    intro z
    rw [pt_dvd, ihe]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have q1 : z (e1 (out e)) = ev e (fun i => z (Sum.inl i)) := vo'' e h1
      have z0 := add_eq_right.1 h3
      have ch : ∀ j : Fin (k + 1), z (Sum.inr (Sum.inr (Sum.inl j))) = (((j : ℕ) : A) + 1) * z (Sum.inr (Sum.inr (Sum.inl 0))) :=
        (chain_iff (fun j => z (Sum.inr (Sum.inr (Sum.inl j))))).1 h2
      have hl := ch (Fin.last k)
      rw [Fin.val_last] at hl
      have c0 : z (Sum.inr (Sum.inr (Sum.inl 0))) = algebraMap ℝ A (1 / ((k : ℝ) + 1)) * ev e (fun i => z (Sum.inl i)) := by
        linear_combination (algebraMap ℝ A (1 / ((k : ℝ) + 1))) * (q1 + h4 - hl - z0) - z (Sum.inr (Sum.inr (Sum.inl 0))) * inv_k (A := A) k
      rintro (t | j | ⟨⟩)
      · exact h1 t
      · show z (Sum.inr (Sum.inr (Sum.inl j))) = (((j : ℕ) : A) + 1) * (algebraMap ℝ A (1 / ((k : ℝ) + 1)) * ev e (fun i => z (Sum.inl i)))
        linear_combination ch j + (((j : ℕ) : A) + 1) * c0
      · exact z0
    · intro h
      have hj : ∀ j : Fin (k + 1), z (Sum.inr (Sum.inr (Sum.inl j))) = (((j : ℕ) : A) + 1) * (algebraMap ℝ A (1 / ((k : ℝ) + 1)) * ev e (fun i => z (Sum.inl i))) :=
        fun j => h (Sum.inr (Sum.inl j))
      have hz : z (Sum.inr (Sum.inr (Sum.inr ()))) = 0 := h (Sum.inr (Sum.inr ()))
      refine ⟨fun t => h (Sum.inl t), fun j => ?_, ?_, ?_⟩
      · have a1 := hj j.castSucc
        have a2 := hj 0
        have a3 := hj j.succ
        rw [Fin.val_castSucc] at a1
        rw [Fin.val_zero] at a2
        rw [Fin.val_succ] at a3
        push_cast at a1 a2 a3
        linear_combination a1 + a2 - a3
      · linear_combination hz
      · have q1 : z (e1 (out e)) = ev e (fun i => z (Sum.inl i)) := vo'' e (z := z ∘ e1) (fun t => h (Sum.inl t))
        have a := hj (Fin.last k)
        rw [Fin.val_last] at a
        linear_combination a + hz - q1 + ev e (fun i => z (Sum.inl i)) * inv_k (A := A) k

/-! ## Naturality and the point 0 -/
theorem ev_map {B : Type} [CommRing B] [Algebra ℝ B] (φ : A →ₐ[ℝ] B) (y : Fin n → A) (e : Ex n) : ev e (fun i => φ (y i)) = φ (ev e y) := by
  induction e with
  | var i => rfl
  | zero => simp [ev]
  | add e f ihe ihf => simp [ev, ihe, ihf]
  | mul e f ihe ihf => simp [ev, ihe, ihf]
  | neg e ihe => simp [ev, ihe]
  | dvd k e ihe => simp only [ev, ihe, map_mul, AlgHom.commutes]

theorem xt_map {B : Type} [CommRing B] [Algebra ℝ B] (φ : A →ₐ[ℝ] B) (y : Fin n → A) (e : Ex n) : ∀ t, xt e (fun i => φ (y i)) t = φ (xt e y t) := by
  induction e with
  | var i => intro t; exact Empty.elim t
  | zero => intro t; simp [xt]
  | add e f ihe ihf =>
    rintro (t | t | ⟨⟩)
    · exact ihe t
    · exact ihf t
    · show ev e _ + ev f _ = φ (ev e y + ev f y)
      rw [map_add, ev_map, ev_map]
  | mul e f ihe ihf =>
    rintro (t | t | ⟨⟩)
    · exact ihe t
    · exact ihf t
    · show ev e _ * ev f _ = φ (ev e y * ev f y)
      rw [map_mul, ev_map, ev_map]
  | neg e ihe =>
    rintro (t | b)
    · exact ihe t
    · cases b
      · show (0 : B) = φ 0; simp
      · show -ev e _ = φ (-ev e y); rw [map_neg, ev_map]
  | dvd k e ihe =>
    rintro (t | j | ⟨⟩)
    · exact ihe t
    · show (((j : ℕ) : B) + 1) * ev (.dvd k e) _ = φ ((((j : ℕ) : A) + 1) * ev (.dvd k e) y)
      rw [ev_map, map_mul, map_add, map_natCast, map_one]
    · show (0 : B) = φ 0; simp

/-! ## Polynomials -/

/-- k times e -/
def nsm : ℕ → Ex n → Ex n
  | 0, _ => .zero
  | k + 1, e => .add (nsm k e) e

/-- m times e, m an integer -/
def zsm : ℤ → Ex n → Ex n
  | .ofNat k, e => nsm k e
  | .negSucc k, e => .neg (nsm (k + 1) e)

/-- q times e, q rational -/
def qsm (q : ℚ) (e : Ex n) : Ex n := zsm q.num (.dvd (q.den - 1) e)

theorem ev_nsm (k : ℕ) (e : Ex n) (y : Fin n → A) : ev (nsm k e) y = (k : A) * ev e y := by
  induction k with
  | zero => simp [nsm, ev]
  | succ k ih => simp only [nsm, ev, ih]; push_cast; ring

theorem ev_zsm (m : ℤ) (e : Ex n) (y : Fin n → A) : ev (zsm m e) y = (m : A) * ev e y := by
  cases m with
  | ofNat k => simp [zsm, ev_nsm]
  | negSucc k => simp only [zsm, ev, ev_nsm, Int.cast_negSucc]; push_cast; ring

theorem ev_qsm (q : ℚ) (e : Ex n) (y : Fin n → A) : ev (qsm q e) y = algebraMap ℝ A (algebraMap ℚ ℝ q) * ev e y := by
  simp only [qsm, ev_zsm, ev]
  have h1 : 1 ≤ q.den := q.den_pos
  have hd : ((q.den - 1 : ℕ) : ℝ) + 1 = q.den := by rw [Nat.cast_sub h1]; push_cast; ring
  have hz : (q.num : A) = algebraMap ℝ A (q.num : ℝ) := by simp
  rw [hd, hz, ← mul_assoc, ← map_mul]
  congr 2
  rw [show algebraMap ℚ ℝ q = (q : ℝ) by simp, Rat.cast_def]
  ring

/-- the value of a polynomial over ℚ at a point of an ℝ-algebra -/
noncomputable def pev (g : MvPolynomial (Fin n) ℚ) (x : Fin n → A) : A := aeval x (map (algebraMap ℚ ℝ) g)

end

/-- EACH POLYNOMIAL IS ITS CONSTANT TERM PLUS AN EXPRESSION, over every ℝ-algebra -/
theorem toEx (g : MvPolynomial (Fin n) ℚ) : ∃ e : Ex n, ∀ (A : Type) [CommRing A] [Algebra ℝ A] (x : Fin n → A), pev g x = algebraMap ℝ A (algebraMap ℚ ℝ (constantCoeff g)) + ev e x := by
  refine MvPolynomial.induction_on (motive := fun g => ∃ e : Ex n, ∀ (A : Type) [CommRing A] [Algebra ℝ A] (x : Fin n → A),
    pev g x = algebraMap ℝ A (algebraMap ℚ ℝ (constantCoeff g)) + ev e x) g ?_ ?_ ?_
  · intro a
    exact ⟨.zero, fun A _ _ x => by simp [pev, ev]⟩
  · rintro p q ⟨e, he⟩ ⟨f, hf⟩
    refine ⟨.add e f, fun A _ _ x => ?_⟩
    have h1 : pev (p + q) x = pev p x + pev q x := by simp [pev]
    rw [h1, he A x, hf A x]
    simp only [ev, map_add]
    ring
  · rintro p i ⟨e, he⟩
    refine ⟨.add (qsm (constantCoeff p) (.var i)) (.mul e (.var i)), fun A _ _ x => ?_⟩
    have h1 : pev (p * X i) x = pev p x * x i := by simp [pev]
    rw [h1, he A x]
    simp only [ev, ev_qsm, map_mul, constantCoeff_X, mul_zero, map_zero, zero_add]
    ring

section

variable {r : ℕ} (es : Fin r → Ex n)
abbrev FI := Fin n ⊕ (Σ j : Fin r, T (es j))

abbrev FK := Σ j : Fin r, KT (es j) ⊕ Unit

abbrev FP := Σ j : Fin r, PT (es j) ⊕ Empty

/-- the names of the part j -/
def ij (j : Fin r) : Fin n ⊕ T (es j) → FI es := Sum.map id fun t => (⟨j, t⟩ : Σ j : Fin r, T (es j))

/-- THE SYSTEM OF A FAMILY: each expression with its inner names, and its output is 0 -/
def fs : Qs (FI es) (FK es) (FP es) :=
  qsig (Kf := fun j => KT (es j) ⊕ Unit) (Pf := fun j => PT (es j) ⊕ Empty) fun j =>
    qapp (qmap (ij es j) (sys (es j))) (qsum (ij es j (out (es j))) (ij es j (out (es j))) (ij es j (out (es j))))

variable {A : Type} [CommRing A] [Algebra ℝ A]
/-- THE SOLUTIONS OF THE FAMILY SYSTEM: the x with es j (x) = 0 for all j, each with its unique inner names -/
theorem fs_iff (z : FI es → A) : (fs es).Pt z ↔ (∀ j t, z (Sum.inr ⟨j, t⟩) = xt (es j) (fun i => z (Sum.inl i)) t) ∧ ∀ j, ev (es j) (fun i => z (Sum.inl i)) = 0 := by
  have hj : ∀ j, (qapp (qmap (ij es j) (sys (es j))) (qsum (ij es j (out (es j))) (ij es j (out (es j))) (ij es j (out (es j))))).Pt z ↔
      (∀ t, z (Sum.inr ⟨j, t⟩) = xt (es j) (fun i => z (Sum.inl i)) t) ∧ ev (es j) (fun i => z (Sum.inl i)) = 0 := by
    intro j
    rw [pt_app, pt_map, sys_iff, pt_sum]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have q : z (ij es j (out (es j))) = ev (es j) (fun i => z (Sum.inl i)) := vo'' (es j) (z := z ∘ ij es j) h1
      rw [← q]
      exact add_eq_right.1 h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have q : z (ij es j (out (es j))) = ev (es j) (fun i => z (Sum.inl i)) := vo'' (es j) (z := z ∘ ij es j) h1
      rw [q, h2, add_zero]
  refine (pt_sig _ z).trans ?_
  exact ⟨fun h => ⟨fun j => ((hj j).1 (h j)).1, fun j => ((hj j).1 (h j)).2⟩, fun ⟨h1, h2⟩ j => (hj j).2 ⟨h1 j, h2 j⟩⟩

end

end PT4.LocShp
