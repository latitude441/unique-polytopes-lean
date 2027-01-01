/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.GridForms.Model
public import Library.GridForms.Planes

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Proposition 8.2, parts (a) and (c), with (4.1) of part (b), Projectively unique polytopes in every dimension at least four: their number and their fields of realization.

Objects. Columns x_0 < ... < x_(n-1) and rows z_0 < ... < z_(m-1) are real numbers, and CC is a set of caps, that is, functions la (x-c)^2 + mu (z-d)^2 - rho. A cell (t,r) is open if no cap is negative there. (G2) says that each row and each column has at least three open cells. (G3) says that for each row r with 1 <= r <= m-2 there are three indices i <= n-2, not equal and not neighbours modulo n, such that the four cells of the columns i, i+1 and the rows r-1, r+1 are open and in the rim of one cap, and the same with rows and columns exchanged. (G4) says that the open cells are connected through common rows and columns. The names of the vertices are v_t (t modulo n), u_r (r modulo m) and the caps. Inc8(t,r) is the set v_(t-1), v_t, u_(r-1), u_r and the caps with the cell in the rim. IsModel says that p is the vertex family of a polytope as in Lemma 8.1: the coefficient vectors vec8 of the functions are carried by a linear bijection to positive multiples of (1, p), and each open cell gives a facet with the vertices Inc8(t,r). Let q be a family of points with an isomorphism sigma from the face lattice of p, and let X(y) = (1, q(sigma(y))) (Xq). V and U are the spans of the X(v_t) and of the X(u_r). For open cells a form psi(t,r) is a facet form (CellForms8) if it is 0 on X(y) for y in Inc8(t,r) and positive for the other y.

key0. The two ways to state "nonnegative, and 0 exactly under p" are equivalent.
forms8. For an open cell Inc8(t,r) is a face of p, so its image is a face of q, and the affine function of this face gives the form.
cast_succ, apart_of. Facts on residues.
tabs. The forms satisfy the hypotheses of the table (Tab) that the imported file uses, once for the columns and once for the rows. The values at the v_t and u_r are those of the forms; the vector of a cap is not a multiple of a vector X(v_t), by hypothesis; for two excluded columns each row has an open cell in a third column, by (G2); and (G3) gives the three caps for each row that is not the first or the last one.
conn_of. Let a and b be functions on the columns and on the rows with values in {-1, 0, 1} such that a(t) = b(r) at each open cell. Along one step between open cells in one row or one column the value of a does not change. So by (G4) a is constant on all columns, since each column has an open cell. Each row has an open cell too, so b has the same constant value.
names. If (1, q(sigma y)) = a (1, q(sigma y')), then a = 1 and the points are equal. The points of a polytope are different, so y = y'.

prop_8_2_a. The imported theorem plane gives dim U = 3 and dim V = 3. Its argument is as follows. If u_(r-2), u_(r-1), u_r, u_(r+1) are independent, then for each of the three indices i of (G3) the vertex of the cap is on the facets of the four cells, and this puts v_i into the span E of the four vectors. With v_(i_l) = b_l u_r + c_l u_(r+1) modulo the span of u_(r-2), u_(r-1), the signs of the forms of the three cells (i_k, r-1) show that c_k and c_l have opposite signs for all k different from l, which is impossible for three numbers. So the spans of consecutive triples agree.
The imported theorem centre' gives a vector o in V and U at which all forms of open cells are positive, with V meet U = <o> and V + U = R^5; it uses the connectedness of conn_of. Put psi(t,r) = phi(t,r)/phi(t,r)(o) for the forms phi of forms8. By the imported lemma coef, on V the form phi(t,r) is a number that depends only on t and the vector, times its value at v_(t+1). So the quotient by the value at o does not depend on r. Hence psi(t,r) restricted to V is a form alpha_t, and in the same way psi(t,r) restricted to U is a form beta_r, both with the value 1 at o. This is (4.1).

prop_8_2_c. Let E_V be the plane of the forms on V with the value 1 at o, and let gamma be an affine map from R^2 onto E_V with gamma(x_t, x_t^2) = alpha_t, and gamma' the map for U. For y in V put L(y) = (gamma(0)(y), and the values at y of the linear parts of gamma at the unit vectors) (Lam). So gamma(a,b)(y) = L_0(y) + a L_1(y) + b L_2(y) (lam_val), and L(o) = (1,0,0) (lam_o). If L_1(y) = L_2(y) = 0, then all forms in E_V have the value L_0(y) at y, so y = L_0(y) o (mult_o). Define M on V x U by M(y, y') = (L_0(y) + L'_0(y'), L_1(y), L_2(y), L'_1(y'), L'_2(y')). If y + y' = 0, then y is in V meet U = <o> by part (a), so y = c o, y' = -c o and M(y,y') = 0. So M gives a linear map G on V + U = R^5. It is injective: if M(y,y') = 0, then y = L_0(y) o and y' = -L_0(y) o, so y + y' = 0. As both spaces have the dimension 5, G is a bijection. At an open cell the function G(y+y') has the value gamma(x_t,x_t^2)(y) + gamma'(z_r,z_r^2)(y') = alpha_t(y) + beta_r(y') = psi(t,r)(y+y').
Now let y be the vertex v_t. The function G(X(v_t)) is 0 at all open cells of the columns t and t+1. By (G2) it is a multiple k v_t of the function with this name (ker_v). There is an open cell outside these columns; there both functions are positive, so k > 0. The same holds for u_r. For a rigid cap w with an open rim, G(X(w)) is 0 at all rim cells, so it is k w. If w were 0 at all open cells, it would be a multiple of the function v_0 by ker_v, but the coefficient of z^2 in w is not 0. So some open cell is outside the rim, and k > 0.

=== STATEMENTS
* key0 : For a real number v and a statement p: (p implies v = 0, and not p implies v > 0) if and only if (v >= 0, and v = 0 if and only if p).
  Reader verdict: FAITHFUL
* forms8 : Let p be a model for (n, m, x, z, CC) (IsModel, with n, m >= 1), let q be a family of points of R^4, and let sigma be a bijection of the labels that carries faces of p to faces of q in both directions. Then there are linear forms psi(t,r) on R x R^4 such that, for each open cell (t,r) and each name y, psi(t,r)(1, q(sigma(y))) is 0 if y is in Inc8(t,r) and positive if not. (q need not be a polytope here.)
  Reader verdict: FAITHFUL
* cast_succ : Let n, t be natural numbers with t+1 < n. The representative in {0, ..., n-1} of the residue t+1 modulo n is t+1.
  Reader verdict: FAITHFUL
* tabs : Let n, m >= 5, let (G2) and (G3) hold, let X be a family of vectors of R x R^4 with the names of the vertices as labels such that X(y) = a X(y') for a real number a only if y = y', and let psi be facet forms for X (CellForms8). Then the table conditions Tab hold for the v_t, the u_r, the caps and psi, and also with the parts of columns and rows exchanged. Tab says: at an open cell the form is >= 0 at each v_i, and 0 exactly for i = t-1, t; the same for the u_j; the form is 0 at the caps with the cell in the rim; no cap vector is a multiple of a v_i; each row has, for any two columns, an open cell in another column; and for each row j other than 0 and -1 modulo m there are three columns, pairwise not equal and not neighbours, and caps, such that the cells of the columns i, i+1 and the rows j-1, j+1 are open and in the rim of the cap.
  Reader verdict: FAITHFUL
* conn_of : Let n, m >= 1 and let (G2) and (G4) hold. If a is a function on the residues modulo n and b a function on the residues modulo m, both with values in {-1, 0, 1}, with a(t) = b(r) for each open cell (t,r), then a and b are constant with one common value.
  Reader verdict: FAITHFUL
* names : Let n, m >= 1 be the numbers of the columns and rows, and let q be a polytope in R^4 (affinely spanning, convexly independent) and sigma a bijection from the names of the vertices to its labels. If (1, q(sigma(y))) = a (1, q(sigma(y'))) for a real number a, then y = y'.
  Reader verdict: FAITHFUL
* prop_8_2_a : Let n, m >= 5, let (G2), (G3) and (G4) hold, let p be a model for (n, m, x, z, CC), q a polytope in R^4 and sigma an isomorphism from the face lattice of p to that of q. Then the span V of the vectors (1, q(sigma(v_t))) and the span U of the vectors (1, q(sigma(u_r))) have the dimension 3, and there are linear forms psi(t,r) on R x R^4, a vector o, linear forms alpha_t on V and beta_r on U such that psi are facet forms for the open cells (CellForms8); o is in V and in U; alpha_t(o) = 1 and beta_r(o) = 1 for all t, r; for each open cell psi(t,r) is alpha_t on V and beta_r on U; the intersection of V and U is the span of o; and V + U is the whole space. (Neither (G1) nor the order of the x_t and z_r is a hypothesis.)
  Reader verdict: FAITHFUL
* prop_8_2_c : Let n, m >= 5, let x_t (t < n) and z_r (r < m) be strictly increasing, let all members of CC be caps (la, mu, rho > 0), let (G2), (G3), (G4) hold, let p be a model, q a polytope in R^4 and sigma an isomorphism from the face lattice of p to that of q. Let psi be facet forms for the open cells and let o, alpha, beta satisfy the conditions of part (a) (Centre8). Let gamma be an injective affine map from R^2 to the dual space of V whose image is the set of all forms with the value 1 at o, with gamma(x_t, x_t^2) = alpha_t for all t, and let gamma' be such a map for U with gamma'(z_r, z_r^2) = beta_r for all r. Then there is a linear bijection G from R x R^4 to R^5 (the coefficients of 1, x, x^2, z, z^2) such that the function G(y) has at (x_t, z_r) the value psi(t,r)(y) for all y and all open cells; G carries the vector of each v_t and of each u_r in q to a positive multiple of the coefficient vector of the function with the same name; and for each cap w in CC that is rigid and whose rim cells are all open, G carries the vector of w in q to a positive multiple of the coefficient vector of w. (The two hypotheses that gamma and gamma' are injective are not used in the proof.)
  Reader verdict: FAITHFUL
-/

open Module PT4.Arith

namespace PT4.PapForm

/-- R^5 as R x R^4 -/
abbrev E5 : Type := ℝ × (Fin 4 → ℝ)

section
variable {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set Ell}

/-- the spaces V and U of Q -/
abbrev V8 (X : Nm n m CC → E5) : Submodule ℝ E5 := Submodule.span ℝ (Set.range fun t : ZMod n => X (.inl t))
abbrev U8 (X : Nm n m CC → E5) : Submodule ℝ E5 := Submodule.span ℝ (Set.range fun r : ZMod m => X (.inr (.inl r)))

/-- for each open cell (t,r), psi t r is the form of the corresponding facet: 0 at the vertices v_(t-1), v_t, u_(r-1), u_r and the caps with the cell in the rim, positive at all other vertices -/
def CellForms8 (x z : ℕ → ℝ) (X : Nm n m CC → E5) (ψ : ZMod n → ZMod m → Dual ℝ E5) : Prop :=
  ∀ t r, OpenC x z CC t.val r.val → ∀ y, (Inc8 x z CC t r y → ψ t r (X y) = 0) ∧ (¬ Inc8 x z CC t r y → 0 < ψ t r (X y))

/-- the choice of o, alpha_t, beta_r with (4.1) -/
structure Centre8 (x z : ℕ → ℝ) (X : Nm n m CC → E5) (ψ : ZMod n → ZMod m → Dual ℝ E5) (o : E5) (α : ZMod n → Dual ℝ (V8 X)) (β : ZMod m → Dual ℝ (U8 X)) : Prop where
  oV : o ∈ V8 X
  oU : o ∈ U8 X
  a1 : ∀ t, α t ⟨o, oV⟩ = 1
  b1 : ∀ r, β r ⟨o, oU⟩ = 1
  ra : ∀ t r, OpenC x z CC t.val r.val → ψ t r ∘ₗ (V8 X).subtype = α t
  rb : ∀ t r, OpenC x z CC t.val r.val → ψ t r ∘ₗ (U8 X).subtype = β r

/-- the vertices of Q as vectors, with the names of the vertices of P -/
def Xq {κ : Type} (q : κ → Fin 4 → ℝ) (σ : Nm n m CC ≃ κ) : Nm n m CC → E5 := fun y => (1, q (σ y))

theorem key0 {v : ℝ} {p : Prop} : ((p → v = 0) ∧ (¬ p → 0 < v)) ↔ (0 ≤ v ∧ (v = 0 ↔ p)) := by
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hp : p
    · exact ⟨(h1 hp).ge, fun _ => hp, h1⟩
    · exact ⟨(h2 hp).le, fun e => absurd e (h2 hp).ne', h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2.2, fun hp => lt_of_le_of_ne h1 fun e => hp (h2.1 e.symm)⟩

/-- the forms exist, by the isomorphism -/
theorem forms8 {p : Nm n m CC → Fin 4 → ℝ} (hp : IsModel n m x z CC p) {κ : Type} (q : κ → Fin 4 → ℝ) (σ : Nm n m CC ≃ κ) (hσ : PU6.IsCombIso p q σ) : ∃ ψ, CellForms8 x z (Xq q σ) ψ := by
  have key : ∀ t r, ∃ ψ : Dual ℝ E5, OpenC x z CC t.val r.val → ∀ y, 0 ≤ ψ (Xq q σ y) ∧ (ψ (Xq q σ y) = 0 ↔ Inc8 x z CC t r y) := by
    intro t r
    by_cases o : OpenC x z CC t.val r.val
    · obtain ⟨b, a, h1, h2⟩ := (hσ _).1 (hp.2.2 t r o).2.1
      let L : Dual ℝ E5 := b • LinearMap.fst ℝ ℝ (Fin 4 → ℝ) + ∑ k, a k • (LinearMap.proj k ∘ₗ LinearMap.snd ℝ ℝ (Fin 4 → ℝ))
      have hL : ∀ y, L (1, y) = b + ∑ k, a k * y k := by intro y; simp [L, LinearMap.sum_apply]
      refine ⟨L, fun _ y => ?_⟩
      rw [Xq, hL]
      refine ⟨h1 _, ?_⟩
      have : σ y ∈ σ '' {y | Inc8 x z CC t r y} ↔ σ y ∈ {i | b + ∑ k, a k * q i k = 0} := by rw [h2]
      rw [Set.mem_image_equiv, Equiv.symm_apply_apply] at this
      exact this.symm
    · exact ⟨0, fun h => absurd h o⟩
  choose ψ hψ using key
  exact ⟨ψ, fun t r o y => key0.2 (hψ t r o y)⟩

theorem cast_succ {n t : ℕ} (h : t + 1 < n) : ((t : ZMod n) + 1).val = t + 1 := by rw [← Nat.cast_succ, ZMod.val_natCast_of_lt h]

theorem apart_of {n a b : ℕ} (hn : 5 ≤ n) (ha : a + 2 ≤ n) (hb : b + 2 ≤ n) (h : a ≠ b ∧ ¬ Nb n a b) : PT4.Red.Apart (a : ZMod n) (b : ZMod n) := by
  have q : ∀ a b : ℕ, ((a : ZMod n) = (b : ZMod n)) ↔ a ≡ b [MOD n] := fun a b => ZMod.natCast_eq_natCast_iff a b n
  refine ⟨fun e => h.1 (Nat.ModEq.eq_of_lt_of_lt ((q _ _).1 e) (by omega) (by omega)), fun e => h.2 (.inr ((q _ _).1 (by push_cast; exact e.symm))), fun e => h.2 (.inl ((q _ _).1 (by push_cast; exact e.symm)))⟩

/-- the table of Q for the rows and for the columns -/
theorem tabs (hn : 5 ≤ n) (hm : 5 ≤ m) (g2 : G2 n m x z CC) (g3 : G3 n m x z CC) {X : Nm n m CC → E5} (hX : ∀ y y' (a : ℝ), X y = a • X y' → y = y')
    {ψ : ZMod n → ZMod m → Dual ℝ E5} (hψ : CellForms8 x z X ψ) :
    Tab (fun t : ZMod n => X (.inl t)) (fun r : ZMod m => X (.inr (.inl r))) (fun w : CC => X (.inr (.inr w))) ψ (fun t r => OpenC x z CC t.val r.val) (fun w t r => w.1.F (x t.val) (z r.val) = 0) ∧
    Tab (fun r : ZMod m => X (.inr (.inl r))) (fun t : ZMod n => X (.inl t)) (fun w : CC => X (.inr (.inr w))) (fun r t => ψ t r) (fun r t => OpenC x z CC t.val r.val) (fun w r t => w.1.F (x t.val) (z r.val) = 0) := by
  have pick : ∀ {q : ℕ} [NeZero q] {A : ℕ → Prop}, 3 ≤ {t | t < q ∧ A t}.ncard → ∀ a b : ZMod q, ∃ t : ZMod q, A t.val ∧ t ≠ a ∧ t ≠ b := by
    intro q _ A h a b
    obtain ⟨u, v, w, hu, hv, hw, h1, h2, h3⟩ := three_of h
    have c : ∀ {u v}, u ∈ {t | t < q ∧ A t} → v ∈ {t | t < q ∧ A t} → u ≠ v → (u : ZMod q) ≠ v := fun hu hv ne e => ne (by
      have := congrArg ZMod.val e; rwa [ZMod.val_natCast_of_lt hu.1, ZMod.val_natCast_of_lt hv.1] at this)
    obtain ⟨t, ht, t1, t2⟩ := PT4.Arith.pick3 (P := fun t : ZMod q => A t.val) (u := (u : ZMod q)) (v := (v : ZMod q)) (w := (w : ZMod q)) (by rw [ZMod.val_natCast_of_lt hu.1]; exact hu.2) (by rw [ZMod.val_natCast_of_lt hv.1]; exact hv.2)
      (by rw [ZMod.val_natCast_of_lt hw.1]; exact hw.2) (c hu hv h1) (c hu hw h2) (c hv hw h3) a b
    exact ⟨t, ht, t1, t2⟩
  have inner : ∀ {q : ℕ} [NeZero q] (j : ZMod q), 5 ≤ q → j ≠ 0 → j ≠ -1 → 1 ≤ j.val ∧ j.val + 2 ≤ q ∧ (j - 1).val = j.val - 1 ∧ (j + 1).val = j.val + 1 := by
    intro q _ j hq j0 j1
    have hj := ZMod.val_lt j
    have ej : ((j.val : ℕ) : ZMod q) = j := ZMod.natCast_zmod_val j
    have a : 1 ≤ j.val := by
      rcases Nat.eq_zero_or_pos j.val with h | h
      · exact absurd ((ZMod.val_eq_zero j).1 h) j0
      · exact h
    have b : j.val + 2 ≤ q := by
      by_contra k
      refine j1 ?_
      have : ((j.val + 1 : ℕ) : ZMod q) = 0 := by rw [show j.val + 1 = q by omega, ZMod.natCast_self]
      push_cast at this; rw [ej] at this
      exact eq_neg_of_add_eq_zero_left this
    refine ⟨a, b, ?_, ?_⟩
    · have : j - 1 = ((j.val - 1 : ℕ) : ZMod q) := by rw [Nat.cast_sub a, ej, Nat.cast_one]
      rw [this, ZMod.val_natCast_of_lt (by omega)]
    · have : j + 1 = ((j.val + 1 : ℕ) : ZMod q) := by push_cast; rw [ej]
      rw [this, ZMod.val_natCast_of_lt (by omega)]
  have K := fun t r o y => key0.1 (hψ t r o y)
  refine ⟨⟨fun t r o i => K t r o (.inl i), fun t r o j => K t r o (.inr (.inl j)), fun t r o w h => (hψ t r o (.inr (.inr w))).1 h, fun w i a e => by have := hX _ _ a e; simp at this,
      fun r a b => pick (g2.1 r.val (ZMod.val_lt r)) a b, fun j j0 j1 => ?_⟩,
    ⟨fun r t o i => K t r o (.inr (.inl i)), fun r t o j => K t r o (.inl j), fun r t o w h => (hψ t r o (.inr (.inr w))).1 h, fun w i a e => by have := hX _ _ a e; simp at this,
      fun t a b => pick (g2.2 t.val (ZMod.val_lt t)) a b, fun j j0 j1 => ?_⟩⟩
  · obtain ⟨a, b, c, d⟩ := inner j hm j0 j1
    obtain ⟨i, i1, i2, i3⟩ := g3.1 j.val a b
    choose w hw D using i3
    refine ⟨fun k => (i k : ZMod n), fun k => ⟨w k, hw k⟩, fun k l kl => apart_of hn (i1 k) (i1 l) (i2 k l kl), fun k t ht r hr => ?_⟩
    have i1k := i1 k
    refine D k t.val ?_ r.val ?_
    · rcases ht with rfl | rfl
      exacts [.inl (ZMod.val_natCast_of_lt (by omega)), .inr (cast_succ (by omega))]
    · rcases hr with rfl | rfl
      exacts [.inl c, .inr d]
  · obtain ⟨a, b, c, d⟩ := inner j hn j0 j1
    obtain ⟨i, i1, i2, i3⟩ := g3.2 j.val a b
    choose w hw D using i3
    refine ⟨fun k => (i k : ZMod m), fun k => ⟨w k, hw k⟩, fun k l kl => apart_of hm (i1 k) (i1 l) (i2 k l kl), fun k r hr t ht => ?_⟩
    have i1k := i1 k
    refine D k t.val ?_ r.val ?_
    · rcases ht with rfl | rfl
      exacts [.inl c, .inr d]
    · rcases hr with rfl | rfl
      exacts [.inl (ZMod.val_natCast_of_lt (by omega)), .inr (cast_succ (by omega))]

omit [NeZero n] [NeZero m] in
/-- (G4) for functions that are constant on the open cells of each row and of each column -/
theorem conn_of [NeZero n] [NeZero m] (g2 : G2 n m x z CC) (g4 : G4 n m x z CC) : PT4.Red.Conn (fun (t : ZMod n) (r : ZMod m) => OpenC x z CC t.val r.val) := by
  intro a b h
  have rows : ∀ r : ZMod m, ∃ t : ZMod n, OpenC x z CC t.val r.val := fun r => by
    obtain ⟨u, -, -, hu, -⟩ := three_of (g2.1 r.val (ZMod.val_lt r))
    exact ⟨(u : ZMod n), by rw [ZMod.val_natCast_of_lt hu.1]; exact hu.2⟩
  have cols : ∀ t : ZMod n, ∃ r : ZMod m, OpenC x z CC t.val r.val := fun t => by
    obtain ⟨u, -, -, hu, -⟩ := three_of (g2.2 t.val (ZMod.val_lt t))
    exact ⟨(u : ZMod m), by rw [ZMod.val_natCast_of_lt hu.1]; exact hu.2⟩
  have st : ∀ p q : ℕ × ℕ, Join n m x z CC p q → a (p.1 : ZMod n) = a (q.1 : ZMod n) := by
    rintro ⟨p1, p2⟩ ⟨q1, q2⟩ ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7⟩
    rcases h7 with rfl | h7
    · rfl
    · have h7 : p2 = q2 := h7
      subst h7
      have k1 : OpenC x z CC (p1 : ZMod n).val (p2 : ZMod m).val := by rw [ZMod.val_natCast_of_lt (show p1 < n from h1), ZMod.val_natCast_of_lt (show p2 < m from h2)]; exact h3
      have k2 : OpenC x z CC (q1 : ZMod n).val (p2 : ZMod m).val := by rw [ZMod.val_natCast_of_lt (show q1 < n from h4), ZMod.val_natCast_of_lt (show p2 < m from h2)]; exact h6
      exact (h _ _ k1).trans (h _ _ k2).symm
  have path : ∀ p q : ℕ × ℕ, Relation.ReflTransGen (Join n m x z CC) p q → a (p.1 : ZMod n) = a (q.1 : ZMod n) := by
    intro p q hpq
    induction hpq with
    | refl => rfl
    | tail _ hj ih => exact ih.trans (st _ _ hj)
  obtain ⟨r0, h0⟩ := cols 0
  have A : ∀ t, a t = a 0 := by
    intro t
    obtain ⟨r, hr⟩ := cols t
    have := path (t.val, r.val) ((0 : ZMod n).val, r0.val) (g4 _ _ ⟨ZMod.val_lt t, ZMod.val_lt r, hr⟩ ⟨ZMod.val_lt 0, ZMod.val_lt r0, h0⟩)
    simp only [ZMod.natCast_zmod_val] at this
    exact this
  refine ⟨a 0, A, fun r => ?_⟩
  obtain ⟨t, ht⟩ := rows r
  rw [← h t r ht, A]

theorem names (P : Nm n m CC → Fin 4 → ℝ) {κ : Type} {q : κ → Fin 4 → ℝ} (hq : PU6.IsPolytope q) (σ : Nm n m CC ≃ κ) : ∀ y y' (a : ℝ), Xq q σ y = a • Xq q σ y' → y = y' := by
  intro y y' a e
  have a1 : (1 : ℝ) = a * 1 := congrArg Prod.fst e
  have a2 : q (σ y) = a • q (σ y') := congrArg Prod.snd e
  rw [mul_one] at a1
  rw [← a1, one_smul] at a2
  exact σ.injective (hq.2.injective a2)

/-- PROPOSITION 8.2 (a), and (4.1) of (b): dim V = dim U = 3, V meet U is a line span o, V + U = R^5, and the forms can be chosen with (4.1) -/
theorem prop_8_2_a (hn : 5 ≤ n) (hm : 5 ≤ m) (g2 : G2 n m x z CC) (g3 : G3 n m x z CC) (g4 : G4 n m x z CC) {p : Nm n m CC → Fin 4 → ℝ} (hp : IsModel n m x z CC p)
    {κ : Type} (q : κ → Fin 4 → ℝ) (hq : PU6.IsPolytope q) (σ : Nm n m CC ≃ κ) (hσ : PU6.IsCombIso p q σ) :
    finrank ℝ (V8 (Xq q σ)) = 3 ∧ finrank ℝ (U8 (Xq q σ)) = 3 ∧ ∃ (ψ : ZMod n → ZMod m → Dual ℝ E5) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ))),
      CellForms8 x z (Xq q σ) ψ ∧ Centre8 x z (Xq q σ) ψ o α β ∧ V8 (Xq q σ) ⊓ U8 (Xq q σ) = Submodule.span ℝ {o} ∧ V8 (Xq q σ) ⊔ U8 (Xq q σ) = ⊤ := by
  have hd : finrank ℝ E5 = 5 := by simp [E5]
  obtain ⟨φ, hφ⟩ := forms8 hp q σ hσ
  obtain ⟨T1, T2⟩ := tabs hn hm g2 g3 (names p hq σ) hφ
  have fU := plane hn hm hd T1
  have fV := plane hm hn hd T2
  obtain ⟨o, oV, oU, pos, L, sup⟩ := centre' hn hm hd T1 T2 (conn_of g2 g4)
  refine ⟨fV.1, fU.1, ?_⟩
  -- on V the ratio to the value at o does not depend on r
  have rv : ∀ t, ∀ y ∈ V8 (Xq q σ), ∃ c : ℝ, ∀ r, OpenC x z CC t.val r.val → (φ t r o)⁻¹ * φ t r y = c := by
    intro t y hy
    obtain ⟨-, -, c, -, h1⟩ := coef hm hn hd T2 t hy
    obtain ⟨-, -, d, -, h2⟩ := coef hm hn hd T2 t oV
    refine ⟨d⁻¹ * c, fun r ok => ?_⟩
    obtain ⟨p1, e1⟩ := h1 r ok
    obtain ⟨-, e2⟩ := h2 r ok
    have p2 := pos t r ok
    have d0 : d ≠ 0 := by rintro rfl; rw [e2, zero_mul] at p2; exact lt_irrefl _ p2
    rw [e1, e2]; field_simp
  have ru : ∀ r, ∀ y ∈ U8 (Xq q σ), ∃ c : ℝ, ∀ t, OpenC x z CC t.val r.val → (φ t r o)⁻¹ * φ t r y = c := by
    intro r y hy
    obtain ⟨-, -, c, -, h1⟩ := coef hn hm hd T1 r hy
    obtain ⟨-, -, d, -, h2⟩ := coef hn hm hd T1 r oU
    refine ⟨d⁻¹ * c, fun t ok => ?_⟩
    obtain ⟨p1, e1⟩ := h1 t ok
    obtain ⟨-, e2⟩ := h2 t ok
    have p2 := pos t r ok
    have d0 : d ≠ 0 := by rintro rfl; rw [e2, zero_mul] at p2; exact lt_irrefl _ p2
    rw [e1, e2]; field_simp
  have cols : ∀ t : ZMod n, ∃ r : ZMod m, OpenC x z CC t.val r.val := fun t => by obtain ⟨r, h, -⟩ := T2.row t 0 0; exact ⟨r, h⟩
  have rows : ∀ r : ZMod m, ∃ t : ZMod n, OpenC x z CC t.val r.val := fun r => by obtain ⟨t, h, -⟩ := T1.row r 0 0; exact ⟨t, h⟩
  choose rt hrt using cols
  choose tr htr using rows
  let ψ : ZMod n → ZMod m → Dual ℝ E5 := fun t r => (φ t r o)⁻¹ • φ t r
  refine ⟨ψ, o, fun t => ψ t (rt t) ∘ₗ (V8 (Xq q σ)).subtype, fun r => ψ (tr r) r ∘ₗ (U8 (Xq q σ)).subtype, fun t r ok y => ?_, ⟨oV, oU, fun t => ?_, fun r => ?_, fun t r ok => ?_, fun t r ok => ?_⟩, L, sup⟩
  · obtain ⟨h1, h2⟩ := hφ t r ok y
    exact ⟨fun h => by show (φ t r o)⁻¹ * φ t r (Xq q σ y) = 0; rw [h1 h, mul_zero], fun h => mul_pos (inv_pos.2 (pos t r ok)) (h2 h)⟩
  · exact inv_mul_cancel₀ (pos _ _ (hrt t)).ne'
  · exact inv_mul_cancel₀ (pos _ _ (htr r)).ne'
  · refine LinearMap.ext fun y => ?_
    obtain ⟨c, hc⟩ := rv t y y.2
    exact (hc r ok).trans (hc _ (hrt t)).symm
  · refine LinearMap.ext fun y => ?_
    obtain ⟨c, hc⟩ := ru r y y.2
    exact (hc t ok).trans (hc _ (htr r)).symm

/-- the three linear forms on V of an affine map to the dual of V -/
noncomputable def Lam {W : Type} [AddCommGroup W] [Module ℝ W] (γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ W) : W →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi ![γ 0, γ.linear (1, 0), γ.linear (0, 1)]

theorem lam_val {W : Type} [AddCommGroup W] [Module ℝ W] (γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ W) (y : W) (a b : ℝ) : γ (a, b) y = Lam γ y 0 + a * Lam γ y 1 + b * Lam γ y 2 := by
  have e : γ (a, b) = γ 0 + a • γ.linear (1, 0) + b • γ.linear (0, 1) := by
    have h := γ.map_vadd 0 (a, b)
    rw [vadd_eq_add, add_zero, vadd_eq_add] at h
    rw [h, show ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) by simp, map_add, map_smul, map_smul]
    abel
  rw [e]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  rfl

/-- a vector with one value at all forms of E_W is a multiple of o -/
theorem mult_o {W : Type} [AddCommGroup W] [Module ℝ W] {o y : W} {c : ℝ} {γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ W} (im : Set.range γ = {a | a o = 1}) (h1 : Lam γ y 0 = c) (h2 : Lam γ y 1 = 0) (h3 : Lam γ y 2 = 0) : y = c • o := by
  have E : ∀ a : Dual ℝ W, a o = 1 → a y = c := by
    intro a ha
    obtain ⟨⟨p, q⟩, rfl⟩ : a ∈ Set.range γ := by rw [im]; exact ha
    rw [lam_val, h1, h2, h3]; ring
  have g0 : (γ 0) o = 1 := by have : γ 0 ∈ Set.range γ := ⟨0, rfl⟩; rw [im] at this; exact this
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro δ
  have e := E (γ 0 + (δ - δ o • γ 0)) (by simp [g0])
  have e0 := E (γ 0) g0
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, e0] at e
  rw [map_sub, map_smul, smul_eq_mul]
  linarith

/-- the values of the three forms at o -/
theorem lam_o {W : Type} [AddCommGroup W] [Module ℝ W] {o : W} {γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ W} (im : Set.range γ = {a | a o = 1}) : Lam γ o 0 = 1 ∧ Lam γ o 1 = 0 ∧ Lam γ o 2 = 0 := by
  have E : ∀ a b, Lam γ o 0 + a * Lam γ o 1 + b * Lam γ o 2 = 1 := by
    intro a b
    rw [← lam_val]
    have : γ (a, b) ∈ Set.range γ := ⟨_, rfl⟩
    rw [im] at this; exact this
  have h0 := E 0 0
  have h1 := E 1 0
  have h2 := E 0 1
  exact ⟨by linarith, by linarith, by linarith⟩

/-- PROPOSITION 8.2 (c), printed form -/
theorem prop_8_2_c (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (hc : ∀ w ∈ CC, IsCap w)
    (g2 : G2 n m x z CC) (g3 : G3 n m x z CC) (g4 : G4 n m x z CC) {p : Nm n m CC → Fin 4 → ℝ} (hp : IsModel n m x z CC p)
    {κ : Type} (q : κ → Fin 4 → ℝ) (hq : PU6.IsPolytope q) (σ : Nm n m CC ≃ κ) (hσ : PU6.IsCombIso p q σ)
    (ψ : ZMod n → ZMod m → Dual ℝ E5) (hψ : CellForms8 x z (Xq q σ) ψ) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ))) (C : Centre8 x z (Xq q σ) ψ o α β)
    (γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ (V8 (Xq q σ))) (_γi : Function.Injective γ) (γr : Set.range γ = {a | a ⟨o, C.oV⟩ = 1}) (γt : ∀ t : ZMod n, γ (x t.val, x t.val ^ 2) = α t)
    (γ' : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ (U8 (Xq q σ))) (_γi' : Function.Injective γ') (γr' : Set.range γ' = {b | b ⟨o, C.oU⟩ = 1}) (γt' : ∀ r : ZMod m, γ' (z r.val, z r.val ^ 2) = β r) :
    ∃ G : E5 ≃ₗ[ℝ] (Fin 5 → ℝ), (∀ y, ∀ t r, OpenC x z CC t.val r.val → fn (G y) (x t.val) (z r.val) = ψ t r y) ∧
      (∀ t : ZMod n, ∃ k : ℝ, 0 < k ∧ G (1, q (σ (.inl t))) = k • vec8 n m x z CC (.inl t)) ∧
      (∀ r : ZMod m, ∃ k : ℝ, 0 < k ∧ G (1, q (σ (.inr (.inl r)))) = k • vec8 n m x z CC (.inr (.inl r))) ∧
      ∀ w : CC, Rigid n m x z w.1 → (∀ t r, t < n → r < m → w.1.F (x t) (z r) = 0 → OpenC x z CC t r) → ∃ k : ℝ, 0 < k ∧ G (1, q (σ (.inr (.inr w)))) = k • vec8 n m x z CC (.inr (.inr w)) := by
  obtain ⟨-, -, ψ', o', α', β', -, C', L', sup⟩ := prop_8_2_a hn hm g2 g3 g4 hp q hq σ hσ
  -- V meet U is the line of o
  have on : o ≠ 0 := by
    intro h
    have := C.a1 0
    have e : (⟨o, C.oV⟩ : (V8 (Xq q σ))) = 0 := Subtype.ext h
    rw [e, map_zero] at this; exact zero_ne_one this
  have L : ∀ y, y ∈ (V8 (Xq q σ)) → y ∈ (U8 (Xq q σ)) → ∃ c : ℝ, y = c • o := by
    intro y h1 h2
    have a : y ∈ Submodule.span ℝ {o'} := by rw [← L']; exact ⟨h1, h2⟩
    have b : o ∈ Submodule.span ℝ {o'} := by rw [← L']; exact ⟨C.oV, C.oU⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 a
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.1 b
    have d0 : d ≠ 0 := by rintro rfl; exact on (zero_smul _ _)
    exact ⟨c / d, by rw [smul_smul, div_mul_cancel₀ _ d0]⟩
  -- the map on V x U
  let T : ((V8 (Xq q σ)) × (U8 (Xq q σ))) →ₗ[ℝ] E5 := (V8 (Xq q σ)).subtype.coprod (U8 (Xq q σ)).subtype
  have hT : ∀ y, T y = (y.1 : E5) + (y.2 : E5) := fun y => by simp [T]
  have Ts : Function.Surjective T := by
    intro y
    have : y ∈ (V8 (Xq q σ)) ⊔ (U8 (Xq q σ)) := by rw [sup]; trivial
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 this
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), by rw [hT]; exact e⟩
  let A : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
    { toFun := fun c => ![c 0, c 1, c 2, 0, 0], map_add' := by intro a b; ext i; fin_cases i <;> simp, map_smul' := by intro k b; ext i; fin_cases i <;> simp }
  let B : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 5 → ℝ) :=
    { toFun := fun c => ![c 0, 0, 0, c 1, c 2], map_add' := by intro a b; ext i; fin_cases i <;> simp, map_smul' := by intro k b; ext i; fin_cases i <;> simp }
  let M : ((V8 (Xq q σ)) × (U8 (Xq q σ))) →ₗ[ℝ] (Fin 5 → ℝ) := (A ∘ₗ Lam γ).coprod (B ∘ₗ Lam γ')
  have hM : ∀ y, M y = ![Lam γ y.1 0 + Lam γ' y.2 0, Lam γ y.1 1, Lam γ y.1 2, Lam γ' y.2 1, Lam γ' y.2 2] := by
    intro y
    ext i; fin_cases i <;> simp [M, A, B]
  obtain ⟨u1, u2, u3⟩ := lam_o γr
  obtain ⟨u1', u2', u3'⟩ := lam_o γr'
  have ker : ∀ y, T y = 0 → M y = 0 := by
    rintro ⟨a, b⟩ h
    rw [hT] at h
    have h : (a : E5) + (b : E5) = 0 := h
    have ab : (a : E5) = -(b : E5) := eq_neg_of_add_eq_zero_left h
    obtain ⟨c, hc⟩ := L a a.2 (by rw [ab]; exact (U8 (Xq q σ)).neg_mem b.2)
    have ea : a = c • (⟨o, C.oV⟩ : (V8 (Xq q σ))) := Subtype.ext hc
    have eb : b = (-c) • (⟨o, C.oU⟩ : (U8 (Xq q σ))) := Subtype.ext (by show (b : E5) = (-c) • o; rw [neg_smul, ← hc, ab, neg_neg])
    rw [hM]
    simp only [ea, eb, map_smul, Pi.smul_apply, smul_eq_mul, u1, u2, u3, u1', u2', u3']
    ext i; fin_cases i <;> simp
  obtain ⟨s, hs⟩ := LinearMap.exists_rightInverse_of_surjective T (LinearMap.range_eq_top.2 Ts)
  have hs' : ∀ y, T (s y) = y := fun y => LinearMap.congr_fun hs y
  let G0 : E5 →ₗ[ℝ] (Fin 5 → ℝ) := M ∘ₗ s
  have G0T : ∀ y, G0 (T y) = M y := by
    intro y
    have := ker (s (T y) - y) (by rw [map_sub, hs', sub_self])
    rw [map_sub, sub_eq_zero] at this
    exact this
  have inj : Function.Injective G0 := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨⟨a, b⟩, rfl⟩ := Ts y
    rw [G0T, hM] at hy
    have e0 : Lam γ a 0 + Lam γ' b 0 = 0 := congrFun hy 0
    have e1 : Lam γ a 1 = 0 := congrFun hy 1
    have e2 : Lam γ a 2 = 0 := congrFun hy 2
    have e3 : Lam γ' b 1 = 0 := congrFun hy 3
    have e4 : Lam γ' b 2 = 0 := congrFun hy 4
    have ea := mult_o γr rfl e1 e2
    have eb := mult_o γr' (c := -Lam γ a 0) (by linarith) e3 e4
    rw [hT]
    have ea' : (a : E5) = (Lam γ a 0) • o := congrArg Subtype.val ea
    have eb' : (b : E5) = (-Lam γ a 0) • o := congrArg Subtype.val eb
    show (a : E5) + (b : E5) = 0
    rw [ea', eb', neg_smul, add_neg_cancel]
  let G : E5 ≃ₗ[ℝ] (Fin 5 → ℝ) := LinearEquiv.ofInjectiveOfFinrankEq G0 inj (by simp [E5])
  have main : ∀ y, ∀ t r, OpenC x z CC t.val r.val → fn (G y) (x t.val) (z r.val) = ψ t r y := by
    intro y t r ok
    obtain ⟨⟨a, b⟩, rfl⟩ := Ts y
    have e : G (T (a, b)) = M (a, b) := G0T _
    have a1 : ψ t r (a : E5) = α t a := by rw [← C.ra t r ok]; rfl
    have b1 : ψ t r (b : E5) = β r b := by rw [← C.rb t r ok]; rfl
    rw [e, hM, hT, map_add, a1, b1, ← γt, ← γt', lam_val, lam_val]
    simp only [fn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have V0 := fun t r ok y => val8 (x := x) (z := z) (CC := CC) hn hm hx hz t r ok y
  -- the factor is positive
  have pos : ∀ (y : Nm n m CC) (k : ℝ), G (Xq q σ y) = k • vec8 n m x z CC y → (∃ t r, OpenC x z CC t.val r.val ∧ ¬ Inc8 x z CC t r y) → 0 < k := by
    rintro y k h ⟨t, r, ok, ni⟩
    have a := (hψ t r ok y).2 ni
    rw [← main _ t r ok, h] at a
    have e : fn (k • vec8 n m x z CC y) (x t.val) (z r.val) = k * fn (vec8 n m x z CC y) (x t.val) (z r.val) := by simp only [fn, Pi.smul_apply, smul_eq_mul]; ring
    rw [e] at a
    exact pos_of_mul_pos_left a (V0 t r ok y).1
  obtain ⟨T1, T2⟩ := tabs hn hm g2 g3 (names p hq σ) hψ
  refine ⟨G, main, fun t => ?_, fun r => ?_, fun w rig rimo => ?_⟩
  · obtain ⟨k, hk⟩ := ker_v hn hx hz g2 t (G (Xq q σ (.inl t))) fun s r ok hs => by
      rw [main _ s r ok]
      exact (hψ s r ok (.inl t)).1 (by rcases hs with rfl | rfl; exacts [.inr rfl, .inl (by ring)])
    obtain ⟨s, ok, s1, s2⟩ := T1.row 0 t (t + 1)
    exact ⟨k, pos _ k hk ⟨s, 0, ok, by rintro (h | h); exacts [s2 (by rw [h]; ring), s1 h.symm]⟩, hk⟩
  · obtain ⟨k, hk⟩ := ker_u hm hx hz g2 r (G (Xq q σ (.inr (.inl r)))) fun t s ok hs => by
      rw [main _ t s ok]
      exact (hψ t s ok (.inr (.inl r))).1 (by rcases hs with rfl | rfl; exacts [.inr rfl, .inl (by ring)])
    obtain ⟨s, ok, s1, s2⟩ := T2.row 0 r (r + 1)
    exact ⟨k, pos _ k hk ⟨0, s, ok, by rintro (h | h); exacts [s2 (by rw [h]; ring), s1 h.symm]⟩, hk⟩
  · obtain ⟨k, hk⟩ := rig (G (Xq q σ (.inr (.inr w)))) fun t r ht hr h => by
      have et := ZMod.val_natCast_of_lt ht
      have er := ZMod.val_natCast_of_lt hr
      have ok : OpenC x z CC (t : ZMod n).val (r : ZMod m).val := by rw [et, er]; exact rimo t r ht hr h
      have := main (Xq q σ (.inr (.inr w))) (t : ZMod n) (r : ZMod m) ok
      rw [(hψ _ _ ok (.inr (.inr w))).1 (by show w.1.F _ _ = 0; rw [et, er]; exact h), et, er] at this
      exact this
    refine ⟨k, pos _ k hk ?_, hk⟩
    by_contra ni
    push Not at ni
    obtain ⟨c, h⟩ := ker_v (n := n) (m := m) (CC := CC) hn hx hz g2 0 w.1.vec fun s r ok _ => by rw [fn_vec]; exact ni s r ok
    have : w.1.mu = c * 0 := congrFun h 4
    rw [mul_zero] at this
    exact (hc w.1 w.2).2.1.ne' this

end

end PT4.PapForm

#print axioms PT4.PapForm.prop_8_2_a
#print axioms PT4.PapForm.prop_8_2_c
