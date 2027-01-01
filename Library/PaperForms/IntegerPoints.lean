/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.PaperForms.Reduction
public import Library.NumberFields.Unique

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: Proposition 9.1 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization".

Objects. x_0 < ... < x_{n-1} are the columns and z_0 < ... < z_{m-1} are the rows (n, m >= 5). CC is a set of caps w(x,z) = la(x-c)^2 + mu(z-d)^2 - rho with positive la, mu, rho. A cell is open if no cap is negative at it. (G2) each row and each column has at least three open cells. (G3) for each inner row r there are three domino caps with the rows r-1 and r+1 at three columns that are pairwise different and not neighbours, and the same for the columns. (G4) the open cells are connected by steps in rows and columns. P is the model polytope with the vertices v_t, u_r and the caps. Q is a polytope in R^4 of the same combinatorial type, given by its vertices q and the bijection sigma. For each open cell (t,r), psi_{t,r} is a linear form that defines the corresponding facet of Q: it is 0 at the vertices of this facet and positive at all others. V and U are the spans of the vectors (1, q) of the vertices v_t and u_r. By the reduction theorem (the printed Proposition 8.2) there are a vector o in V and U and linear forms al_t on V, be_r on U with the value 1 at o, such that psi_{t,r} restricted to V is al_t and restricted to U is be_r. These are given by the hypothesis Centre8. E_V is the affine plane of the linear forms on V with the value 1 at o; E_U is the same for U.

interp. Three points of a convex polygon are not on a line, so an affine function on the plane with three given values at them exists. In detail, the determinant (X_1 - X_0)(Y_2 - Y_0) - (Y_1 - Y_0)(X_2 - X_0) is not 0, because else a nonzero linear function has the same value at the three points. Cramer's rule gives the coefficients.

prop_integer.
1. In the coordinates given by v_0 and v_1, the al_t are the vertices of a strictly convex polygon in the plane (co_poly). So a linear function that has the same value at three different al_t is 0. The same holds for the be_r.
2. The vertex of a cap w in Q is a sum y + y' with y in V and y' in U. So psi_{t,r} has the value f(al_t) + g(be_r) at it, with affine functions f and g. This is 0 at the rim cells of w and positive at an open cell that is not in the rim. Hence f and g are not both constant with the sum 0 (cap_fun).
3. For the caps D(i, .) and X(i, .) the row number j is free. Only the values of g at the three rows j-1, j, j+1 are used. By interp there is an affine function g' with these values at the rows 0, 1, 2, and f, g' are again not constant with the sum 0 (synth). For D', X' the roles are exchanged.
4. Now the theorem integer_points applies to the points al_0, ..., al_N and be_0, ..., be_M. The caps D and X give one recursion for the al_k with one number kappa. The caps L_1 and L_2 have the same rows and give kappa = 2. So al_k = p + k u + k^2 w, with u and w linearly independent. The cap L_3 gives the same form for the be_k.
5. The affine map (s, t) -> p + s u + t w from R^2 to E_V is injective and onto, because u and w are independent and E_V has dimension 2. It takes (k, k^2) to al_k. The same holds for E_U.

=== STATEMENTS
* interp : Let (X_k, Y_k), k an integer, be points of R^2 and let M >= 2 be an integer. Assume that for each three different indices i, j, k in 0, ..., M a linear function v X + w Y that has the same value at the three points is 0 (v = w = 0). Then for all real numbers s0, s1, s2 there is an affine function on R^2 with the values s0, s1, s2 at the points with the numbers 0, 1, 2.
  Reader verdict: FAITHFUL
* prop_integer : Let n, m >= 5, let x be strictly increasing on 0, ..., n-1 and z strictly increasing on 0, ..., m-1, and let CC be a set of caps with positive la, mu, rho that satisfies (G2), (G3), (G4). Let p be a family of vertices of the model polytope of (x, z, CC), q a polytope in R^4 with vertices indexed by a type kappa, and sigma a bijection of the vertices that is an isomorphism of the face lattices from p to q. Let psi be a choice of facet forms of q at the open cells, and let o, al_t, be_r satisfy Centre8. Let N, M be integers such that each integer 0, ..., N is a column and each integer 0, ..., M is a row (other columns and rows are allowed). Assume that CC has, with all rim cells of Table 9.1 being open cells: for each integer i with 1 <= i <= N-2 a cap D(i, j) with some real j; for each i with 2 <= i <= N-2 a cap X(i, j) with some real j; for each j with 1 <= j <= M-2 a cap D'(i, j) with some real i; for each j with 2 <= j <= M-2 a cap X'(i, j) with some real i; and level caps L_1(c, c'), L_2(d, c'), L_3(e, e') with integers 4 <= c <= N-4, 4 <= d <= N-4, 8 <= c' <= M-8, 8 <= e <= N-8, 4 <= e' <= M-4. Then there is an injective affine map from R^2 to the dual space of V whose image is the set of all forms with the value 1 at o and that takes (k, k^2) to al_t for each integer 0 <= k <= N and each index t with x_t = k. There is also such a map for U with (k, k^2) -> be_r for each integer 0 <= k <= M and each index r with z_r = k. Condition (G1) is not assumed.
  Reader verdict: FAITHFUL
-/

/-!
Proposition prop:integer of the paper (with Table tab:caps): caps that force the integer points.
The number theory of the five caps (kappa = 2) is the theorem PT4.Red.Int.integer_points; this file joins it to the polytopes Q of Proposition prop:reduction.
-/

open Module PT4.Arith PT4.PapForm PT4.Red PT4.Red.Int

namespace PaperU

/-! ## 1. Points of the plane -/

/-- an affine function with given values at three points of (0.1) -/
theorem interp {X Y : ℤ → ℝ} {M : ℤ} (hM : 2 ≤ M) (h : NC X Y 0 M) (s0 s1 s2 : ℝ) : ∃ g : ℝ × ℝ × ℝ, af g (X 0) (Y 0) = s0 ∧ af g (X 1) (Y 1) = s1 ∧ af g (X 2) (Y 2) = s2 := by
  have K := h 0 1 2 le_rfl (by omega) (by omega) (by omega) (by omega) hM (by omega) (by omega) (by omega)
  have D : (X 1 - X 0) * (Y 2 - Y 0) - (Y 1 - Y 0) * (X 2 - X 0) ≠ 0 := by
    intro D
    obtain ⟨a1, a2⟩ := K (Y 1 - Y 0) (-(X 1 - X 0)) (by ring) (by linarith)
    obtain ⟨b1, b2⟩ := K (Y 2 - Y 0) (-(X 2 - X 0)) (by rw [show Y 1 = Y 0 by linarith, show X 1 = X 0 by linarith]) (by rw [show Y 1 = Y 0 by linarith, show X 1 = X 0 by linarith]; ring)
    exact one_ne_zero (K 1 0 (by linarith) (by linarith)).1
  let d := (X 1 - X 0) * (Y 2 - Y 0) - (Y 1 - Y 0) * (X 2 - X 0)
  let v := ((s1 - s0) * (Y 2 - Y 0) - (Y 1 - Y 0) * (s2 - s0)) / d
  let w := ((X 1 - X 0) * (s2 - s0) - (s1 - s0) * (X 2 - X 0)) / d
  have hd : d ≠ 0 := D
  have e1 : v * (X 1 - X 0) + w * (Y 1 - Y 0) = s1 - s0 := by simp only [v, w]; field_simp; simp only [d]; ring
  have e2 : v * (X 2 - X 0) + w * (Y 2 - Y 0) = s2 - s0 := by simp only [v, w]; field_simp; simp only [d]; ring
  refine ⟨(s0 - v * X 0 - w * Y 0, v, w), ?_, ?_, ?_⟩ <;> simp only [af]
  · ring
  · linarith
  · linarith

/-- a cap with three rows r1, r0, r2 of a polygon gives a cap with the rows 2, 1, 0 -/
theorem synth {m : ℕ} (hm : 3 ≤ m) {X Y X' Y' : ℤ → ℝ} {M : ℤ} (hM : 2 ≤ M) (h : NC X' Y' 0 M) {b : ZMod m → ℝ × ℝ} (hb : Poly b) {f g : ℝ × ℝ × ℝ} (ne : ¬ (f.2.1 = 0 ∧ f.2.2 = 0 ∧ g.2.1 = 0 ∧ g.2.2 = 0 ∧ f.1 + g.1 = 0))
    {r1 r0 r2 : ZMod m} (h1 : r1 ≠ r0) (h2 : r0 ≠ r2) (h3 : r1 ≠ r2) {k1 k2 k3 k4 : ℤ}
    (e1 : af f (X k1) (Y k1) + af g (b r1).1 (b r1).2 = 0) (e2 : af f (X k2) (Y k2) + af g (b r1).1 (b r1).2 = 0)
    (e3 : af f (X k1) (Y k1) + af g (b r2).1 (b r2).2 = 0)
    (e5 : af f (X k3) (Y k3) + af g (b r0).1 (b r0).2 = 0) (e6 : af f (X k4) (Y k4) + af g (b r0).1 (b r0).2 = 0) :
    Cap X Y X' Y' [(k1, 2), (k2, 2), (k1, 0), (k2, 0), (k3, 1), (k4, 1)] := by
  obtain ⟨g', a0, a1, a2⟩ := interp hM h (af g (b r1).1 (b r1).2) (af g (b r0).1 (b r0).2) (af g (b r1).1 (b r1).2)
  refine ⟨f, g', ?_, ?_⟩
  · intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [a0, a1, a2] <;> assumption
  · rintro ⟨n1, n2, n3, n4, n5⟩
    have F : ∀ s t, af f s t = f.1 := fun s t => by simp only [af, n1, n2]; ring
    have c0 : af g (b r1).1 (b r1).2 = -f.1 := by rw [F] at e1; linarith
    have c1 : af g (b r0).1 (b r0).2 = -f.1 := by rw [F] at e5; linarith
    have c2 : af g (b r2).1 (b r2).2 = -f.1 := by rw [F] at e3; linarith
    obtain ⟨z1, z2⟩ := poly_nc (by omega) hb h1 h2 h3 (v := g.2.1) (w := g.2.2) (by simp only [af] at c0 c1; linarith) (by simp only [af] at c1 c2; linarith)
    refine ne ⟨n1, n2, z1, z2, ?_⟩
    simp only [af, z1, z2] at c0; linarith

theorem cap_swap {X Y X' Y' : ℤ → ℝ} {R : List (ℤ × ℤ)} (h : Cap X' Y' X Y R) : Cap X Y X' Y' (R.map Prod.swap) := by
  obtain ⟨f, g, h1, h2⟩ := h
  refine ⟨g, f, fun p hp => ?_, fun ⟨a, b, c, d, e⟩ => h2 ⟨c, d, a, b, by linarith⟩⟩
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  have := h1 q hq
  simp only [Prod.fst_swap, Prod.snd_swap]; linarith

/-! ## 2. The caps of Table tab:caps as printed: the function and the cells of the rim -/

noncomputable def fD (i j : ℝ) : ℝ → ℝ → ℝ := fun x z => 1 / 2 * (x - i) * (x - i - 1) + (z - j) ^ 2 - 1
noncomputable def fD' (i j : ℝ) : ℝ → ℝ → ℝ := fun x z => (x - i) ^ 2 - 1 + 1 / 2 * (z - j) * (z - j - 1)
noncomputable def fX (i j : ℝ) : ℝ → ℝ → ℝ := fun x z => 1 / 3 * ((x - i) ^ 2 - 1) + (z - j) ^ 2 - 1
noncomputable def fX' (i j : ℝ) : ℝ → ℝ → ℝ := fun x z => (x - i) ^ 2 - 1 + 1 / 3 * ((z - j) ^ 2 - 1)
noncomputable def fL1 (i j : ℝ) : ℝ → ℝ → ℝ := fun x z => 15 * (x - i) ^ 2 + (z - j) ^ 2 - 64
noncomputable def fL2 (i j : ℝ) : ℝ → ℝ → ℝ := fun x z => 15 * (x - i) ^ 2 + 4 * (z - j) ^ 2 - 256
noncomputable def fL3 (i j : ℝ) : ℝ → ℝ → ℝ := fun x z => (x - i) ^ 2 + 15 * (z - j) ^ 2 - 64

def cD (i j : ℝ) : List (ℝ × ℝ) := [(i, j + 1), (i, j - 1), (i + 1, j + 1), (i + 1, j - 1), (i - 1, j), (i + 2, j)]
def cD' (i j : ℝ) : List (ℝ × ℝ) := [(i + 1, j), (i - 1, j), (i + 1, j + 1), (i - 1, j + 1), (i, j - 1), (i, j + 2)]
def cX (i j : ℝ) : List (ℝ × ℝ) := [(i + 1, j + 1), (i + 1, j - 1), (i - 1, j + 1), (i - 1, j - 1), (i + 2, j), (i - 2, j)]
def cX' (i j : ℝ) : List (ℝ × ℝ) := [(i + 1, j + 1), (i + 1, j - 1), (i - 1, j + 1), (i - 1, j - 1), (i, j + 2), (i, j - 2)]
def cL1 (i j : ℝ) : List (ℝ × ℝ) := [(i, j + 8), (i, j - 8), (i + 1, j + 7), (i + 1, j - 7), (i - 1, j + 7), (i - 1, j - 7), (i + 2, j + 2), (i + 2, j - 2), (i - 2, j + 2), (i - 2, j - 2)]
def cL2 (i j : ℝ) : List (ℝ × ℝ) := [(i, j + 8), (i, j - 8), (i + 2, j + 7), (i + 2, j - 7), (i - 2, j + 7), (i - 2, j - 7), (i + 4, j + 2), (i + 4, j - 2), (i - 4, j + 2), (i - 4, j - 2)]
def cL3 (i j : ℝ) : List (ℝ × ℝ) := [(i + 8, j), (i - 8, j), (i + 7, j + 1), (i + 7, j - 1), (i - 7, j + 1), (i - 7, j - 1), (i + 2, j + 2), (i + 2, j - 2), (i - 2, j + 2), (i - 2, j - 2)]

/-- CC contains the cap with the function f, all points of the list R are cells, and these cells are open -/
def HasCap (n m : ℕ) (x z : ℕ → ℝ) (CC : Set Ell) (f : ℝ → ℝ → ℝ) (R : List (ℝ × ℝ)) : Prop :=
  (∃ w ∈ CC, ∀ a b, w.F a b = f a b) ∧ ∀ p ∈ R, ∃ t r, t < n ∧ r < m ∧ x t = p.1 ∧ z r = p.2 ∧ OpenC x z CC t r

section
variable {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set Ell}

/-- the coordinates of the point alpha_t: its values at vs 0 and vs 1 -/
def co {W : Type} [AddCommGroup W] [Module ℝ W] {q : ℕ} (vs : ZMod q → W) (α : ZMod q → Dual ℝ W) (t : ZMod q) : ℝ × ℝ := (α t (vs 0), α t (vs (0 + 1)))

theorem co_af {W : Type} [AddCommGroup W] [Module ℝ W] {q : ℕ} (hq : 5 ≤ q) {vs : ZMod q → W} {o : W} {α : ZMod q → Dual ℝ W} (h : Pol vs o α) (y : W) :
    ∃ f : ℝ × ℝ × ℝ, ∀ t, α t y = af f (co vs α t).1 (co vs α t).2 := by
  obtain ⟨a, b, c, e⟩ := h.comb hq 0 y
  refine ⟨(a, b, c), fun t => ?_⟩
  rw [e]; simp only [map_add, map_smul, smul_eq_mul, h.one, af, co]; ring

theorem co_poly {W : Type} [AddCommGroup W] [Module ℝ W] {q : ℕ} (hq : 5 ≤ q) {vs : ZMod q → W} {o : W} {α : ZMod q → Dual ℝ W} (h : Pol vs o α) : Poly (co vs α) := by
  intro i
  obtain ⟨f, hf⟩ := co_af hq h (vs i)
  refine ⟨f.1, f.2.1, f.2.2, fun t => ?_⟩
  have := hf t
  simp only [af] at this
  rw [← this]
  exact ⟨h.pos t i, h.zer t i⟩

/-- the two functions f, g of the vertex of a cap: f(alpha_t) + g(beta_r) = 0 at the listed cells, and not both constant with the sum 0 -/
theorem cap_fun (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (hc : ∀ w ∈ CC, IsCap w)
    (g2 : G2 n m x z CC) (g3 : G3 n m x z CC) (g4 : G4 n m x z CC) {p : Nm n m CC → Fin 4 → ℝ} (hp : IsModel n m x z CC p)
    {κ : Type} (q : κ → Fin 4 → ℝ) (hq : PU6.IsPolytope q) (σ : Nm n m CC ≃ κ) (hσ : PU6.IsCombIso p q σ)
    (ψ : ZMod n → ZMod m → Dual ℝ E5) (hψ : CellForms8 x z (Xq q σ) ψ) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ))) (C : Centre8 x z (Xq q σ) ψ o α β)
    {f : ℝ → ℝ → ℝ} {R : List (ℝ × ℝ)} (h : HasCap n m x z CC f R) (z0 : ∀ p ∈ R, f p.1 p.2 = 0) :
    ∃ F G : ℝ × ℝ × ℝ, (∀ p ∈ R, ∃ (t : ZMod n) (r : ZMod m), x t.val = p.1 ∧ z r.val = p.2 ∧ af F (co (vV q σ) α t).1 (co (vV q σ) α t).2 + af G (co (uU q σ) β r).1 (co (uU q σ) β r).2 = 0) ∧
      ¬ (F.2.1 = 0 ∧ F.2.2 = 0 ∧ G.2.1 = 0 ∧ G.2.2 = 0 ∧ F.1 + G.1 = 0) := by
  obtain ⟨⟨w, wC, hw⟩, hR⟩ := h
  obtain ⟨P1, P2⟩ := pol8 hn hm g2 g3 g4 hp q hq σ hσ ψ hψ o α β C
  obtain ⟨-, -, -, fin⟩ := prop_reduction hn hm hx hz hc g2 g3 g4 hp q hq σ hσ
  obtain ⟨-, -, ⟨dec, fg⟩, -⟩ := fin ψ hψ o α β C
  obtain ⟨y, y', e⟩ := dec (Xq q σ (.inr (.inr ⟨w, wC⟩)))
  obtain ⟨F, hF⟩ := co_af hn P1 y
  obtain ⟨G, hG⟩ := co_af hm P2 y'
  have val : ∀ t r, OpenC x z CC t.val r.val → ψ t r (Xq q σ (.inr (.inr ⟨w, wC⟩))) = af F (co (vV q σ) α t).1 (co (vV q σ) α t).2 + af G (co (uU q σ) β r).1 (co (uU q σ) β r).2 := fun t r ok => by
    rw [e, fg y y' t r ok, hF, hG]
  refine ⟨F, G, fun p hp => ?_, fun ⟨n1, n2, n3, n4, n5⟩ => ?_⟩
  · obtain ⟨t, r, ht, hr, e1, e2, ok⟩ := hR p hp
    have et := ZMod.val_natCast_of_lt ht
    have er := ZMod.val_natCast_of_lt hr
    refine ⟨t, r, by rw [et]; exact e1, by rw [er]; exact e2, ?_⟩
    have ok' : OpenC x z CC (t : ZMod n).val (r : ZMod m).val := by rw [et, er]; exact ok
    rw [← val _ _ ok']
    exact (hψ _ _ ok' _).1 (by show w.F _ _ = 0; rw [et, er, e1, e2, hw]; exact z0 p hp)
  · -- an open cell that is not in the rim
    have : ∃ t r, OpenC x z CC t.val r.val ∧ ¬ Inc8 x z CC t r (.inr (.inr ⟨w, wC⟩) : Nm n m CC) := by
      by_contra ni
      push Not at ni
      obtain ⟨c, h⟩ := ker_v (n := n) (m := m) (CC := CC) hn hx hz g2 0 w.vec fun s r ok _ => by rw [fn_vec]; exact ni s r ok
      have : w.mu = c * 0 := congrFun h 4
      rw [mul_zero] at this
      exact (hc w wC).2.1.ne' this
    obtain ⟨t, r, ok, ni⟩ := this
    have a := (hψ t r ok _).2 ni
    rw [val t r ok] at a
    simp only [af, n1, n2, n3, n4] at a
    linarith

/-- **Proposition prop:integer** (; Table tab:caps). STATEMENT IN WORDS. Let P and Q be as in Proposition prop:reduction. The integers 0,...,N are columns and the integers 0,...,M are rows. CC contains a cap D(i, .) for each i = 1,...,N-2, a cap X(i, .) for each i = 2,...,N-2, a cap D'(., j) for each j = 1,...,M-2,
a cap X'(., j) for each j = 2,...,M-2, and three level caps L_1(c,c'), L_2(d,c'), L_3(e,e') with integers 4 <= c,d <= N-4, 8 <= c' <= M-8, 8 <= e <= N-8, 4 <= e' <= M-4. All points in the third column of the table are cells for these caps, and these cells are open. Then there are affine bijections R^2 -> E_V with (k,k^2) -> alpha_k for k = 0,...,N and
R^2 -> E_U with (k,k^2) -> beta_k for k = 0,...,M.
HAND PROOF. By (eq:fg) the vertex of a cap gives affine functions f on E_V and g on E_U with f(alpha_x) + g(beta_z) = 0 at its rim cells and > 0 at some open cell. So f, g are not both constant with the sum 0. In the coordinates given by the basis o, v_0, v_1 of V a function takes no value three times on the vertices of the polygon (convex position). The free row j of D(i, .) and X(i, .)
does not matter: only the values g(beta_(j-1)) = g(beta_(j+1)) and g(beta_j) enter, and an affine function with these values at beta_0, beta_2 and beta_1 exists. So the theorem `integer_points` applies: D and X give one number kappa, L_1 and L_2 give kappa^2 = kappa + 2 and kappa = 2, then alpha_k = p + k u + k^2 w with independent u, w, and L_3 gives the same for the rows. The affine map
with (k,k^2) -> alpha_k is a bijection onto E_V because u, w are independent.
FIDELITY. `HasCap f R`: a cap in CC has the printed function f, and each point of the printed list R is an open cell. The free coordinates of D, X, D', X' are arbitrary real numbers (the rim cells must be cells, as printed). "The integers 0..N are columns" is `hcol`; other columns are allowed, and here also other rows. alpha_k is alpha_t for the index t with x_t = k. The statement holds for each choice of psi, o, alpha, beta as in
Proposition prop:reduction. N and M are integers; the positions of the level caps give N, M >= 16. (G1) is not assumed. Nothing printed is left out. -/
theorem prop_integer (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (hc : ∀ w ∈ CC, IsCap w)
    (g2 : G2 n m x z CC) (g3 : G3 n m x z CC) (g4 : G4 n m x z CC) {p : Nm n m CC → Fin 4 → ℝ} (hp : IsModel n m x z CC p)
    {κ : Type} (q : κ → Fin 4 → ℝ) (hq : PU6.IsPolytope q) (σ : Nm n m CC ≃ κ) (hσ : PU6.IsCombIso p q σ)
    (ψ : ZMod n → ZMod m → Dual ℝ E5) (hψ : CellForms8 x z (Xq q σ) ψ) (o : E5) (α : ZMod n → Dual ℝ (V8 (Xq q σ))) (β : ZMod m → Dual ℝ (U8 (Xq q σ))) (C : Centre8 x z (Xq q σ) ψ o α β)
    {N M : ℤ} (hcol : ∀ k : ℤ, 0 ≤ k → k ≤ N → ∃ t, t < n ∧ x t = k) (hrow : ∀ k : ℤ, 0 ≤ k → k ≤ M → ∃ r, r < m ∧ z r = k)
    (hD : ∀ i : ℤ, 1 ≤ i → i ≤ N - 2 → ∃ j : ℝ, HasCap n m x z CC (fD i j) (cD i j))
    (hX : ∀ i : ℤ, 2 ≤ i → i ≤ N - 2 → ∃ j : ℝ, HasCap n m x z CC (fX i j) (cX i j))
    (hD' : ∀ j : ℤ, 1 ≤ j → j ≤ M - 2 → ∃ i : ℝ, HasCap n m x z CC (fD' i j) (cD' i j))
    (hX' : ∀ j : ℤ, 2 ≤ j → j ≤ M - 2 → ∃ i : ℝ, HasCap n m x z CC (fX' i j) (cX' i j))
    {c d c' e e' : ℤ} (hc4 : 4 ≤ c ∧ c ≤ N - 4) (hd4 : 4 ≤ d ∧ d ≤ N - 4) (hc8 : 8 ≤ c' ∧ c' ≤ M - 8) (he8 : 8 ≤ e ∧ e ≤ N - 8) (he4 : 4 ≤ e' ∧ e' ≤ M - 4)
    (hL1 : HasCap n m x z CC (fL1 c c') (cL1 c c')) (hL2 : HasCap n m x z CC (fL2 d c') (cL2 d c')) (hL3 : HasCap n m x z CC (fL3 e e') (cL3 e e')) :
    (∃ γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ (V8 (Xq q σ)), Function.Injective γ ∧ Set.range γ = {f | f ⟨o, C.oV⟩ = 1} ∧
      ∀ (k : ℤ) (t : ZMod n), 0 ≤ k → k ≤ N → x t.val = k → γ ((k : ℝ), (k : ℝ) ^ 2) = α t) ∧
    ∃ γ : (ℝ × ℝ) →ᵃ[ℝ] Dual ℝ (U8 (Xq q σ)), Function.Injective γ ∧ Set.range γ = {f | f ⟨o, C.oU⟩ = 1} ∧
      ∀ (k : ℤ) (r : ZMod m), 0 ≤ k → k ≤ M → z r.val = k → γ ((k : ℝ), (k : ℝ) ^ 2) = β r := by
  obtain ⟨P1, P2⟩ := pol8 hn hm g2 g3 g4 hp q hq σ hσ ψ hψ o α β C
  have A := co_poly hn P1
  have B := co_poly hm P2
  have cf := fun {f R} => cap_fun hn hm hx hz hc g2 g3 g4 hp q hq σ hσ ψ hψ o α β C (f := f) (R := R)
  -- different columns have different numbers
  have inj : ∀ {q : ℕ} [NeZero q] {y : ℕ → ℝ}, (∀ a b, a < b → b < q → y a < y b) → ∀ t s : ZMod q, y t.val = y s.val → t = s := by
    intro q _ y hy t s h
    apply ZMod.val_injective q
    rcases lt_trichotomy t.val s.val with l | l | l
    · exact absurd h (hy _ _ l (ZMod.val_lt s)).ne
    · exact l
    · exact absurd h (hy _ _ l (ZMod.val_lt t)).ne'
  have idx : ∀ {q : ℕ} [NeZero q] {y : ℕ → ℝ} {N : ℤ}, (∀ k : ℤ, 0 ≤ k → k ≤ N → ∃ t, t < q ∧ y t = k) → ∃ ι : ℤ → ZMod q, ∀ k, 0 ≤ k → k ≤ N → y (ι k).val = k := by
    intro q _ y N h
    have : ∀ k : ℤ, ∃ t : ZMod q, 0 ≤ k → k ≤ N → y t.val = k := fun k => by
      by_cases h0 : 0 ≤ k ∧ k ≤ N
      · obtain ⟨t, ht, e⟩ := h k h0.1 h0.2
        exact ⟨t, fun _ _ => by rw [ZMod.val_natCast_of_lt ht]; exact e⟩
      · exact ⟨0, fun a b => absurd ⟨a, b⟩ h0⟩
    choose ι hι using this
    exact ⟨ι, hι⟩
  obtain ⟨ι, hι⟩ := idx hcol
  obtain ⟨ι', hι'⟩ := idx hrow
  let X : ℤ → ℝ := fun k => (co (vV q σ) α (ι k)).1
  let Y : ℤ → ℝ := fun k => (co (vV q σ) α (ι k)).2
  let X' : ℤ → ℝ := fun k => (co (uU q σ) β (ι' k)).1
  let Y' : ℤ → ℝ := fun k => (co (uU q σ) β (ι' k)).2
  have ha : NC X Y 0 N := nc_of_poly (by omega) A fun k l k0 k1 l0 l1 h => by
    have := hι k k0 k1; rw [h, hι l l0 l1] at this; exact_mod_cast this.symm
  have hb : NC X' Y' 0 M := nc_of_poly (by omega) B fun k l k0 k1 l0 l1 h => by
    have := hι' k k0 k1; rw [h, hι' l l0 l1] at this; exact_mod_cast this.symm
  -- a cap with integer rim cells in the range
  have full : ∀ {f : ℝ → ℝ → ℝ} {R : List (ℝ × ℝ)} {S : List (ℤ × ℤ)}, HasCap n m x z CC f R → (∀ p ∈ R, f p.1 p.2 = 0) →
      (∀ s ∈ S, ((s.1 : ℝ), (s.2 : ℝ)) ∈ R ∧ 0 ≤ s.1 ∧ s.1 ≤ N ∧ 0 ≤ s.2 ∧ s.2 ≤ M) → Cap X Y X' Y' S := by
    intro f R S h z0 hS
    obtain ⟨F, G, h1, h2⟩ := cf h z0
    refine ⟨F, G, fun s hs => ?_, h2⟩
    obtain ⟨m1, l1, l2, l3, l4⟩ := hS s hs
    obtain ⟨t, r, e1, e2, e3⟩ := h1 _ m1
    rw [inj hx t (ι s.1) (by rw [e1, hι _ l1 l2]), inj hz r (ι' s.2) (by rw [e2, hι' _ l3 l4])] at e3
    exact e3
  -- the four kinds with a free coordinate
  have free : ∀ {i j : ℝ} {k1 k2 k3 k4 : ℤ} {f R}, HasCap n m x z CC f R → (∀ p ∈ R, f p.1 p.2 = 0) → (0 ≤ k1 ∧ k1 ≤ N) → (0 ≤ k2 ∧ k2 ≤ N) → (0 ≤ k3 ∧ k3 ≤ N) → (0 ≤ k4 ∧ k4 ≤ N) →
      ((k1 : ℝ), j + 1) ∈ R → ((k2 : ℝ), j + 1) ∈ R → ((k1 : ℝ), j - 1) ∈ R → ((k3 : ℝ), j) ∈ R → ((k4 : ℝ), j) ∈ R → Cap X Y X' Y' [(k1, 2), (k2, 2), (k1, 0), (k2, 0), (k3, 1), (k4, 1)] := by
    intro i j k1 k2 k3 k4 f R h z0 l1 l2 l3 l4 m1 m2 m3 m4 m5
    obtain ⟨F, G, h1, h2⟩ := cf h z0
    obtain ⟨t1, r1, a1, b1, c1⟩ := h1 _ m1
    obtain ⟨t2, r2, a2, b2, c2⟩ := h1 _ m2
    obtain ⟨t3, r3, a3, b3, c3⟩ := h1 _ m3
    obtain ⟨t4, r4, a4, b4, c4⟩ := h1 _ m4
    obtain ⟨t5, r5, a5, b5, c5⟩ := h1 _ m5
    rw [inj hx t1 (ι k1) (by rw [a1, hι _ l1.1 l1.2])] at c1
    rw [inj hx t2 (ι k2) (by rw [a2, hι _ l2.1 l2.2]), inj hz r2 r1 (by rw [b2, b1])] at c2
    rw [inj hx t3 (ι k1) (by rw [a3, hι _ l1.1 l1.2])] at c3
    rw [inj hx t4 (ι k3) (by rw [a4, hι _ l3.1 l3.2])] at c4
    rw [inj hx t5 (ι k4) (by rw [a5, hι _ l4.1 l4.2]), inj hz r5 r4 (by rw [b5, b4])] at c5
    simp only at b1 b3 b4
    exact synth (by omega) (by omega) hb B h2 (r1 := r1) (r0 := r4) (r2 := r3) (fun h => by rw [h] at b1; linarith) (fun h => by rw [h] at b4; linarith) (fun h => by rw [h] at b1; linarith) c1 c2 c3 c4 c5
  have free' : ∀ {i j : ℝ} {k1 k2 k3 k4 : ℤ} {f R}, HasCap n m x z CC f R → (∀ p ∈ R, f p.1 p.2 = 0) → (0 ≤ k1 ∧ k1 ≤ M) → (0 ≤ k2 ∧ k2 ≤ M) → (0 ≤ k3 ∧ k3 ≤ M) → (0 ≤ k4 ∧ k4 ≤ M) →
      (i + 1, (k1 : ℝ)) ∈ R → (i + 1, (k2 : ℝ)) ∈ R → (i - 1, (k1 : ℝ)) ∈ R → (i, (k3 : ℝ)) ∈ R → (i, (k4 : ℝ)) ∈ R → Cap X Y X' Y' [(2, k1), (2, k2), (0, k1), (0, k2), (1, k3), (1, k4)] := by
    intro i j k1 k2 k3 k4 f R h z0 l1 l2 l3 l4 m1 m2 m3 m4 m5
    obtain ⟨F, G, h1, h2⟩ := cf h z0
    obtain ⟨t1, r1, a1, b1, c1⟩ := h1 _ m1
    obtain ⟨t2, r2, a2, b2, c2⟩ := h1 _ m2
    obtain ⟨t3, r3, a3, b3, c3⟩ := h1 _ m3
    obtain ⟨t4, r4, a4, b4, c4⟩ := h1 _ m4
    obtain ⟨t5, r5, a5, b5, c5⟩ := h1 _ m5
    rw [inj hz r1 (ι' k1) (by rw [b1, hι' _ l1.1 l1.2]), add_comm] at c1
    rw [inj hz r2 (ι' k2) (by rw [b2, hι' _ l2.1 l2.2]), inj hx t2 t1 (by rw [a2, a1]), add_comm] at c2
    rw [inj hz r3 (ι' k1) (by rw [b3, hι' _ l1.1 l1.2]), add_comm] at c3
    rw [inj hz r4 (ι' k3) (by rw [b4, hι' _ l3.1 l3.2]), add_comm] at c4
    rw [inj hz r5 (ι' k4) (by rw [b5, hι' _ l4.1 l4.2]), inj hx t5 t4 (by rw [a5, a4]), add_comm] at c5
    simp only at a1 a3 a4
    exact cap_swap (synth (X := X') (Y := Y') (by omega) (by omega) ha A (fun ⟨u1, u2, u3, u4, u5⟩ => h2 ⟨u3, u4, u1, u2, by linarith⟩) (r1 := t1) (r0 := t4) (r2 := t3)
      (fun h => by rw [h] at a1; linarith) (fun h => by rw [h] at a4; linarith) (fun h => by rw [h] at a1; linarith) c1 c2 c3 c4 c5)
  obtain ⟨⟨px, py, ux, uy, wx, wy, dt, hk⟩, px', py', ux', uy', wx', wy', dt', hk'⟩ := integer_points (N := N) (M := M) (by omega) (by omega) ha hb
    (fun i i1 i2 => by
      obtain ⟨j, h⟩ := hD i i1 i2
      refine ⟨1, le_rfl, by omega, ?_⟩
      exact free (i := i) (j := j) (k1 := i) (k2 := i + 1) (k3 := i - 1) (k4 := i + 2) h (by intro p hp; simp only [cD, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [fD] <;> ring)
        (by omega) (by omega) (by omega) (by omega) (by simp [cD]) (by simp [cD]) (by simp [cD]) (by simp [cD]) (by simp [cD]))
    (fun i i1 i2 => by
      obtain ⟨j, h⟩ := hX i i1 i2
      refine ⟨1, le_rfl, by omega, ?_⟩
      exact free (i := i) (j := j) (k1 := i - 1) (k2 := i + 1) (k3 := i - 2) (k4 := i + 2) h (by intro p hp; simp only [cX, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [fX] <;> ring)
        (by omega) (by omega) (by omega) (by omega) (by simp [cX]) (by simp [cX]) (by simp [cX]) (by simp [cX]) (by simp [cX]))
    (fun j j1 j2 => by
      obtain ⟨i, h⟩ := hD' j j1 j2
      refine ⟨1, le_rfl, by omega, ?_⟩
      exact free' (i := i) (j := j) (k1 := j) (k2 := j + 1) (k3 := j - 1) (k4 := j + 2) h (by intro p hp; simp only [cD', List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [fD'] <;> ring)
        (by omega) (by omega) (by omega) (by omega) (by simp [cD']) (by simp [cD']) (by simp [cD']) (by simp [cD']) (by simp [cD']))
    (fun j j1 j2 => by
      obtain ⟨i, h⟩ := hX' j j1 j2
      refine ⟨1, le_rfl, by omega, ?_⟩
      exact free' (i := i) (j := j) (k1 := j - 1) (k2 := j + 1) (k3 := j - 2) (k4 := j + 2) h (by intro p hp; simp only [cX', List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [fX'] <;> ring)
        (by omega) (by omega) (by omega) (by omega) (by simp [cX']) (by simp [cX']) (by simp [cX']) (by simp [cX']) (by simp [cX']))
    (c := c) (d := d) (c' := c') (c1 := e) (c1' := e') (by omega) hd4 hc8 he8 (by omega)
    (full hL1 (by intro p hp; simp only [cL1, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [fL1] <;> ring)
      (by intro s hs; simp only [rimL1, List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [cL1], by omega, by omega, by omega, by omega⟩))
    (full hL2 (by intro p hp; simp only [cL2, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [fL2] <;> ring)
      (by intro s hs; simp only [rimL2, List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [cL2], by omega, by omega, by omega, by omega⟩))
    (full hL3 (by intro p hp; simp only [cL3, List.mem_cons, List.not_mem_nil, or_false] at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [fL3] <;> ring)
      (by intro s hs; simp only [rimL3, List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by simp [cL3], by omega, by omega, by omega, by omega⟩))
  constructor
  · obtain ⟨γ, i1, i2, i3⟩ := P1.frame hn (px, py) (ux, uy) (wx, wy) dt
    refine ⟨γ, i1, i2, fun k t k0 k1 e => ?_⟩
    obtain ⟨j0, j1, j2⟩ := i3 ((k : ℝ), (k : ℝ) ^ 2)
    obtain ⟨l1, l2⟩ := hk k k0 k1
    rw [inj hx t (ι k) (by rw [e, hι k k0 k1])]
    exact P1.ext hn 0 (by rw [j0, P1.one]) (by rw [j1]; exact l1.symm) (by rw [j2]; exact l2.symm)
  · obtain ⟨γ, i1, i2, i3⟩ := P2.frame hm (px', py') (ux', uy') (wx', wy') dt'
    refine ⟨γ, i1, i2, fun k t k0 k1 e => ?_⟩
    obtain ⟨j0, j1, j2⟩ := i3 ((k : ℝ), (k : ℝ) ^ 2)
    obtain ⟨l1, l2⟩ := hk' k k0 k1
    rw [inj hz t (ι' k) (by rw [e, hι' k k0 k1])]
    exact P2.ext hm 0 (by rw [j0, P2.one]) (by rw [j1]; exact l1.symm) (by rw [j2]; exact l2.symm)

end

end PaperU

#print axioms PaperU.prop_integer
