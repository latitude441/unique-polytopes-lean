/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Classes.Exist
public import Library.NumberFields.ProjectiveUniqueness

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Printed: the uniqueness part of Theorem 10.2 of "Projectively unique polytopes in every dimension at least four: their number and their fields of realization", in a more general form with a property R of the column polygon.

Objects. X is a finite set of real numbers. The columns col(0), col(1), ... are the elements of the set X together with 0, 1, ..., N1 + 100, in increasing order; there are nn = N1 + |X| + 101 of them. The rows are 0, ..., M1 + 100; there are mm = M1 + 101 of them. Put pt(t) = (t, t^2). For p, q in R^2 let T(p,q) be the linear form x0 + p1 x1 + p2 x2 + q1 x3 + q2 x4 on R^5. A cap is a polynomial la(x-c)^2 + mu(z-d)^2 - rho; its coefficient vector in the basis (1, x, x^2, z, z^2) is a vector of R^5, and T(pt(x), pt(z)) of this vector is the value of the cap at (x, z). A cell (t, r) is valid if no cap is negative at it. The rim of a cap is the set of cells where the cap is 0. The vertex names Vtx are the sides of the two polygons and the caps; vec i in R^5 is the vector of the vertex i. The form hgt is the sum of the forms T of all valid cells, and pol i is the point of R^4 with the last four coordinates of vec i divided by hgt(vec i). The relation Inc t r i says that the form of the cell (t, r) is 0 at vec i.

The hypothesis Layout is a list of combinatorial facts about the caps and the grid: the columns are increasing and are the given set; each cap has a valid cell off its rim, and all its rim cells are valid; each row and each column has a valid cell that avoids two given ones; for all but three indices there are three domino caps, in both directions; the graph of these is connected; the cap conditions of the integer cells hold; and the level caps are in place. The hypothesis Exist says that pol is the list of the vertices of a polytope in R^4, that each valid cell gives a face with the vertex set Inc, and that hgt is positive at each vec i.

first. The faces of pol from the valid cells go under the combinatorial isomorphism sigma to faces of w. So for each valid cell there is an affine function on R^4 that is >= 0 at all vertices of w and is 0 exactly at the vertices w(sigma i) with Inc t r i. Write it as a linear form F(t,r) on R x R^4. The Layout facts give the hypotheses of the reduction theorem (the printed Proposition 8.2): there are a cyclically ordered strictly convex polygon a with nn vertices, one, b, with mm vertices, a linear bijection Phi from R x R^4 to R^5, and numbers k > 0 with F(t,r) = k T(a_t, b_r) composed with Phi at the valid cells. A cap vertex is a vector at which exactly the forms of its rim vanish. So for each cap there are affine functions f and g on R^2 with f(a_t) + g(b_r) >= 0 at the valid cells, and = 0 exactly at the rim cells.

Now look at the integer columns and all rows. The caps D, X, D', X' and the three level caps satisfy the hypotheses of the integer point theorem (the printed Proposition 9.1), with N = N1 + 100 and M = M1 + 100. Thus a at the integer k is p + k u + k^2 w with u, w linearly independent, and b_k has the same form with other vectors. An affine change of coordinates in each factor R^2 takes these to a_k = (k, k^2) and b_k = (k, k^2). Such a change keeps the convexity and the order of the polygons and the cap conditions, and it changes T(a,b) by a linear bijection of R^5, which goes into Phi. So b_r = pt(r) for all rows, and a is a convex polygon with a = (k, k^2) at each integer column. The further caps C(i) satisfy the condition in the hypothesis on R. So R a holds. This is the conclusion, with a0 = a and Psi = the new bijection.
The general step with abstract N, M and abstract centres of the level caps is the lemma completion_set; first applies it with the centres N1 + 40, N1 + 48, N1 + 47 for the columns and M1 + 45, M1 + 56 for the rows.

finish. Here a0(t) = pt(col t). Let i be a vertex. All forms F(t,r) of valid cells with Inc t r i vanish at (1, w(sigma i)). Hence the forms T(pt(col t), pt r) of these cells vanish at Psi(1, w(sigma i)). The common zeros of these forms are the multiples of vec i (for the sides of the polygons this is the kernel statement for two adjacent columns or rows, and for the caps it is the part of Layout that a cap is known from its rim up to a factor). So Psi(1, w(sigma i)) = l_i vec i. There is a valid cell that is not in Inc for i. At Psi(1, w(sigma i)) all forms of valid cells are >= 0 and this one is > 0, so hgt is > 0 there. Since hgt(vec i) > 0, l_i > 0. Let J : R^5 -> R x R^4 be e -> (hgt(e), e_1, ..., e_4). The coefficient of e_0 in hgt is the number of valid cells, which is positive, so J is a linear bijection. J(vec i) = hgt(vec i) (1, pol i). Thus the inverse of J followed by the inverse of Psi takes (1, pol i) to the multiple 1/(l_i hgt(vec i)) > 0 of (1, w(sigma i)). This is the projective isomorphism.

The other results of the file.
The realizations of a system with several solutions. `completion_set`: the completion theorem with a property R of the planar data in place of one fixed solution. `first`: in each realization of the face lattice of `pol` the facet forms are the cell forms of planar columns a₀ with the property R. `finish`: if these are the columns of the system itself, the realization is projectively equivalent to `pol`.
That of the two modules: the reduction theorem gives planar columns a and rows b with F(t,r) = k T(a t, b r) o Phi; the integer columns and rows are, up to one affine map of each plane, the points (k,k^2); after these maps the columns a₀ satisfy the polygon condition, the integer columns and the cap conditions, so R a₀. If a₀ t = (x_t, x_t^2) for the columns of the system, the vector of each vertex is known from the forms that vanish on it, up to a factor, and the factor is positive; this is a projective isomorphism.

Notes on the statements. `PU6.IsCombIso`, `PU6.IsProjIso` are the definitions. R is any property. No cited theorem, no table.

=== STATEMENTS
* first : Let N1, M1 be natural numbers, X a finite set of real numbers, C a family of caps with index type iota. Assume Layout N1 M1 X C and Exist N1 M1 X C, and that no element of X equals a natural number. Let R be a property of families a : Z/nn -> R^2, where nn = N1 + |X| + 101. Assume (rg): each family a has the property R if (1) a is a strictly convex polygon in this cyclic order, (2) a_t = (k, k^2) for each t < nn and each natural number k with col t = k, and (3) for each i in iota there are two triples f, g such that, at each valid cell (t, r), f_0 + f_1 (a_t)_1 + f_2 (a_t)_2 + g_0 + g_1 r + g_2 r^2 is >= 0, and is 0 if and only if the cap C i is 0 at (col t, r). Let kappa be a finite type, w : kappa -> R^4, and sigma a bijection from the vertex names Vtx to kappa that carries the faces of pol to the faces of w in both directions. Then there are linear forms F(t, r) on R x R^4 (one for each t in Z/nn and each r in Z/mm, where mm = M1 + 101; the columns and rows are named by the standard representatives of t and r), a family a0 : Z/nn -> R^2 and a linear bijection Psi : R x R^4 -> R^5 with: R a0; for each valid cell (t, r) and each vertex i, F(t, r)(1, w(sigma i)) >= 0, with equality if and only if Inc t r i; and for each valid cell (t, r) there is k > 0 with F(t, r)(x) = k T(a0 t, (r, r^2))(Psi x) for all x. It is not assumed that w is a polytope.
  Reader verdict: FAITHFUL
* finish : Let N1, M1, X, C be as above. Assume Layout N1 M1 X C and Exist N1 M1 X C. Let kappa be a type (not assumed finite), w : kappa -> R^4 a family of points, and sigma a bijection from Vtx to kappa. Let F(t, r), for t in Z/nn and r in Z/mm, be linear forms on R x R^4 (nn = N1 + |X| + 101, mm = M1 + 101) and Psi : R x R^4 -> R^5 a linear bijection. Assume that for each valid cell (t, r) and each vertex i, F(t, r)(1, w(sigma i)) >= 0, with equality if and only if Inc t r i. Assume that for each valid cell (t, r) there is k > 0 with F(t, r)(x) = k T((col t, (col t)^2), (r, r^2))(Psi x) for all x. Then there are a linear bijection g of R x R^4 and numbers c_i > 0 with g(1, pol i) = c_i (1, w(sigma i)) for each vertex i, that is, a projective transformation carries pol i to w(sigma i).
  Reader verdict: FAITHFUL
* completion_set : The completion theorem with any property R of the planar columns in place of one fixed solution.
-/

/-! # Classes: uniqueness

An extract: this file holds only the declarations that the theorems of this repository use. -/

open Module PT4.Red PT4.Arith

namespace PT4.Cls

section

variable {n m : ℕ} [NeZero n] [NeZero m] {E κ : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {V : ZMod n → E} {U : ZMod m → E} {W : κ → E}
  {F : ZMod n → ZMod m → Dual ℝ E} {ok : ZMod n → ZMod m → Prop} {rim : κ → ZMod n → ZMod m → Prop}

theorem completion_set (hn : 4 ≤ n) (hm : 4 ≤ m) (hd : finrank ℝ E = 5) (h : Side V U W F ok rim)
    (h' : Side U V W (fun r t => F t r) (fun r t => ok t r) (fun c r t => rim c t r)) (conn : Conn ok)
    {N M : ℤ} (hN : 16 ≤ N) (hM : 16 ≤ M) (ι : ℤ → ZMod n) (ι' : ℤ → ZMod m)
    (inj : ∀ k l, 0 ≤ k → k ≤ N → 0 ≤ l → l ≤ N → ι k = ι l → k = l)
    (inj' : ∀ k l, 0 ≤ k → k ≤ M → 0 ≤ l → l ≤ M → ι' k = ι' l → k = l)
    (cD : ∀ i, 1 ≤ i → i ≤ N - 2 → ∃ j, 1 ≤ j ∧ j ≤ M - 1 ∧ ∃ c, Lay ok rim ι ι' c (Int.rimD i j))
    (cX : ∀ i, 2 ≤ i → i ≤ N - 2 → ∃ j, 1 ≤ j ∧ j ≤ M - 1 ∧ ∃ c, Lay ok rim ι ι' c (Int.rimX i j))
    (cD' : ∀ j, 1 ≤ j → j ≤ M - 2 → ∃ i, 1 ≤ i ∧ i ≤ N - 1 ∧ ∃ c, Lay ok rim ι ι' c (Int.rimD' i j))
    (cX' : ∀ j, 2 ≤ j → j ≤ M - 2 → ∃ i, 1 ≤ i ∧ i ≤ N - 1 ∧ ∃ c, Lay ok rim ι ι' c (Int.rimX' i j))
    {c d c' c1 c1' : ℤ} (hc : 2 ≤ c ∧ c ≤ N - 4) (hd4 : 4 ≤ d ∧ d ≤ N - 4) (hc' : 8 ≤ c' ∧ c' ≤ M - 8)
    (hc1 : 8 ≤ c1 ∧ c1 ≤ N - 8) (hc1' : 2 ≤ c1' ∧ c1' ≤ M - 4)
    (cL1 : ∃ e, Lay ok rim ι ι' e (Int.rimL1 c c')) (cL2 : ∃ e, Lay ok rim ι ι' e (Int.rimL2 d c'))
    (cL3 : ∃ e, Lay ok rim ι ι' e (Int.rimL3 c1 c1'))
    (R : (ZMod n → ℝ × ℝ) → Prop) (b₀ : ZMod m → ℝ × ℝ)
    (rigid : ∀ (a : ZMod n → ℝ × ℝ) (b : ZMod m → ℝ × ℝ) (w : κ → Fin 5 → ℝ), Poly a → Poly b → CapCond ok rim a b w →
      (∀ k, 0 ≤ k → k ≤ N → a (ι k) = ((k : ℝ), (k : ℝ) ^ 2)) → (∀ k, 0 ≤ k → k ≤ M → b (ι' k) = ((k : ℝ), (k : ℝ) ^ 2)) →
      R a ∧ ∀ r, b r = b₀ r) :
    ∃ a₀, R a₀ ∧ ∃ Ψ : E ≃ₗ[ℝ] (Fin 5 → ℝ), ∀ t r, ok t r → ∃ k : ℝ, 0 < k ∧ ∀ x, F t r x = k * T (a₀ t) (b₀ r) (Ψ x) := by
  obtain ⟨a, b, Φ, k, pa, pb, hk, -, -⟩ := reduction hn hm hd h h' conn
  have cc : CapCond ok rim a b (fun c => Φ (W c)) := fun c t r o => reduction_caps h hk c t r o
  have cap : ∀ e R, Lay ok rim ι ι' e R →
      Int.Cap (fun k => (a (ι k)).1) (fun k => (a (ι k)).2) (fun k => (b (ι' k)).1) (fun k => (b (ι' k)).2) R :=
    fun e R hl => cap_of_lay cc h.off hl
  obtain ⟨⟨px, py, ux, uy, wx, wy, dA, eA⟩, ⟨qx, qy, ux', uy', wx', wy', dB, eB⟩⟩ := Int.integer_points hN hM
    (nc_of_poly (by omega) pa inj) (nc_of_poly (by omega) pb inj')
    (fun i h1 h2 => by obtain ⟨j, j1, j2, e, hl⟩ := cD i h1 h2; exact ⟨j, j1, j2, cap e _ hl⟩)
    (fun i h1 h2 => by obtain ⟨j, j1, j2, e, hl⟩ := cX i h1 h2; exact ⟨j, j1, j2, cap e _ hl⟩)
    (fun j h1 h2 => by obtain ⟨i, i1, i2, e, hl⟩ := cD' j h1 h2; exact ⟨i, i1, i2, cap e _ hl⟩)
    (fun j h1 h2 => by obtain ⟨i, i1, i2, e, hl⟩ := cX' j h1 h2; exact ⟨i, i1, i2, cap e _ hl⟩)
    hc hd4 hc' hc1 hc1' (cap _ _ cL1.choose_spec) (cap _ _ cL2.choose_spec) (cap _ _ cL3.choose_spec)
  choose a'' ha'' using fun t => aff_surj (p := (px, py)) (u := (ux, uy)) (v := (wx, wy)) dA (a t)
  choose b'' hb'' using fun r => aff_surj (p := (qx, qy)) (u := (ux', uy')) (v := (wx', wy')) dB (b r)
  have rg := rigid a'' b'' (fun e => Gf (px, py) (ux, uy) (wx, wy) (qx, qy) (ux', uy') (wx', wy') (Φ (W e)))
    (poly_aff (fun t => (ha'' t).symm) pa) (poly_aff (fun r => (hb'' r).symm) pb)
    (fun e t r o => by rw [← T_aff, ha'' t, hb'' r]; exact cc e t r o)
    (fun k k0 kN => aff_inj (p := (px, py)) (u := (ux, uy)) (v := (wx, wy)) dA (by
      rw [ha'']
      have x1 : (a (ι k)).1 = px + (k : ℝ) * ux + (k : ℝ) ^ 2 * wx := (eA k k0 kN).1
      have x2 : (a (ι k)).2 = py + (k : ℝ) * uy + (k : ℝ) ^ 2 * wy := (eA k k0 kN).2
      exact Prod.ext (by simp only [PT4.Red.aff]; linarith) (by simp only [PT4.Red.aff]; linarith)))
    (fun k k0 kM => aff_inj (p := (qx, qy)) (u := (ux', uy')) (v := (wx', wy')) dB (by
      rw [hb'']
      have x1 : (b (ι' k)).1 = qx + (k : ℝ) * ux' + (k : ℝ) ^ 2 * wx' := (eB k k0 kM).1
      have x2 : (b (ι' k)).2 = qy + (k : ℝ) * uy' + (k : ℝ) ^ 2 * wy' := (eB k k0 kM).2
      exact Prod.ext (by simp only [PT4.Red.aff]; linarith) (by simp only [PT4.Red.aff]; linarith)))
  refine ⟨a'', rg.1, Φ.trans (Ge (p := (px, py)) (u := (ux, uy)) (v := (wx, wy)) (q := (qx, qy)) (u' := (ux', uy')) (v' := (wx', wy')) dA dB), fun t r o => ⟨k t r, (hk t r o).1, fun x => ?_⟩⟩
  rw [(hk t r o).2 x, ← ha'' t, ← hb'' r, rg.2 r, T_aff]
  simp only [LinearEquiv.trans_apply, Ge, LinearEquiv.ofBijective_apply] <;> rfl

end

section

variable {ι : Type} {N1 M1 : ℕ} {X : Finset ℝ} {C : ι → Ell}

/-- FIRST HALF: a realization w of the face lattice of `pol` has facet forms that are cell forms of planar data a₀ with the property R, if R follows from the polygon condition, the integer columns and the cap conditions -/
theorem first (L : Layout N1 M1 X C) (Ex : Exist N1 M1 X C) (hC : ∀ k : ℕ, ∀ x ∈ X, x ≠ k) (R : (ZMod (nn N1 X) → ℝ × ℝ) → Prop)
    (rg : ∀ a : ZMod (nn N1 X) → ℝ × ℝ, Poly a → (∀ t, ∀ k : ℕ, col N1 X t.val = k → a t = pt (k : ℝ)) →
      (∀ i : ι, ∃ f g : Fin 3 → ℝ, ∀ t r, ok N1 M1 X C t r → 0 ≤ PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) ∧
        (PT4.Arith.aff f (a t) + PT4.Arith.aff g (pt (r.val : ℝ)) = 0 ↔ (C i).F (col N1 X t.val) (r.val : ℝ) = 0)) → R a)
    {κ : Type} [Fintype κ] (w : κ → Fin 4 → ℝ) (σ : Vtx ι N1 M1 X ≃ κ) (hσ : PU6.IsCombIso (pol N1 M1 X C) w σ) :
    ∃ (F : ZMod (nn N1 X) → ZMod (mm M1) → Dual ℝ (ℝ × (Fin 4 → ℝ))) (a₀ : ZMod (nn N1 X) → ℝ × ℝ) (Ψ : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ)), R a₀ ∧
      (∀ t r, ok N1 M1 X C t r → ∀ i, 0 ≤ F t r ((1 : ℝ), w (σ i)) ∧ (F t r ((1 : ℝ), w (σ i)) = 0 ↔ Inc N1 M1 X C t r i)) ∧
      ∀ t r, ok N1 M1 X C t r → ∃ k : ℝ, 0 < k ∧ ∀ x, F t r x = k * T (a₀ t) (pt (r.val : ℝ)) (Ψ x) := by
  have hn3 : 3 ≤ nn N1 X := by simp only [nn]; omega
  have hn : 4 ≤ nn N1 X := by simp only [nn]; omega
  have hm : 4 ≤ mm M1 := by simp only [mm]; omega
  -- the facet forms of the realization w
  have hF : ∀ t r, ok N1 M1 X C t r → ∃ H : Dual ℝ (ℝ × (Fin 4 → ℝ)),
      ∀ i, 0 ≤ H ((1 : ℝ), w (σ i)) ∧ (H ((1 : ℝ), w (σ i)) = 0 ↔ Inc N1 M1 X C t r i) := by
    intro t r o
    obtain ⟨H, hH⟩ := puFaceForm ((hσ _).1 (Ex.face t r o))
    exact ⟨H, fun i => ⟨(hH (σ i)).1, (hH (σ i)).2.trans σ.injective.mem_set_image⟩⟩
  choose! F hF' using hF
  have hS : Side (fun t => ((1 : ℝ), w (σ (Sum.inl t)))) (fun r => ((1 : ℝ), w (σ (Sum.inr (Sum.inl r)))))
      (fun c => ((1 : ℝ), w (σ (Sum.inr (Sum.inr c))))) F (ok N1 M1 X C) (rim N1 M1 X C) :=
    { fv := fun t r o i => hF' t r o (Sum.inl i)
      fu := fun t r o j => hF' t r o (Sum.inr (Sum.inl j))
      fw := fun t r o c => hF' t r o (Sum.inr (Sum.inr c))
      off := L.off
      row := L.row
      dom := L.dom }
  have hS' : Side (fun r => ((1 : ℝ), w (σ (Sum.inr (Sum.inl r))))) (fun t => ((1 : ℝ), w (σ (Sum.inl t))))
      (fun c => ((1 : ℝ), w (σ (Sum.inr (Sum.inr c))))) (fun r t => F t r) (fun r t => ok N1 M1 X C t r)
      (fun c r t => rim N1 M1 X C c t r) :=
    { fv := fun r t o j => hF' t r o (Sum.inr (Sum.inl j))
      fu := fun r t o i => hF' t r o (Sum.inl i)
      fw := fun r t o c => hF' t r o (Sum.inr (Sum.inr c))
      off := fun c => by obtain ⟨t, r, o, nr⟩ := L.off c; exact ⟨r, t, o, nr⟩
      row := L.colu
      dom := L.dom' }
  have hd : finrank ℝ (ℝ × (Fin 4 → ℝ)) = 5 := by simp
  have sub : ∀ x ∈ Cols N1 X, x ∈ Cols (N1 + 100) X := by
    rintro x (hx | ⟨k, hk, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨k, by omega, rfl⟩
  have tI : ∀ t : ZMod (nn N1 X), ∀ x, col N1 X t.val = x → x ∈ Cols (N1 + 100) X → ((puCidx N1 X x : ℕ) : ZMod (nn N1 X)) = t := by
    intro t x e hx
    obtain ⟨lt, e2⟩ := puCidxSpec L hx
    have := puColInj L lt (ZMod.val_lt t) (e2.trans e.symm)
    rw [this, ZMod.natCast_zmod_val]
  -- the completion step
  obtain ⟨a₀, hR, Ψ, hΨ⟩ := completion_set (N := (N1 : ℤ) + 100) (M := (M1 : ℤ) + 100) hn hm hd hS hS' L.conn (by omega) (by omega)
    (puIota N1 X) (puIota' M1)
    (fun k l k0 k1 l0 l1 e => by
      have hk := puIotaCol L k0 k1
      have hl := puIotaCol L l0 l1
      rw [e] at hk
      exact_mod_cast hk.symm.trans hl)
    (fun k l k0 k1 l0 l1 e => by
      have hk := puIota'Val (M1 := M1) k0 k1
      have hl := puIota'Val (M1 := M1) l0 l1
      rw [e] at hk
      exact_mod_cast hk.symm.trans hl)
    (fun i h1 h2 => by
      obtain ⟨j, j1, j2, hr⟩ := L.capD i h1 h2
      exact ⟨j, j1, j2, puLayOf L (fun a b hab => by simp only [Int.rimD, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun i h1 h2 => by
      obtain ⟨j, j1, j2, hr⟩ := L.capX i h1 h2
      exact ⟨j, j1, j2, puLayOf L (fun a b hab => by simp only [Int.rimX, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun j h1 h2 => by
      obtain ⟨i, i1, i2, hr⟩ := L.capD' j h1 h2
      exact ⟨i, i1, i2, puLayOf L (fun a b hab => by simp only [Int.rimD', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (fun j h1 h2 => by
      obtain ⟨i, i1, i2, hr⟩ := L.capX' j h1 h2
      exact ⟨i, i1, i2, puLayOf L (fun a b hab => by simp only [Int.rimX', List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) hr⟩)
    (c := (N1 : ℤ) + 40) (d := (N1 : ℤ) + 48) (c' := (M1 : ℤ) + 45) (c1 := (N1 : ℤ) + 47) (c1' := (M1 : ℤ) + 56)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (puLayOf L (fun a b hab => by simp only [Int.rimL1, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL1)
    (puLayOf L (fun a b hab => by simp only [Int.rimL2, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL2)
    (puLayOf L (fun a b hab => by simp only [Int.rimL3, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hab; omega) L.capL3)
    R (fun r => pt (r.val : ℝ))
    (fun a b wv pa pb cc ha hb => by
      have bE : ∀ r : ZMod (mm M1), b r = pt (r.val : ℝ) := by
        intro r
        have r1 : (r.val : ℤ) ≤ (M1 : ℤ) + 100 := by have := ZMod.val_lt r; simp only [mm] at this; omega
        have e := hb (r.val : ℤ) (by positivity) r1
        have er : puIota' M1 (r.val : ℤ) = r := by
          show (((r.val : ℤ).toNat : ℕ) : ZMod (mm M1)) = r
          rw [Int.toNat_natCast]
          exact ZMod.natCast_zmod_val r
        rw [er] at e
        rw [e]; simp [pt]
      refine ⟨rg a pa (fun t k e => ?_) (fun i => ?_), bE⟩
      · have hk : k ≤ N1 + 100 := by
          rcases L.mem t.val (ZMod.val_lt t) with hX | ⟨k', hk', e'⟩
          · exact absurd e (hC k _ hX)
          · rw [e] at e'; have : k = k' := by exact_mod_cast e'
            omega
        have e1 := ha (k : ℤ) (by positivity) (by omega)
        simp only [puIota, Int.cast_natCast] at e1
        rw [← tI t k e (Or.inr ⟨k, hk, rfl⟩), e1]; simp [pt]
      · refine ⟨![wv (Sum.inl i) 0, wv (Sum.inl i) 1, wv (Sum.inl i) 2], ![0, wv (Sum.inl i) 3, wv (Sum.inl i) 4], fun t r o => ?_⟩
        have T0 := cc (Sum.inl i) t r o
        rw [bE] at T0
        have e2 : PT4.Arith.aff ![wv (Sum.inl i) 0, wv (Sum.inl i) 1, wv (Sum.inl i) 2] (a t) + PT4.Arith.aff ![0, wv (Sum.inl i) 3, wv (Sum.inl i) 4] (pt (r.val : ℝ)) = T (a t) (pt (r.val : ℝ)) (wv (Sum.inl i)) := by
          simp only [T, PT4.Arith.aff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
        rw [e2]; exact T0)
  exact ⟨F, a₀, Ψ, hR, hF', hΨ⟩

/-- SECOND HALF: if the facet forms of w are the cell forms of the columns of this system, w is projectively equivalent to `pol` -/
theorem finish (L : Layout N1 M1 X C) (Ex : Exist N1 M1 X C) {κ : Type} (w : κ → Fin 4 → ℝ) (σ : Vtx ι N1 M1 X ≃ κ)
    (F : ZMod (nn N1 X) → ZMod (mm M1) → Dual ℝ (ℝ × (Fin 4 → ℝ))) (Ψ : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] (Fin 5 → ℝ))
    (hF' : ∀ t r, ok N1 M1 X C t r → ∀ i, 0 ≤ F t r ((1 : ℝ), w (σ i)) ∧ (F t r ((1 : ℝ), w (σ i)) = 0 ↔ Inc N1 M1 X C t r i))
    (hΨ : ∀ t r, ok N1 M1 X C t r → ∃ k : ℝ, 0 < k ∧ ∀ x, F t r x = k * T (pt (col N1 X t.val)) (pt (r.val : ℝ)) (Ψ x)) :
    PU6.IsProjIso (pol N1 M1 X C) w σ := by
  -- each vertex of w goes to a positive multiple of the vertex of pol
  have hker : ∀ i : Vtx ι N1 M1 X, ∃ l : ℝ, Ψ ((1 : ℝ), w (σ i)) = l • vec N1 M1 X C i := by
    intro i
    have z : ∀ t r, ok N1 M1 X C t r → Inc N1 M1 X C t r i → TT N1 M1 X t r (Ψ ((1 : ℝ), w (σ i))) = 0 := by
      intro t r o hi
      obtain ⟨k, kp, hk⟩ := hΨ t r o
      have e0 := (hF' t r o i).2.2 hi
      rw [hk] at e0
      exact (mul_eq_zero.1 e0).resolve_left kp.ne'
    rcases i with s | j | c
    · exact puKerV L s _ (fun t r o hi => z t r o hi)
    · exact puKerU L j _ (fun t r o hi => z t r o hi)
    · obtain ⟨l, hl⟩ := L.ker c _ (fun t r hr => z t r (L.rim_ok c t r hr) hr)
      exact ⟨l, hl⟩
  choose l hl using hker
  have lpos : ∀ i, 0 < l i := by
    intro i
    have hv := Ex.pos i
    have nn0 : ∀ t r, ok N1 M1 X C t r → 0 ≤ TT N1 M1 X t r (Ψ ((1 : ℝ), w (σ i))) := by
      intro t r o
      obtain ⟨k, kp, hk⟩ := hΨ t r o
      have := (hF' t r o i).1
      rw [hk] at this
      exact nonneg_of_mul_nonneg_right this kp
    obtain ⟨t0, r0, o0, n0⟩ : ∃ t r, ok N1 M1 X C t r ∧ ¬ Inc N1 M1 X C t r i := by
      rcases i with s | j | c
      · obtain ⟨t, o, h1, h2⟩ := L.row 0 s (s + 1)
        exact ⟨t, 0, o, fun h => h.elim h1 h2⟩
      · obtain ⟨r, o, h1, h2⟩ := L.colu 0 j (j + 1)
        exact ⟨0, r, o, fun h => h.elim h1 h2⟩
      · exact L.off c
    have p0 : 0 < TT N1 M1 X t0 r0 (Ψ ((1 : ℝ), w (σ i))) := by
      refine lt_of_le_of_ne (nn0 t0 r0 o0) (fun e => n0 ?_)
      obtain ⟨k, kp, hk⟩ := hΨ t0 r0 o0
      apply ((hF' t0 r0 o0 i).2).1
      rw [hk]
      have e' : T (pt (col N1 X t0.val)) (pt (r0.val : ℝ)) (Ψ ((1 : ℝ), w (σ i))) = 0 := e.symm
      rw [e', mul_zero]
    have hpos : 0 < hgt N1 M1 X C (Ψ ((1 : ℝ), w (σ i))) := by
      unfold hgt
      apply Finset.sum_pos'
      · intro t _
        apply Finset.sum_nonneg
        intro r _
        split_ifs with o
        · exact nn0 t r o
        · exact le_refl 0
      · refine ⟨t0, Finset.mem_univ _, ?_⟩
        apply Finset.sum_pos'
        · intro r _
          split_ifs with o
          · exact nn0 t0 r o
          · exact le_refl 0
        · refine ⟨r0, Finset.mem_univ _, ?_⟩
          rw [if_pos o0]
          exact p0
    rw [hl i, puHgtSmul] at hpos
    nlinarith
  -- the linear map J e = (hgt e, e ∘ succ)
  let J : (Fin 5 → ℝ) →ₗ[ℝ] (ℝ × (Fin 4 → ℝ)) :=
    { toFun := fun e => (hgt N1 M1 X C e, fun j => e j.succ)
      map_add' := fun e e' => Prod.ext (puHgtAdd e e') (funext fun j => rfl)
      map_smul' := fun c e => Prod.ext (puHgtSmul c e) (funext fun j => rfl) }
  have hδ : 0 < hgt N1 M1 X C ![1, 0, 0, 0, 0] := by
    obtain ⟨t0, o0, -, -⟩ := L.row 0 0 0
    unfold hgt
    apply Finset.sum_pos'
    · intro t _
      apply Finset.sum_nonneg
      intro r _
      split_ifs
      · simp [TT, T]
      · exact le_refl 0
    · refine ⟨t0, Finset.mem_univ _, ?_⟩
      apply Finset.sum_pos'
      · intro r _
        split_ifs
        · simp [TT, T]
        · exact le_refl 0
      · refine ⟨0, Finset.mem_univ _, ?_⟩
        rw [if_pos o0]
        simp [TT, T]
  have Jinj : Function.Injective J := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro e he
    have h0 : hgt N1 M1 X C e = 0 := congrArg Prod.fst he
    have h1 : ∀ j : Fin 4, e j.succ = 0 := fun j => congrFun (congrArg Prod.snd he) j
    have e1 : e 1 = 0 := h1 0
    have e2 : e 2 = 0 := h1 1
    have e3 : e 3 = 0 := h1 2
    have e4 : e 4 = 0 := h1 3
    have ee : e = e 0 • ![1, 0, 0, 0, 0] := by
      funext k
      fin_cases k <;> simp [e1, e2, e3, e4]
    rw [ee, puHgtSmul] at h0
    have e0 : e 0 = 0 := (mul_eq_zero.1 h0).resolve_right hδ.ne'
    rw [ee, e0, zero_smul]
  have h55 : finrank ℝ (Fin 5 → ℝ) = finrank ℝ (ℝ × (Fin 4 → ℝ)) := by simp
  let Jeq : (Fin 5 → ℝ) ≃ₗ[ℝ] (ℝ × (Fin 4 → ℝ)) :=
    LinearEquiv.ofBijective J ⟨Jinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank h55).1 Jinj⟩
  refine ⟨Jeq.symm.trans Ψ.symm, fun i => 1 / (l i * hgt N1 M1 X C (vec N1 M1 X C i)), fun i => ⟨?_, ?_⟩⟩
  · have := lpos i
    have := Ex.pos i
    positivity
  · have hp := (Ex.pos i).ne'
    have hJ : Jeq ((hgt N1 M1 X C (vec N1 M1 X C i))⁻¹ • vec N1 M1 X C i) = ((1 : ℝ), pol N1 M1 X C i) := by
      rw [map_smul]
      refine Prod.ext ?_ (funext fun j => ?_)
      · show (hgt N1 M1 X C (vec N1 M1 X C i))⁻¹ * hgt N1 M1 X C (vec N1 M1 X C i) = 1
        exact inv_mul_cancel₀ hp
      · show (hgt N1 M1 X C (vec N1 M1 X C i))⁻¹ * vec N1 M1 X C i j.succ = pol N1 M1 X C i j
        simp only [pol, div_eq_inv_mul]
    have hΨ' : Ψ.symm (vec N1 M1 X C i) = (l i)⁻¹ • ((1 : ℝ), w (σ i)) := by
      have : vec N1 M1 X C i = (l i)⁻¹ • Ψ ((1 : ℝ), w (σ i)) := by
        rw [hl i, smul_smul, inv_mul_cancel₀ (lpos i).ne', one_smul]
      rw [this, map_smul, LinearEquiv.symm_apply_apply]
    rw [LinearEquiv.trans_apply, ← hJ, LinearEquiv.symm_apply_apply, map_smul, hΨ', smul_smul]
    congr 1
    simp only [one_div, mul_inv_rev]

end

end PT4.Cls
