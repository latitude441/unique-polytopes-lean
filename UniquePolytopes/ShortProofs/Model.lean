/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import UniquePolytopes.Statements

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

## Hand proof

This is the short proof of Lemma 8.1. The elements of the space F are the functions f(x) + g(z) with polynomials f, g of degree at most 2.

1. Two columns. Let f + g be 0 at all open cells of the columns x_t and x_(t+1). By (G2) the column x_t has three open cells, so g has the value -f(x_t) at three different rows, and g is constant. So f + g is a polynomial in x of degree at most 2, and it is 0 at x_t and x_(t+1). So it is a multiple of v_t. In the same way, a function that is 0 at all open cells of two neighbouring rows is a multiple of u_r. A function that is 0 at all open cells is 0: it is constant in z and constant in x by the same argument, and it has a zero.

2. For each y in the set L, the forms in S that are 0 at y have the common kernel <y>. For the functions v_t and u_r this is 1, because S contains the values at the open cells and v_t is 0 at the cells of the columns x_t, x_(t+1). For the caps it is a hypothesis.

3. No two different elements of L are proportional. Two functions v_t have different zero sets on the columns, and in the same way for the u_r. A cap depends on x and on z, but v_t does not depend on z and u_r does not depend on x. For two caps the claim is a hypothesis.

4. The polytope. Let H be the sum of the forms in S. It is non-negative on L. If H(y) = 0 for some y in L, all forms in S are 0 at y, and y = 0 by 1, which is false. So H is positive on L. Complete H to linear coordinates of F with H as the first coordinate, and let P be the convex hull of the points y / H(y) in the affine chart H = 1.

5. The vertices. For y in L let G_y be the sum of the forms in S that are 0 at y. It is non-negative on L, and G_y(y) = 0. If G_y(y') = 0 for y' in L, all forms in the sum are 0 at y', so y' is a multiple of y by 2, and y' = y by 3. So G_y shows that the point of y is a vertex. This gives (a). The number of names is n + m + |C|, and different names give different points.

6. The facets. Let (x_t, z_r) be an open cell. The value at this cell is non-negative on L. By the zeros of v_i and u_j it is 0 exactly at v_(t-1), v_t, u_(r-1), u_r and at the caps with this cell in the rim. The four functions v_(t-1), v_t, u_(r-1), u_r are linearly independent: if a v_(t-1) + b v_t + a' u_(r-1) + b' u_r = 0, then a v_(t-1) + b v_t is constant and is 0 at x_t, so it is 0. At x_(t-1) the function v_(t-1) is 0 and v_t is not 0, so b = 0 and then a = 0. In the same way a' = b' = 0. The value at the cell is positive at v_(t+1). So these four functions span the kernel of the value, the points of P span an affine space of dimension 4, and the zero face is a facet. This gives (b).

## Fidelity statement

The printed statement (Lemma 8.1):

Let (G2) hold, and let no two caps in $\mathcal C$ be proportional. Let $S$ be a finite set of linear forms on $\mathcal F$ that contains the values at all open cells. Suppose that each form in $S$ is non-negative on the set $\mathcal L=\{v_0,\dots,v_{n-1},u_0,\dots,u_{m-1}\}\cup\mathcal C$. Suppose also that for each $w\in\mathcal C$ the forms in $S$ that are $0$ at $w$ have the common kernel $\langle w\rangle$. Then there are a linear bijection from $\mathcal F$ to $\mathbb R^5$ and a polytope $P$ with the following properties.

**(a)** The bijection maps the elements of $\mathcal L$ to positive multiples of the vectors of the vertices of $P$, and $P$ has $n+m+|\mathcal C|$ vertices.

**(b)** For each open cell $s=(x_t,z_r)$ the value at $s$ is the form of a facet of $P$. The vertices of this facet are $v_{t-1},v_t,u_{r-1},u_r$ and the caps with $s$ in the rim.

The Lean statement and all differences:

- `lem_model_short` has the statement of `UniquePolytopes.lem_model`, word for word. The last line of this file checks this.
- The columns `x 0 < x 1 < ...` and the rows `z 0 < z 1 < ...` are strictly increasing, with `n, m >= 5`, as in Section 8. An element of F is given by its five coefficients of 1, x, x^2, z, z^2.
- `CC` is the finite set of caps, `IsCap` says that both quadratic coefficients and the constant rho are positive, and `np` says that no two caps are proportional.
- The hypothesis on the common kernel asks only that the common kernel is contained in the line of the cap. The other inclusion is clear, so the hypothesis is not stronger than the printed one.
- `IsModel` holds the linear bijection, part (a) and part (b): the family `p` is a polytope with these vertices, the bijection carries each named function to a positive multiple of the vector of its vertex, and for each open cell the value is non-negative, is 0 exactly at the named vertices, and defines a facet.
- `Function.Injective p` and the last equation give the number n + m + |C| of the vertices.
- AI reader verdict: SAME.

## Results used

Facts from other parts of the library: the zeros of the functions v_t and u_r at the columns and rows, the completion of a non-zero form to linear coordinates, and the fact that a face with four independent vertex vectors that is not the whole polytope is a facet.
-/

namespace ShortProofs.Model

open Module PT4.Arith PT4.PapForm

private abbrev Coeff := Fin 5 → ℝ

variable {n m : ℕ} [NeZero n] [NeZero m] {x z : ℕ → ℝ} {CC : Set Ell}

private theorem line_zero {P : ℕ → Prop} {a b d : ℝ}
    (hx : ∀ i j, i < j → j < n → x i < x j)
    (many : 3 ≤ {i | i < n ∧ P i}.ncard)
    (h : ∀ i, i < n → P i → d + a * x i + b * x i ^ 2 = 0) :
    a = 0 ∧ b = 0 ∧ d = 0 := by
  obtain ⟨i, j, k, hi, hj, hk, ij, ik, jk⟩ := three_of many
  exact const3 (inj_of hx hi.1 hj.1 ij) (inj_of hx hi.1 hk.1 ik)
    (inj_of hx hj.1 hk.1 jk) (h i hi.1 hi.2) (h j hj.1 hj.2) (h k hk.1 hk.2)

private theorem grid_kernels
    (hn : 5 ≤ n) (hm : 5 ≤ m)
    (hx : ∀ a b, a < b → b < n → x a < x b)
    (hz : ∀ a b, a < b → b < m → z a < z b) (g : G2 n m x z CC)
    (S : Set (Dual ℝ Coeff))
    (val : ∀ t r, t < n → r < m → OpenC x z CC t r →
      ∃ ψ ∈ S, ∀ e, ψ e = fn e (x t) (z r))
    (ker : ∀ w ∈ CC, ∀ e, (∀ ψ ∈ S, ψ w.vec = 0 → ψ e = 0) → ∃ k : ℝ, e = k • w.vec) :
    (∀ e, (∀ ψ ∈ S, ψ e = 0) → e = 0) ∧
    ∀ y, ∀ e, (∀ ψ ∈ S, ψ (vec8 n m x z CC y) = 0 → ψ e = 0) →
      ∃ k : ℝ, e = k • vec8 n m x z CC y := by
  have col (e : Coeff) (i : ℕ) (hi : i < n)
      (h : ∀ r, r < m → OpenC x z CC i r → fn e (x i) (z r) = 0) :
      e 3 = 0 ∧ e 4 = 0 ∧ e 0 + e 1 * x i + e 2 * x i ^ 2 = 0 :=
    line_zero (P := OpenC x z CC i) hz (g.2 i hi) h
  have row (e : Coeff) (j : ℕ) (hj : j < m)
      (h : ∀ t, t < n → OpenC x z CC t j → fn e (x t) (z j) = 0) :
      e 1 = 0 ∧ e 2 = 0 ∧ e 0 + e 3 * z j + e 4 * z j ^ 2 = 0 := by
    refine line_zero (P := fun t => OpenC x z CC t j) hx (g.1 j hj) ?_
    intro t ht o
    have he := h t ht o
    unfold fn at he
    linear_combination he
  constructor
  · intro e h
    have allCells (t r : ℕ) (ht : t < n) (hr : r < m) (o : OpenC x z CC t r) :
        fn e (x t) (z r) = 0 := by
      obtain ⟨ψ, hψ, ev⟩ := val t r ht hr o
      exact (ev e).symm.trans (h ψ hψ)
    obtain ⟨h3,h4,h0⟩ := col e 0 (by omega) (fun r hr => allCells 0 r (by omega) hr)
    obtain ⟨h1,h2,-⟩ := row e 0 (by omega) (fun t ht => allCells t 0 ht (by omega))
    simp only [h1, h2, zero_mul, add_zero] at h0
    funext i
    fin_cases i
    exacts [h0, h1, h2, h3, h4]
  · rintro (i | j | w) e h
    · have van (s : ZMod n) (hs : s = i ∨ s = i + 1) :
          e 3 = 0 ∧ e 4 = 0 ∧ e 0 + e 1 * x s.val + e 2 * x s.val ^ 2 = 0 := by
        apply col e s.val (ZMod.val_lt s)
        intro r hr o
        obtain ⟨ψ, hψ, ev⟩ := val _ _ (ZMod.val_lt s) hr o
        rw [← ev]
        apply h ψ hψ
        rw [ev, fnv]
        exact (side_val (by omega) hx i s).2.mpr hs
      obtain ⟨h3,h4,h0⟩ := van i (.inl rfl)
      obtain ⟨k,a,b,c⟩ := side_mul (by omega) hx i h0 (van (i+1) (.inr rfl)).2.2
      refine ⟨k, funext fun q => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul]
      fin_cases q
      exacts [a, b, c, h3.trans (mul_zero k).symm, h4.trans (mul_zero k).symm]
    · have van (s : ZMod m) (hs : s = j ∨ s = j + 1) :
          e 1 = 0 ∧ e 2 = 0 ∧ e 0 + e 3 * z s.val + e 4 * z s.val ^ 2 = 0 := by
        apply row e s.val (ZMod.val_lt s)
        intro t ht o
        obtain ⟨ψ, hψ, ev⟩ := val _ _ ht (ZMod.val_lt s) o
        rw [← ev]
        apply h ψ hψ
        rw [ev, fnu]
        exact (side_val (by omega) hz j s).2.mpr hs
      obtain ⟨h1,h2,h0⟩ := van j (.inl rfl)
      obtain ⟨k,a,b,c⟩ := side_mul (by omega) hz j h0 (van (j+1) (.inr rfl)).2.2
      refine ⟨k, funext fun q => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul]
      fin_cases q
      exacts [a, h1.trans (mul_zero k).symm, h2.trans (mul_zero k).symm, b, c]
    · exact ker w.1 w.2 e h

-- Inclusion of the two cyclic zero sets already identifies a side.
private theorem same_side (hn : 5 ≤ n) (hx : ∀ a b, a < b → b < n → x a < x b)
    (i j : ZMod n) (k : ℝ)
    (h0 : side n x i.val 0 = k * side n x j.val 0)
    (h1 : side n x i.val 1 = k * side n x j.val 1)
    (h2 : side n x i.val 2 = k * side n x j.val 2) : i = j := by
  have incl (s : ZMod n) (h : s = j ∨ s = j + 1) : s = i ∨ s = i + 1 := by
    apply (side_val (by omega) hx i s).2.mp
    rw [h0,h1,h2]
    have hj := (side_val (by omega) hx j s).2.mpr h
    linear_combination k * hj
  rcases incl j (.inl rfl) with e | e
  · exact e.symm
  rcases incl (j+1) (.inr rfl) with f | f
  · exfalso
    apply PT4.Red.nz2 (n := n) (by omega)
    linear_combination f - e
  · exact (add_right_cancel f).symm

private theorem vector_ne (hc : ∀ w ∈ CC, IsCap w) (y : Nm n m CC) :
    vec8 n m x z CC y ≠ 0 := by
  rintro h
  rcases y with i | j | w
  · exact side2 (n := n) x i.val (congrFun h 2)
  · exact side2 (n := m) z j.val (congrFun h 4)
  · exact (hc _ w.2).1.ne' (congrFun h 2)

private theorem distinct_names
    (hn : 5 ≤ n) (hm : 5 ≤ m)
    (hx : ∀ a b, a < b → b < n → x a < x b)
    (hz : ∀ a b, a < b → b < m → z a < z b) (hc : ∀ w ∈ CC, IsCap w)
    (np : ∀ w ∈ CC, ∀ w' ∈ CC, w ≠ w' → ∀ k : ℝ, w'.vec ≠ k • w.vec)
    {u v : Nm n m CC} {k : ℝ} (h : vec8 n m x z CC u = k • vec8 n m x z CC v) :
    u = v := by
  have hk : k ≠ 0 := by
    intro he
    rw [he, zero_smul] at h
    exact vector_ne hc u h
  rcases u with i | j | w <;> rcases v with i' | j' | w'
  · rw [same_side hn hx i i' k (congrFun h 0) (congrFun h 1) (congrFun h 2)]
  · have e : side n x i.val 2 = k * 0 := congrFun h 2
    exact False.elim (side2 (n := n) x i.val (e.trans (mul_zero k)))
  · exact False.elim (mul_ne_zero hk (hc _ w'.2).2.1.ne' (congrFun h 4).symm)
  · have e : side m z j.val 2 = k * 0 := congrFun h 4
    exact False.elim (side2 (n := m) z j.val (e.trans (mul_zero k)))
  · rw [same_side hm hz j j' k (congrFun h 0) (congrFun h 3) (congrFun h 4)]
  · exact False.elim (mul_ne_zero hk (hc _ w'.2).1.ne' (congrFun h 2).symm)
  · have e : w.1.mu = k * 0 := congrFun h 4
    exact False.elim ((hc _ w.2).2.1.ne' (e.trans (mul_zero k)))
  · have e : w.1.la = k * 0 := congrFun h 2
    exact False.elim ((hc _ w.2).1.ne' (e.trans (mul_zero k)))
  · by_cases e : w'.1 = w.1
    · rw [Subtype.ext e]
    · exact False.elim (np _ w'.2 _ w.2 e k h)

-- A sum of nonnegative forms vanishes precisely where all summands vanish.
private theorem sum_strict {E : Type} [AddCommGroup E] [Module ℝ E]
    (T : Finset (Dual ℝ E)) (v : E) (nn : ∀ f ∈ T, 0 ≤ f v)
    (h : (∀ f ∈ T, f v = 0) → False) : 0 < (∑ f ∈ T, f) v := by
  rw [LinearMap.sum_apply]
  exact lt_of_le_of_ne (Finset.sum_nonneg nn) fun e =>
    h ((Finset.sum_eq_zero_iff_of_nonneg nn).mp e.symm)

private theorem expose_family {ι E : Type} [AddCommGroup E] [Module ℝ E] (V : ι → E)
    (S : Set (Dual ℝ E)) (hS : S.Finite)
    (nn : ∀ ψ ∈ S, ∀ y, 0 ≤ ψ (V y))
    (total : ∀ e, (∀ ψ ∈ S, ψ e = 0) → e = 0)
    (lines : ∀ y, ∀ e, (∀ ψ ∈ S, ψ (V y) = 0 → ψ e = 0) → ∃ k : ℝ, e = k • V y)
    (nz : ∀ y, V y ≠ 0) (sep : ∀ {u v} {k : ℝ}, V u = k • V v → u = v)
    : (∀ y, 0 < (∑ ψ ∈ hS.toFinset, ψ) (V y)) ∧
      ∀ y, ∃ f : Dual ℝ E, f (V y) = 0 ∧ ∀ u, u ≠ y → 0 < f (V u) := by
  classical
  refine ⟨fun y => ?_, fun y => ?_⟩
  · apply sum_strict hS.toFinset (V y) (fun ψ h => nn ψ (hS.mem_toFinset.mp h) y)
    intro zero
    exact nz y (total _ fun ψ h => zero ψ (hS.mem_toFinset.mpr h))
  · let T := hS.toFinset.filter fun ψ => ψ (V y) = 0
    refine ⟨∑ ψ ∈ T, ψ, ?_, ?_⟩
    · rw [LinearMap.sum_apply]
      exact Finset.sum_eq_zero fun ψ h => (Finset.mem_filter.mp h).2
    · intro u hu
      have nnT : ∀ ψ ∈ T, 0 ≤ ψ (V u) :=
        fun ψ h => nn ψ (hS.mem_toFinset.mp (Finset.mem_filter.mp h).1) u
      apply sum_strict T _ nnT
      intro zero
      obtain ⟨k, hk⟩ := lines y (V u) fun ψ h hy =>
        zero ψ (Finset.mem_filter.mpr ⟨hS.mem_toFinset.mpr h, hy⟩)
      exact hu (sep hk)

-- Each pair vanishes at the shared place. Thus any constant combination
-- vanishes there too and is identically zero. Evaluate at the previous place.
private theorem adjacent_free (hn : 5 ≤ n)
    (hx : ∀ a b, a < b → b < n → x a < x b) (i : ZMod n) (a b : ℝ)
    (h1 : a * side n x (i-1).val 1 + b * side n x i.val 1 = 0)
    (h2 : a * side n x (i-1).val 2 + b * side n x i.val 2 = 0) :
    a = 0 ∧ b = 0 := by
  let p := side n x (i-1).val
  let q := side n x i.val
  change a * p 1 + b * q 1 = 0 at h1
  change a * p 2 + b * q 2 = 0 at h2
  have hp : p 0 + x i.val * p 1 + x i.val ^ 2 * p 2 = 0 :=
    (side_val (by omega) hx (i-1) i).2.mpr (.inr (by ring))
  have hq : q 0 + x i.val * q 1 + x i.val ^ 2 * q 2 = 0 :=
    (side_val (by omega) hx i i).2.mpr (.inl rfl)
  have h0 : a * p 0 + b * q 0 = 0 := by
    linear_combination a * hp + b * hq - x i.val * h1 - x i.val ^ 2 * h2
  let s := x (i-1).val
  have hp' : p 0 + s * p 1 + s ^ 2 * p 2 = 0 :=
    (side_val (by omega) hx (i-1) (i-1)).2.mpr (.inl rfl)
  have hq' : q 0 + s * q 1 + s ^ 2 * q 2 ≠ 0 := by
    intro he
    rcases (side_val (by omega) hx i (i-1)).2.mp he with h | h
    · apply PT4.Red.nz1 (n := n) (by omega)
      linear_combination -h
    · apply PT4.Red.nz2 (n := n) (by omega)
      linear_combination -h
  have hb : b * (q 0 + s * q 1 + s ^ 2 * q 2) = 0 := by
    linear_combination h0 + s * h1 + s ^ 2 * h2 - a * hp'
  have eb := (mul_eq_zero.mp hb).resolve_right hq'
  rw [eb, zero_mul, add_zero] at h2
  exact ⟨(mul_eq_zero.mp h2).resolve_right (side2 (n := n) x (i-1).val), eb⟩

private noncomputable def corners (t : ZMod n) (r : ZMod m) (C : Set Ell) : Fin 4 → Nm n m C :=
  ![.inl (t-1), .inl t, .inr (.inl (r-1)), .inr (.inl r)]

private theorem four_free (hn : 5 ≤ n) (hm : 5 ≤ m)
    (hx : ∀ a b, a < b → b < n → x a < x b)
    (hz : ∀ a b, a < b → b < m → z a < z b) (t : ZMod n) (r : ZMod m) :
    LinearIndependent ℝ (fun i => vec8 n m x z CC (corners t r CC i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c h
  rw [Fin.sum_univ_four] at h
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  have h4 := congrFun h 4
  simp only [corners, vec8, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, add_zero,
    zero_add] at h1 h2 h3 h4
  obtain ⟨a,b⟩ := adjacent_free hn hx t (c 0) (c 1) h1 h2
  obtain ⟨d,e⟩ := adjacent_free hm hz r (c 2) (c 3) h3 h4
  intro i
  fin_cases i
  exacts [a,b,d,e]

private theorem side_at (hn : 5 ≤ n) (hx : ∀ a b, a < b → b < n → x a < x b)
    (i t : ZMod n) :
    0 ≤ side n x i.val 0 + x t.val * side n x i.val 1 + x t.val ^ 2 * side n x i.val 2 ∧
    (side n x i.val 0 + x t.val * side n x i.val 1 + x t.val ^ 2 * side n x i.val 2 = 0 ↔
      i = t - 1 ∨ i = t) := by
  obtain ⟨h, e⟩ := side_val (by omega) hx i t
  refine ⟨h, e.trans ?_⟩
  constructor
  · rintro (h' | h')
    · exact .inr h'.symm
    · exact .inl (by rw [h']; ring)
  · rintro (h' | h')
    · exact .inr (by rw [h']; ring)
    · exact .inl h'.symm

private theorem at_cell (hn : 5 ≤ n) (hm : 5 ≤ m)
    (hx : ∀ a b, a < b → b < n → x a < x b)
    (hz : ∀ a b, a < b → b < m → z a < z b)
    (t : ZMod n) (r : ZMod m) (o : OpenC x z CC t.val r.val) (y : Nm n m CC) :
    0 ≤ fn (vec8 n m x z CC y) (x t.val) (z r.val) ∧
      (fn (vec8 n m x z CC y) (x t.val) (z r.val) = 0 ↔ Inc8 x z CC t r y) := by
  rcases y with i | j | w
  · rw [fnv]
    exact side_at hn hx i t
  · rw [fnu]
    exact side_at hm hz j r
  · change 0 ≤ fn w.1.vec (x t.val) (z r.val) ∧
      (fn w.1.vec (x t.val) (z r.val) = 0 ↔ w.1.F (x t.val) (z r.val) = 0)
    rw [fn_vec]
    exact ⟨not_lt.mp (o _ w.2), Iff.rfl⟩

private theorem on_cell (t : ZMod n) (r : ZMod m) (i : Fin 4) :
    Inc8 x z CC t r (corners t r CC i) := by
  fin_cases i
  exacts [.inl rfl, .inr rfl, .inl rfl, .inr rfl]

private theorem off_cell (hn : 5 ≤ n) (t : ZMod n) (r : ZMod m) :
    ¬ Inc8 x z CC t r (.inl (t+1)) := by
  rintro (h | h)
  · apply PT4.Red.nz2 (n := n) (by omega)
    linear_combination h
  · apply PT4.Red.nz1 (n := n) (by omega)
    linear_combination h

-- Four independent zeros fill the kernel. A single positive value then
-- supplies every missing multiple of the transverse vector.
private theorem fill {ι : Type} (V : ι → Coeff) (L : Dual ℝ Coeff) (w : Fin 4 → ι)
    (li : LinearIndependent ℝ (fun i => V (w i))) (hz : ∀ i, L (V (w i)) = 0)
    (u : ι) (hu : 0 < L (V u)) : Submodule.span ℝ (Set.range V) = ⊤ := by
  have lt : finrank ℝ (LinearMap.ker L) < finrank ℝ Coeff := by
    apply Submodule.finrank_lt
    intro top
    have h : V u ∈ LinearMap.ker L := by rw [top]; trivial
    exact hu.ne' h
  have le : Submodule.span ℝ (Set.range fun i => V (w i)) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hz i
  have eq := Submodule.eq_of_le_of_finrank_le le (by
    rw [finrank_span_eq_card li, Fintype.card_fin]
    change finrank ℝ (LinearMap.ker L) < finrank ℝ (Fin 5 → ℝ) at lt
    rw [finrank_fin_fun] at lt
    omega)
  let M := Submodule.span ℝ (Set.range V)
  have base (j : ι) : V j ∈ M := by
    apply Submodule.subset_span
    exact ⟨j, rfl⟩
  have sub : LinearMap.ker L ≤ M := by
    rw [← eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact base (w i)
  rw [eq_top_iff]
  intro y _
  let a := L y / L (V u)
  have diff : y - a • V u ∈ LinearMap.ker L := by
    change L (y - (L y / L (V u)) • V u) = 0
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hu.ne', sub_self]
  have mem : a • V u ∈ M := M.smul_mem a (base u)
  have hy := M.add_mem (sub diff) mem
  rw [sub_add_cancel] at hy
  exact hy

private theorem grid_span (hn : 5 ≤ n) (hm : 5 ≤ m)
    (hx : ∀ a b, a < b → b < n → x a < x b)
    (hz : ∀ a b, a < b → b < m → z a < z b) (g : G2 n m x z CC) :
    Submodule.span ℝ (Set.range (vec8 n m x z CC)) = ⊤ := by
  let t : ZMod n := 0
  obtain ⟨j, _, _, hj, -⟩ := three_of (g.2 t.val (ZMod.val_lt t))
  let r : ZMod m := j
  have o : OpenC x z CC t.val r.val := by
    dsimp only [r]
    rw [ZMod.val_natCast_of_lt hj.1]
    exact hj.2
  have vals := at_cell hn hm hx hz t r o
  refine fill (vec8 n m x z CC) (TL (pt (x t.val)) (pt (z r.val))) (corners t r CC)
    (four_free (CC := CC) hn hm hx hz t r) ?_ (.inl (t+1)) ?_
  · intro i
    rw [TL_apply, ← fn_T]
    exact (vals _).2.mpr (on_cell (x := x) (z := z) (CC := CC) t r i)
  · rw [TL_apply, ← fn_T]
    obtain ⟨nn, ez⟩ := vals (.inl (t+1))
    exact lt_of_le_of_ne nn fun h => off_cell (x := x) (z := z) (CC := CC) hn t r (ez.mp h.symm)

open PaperU

theorem lem_model_short (hn : 5 ≤ n) (hm : 5 ≤ m) (hx : ∀ a b, a < b → b < n → x a < x b) (hz : ∀ a b, a < b → b < m → z a < z b) (fin : CC.Finite) (hc : ∀ w ∈ CC, IsCap w)
    (g2 : G2 n m x z CC) (np : ∀ w ∈ CC, ∀ w' ∈ CC, w ≠ w' → ∀ k : ℝ, w'.vec ≠ k • w.vec)
    (S : Set (Dual ℝ (Fin 5 → ℝ))) (hS : S.Finite) (val : ∀ t r, t < n → r < m → OpenC x z CC t r → ∃ ψ ∈ S, ∀ e, ψ e = fn e (x t) (z r))
    (nonneg : ∀ ψ ∈ S, ∀ y, 0 ≤ ψ (vec8 n m x z CC y)) (ker : ∀ w ∈ CC, ∀ e, (∀ ψ ∈ S, ψ w.vec = 0 → ψ e = 0) → ∃ k : ℝ, e = k • w.vec) :
    ∃ p, IsModel n m x z CC p ∧ Function.Injective p ∧ Nat.card (Nm n m CC) = n + m + CC.ncard := by
  classical
  have := fin.to_subtype
  let : Fintype (Nm n m CC) := Fintype.ofFinite _
  let V := vec8 n m x z CC
  obtain ⟨total, lines⟩ := grid_kernels hn hm hx hz g2 S val ker
  let H : Dual ℝ Coeff := ∑ ψ ∈ hS.toFinset, ψ
  obtain ⟨pos, vert⟩ := expose_family V S hS nonneg total lines
    (vector_ne (x := x) (z := z) hc)
    (fun {u v k} h => distinct_names hn hm hx hz hc np h)
  change ∀ y, 0 < H (V y) at pos
  have hp : PU6.HPoly V := ⟨grid_span hn hm hx hz g2, ⟨H, pos⟩, vert⟩
  have nz : H ≠ 0 := by
    intro h
    have gt := pos (.inl 0)
    rw [h] at gt
    exact lt_irrefl _ gt
  obtain ⟨Θ, hfirst⟩ := chartH H nz
  let l := fun y => H (V y)
  have lp (y) : 0 < l y := pos y
  let p := fun y => (Θ.symm ((l y)⁻¹ • V y)).2
  have normalize (y) : Θ.symm ((l y)⁻¹ • V y) = (1, p y) := by
    refine Prod.ext ?_ rfl
    change (Θ.symm ((l y)⁻¹ • V y)).1 = 1
    rw [← hfirst, LinearEquiv.apply_symm_apply, map_smul, smul_eq_mul]
    exact inv_mul_cancel₀ (lp y).ne'
  have chart (y) : V y = l y • Θ (1, p y) := by
    rw [← normalize y, LinearEquiv.apply_symm_apply, smul_smul, mul_inv_cancel₀ (lp y).ne',
      one_smul]
  have P := poly_chart Θ V hp p l pos chart
  refine ⟨p, ⟨P, ⟨Θ.symm, l, fun y => ⟨pos y, ?_⟩⟩, ?_⟩, P.2.injective, ?_⟩
  · rw [LinearEquiv.symm_apply_eq, map_smul]
    exact chart y
  · intro t r o
    have vals := at_cell hn hm hx hz t r o
    refine ⟨vals, ?_⟩
    have face : PU6.IsFace p {y | Inc8 x z CC t r y} := by
      refine face_form Θ V p l pos chart (TL (pt (x t.val)) (pt (z r.val)))
        {y | Inc8 x z CC t r y} ?_
      intro y
      rw [TL_apply, ← fn_T]
      exact vals y
    exact facet_of Θ V p l pos chart face ⟨.inl (t+1), off_cell (x := x) (z := z) (CC := CC) hn t r⟩
      (corners t r CC) (on_cell (x := x) (z := z) (CC := CC) t r)
      (Fintype.linearIndependent_iff.mp (four_free (CC := CC) hn hm hx hz t r))
  · rw [Nat.card_sum, Nat.card_sum, Nat.card_zmod, Nat.card_zmod, Nat.card_coe_set_eq, add_assoc]

end ShortProofs.Model

/-! Lean checks here that this is the statement of the theorem of `Statements.lean`, word for word. -/

example : type_of% @UniquePolytopes.lem_model := @ShortProofs.Model.lem_model_short
