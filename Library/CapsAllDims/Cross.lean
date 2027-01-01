/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.Flat

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. n is a positive integer, th = 2 pi/n, and residues modulo n are used as numbers of columns and rows. m is a number of pairs. A cell of the free sum of m+1 regular n-gons is a tuple t = (t_0, ..., t_m) of residues. TT_t is the linear form h - sum over l of (cos(t_l th)*y_(l,1) + sin(t_l th)*y_(l,2)) on the space of the vectors ((y_0, ..., y_m), h) with y_l in R^2 and h in R.
There are 8 families of caps in dimension 4, each with one cap for each row r. A cell (t,r) of dimension 4 is a boundary cell if it is a rim cell of one of these forced caps. The forced vectors bs_a in dimension 2(m+1) are the vertices of the m+1 polygons and, for each pair of the places 0 and l (1 <= l <= m), the forced caps of dimension 4 put into the coordinates of this pair. The labels of one pair l are written pr(l, a), where a runs through the labels of dimension 4: the vertices of the polygon 0, the vertices of the polygon l, and the forced caps. g4(a) is the vector of the label a in R^5. The table I4(s,a) says that the vector a lies on the cell s = (t,r): t = i or t = i+1 for the vertex i of the first polygon, r = j or r = j+1 for the vertex j of the second polygon, and s is a rim cell for a cap.
A cell t is called good here if (t_0, t_l) is a boundary cell for each l = 1, ..., m.

ker_dim. Let f0 and f_j (j in a finite set J) be linear forms, u and v_j vectors with f0(u) not 0, f0(v_j) = 0, f_i(v_j) = 0 for i different from j, and f_j(v_j) not 0. The map x -> (f0(x), (f_j(x))_j) to R x R^J is surjective: a target (a0, a) is the image of (a0/f0(u))*u + sum over j of ((a_j - (a0/f0(u))*f_j(u))/f_j(v_j))*v_j. So the kernel Z has the dimension dim E - |J| - 1, and Z contains every common zero.

pair_core. Let vectors y_a in E be given, for a in the labels of dimension 4. Suppose that each boundary cell s has a form f with f(y_a) >= 0 for all a and f(y_a) = 0 exactly if I4(s,a), and a subspace Z of dimension at most 4 that contains all y_a with I4(s,a). By pair_span (Library.CapsAllDims.Flat) the y_a span a space of dimension 5. By pair_unique (Library.CapsAllDims.Pair), applied in this span, there are a linear isomorphism g from R^5 onto the span and numbers c_a > 0 with y_a = c_a*g(g4(a)).

Crosses. Fix a place l, a cell (t,r) of dimension 4 and a residue c. The cell crs(e) has t at the place 0, r at the place l and c + e_j at each other place j. The offsets off(j,b) are 1 (for b = true) or -1 (for b = false) at the place j and 0 at the other places. The number nb(b) is c-1 for b = true and c for b = false.
small. For n >= 55 neither 1 nor 2 is divisible by n.
vert. Let crs(e) be good and j different from l. The vertex number nb(b) of the polygon j lies on crs(e) exactly if c + e_j is nb(b) or nb(b)+1. For b = true this says e_j = -1 or e_j = 0, and for b = false it says e_j = 0 or e_j = 1. So it says e_j = 0 or e_j = -(sign of b).
on_pair. A vector of the pair l is on crs(e) exactly if I4((t,r), a), because crs(e) has the coordinates t and r at the places 0 and l.
off_self, off_other. The offset off(j,b) has the value (sign of b) at j, and this is not 0 and not -(sign of b), since 1 and 2 are not 0 modulo n. So the vertex (j, nb(b)) is not on the cell crs(off(j,b)). If (i,b) and (j,b') are different, then off(i,b) at j is 0 (for i different from j) or -(sign of b') (for i = j). So the vertex (j, nb(b')) is on the cell crs(off(i,b)).

pair_even. We verify the hypothesis of pair_core for y_a = x(pr(l,a)). Let (t,r) be a boundary cell. By col_three there is c such that (t,c), (t,c+1), (t,c-1) are boundary cells. So the cells crs(0) and crs(off(j,b)) for j different from l are all good. Take f0 = F at crs(0), and f_(j,b) = F at crs(off(j,b)), 2(m-1) forms. Take v_(j,b) = x of the vertex nb(b) of the polygon j, and u = x of the vertex t+1 of the polygon 0. The vertex t+1 is not on the column t, since t is not t+1 and not t+2; so f0(u) is not 0. By vert, off_self and off_other the other hypotheses of ker_dim hold. So the common kernel Z has the dimension 2(m+1) + 1 - (2(m-1) + 1) = 4. All vectors of the pair l on the cell (t,r) are zeros of all these forms by on_pair, so they are in Z. The form f0 has the sign and zero pattern I4((t,r), .) by on_pair. So pair_core applies.

pair_odd. The space has one more dimension, and each cell has two forms F(t,false) and F(t,true). We use the forms F(crs(0), false), F(crs(off(j,b)), false) and the additional form F(crs(0), true). To the additional form belongs the vector A: it is a zero of all forms with the sign false, and F(crs(0), true)(A) > 0. The vertices v_(j,b) are zeros of F(crs(0), true), because they are on the cell crs(0). So ker_dim applies with 2(m-1) + 1 forms f_j, and dim Z = 2(m+1) + 2 - (2(m-1) + 2) = 4. The end is the same as before.

=== STATEMENTS
* ker_dim : Let E be a real vector space of finite dimension, J a finite set, f0 and f_j (j in J) linear forms on E, v_j (j in J) and u vectors of E. Suppose f0(u) is not 0, f0(v_j) = 0 for all j, f_i(v_j) = 0 for all i different from j, and f_j(v_j) is not 0 for all j. Then there is a subspace Z of E with dim Z + (|J| + 1) = dim E that contains every x with f0(x) = 0 and f_j(x) = 0 for all j.
  Reader verdict: FAITHFUL
* ne_val : Let l be one of the m places and let i and j be pairs (place different from l, sign). If i and j are different, then the pairs (place of i, sign of i) and (place of j, sign of j) are different, where the places are now taken as elements of the full set of m places.
  Reader verdict: FAITHFUL
* small : If n >= 55, then 1 is not 0 and 2 is not 0 in Z/n.
  Reader verdict: FAITHFUL
* vert : Let n >= 55, let l and j be places among 1, ..., m with j different from l, let t, r, c be residues modulo n, let e be a function from the places to Z/n, and let b be a sign. Let s be the cell with t at the place 0, r at the place l and c + e_i at each other place i, and suppose that (t, s_i) is a boundary cell for every place i = 1, ..., m. Then the form TT_s is 0 at the vertex number q of the polygon of the place j, where q = c-1 for b = true and q = c for b = false, if and only if e_j = 0 or e_j = -sg(b), where sg(true) = 1 and sg(false) = -1.
  Reader verdict: FAITHFUL
* pair_even : Let n >= 55 with 3 invertible modulo n, let m be a natural number, and let E be a real vector space of dimension 2(m+1) + 1. Let x_a be vectors of E for the labels a of the forced vectors (the vertices of the m+1 polygons, and for each pair (0,l), 1 <= l <= m, the caps (family, row) of the 8 families), and let F_t be a linear form on E for each cell t = (t_0, ..., t_m). Suppose that for every t for which (t_0, t_l) is a boundary cell for all l = 1, ..., m, and for every label a: F_t(x_a) >= 0, and F_t(x_a) = 0 if and only if TT_t(bs_a) = 0. Then for every l = 1, ..., m there are an injective linear map g : R^5 -> E and numbers c_a such that for every label a of dimension 4: c_a > 0 and x(pr(l,a)) = c_a*g(g4(a)). No hypothesis is made on the forms of the other cells. For m = 0 the statement is empty.
  Reader verdict: FAITHFUL
* pair_odd : Let n >= 55 with 3 invertible modulo n, let m be a natural number, and let E be a real vector space of dimension 2(m+1) + 2. Let x_a be vectors of E for the labels a of the forced vectors of m+1 polygons, let F_(t,b) be a linear form on E for each cell t and each sign b, and let A be a vector of E. Suppose that for every t for which (t_0, t_l) is a boundary cell for all l = 1, ..., m: for both signs b and every label a, F_(t,b)(x_a) >= 0, and F_(t,b)(x_a) = 0 if and only if TT_t(bs_a) = 0; and F_(t,false)(A) = 0 and F_(t,true)(A) > 0. Then for every l = 1, ..., m there are an injective linear map g : R^5 -> E and numbers c_a such that for every label a of dimension 4: c_a > 0 and x(pr(l,a)) = c_a*g(g4(a)).
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.Dim
open PT4.Cap

namespace Cross

section
variable {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

/-- triangular lemma: the common kernel of f0 and the f j -/
theorem ker_dim {J : Type} [Fintype J] (f0 : Dual ℝ E) (f : J → Dual ℝ E) (v : J → E) (u : E) (h0 : f0 u ≠ 0) (h1 : ∀ j, f0 (v j) = 0)
    (h2 : ∀ i j, i ≠ j → f i (v j) = 0) (h3 : ∀ j, f j (v j) ≠ 0) :
    ∃ Z : Submodule ℝ E, finrank ℝ Z + (Fintype.card J + 1) = finrank ℝ E ∧ ∀ x, f0 x = 0 → (∀ j, f j x = 0) → x ∈ Z := by
  classical
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : E →ₗ[ℝ] ℝ × (J → ℝ), Φ = f0.prod (LinearMap.pi f) := ⟨_, rfl⟩
  have e1 : ∀ x, Φ x = (f0 x, fun j => f j x) := fun x => by rw [hΦ]; rfl
  have sur : Function.Surjective Φ := by
    rintro ⟨a0, a⟩
    refine ⟨(a0 / f0 u) • u + ∑ j, ((a j - a0 / f0 u * f j u) / f j (v j)) • v j, ?_⟩
    rw [e1]
    refine Prod.ext ?_ (funext fun i => ?_)
    · simp only [map_add, map_smul, map_sum, h1, smul_eq_mul, mul_zero, Finset.sum_const_zero, add_zero]
      exact div_mul_cancel₀ _ h0
    · simp only [map_add, map_smul, map_sum, smul_eq_mul]
      rw [Finset.sum_eq_single i (fun j _ hj => by rw [h2 i j hj.symm, mul_zero]) (fun h => absurd (Finset.mem_univ _) h), div_mul_cancel₀ _ (h3 i)]
      ring
  refine ⟨LinearMap.ker Φ, ?_, fun x hx hj => ?_⟩
  · have r := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.2 sur, finrank_top, finrank_prod, finrank_self, finrank_fintype_fun_eq_card] at r
    omega
  · rw [LinearMap.mem_ker, e1, hx]
    exact Prod.ext rfl (funext hj)

variable {n : ℕ} [NeZero n]

/-- a pair with a form and a space of dimension at most 4 for each boundary cell is standard -/
theorem pair_core (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (y : V4 n → E)
    (K : ∀ s : Cl n, ∃ (f : Dual ℝ E) (Z : Submodule ℝ E), FB s → finrank ℝ Z ≤ 4 ∧ ∀ a, (0 ≤ f (y a) ∧ (f (y a) = 0 ↔ I4 s a)) ∧ (I4 s a → y a ∈ Z)) :
    ∃ (g : E5 →ₗ[ℝ] E) (c : V4 n → ℝ), Function.Injective g ∧ ∀ a, 0 < c a ∧ y a = c a • g (g4 n a) := by
  choose f Z hK using K
  have d5 := pair_span hn h3 y f Z (fun s hs a => ((hK s hs).2 a).1) (fun s hs => (hK s hs).1) (fun s hs a => ((hK s hs).2 a).2)
  obtain ⟨g, c, hg⟩ := pair_unique (E := Submodule.span ℝ (Set.range y)) hn h3 d5 (fun a => ⟨y a, Submodule.subset_span ⟨a, rfl⟩⟩)
    (fun s => (f s).comp (Submodule.subtype _)) (fun s hs a => ((hK s hs).2 a).1)
  refine ⟨(Submodule.subtype _).comp g.toLinearMap, c, fun a b h => g.injective (Subtype.ext h), fun a => ⟨(hg a).1, ?_⟩⟩
  exact congrArg Subtype.val (hg a).2

end

section
variable {n m : ℕ}

/-- the two steps of a cross -/
def sg (n : ℕ) : Bool → ZMod n
  | true => 1
  | false => -1
/-- the cells of the cross next to the middle cell -/
def off (n : ℕ) (j : Fin m) (b : Bool) : Fin m → ZMod n := Pi.single j (sg n b)
theorem off_step (j : Fin m) (b : Bool) (i : Fin m) : off n j b i = 0 ∨ off n j b i = 1 ∨ off n j b i = -1 := by
  by_cases h : i = j
  · subst h; rw [off, Pi.single_eq_same]; cases b
    · exact .inr (.inr rfl)
    · exact .inr (.inl rfl)
  · rw [off, Pi.single_eq_of_ne h]; exact .inl rfl
/-- the number of the polygon vertex that only one cell of the cross does not kill -/
def nb (c : ZMod n) : Bool → ZMod n
  | true => c - 1
  | false => c

theorem card_J (l : Fin m) : Fintype.card ({j : Fin m // j ≠ l} × Bool) = (m - 1) * 2 := by
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_subtype_eq]

theorem ne_val {l : Fin m} {i j : {j : Fin m // j ≠ l} × Bool} (h : i ≠ j) : (i.1.1, i.2) ≠ (j.1.1, j.2) := fun e =>
  h (Prod.ext (Subtype.ext (Prod.ext_iff.1 e).1) (Prod.ext_iff.1 e).2)

theorem small (hn : 55 ≤ n) : (1 : ZMod n) ≠ 0 ∧ (2 : ZMod n) ≠ 0 := by
  constructor
  · intro h
    have h1 : ((1 : ℕ) : ZMod n) = 0 := by simpa using h
    exact absurd (Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 1 n).1 h1)) (by omega)
  · intro h
    have h1 : ((2 : ℕ) : ZMod n) = 0 := by simpa using h
    exact absurd (Nat.le_of_dvd (by norm_num) ((ZMod.natCast_eq_zero_iff 2 n).1 h1)) (by omega)

variable [NeZero n]

/-- the zeros of the two vertices of the polygon j on the cells of the cross -/
theorem vert (hn : 55 ≤ n) {l : Fin m} {t r c : ZMod n} {e : Fin m → ZMod n} (hb : BC (crs l t r c e)) (j : Fin m) (hj : j ≠ l) (b : Bool) :
    TT (crs l t r c e) (bs (.inl (j.succ, nb c b))) = 0 ↔ e j = 0 ∨ e j = - sg n b := by
  have h := bs_pr_zero (by omega) (crs l t r c e) j (hb.fv hn j) (.inl (.inr (nb c b)))
  rw [crs_ne l t r c e hj] at h
  refine h.trans ?_
  show (c + e j = nb c b ∨ c + e j = nb c b + 1) ↔ _
  cases b
  · show (c + e j = c ∨ c + e j = c + 1) ↔ (e j = 0 ∨ e j = - -1)
    rw [neg_neg, add_eq_left, add_right_inj]
  · show (c + e j = c - 1 ∨ c + e j = c - 1 + 1) ↔ (e j = 0 ∨ e j = -1)
    rw [sub_add_cancel, add_eq_left, sub_eq_add_neg, add_right_inj]
    exact or_comm

/-- the zeros of the vectors of the pair l on the cells of the cross -/
theorem on_pair (hn : 55 ≤ n) {l : Fin m} {t r c : ZMod n} {e : Fin m → ZMod n} (hb : BC (crs l t r c e)) (a : V4 n) :
    TT (crs l t r c e) (bs (pr l a)) = 0 ↔ I4 (t, r) a := by
  have h := bs_pr_zero (by omega) (crs l t r c e) l (hb.fv hn l) a
  rwa [crs_zero, crs_same] at h

omit [NeZero n] in
theorem off_self (hn : 55 ≤ n) (j : Fin m) (b : Bool) : ¬ (off n j b j = 0 ∨ off n j b j = - sg n b) := by
  obtain ⟨h1, h2⟩ := small hn
  rw [off, Pi.single_eq_same]
  cases b
  · show ¬ ((-1 : ZMod n) = 0 ∨ (-1 : ZMod n) = - -1)
    rw [neg_neg]
    rintro (h | h)
    · exact h1 (neg_eq_zero.1 h)
    · exact h2 (by linear_combination -h)
  · show ¬ ((1 : ZMod n) = 0 ∨ (1 : ZMod n) = -1)
    rintro (h | h)
    · exact h1 h
    · exact h2 (by linear_combination h)

omit [NeZero n] in
theorem off_other (i j : Fin m) (b b' : Bool) (h : (i, b) ≠ (j, b')) : off n i b j = 0 ∨ off n i b j = - sg n b' := by
  by_cases hij : j = i
  · subst hij
    rw [off, Pi.single_eq_same]
    cases b <;> cases b'
    · exact absurd rfl h
    · exact .inr rfl
    · exact .inr (neg_neg _).symm
    · exact absurd rfl h
  · rw [off, Pi.single_eq_of_ne hij]; exact .inl rfl

end

end Cross

open PT4.Dim.Cross in
/-- **Each pair is standard**, even dimension. -/
theorem pair_even {n : ℕ} [NeZero n] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {m : ℕ} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hd : finrank ℝ E = 2 * (m + 1) + 1) (x : Bs m n → E) (F : Ce (m + 1) n → Dual ℝ E)
    (H : ∀ t : Ce (m + 1) n, (∀ l : Fin m, FB (t 0, t l.succ)) → ∀ a, 0 ≤ F t (x a) ∧ (F t (x a) = 0 ↔ TT t (bs a) = 0)) (l : Fin m) :
    ∃ (g : E5 →ₗ[ℝ] E) (c : V4 n → ℝ), Function.Injective g ∧ ∀ a, 0 < c a ∧ x (pr l a) = c a • g (g4 n a) := by
  refine pair_core hn h3 (fun a => x (pr l a)) ?_
  rintro ⟨t, r⟩
  obtain ⟨c, hc⟩ := col_three h3 t
  by_cases hs : FB (t, r)
  swap
  · exact ⟨0, ⊥, fun h => absurd h hs⟩
  have b0 : BC (crs l t r c 0) := crs_BC hs hc fun _ => .inl rfl
  have b1 : ∀ (j : Fin m) (b : Bool), BC (crs l t r c (off n j b)) := fun j b => crs_BC hs hc (off_step j b)
  obtain ⟨Z, hZ, mZ⟩ := ker_dim (J := {j : Fin m // j ≠ l} × Bool) (F (crs l t r c 0)) (fun i => F (crs l t r c (off n i.1.1 i.2))) (fun j => x (.inl (j.1.1.succ, nb c j.2)))
    (x (pr l (.inl (.inl (t + 1)))))
    (fun h => by
      have h' := (on_pair hn b0 _).1 ((H _ b0 _).2.1 h)
      obtain ⟨o1, o2⟩ := small hn
      rcases h' with h' | h'
      · exact o1 (add_eq_left.1 h'.symm)
      · exact o2 (by have h'' : t = t + 1 + 1 := h'; linear_combination -h''))
    (fun j => (H _ b0 _).2.2 ((vert hn b0 j.1.1 j.1.2 j.2).2 (.inl rfl)))
    (fun i j hij => (H _ (b1 _ _) _).2.2 ((vert hn (b1 _ _) j.1.1 j.1.2 j.2).2 (off_other i.1.1 j.1.1 i.2 j.2 (ne_val hij))))
    (fun j h => off_self hn j.1.1 j.2 ((vert hn (b1 _ _) j.1.1 j.1.2 j.2).1 ((H _ (b1 _ _) _).2.1 h)))
  refine ⟨F (crs l t r c 0), Z, fun _ => ⟨?_, fun a => ⟨⟨(H _ b0 _).1, (H _ b0 _).2.trans (on_pair hn b0 a)⟩, fun ha => ?_⟩⟩⟩
  · rw [card_J, hd] at hZ
    have := l.pos
    omega
  · exact mZ _ ((H _ b0 _).2.2 ((on_pair hn b0 a).2 ha)) fun j => (H _ (b1 _ _) _).2.2 ((on_pair hn (b1 _ _) a).2 ha)

open PT4.Dim.Cross in
/-- **Each pair is standard**, odd dimension: two forms for each cell and one vector that the first kills and the second does not. -/
theorem pair_odd {n : ℕ} [NeZero n] {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] {m : ℕ} (hn : 55 ≤ n) (h3 : IsUnit (3 : ZMod n)) (hd : finrank ℝ E = 2 * (m + 1) + 2) (x : Bs m n → E) (F : Ce (m + 1) n × Bool → Dual ℝ E) (A : E)
    (H : ∀ t : Ce (m + 1) n, (∀ l : Fin m, FB (t 0, t l.succ)) → ∀ b a, 0 ≤ F (t, b) (x a) ∧ (F (t, b) (x a) = 0 ↔ TT t (bs a) = 0))
    (hA : ∀ t : Ce (m + 1) n, (∀ l : Fin m, FB (t 0, t l.succ)) → F (t, false) A = 0 ∧ 0 < F (t, true) A) (l : Fin m) :
    ∃ (g : E5 →ₗ[ℝ] E) (c : V4 n → ℝ), Function.Injective g ∧ ∀ a, 0 < c a ∧ x (pr l a) = c a • g (g4 n a) := by
  refine pair_core hn h3 (fun a => x (pr l a)) ?_
  rintro ⟨t, r⟩
  obtain ⟨c, hc⟩ := col_three h3 t
  by_cases hs : FB (t, r)
  swap
  · exact ⟨0, ⊥, fun h => absurd h hs⟩
  have b0 : BC (crs l t r c 0) := crs_BC hs hc fun _ => .inl rfl
  have b1 : ∀ (j : Fin m) (b : Bool), BC (crs l t r c (off n j b)) := fun j b => crs_BC hs hc (off_step j b)
  obtain ⟨Z, hZ, mZ⟩ := ker_dim (J := Option ({j : Fin m // j ≠ l} × Bool)) (F (crs l t r c 0, false))
    (fun i => i.elim (F (crs l t r c 0, true)) fun i => F (crs l t r c (off n i.1.1 i.2), false)) (fun j => j.elim A fun j => x (.inl (j.1.1.succ, nb c j.2)))
    (x (pr l (.inl (.inl (t + 1)))))
    (fun h => by
      have h' := (on_pair hn b0 _).1 ((H _ b0 _ _).2.1 h)
      obtain ⟨o1, o2⟩ := small hn
      rcases h' with h' | h'
      · exact o1 (add_eq_left.1 h'.symm)
      · exact o2 (by have h'' : t = t + 1 + 1 := h'; linear_combination -h''))
    (by
      rintro (_ | j)
      · exact (hA _ b0).1
      · exact (H _ b0 _ _).2.2 ((vert hn b0 j.1.1 j.1.2 j.2).2 (.inl rfl)))
    (by
      rintro (_ | i) (_ | j) hij
      · exact absurd rfl hij
      · exact (H _ b0 _ _).2.2 ((vert hn b0 j.1.1 j.1.2 j.2).2 (.inl rfl))
      · exact (hA _ (b1 _ _)).1
      · exact (H _ (b1 _ _) _ _).2.2 ((vert hn (b1 _ _) j.1.1 j.1.2 j.2).2 (off_other i.1.1 j.1.1 i.2 j.2 (ne_val fun e => hij (congrArg some e)))))
    (by
      rintro (_ | j)
      · exact (hA _ b0).2.ne'
      · exact fun h => off_self hn j.1.1 j.2 ((vert hn (b1 _ _) j.1.1 j.1.2 j.2).1 ((H _ (b1 _ _) _ _).2.1 h)))
  refine ⟨F (crs l t r c 0, false), Z, fun _ => ⟨?_, fun a => ⟨⟨(H _ b0 _ _).1, (H _ b0 _ _).2.trans (on_pair hn b0 a)⟩, fun ha => ?_⟩⟩⟩
  · rw [Fintype.card_option, card_J, hd] at hZ
    have := l.pos
    omega
  · refine mZ _ ((H _ b0 _ _).2.2 ((on_pair hn b0 a).2 ha)) ?_
    rintro (_ | j)
    · exact (H _ b0 _ _).2.2 ((on_pair hn b0 a).2 ha)
    · exact (H _ (b1 _ _) _ _).2.2 ((on_pair hn (b1 _ _) a).2 ha)

end PT4.Dim

#print axioms PT4.Dim.pair_even
#print axioms PT4.Dim.pair_odd
