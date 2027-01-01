/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.CapsAllDims.Defs
public import Library.CapsFour.Rigid

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
# Hand proof and fidelity statement

=== HAND PROOF
Written from the Lean proof.

Objects. n is a natural number, th = 2 pi / n, ang(t) = (the representative of t in 0, ..., n-1) times th. Sp k = (R^2)^k x R is the space of k planes and a height. A cell t is a k-tuple of residues modulo n. Its form is TT_t(y, h) = h - sum over l of dt_(t_l)(y_l), with dt_t(y) = cos(ang t) y0 + sin(ang t) y1. The vertex j of polygon l is pv(l, j): the vector (cos(ang j + th/2), sin(ang j + th/2)) in plane l, 0 in the other planes, height cos(th/2). ctrS is the vector (0, 1).
In dimension 4 the space is R^5, a cell is a pair s of residues, T_s is the form x4 - cos(ang s1) x0 - sin(ang s1) x1 - cos(ang s2) x2 - sin(ang s2) x3, VE_i and UE_j are the vertices of the two polygons, and cap(kind, centre) is the vector of a cap. There are eight families of forced caps, with (kind, number): (D,0), (D,5), (D,10), (D',18), (D',23), (D',28), (X,35), (X',45). The forced cap a = (family, j) has the centre (3 j + number, j). FV(s) says that s is in no hole of a forced cap, and FB(s) that s is in the rim of a forced cap. g4 lists the vectors VE_i, UE_j and the forced caps, with the labels V4, and I4(s, a) is the incidence table: s1 = i or i + 1 for VE_i, s2 = j or j + 1 for UE_j, and s in the rim for a forced cap.
With m + 1 planes, numbered 0, 1, ..., m, the pair l (l = 0, ..., m-1) consists of the planes 0 and l + 1. emb_l : R^5 -> Sp(m+1) puts (x0, x1) into plane 0, (x2, x3) into plane l + 1 and x4 into the height. The forced vectors bs are all pv(i, j) and all emb_l(forced cap), and pr_l sends a label of V4 to the label of the vector in the pair l. FVd(t) says FV(t_0, t_(l+1)) for all l. BC(t) says FB(t_0, t_(l+1)) for all l. Fr(t) says that for each l the residue t_0 - 3 t_(l+1) is one of 52, ..., n - 5.

Coordinates of emb_l (emb_fst, emb_snd, emb_zero, emb_succ, emb_ne). These are read off from the definition: height x4, plane 0 is (x0, x1), plane l + 1 is (x2, x3), all other planes are 0.
sum_two: a sum over the planes in which only the terms 0 and l + 1 can be nonzero is the sum of these two terms.
TT_emb: by sum_two, TT_t(emb_l x) = x4 - dt_(t_0)(x0, x1) - dt_(t_(l+1))(x2, x3), and this is T_(t_0, t_(l+1))(x).
emb_VE, emb_UE: compare the planes one by one; the images are pv(0, i) and pv(l + 1, i). With the definition of the forced caps this gives bs(pr_l a) = emb_l(g4 a) (bs_pr).
pr_surj: a label is a polygon vertex (i, j) or a cap of a pair l. For i = 0 take any pair, which exists as m >= 1. For i = l + 1 take the pair l. A cap belongs to its pair.
TT_pr: the last two facts give TT_t(bs(pr_l a)) = T_(t_0, t_(l+1))(g4 a).
dt_vert, TT_pv: dt_t at the vertex j is cos(th/2) - A(t - j), where A(k) = cos(th/2) - cos(ang k - th/2). This follows from T(VE_j) = A(t - j) (T_points). In TT_t(pv(l, j)) only plane l counts, so the value is A(t_l - j).
TT_ctr: at (0, 1) all planes are 0 and the height is 1.

g4_sign. Let n >= 7 and let s be in no hole of a forced cap. For the polygon vertices the sign table is VE_sign and UE_sign: the form is >= 0, with equality exactly for the two neighbouring sides. For a forced cap, cap_sign says that the form is 0 in the rim and positive outside the hole and the rim. As s is not in the hole, the value is >= 0, and it is 0 exactly in the rim.
bs_nonneg, bs_pr_zero: by TT_pr these are statements about one pair, so g4_sign applies.

BC.fv: for n >= 55 a rim cell of a forced cap is in no hole of a forced cap (fb_fv). Apply this to each pair.
fb_not_free, BC.not_free: for a rim cell s of a forced cap the residue s1 - 3 s2 is one of the integers from -3 to 51 (rng_bd). If it were congruent to a number c with 52 <= c <= n - 5, then the difference would be between 1 and n - 2, which is not a multiple of n. So a cell with BC is not in the free region, as there is a pair (m >= 1).
BC.vl, BC.vlo: let w be admissible general caps. Then a cell with a negative value at some w_a is in the free region. A cell with BC is not, so it is >= 0 at all w_a. With BC.fv it is a valid cell. The odd case is the same for both signs.

col_three. Let 3 be invertible modulo n and t a residue. Choose c with t = 3c + 16. The cells (t, c), (t, c - 1) are in the rim of the cap D' with number 18 and row c - 1: its centre is (3(c-1) + 18, c - 1) = (t - 1, c - 1), and the offsets are (1, 1) and (1, 0). The cell (t, c + 1) is in the rim of the cap D with number 10 and row c + 2: its centre is (3(c+2) + 10, c + 2) = (t, c + 2), and the offset is (0, -1). So FB holds for (t, c), (t, c + 1), (t, c - 1).

Crosses. crs(l, t, r, c, e) is the cell with t in plane 0, r in plane l + 1 and c + e_j in each other plane j + 1 (crs_zero, crs_same, crs_ne). crs_BC: the pair l gives (t, r), a rim cell by assumption. Another pair j gives (t, c + e_j) with e_j in {0, 1, -1}, which is one of the three given rim cells. So BC holds.

=== STATEMENTS
* emb_snd : For a pair index l in {0, ..., m-1} and x in R^5, the height (last component) of emb_l(x) is x4. Here emb_l(x) in (R^2)^(m+1) x R has (x0, x1) in plane 0, (x2, x3) in plane l + 1, 0 in the other planes, and height x4.
  Reader verdict: FAITHFUL
* emb_zero : For l in {0, ..., m-1} and x in R^5, the component of emb_l(x) in plane 0 is (x0, x1).
  Reader verdict: FAITHFUL
* emb_succ : For l in {0, ..., m-1} and x in R^5, the component of emb_l(x) in plane l + 1 is (x2, x3).
  Reader verdict: FAITHFUL
* emb_ne : For l in {0, ..., m-1}, x in R^5 and a plane i in {0, ..., m} with i not 0 and i not l + 1, the component of emb_l(x) in plane i is 0.
  Reader verdict: FAITHFUL
* sum_two : Let M be a commutative additive monoid, l in {0, ..., m-1} and f a function from {0, ..., m} to M with f(i) = 0 for all i different from 0 and l + 1. Then the sum of f over {0, ..., m} is f(0) + f(l + 1).
  Reader verdict: FAITHFUL
* TT_emb : For a cell t in (Z/n)^(m+1), l in {0, ..., m-1} and x in R^5, TT_t(emb_l(x)) = T_(t_0, t_(l+1))(x). (n is any natural number.)
  Reader verdict: FAITHFUL
* emb_VE : For l in {0, ..., m-1} and a residue i modulo n, emb_l(VE_i) = pv(0, i), the vertex i of polygon 0.
  Reader verdict: FAITHFUL
* emb_UE : For l in {0, ..., m-1} and a residue i modulo n, emb_l(UE_i) = pv(l + 1, i), the vertex i of polygon l + 1.
  Reader verdict: FAITHFUL
* bs_pr : For l in {0, ..., m-1} and a label a in V4 (a vertex of one of the two polygons or a forced cap), the forced vector with the label pr_l(a) is emb_l(g4(a)).
  Reader verdict: FAITHFUL
* pr_surj : If m >= 1, then for every label a of a forced vector there are l in {0, ..., m-1} and b in V4 with a = pr_l(b).
  Reader verdict: FAITHFUL
* TT_pv : For n >= 1, a cell t in (Z/n)^k, a plane l and a residue j, TT_t(pv(l, j)) = A(t_l - j), where A(u) = cos(th/2) - cos(ang u - th/2) and th = 2 pi / n.
  Reader verdict: FAITHFUL
* TT_ctr : For every cell t in (Z/n)^k, TT_t(0, 1) = 1: the form of the cell is 1 at the vector with all planes 0 and height 1.
  Reader verdict: FAITHFUL
* g4_sign : Let n >= 7, s a cell (pair of residues) that is in no hole of a forced cap, and a a label in V4. Then T_s(g4(a)) >= 0, and T_s(g4(a)) = 0 if and only if I4(s, a). I4(s, a) means: s1 = i or s1 = i + 1 for a = VE_i; s2 = j or s2 = j + 1 for a = UE_j; s is in the rim of the cap for a forced cap a.
  Reader verdict: FAITHFUL
* bs_nonneg : Let n >= 7, m >= 1, and let t in (Z/n)^(m+1) be such that for each l in {0, ..., m-1} the pair (t_0, t_(l+1)) is in no hole of a forced cap. Then TT_t is >= 0 at every forced vector.
  Reader verdict: FAITHFUL
* bs_pr_zero : Let n >= 7, t in (Z/n)^(m+1) and l in {0, ..., m-1}, and let the pair (t_0, t_(l+1)) be in no hole of a forced cap. Then for each a in V4, TT_t is 0 at the forced vector pr_l(a) if and only if I4((t_0, t_(l+1)), a). (The other pairs of t are not restricted.)
  Reader verdict: FAITHFUL
* BC.fv : Let n >= 55 and let t in (Z/n)^(m+1) be such that for each l in {0, ..., m-1} the pair (t_0, t_(l+1)) is in the rim of a forced cap. Then for each l the pair (t_0, t_(l+1)) is in no hole of a forced cap.
  Reader verdict: FAITHFUL
* BC.vl : Let n >= 55, m >= 1, w an admissible family of general caps for even dimension (AdmE), and t a cell such that each pair (t_0, t_(l+1)) is in the rim of a forced cap. Then t is a valid cell: each pair (t_0, t_(l+1)) is in no hole of a forced cap, and TT_t(w_a) >= 0 for all a.
  Reader verdict: FAITHFUL
* BC.vlo : Let n >= 55, m >= 1, w an admissible family of general caps for odd dimension (AdmO), t a cell such that each pair (t_0, t_(l+1)) is in the rim of a forced cap, and b one of the two signs. Then the signed cell (t, b) is valid: each pair (t_0, t_(l+1)) is in no hole of a forced cap, and TO_(t,b)(w_a) >= 0 for all a. Here TO_(t,b)(x, r) is TT_t(x) for the sign + and TT_t(x) + r for the sign -.
  Reader verdict: FAITHFUL
* col_three : Let 3 be invertible modulo n. For every residue t modulo n there is a residue c such that the three cells (t, c), (t, c + 1), (t, c - 1) are in rims of forced caps.
  Reader verdict: FAITHFUL
* crs_zero : The coordinate 0 of the cell crs(l, t, r, c, e) is t.
  Reader verdict: FAITHFUL
* crs_same : The coordinate l + 1 of the cell crs(l, t, r, c, e) is r.
  Reader verdict: FAITHFUL
* crs_ne : For j in {0, ..., m-1} with j not l, the coordinate j + 1 of the cell crs(l, t, r, c, e) is c + e_j.
  Reader verdict: FAITHFUL
* crs_BC : Let (t, r) be a rim cell of a forced cap, let c be a residue such that (t, c), (t, c + 1) and (t, c - 1) are rim cells of forced caps, and let e_j be 0, 1 or -1 for each j in {0, ..., m-1}. Then for the cell u = crs(l, t, r, c, e) each pair (u_0, u_(j+1)) is a rim cell of a forced cap.
  Reader verdict: FAITHFUL
-/

open Module

namespace PT4.Dim
open PT4.Cap PT4.Cap.Comb PT4.Cap.Ker

section
variable {m n : ℕ}

/-! ## 1. Forms at the forced vectors -/

theorem emb_fst (l : Fin m) (x : E5) : (emb l x).1 = Pi.single 0 ![x 0, x 1] + Pi.single l.succ ![x 2, x 3] := rfl
theorem emb_snd (l : Fin m) (x : E5) : (emb l x).2 = x 4 := rfl
theorem emb_zero (l : Fin m) (x : E5) : (emb l x).1 0 = ![x 0, x 1] := by
  rw [emb_fst, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Fin.succ_ne_zero l).symm, add_zero]
theorem emb_succ (l : Fin m) (x : E5) : (emb l x).1 l.succ = ![x 2, x 3] := by
  rw [emb_fst, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne (Fin.succ_ne_zero l), zero_add]
theorem emb_ne (l : Fin m) (x : E5) {i : Fin (m + 1)} (h0 : i ≠ 0) (h1 : i ≠ l.succ) : (emb l x).1 i = 0 := by
  rw [emb_fst, Pi.add_apply, Pi.single_eq_of_ne h0, Pi.single_eq_of_ne h1, add_zero]

theorem sum_two {M : Type} [AddCommMonoid M] (l : Fin m) (f : Fin (m + 1) → M) (h : ∀ i, i ≠ 0 → i ≠ l.succ → f i = 0) : ∑ i, f i = f 0 + f l.succ := by
  rw [Fin.sum_univ_succ, Finset.sum_eq_single l (fun j _ hj => h _ (Fin.succ_ne_zero j) fun e => hj (Fin.succ_injective _ e)) (fun h => absurd (Finset.mem_univ _) h)]

theorem TT_emb (t : Ce (m + 1) n) (l : Fin m) (x : E5) : TT t (emb l x) = T (t 0, t l.succ) x := by
  rw [TT_apply, sum_two l _ (fun i h0 h1 => by rw [emb_ne l x h0 h1, map_zero]), emb_zero, emb_succ, emb_snd, dt_apply, dt_apply, T_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

theorem emb_VE (l : Fin m) (i : ZMod n) : emb l (VE i) = pv 0 i := by
  refine Prod.ext (funext fun j => ?_) rfl
  by_cases h0 : j = 0
  · subst h0; rw [emb_zero]; simp [VE, pv]
  · by_cases h1 : j = l.succ
    · subst h1; rw [emb_succ]; simp only [VE, pv, Pi.single_eq_of_ne (Fin.succ_ne_zero l)]
      funext e; fin_cases e <;> simp
    · rw [emb_ne l _ h0 h1]; simp [pv, Pi.single_eq_of_ne h0]

theorem emb_UE (l : Fin m) (i : ZMod n) : emb l (UE i) = pv l.succ i := by
  refine Prod.ext (funext fun j => ?_) rfl
  by_cases h0 : j = 0
  · subst h0; rw [emb_zero]; simp only [UE, pv, Pi.single_eq_of_ne (Fin.succ_ne_zero l).symm]
    funext e; fin_cases e <;> simp
  · by_cases h1 : j = l.succ
    · subst h1; rw [emb_succ]; simp [UE, pv]
    · rw [emb_ne l _ h0 h1]; simp [pv, Pi.single_eq_of_ne h1]

/-- the forced vectors of one pair -/
theorem bs_pr (l : Fin m) (a : V4 n) : (bs (pr l a) : Sp (m + 1)) = emb l (g4 n a) := by
  rcases a with (i | j) | a
  · exact (emb_VE l i).symm
  · exact (emb_UE l j).symm
  · rfl

/-- each forced vector belongs to a pair -/
theorem pr_surj (hm : 1 ≤ m) (a : Bs m n) : ∃ (l : Fin m) (b : V4 n), a = pr l b := by
  rcases a with ⟨i, j⟩ | ⟨l, a⟩
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨l, rfl⟩
    · exact ⟨⟨0, hm⟩, .inl (.inl j), rfl⟩
    · exact ⟨l, .inl (.inr j), rfl⟩
  · exact ⟨l, .inr a, rfl⟩

theorem TT_pr (t : Ce (m + 1) n) (l : Fin m) (a : V4 n) : TT t (bs (pr l a)) = T (t 0, t l.succ) (g4 n a) := by rw [bs_pr, TT_emb]

theorem dt_vert [NeZero n] (t j : ZMod n) : dt t ![Real.cos (ang j + th n / 2), Real.sin (ang j + th n / 2)] = Real.cos (th n / 2) - A (t - j) := by
  have h := T_apply (n := n) (t, 0) (VE j)
  have h2 : T (t, (0 : ZMod n)) (VE j) = A (t - j) := (T_points (t, 0) j).1
  rw [h2] at h
  rw [dt_apply]
  simp [VE] at h ⊢
  linarith

theorem TT_pv {k : ℕ} [NeZero n] (t : Ce k n) (l : Fin k) (j : ZMod n) : TT t (pv l j) = A (t l - j) := by
  rw [TT_apply, Finset.sum_eq_single l]
  · simp only [pv, Pi.single_eq_same]; rw [dt_vert]; ring
  · intro i _ hi; simp only [pv, Pi.single_eq_of_ne hi, map_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem TT_ctr {k : ℕ} (t : Ce k n) : TT t (ctrS k) = 1 := by rw [TT_apply]; simp [ctrS]

/-- the sign table of one pair -/
theorem g4_sign [NeZero n] (hn : 7 ≤ n) (s : Cl n) (hs : FV s) (a : V4 n) : 0 ≤ T s (g4 n a) ∧ (T s (g4 n a) = 0 ↔ I4 s a) := by
  rcases a with (i | j) | a
  · exact VE_sign hn s i
  · exact UE_sign hn s j
  · obtain ⟨_, h2, h3⟩ := cap_sign hn (fam a.1).1 (fce a) s
    show 0 ≤ T s (cap (fam a.1).1 (fce a)) ∧ (T s (cap (fam a.1).1 (fce a)) = 0 ↔ InBd (fam a.1).1 (fce a) s)
    by_cases b : InBd (fam a.1).1 (fce a) s
    · exact ⟨(h2 b).ge, fun _ => b, h2⟩
    · have hp := h3 (hs a) b
      exact ⟨hp.le, fun e => absurd e hp.ne', fun e => absurd e b⟩

theorem bs_nonneg [NeZero n] (hn : 7 ≤ n) (hm : 1 ≤ m) (t : Ce (m + 1) n) (ht : FVd t) (a : Bs m n) : 0 ≤ TT t (bs a) := by
  obtain ⟨l, b, rfl⟩ := pr_surj hm a
  rw [TT_pr]; exact (g4_sign hn _ (ht l) b).1
theorem bs_pr_zero [NeZero n] (hn : 7 ≤ n) (t : Ce (m + 1) n) (l : Fin m) (ht : FV (t 0, t l.succ)) (a : V4 n) : TT t (bs (pr l a)) = 0 ↔ I4 (t 0, t l.succ) a := by
  rw [TT_pr]; exact (g4_sign hn _ ht a).2

/-! ## 2. B-cells and crosses -/

/-- a B-cell: each pair (t_0, t_l) is a boundary cell of a forced cap -/
def BC (t : Ce (m + 1) n) : Prop := ∀ l : Fin m, FB (t 0, t l.succ)

theorem BC.fv (hn : 55 ≤ n) {t : Ce (m + 1) n} (h : BC t) : FVd t := fun l => Gen.fb_fv hn _ (h l)

/-- a class of a boundary cell is not a class of the free region -/
theorem fb_not_free (s : Cl n) (h : FB s) (c : ℕ) (h1 : 52 ≤ c) (h2 : c + 5 ≤ n) : s.1 - 3 * s.2 ≠ (c : ZMod n) := by
  intro hc'
  have h1' : (52 : ℤ) ≤ c := by exact_mod_cast h1
  have h2' : (c : ℤ) + 5 ≤ n := by exact_mod_cast h2
  have hc : cls s = (((c : ℕ) : ℤ) : ZMod n) := by rw [cls, hc']; simp
  obtain ⟨⟨i, j⟩, e, he, hs⟩ := h
  rw [hs, Gen.cls_fce] at hc
  have r := rng_bd i e he
  have := eq_of_cast hc (by linarith) (by linarith)
  linarith

theorem BC.not_free (hm : 1 ≤ m) {t : Ce (m + 1) n} (h : BC t) : ¬ Fr t := by
  intro hf
  obtain ⟨c, h1, h2, h3⟩ := hf ⟨0, hm⟩
  exact fb_not_free _ (h ⟨0, hm⟩) c h1 h2 h3

theorem BC.vl (hn : 55 ≤ n) (hm : 1 ≤ m) {κ : Type} {w : κ → Sp (m + 1)} (hw : AdmE n w) {t : Ce (m + 1) n} (h : BC t) : Vl w t :=
  ⟨h.fv hn, fun a => not_lt.1 fun hlt => h.not_free hm (hw.fr a t hlt)⟩
theorem BC.vlo (hn : 55 ≤ n) (hm : 1 ≤ m) {κ : Type} {w : κ → Sp (m + 1) × ℝ} (hw : AdmO n w) {t : Ce (m + 1) n} (h : BC t) (b : Bool) : Vlo w (t, b) :=
  ⟨h.fv hn, fun a => not_lt.1 fun hlt => h.not_free hm (hw.fr a (t, b) hlt)⟩

/-- three consecutive boundary cells in each column -/
theorem col_three (h3 : IsUnit (3 : ZMod n)) (t : ZMod n) : ∃ c : ZMod n, FB (t, c) ∧ FB (t, c + 1) ∧ FB (t, c - 1) := by
  obtain ⟨c, hc⟩ := Gen.col' h3 16 t
  refine ⟨c, ⟨(3, c - 1), (1, 1), by simp [fam, Kind.bd], ?_⟩, ⟨(2, c + 2), (0, -1), by simp [fam, Kind.bd], ?_⟩, ⟨(3, c - 1), (1, 0), by simp [fam, Kind.bd], ?_⟩⟩
  · refine Prod.ext ?_ ?_
    · simp [shift, fce, fam, hc]; ring
    · simp [shift, fce]
  · refine Prod.ext ?_ ?_
    · simp [shift, fce, fam, hc]; ring
    · simp [shift, fce]; ring
  · refine Prod.ext ?_ ?_
    · simp [shift, fce, fam, hc]; ring
    · simp [shift, fce]

/-- the cells of a cross over the pair cell (t, r) of the place l -/
def crs (l : Fin m) (t r c : ZMod n) (e : Fin m → ZMod n) : Ce (m + 1) n := Fin.cons t (Function.update (fun j => c + e j) l r)
theorem crs_zero (l : Fin m) (t r c : ZMod n) (e : Fin m → ZMod n) : crs l t r c e 0 = t := rfl
theorem crs_same (l : Fin m) (t r c : ZMod n) (e : Fin m → ZMod n) : crs l t r c e l.succ = r := by simp [crs]
theorem crs_ne (l : Fin m) (t r c : ZMod n) (e : Fin m → ZMod n) {j : Fin m} (h : j ≠ l) : crs l t r c e j.succ = c + e j := by simp [crs, h]
theorem crs_BC {l : Fin m} {t r c : ZMod n} (h : FB (t, r)) (hc : FB (t, c) ∧ FB (t, c + 1) ∧ FB (t, c - 1)) {e : Fin m → ZMod n}
    (he : ∀ j, e j = 0 ∨ e j = 1 ∨ e j = -1) : BC (crs l t r c e) := by
  intro j
  rw [crs_zero]
  by_cases hj : j = l
  · subst hj; rw [crs_same]; exact h
  · rw [crs_ne l t r c e hj]
    rcases he j with h | h | h <;> rw [h]
    · rw [add_zero]; exact hc.1
    · exact hc.2.1
    · rw [← sub_eq_add_neg]; exact hc.2.2

end

end PT4.Dim

#print axioms PT4.Dim.TT_pv
#print axioms PT4.Dim.bs_pr_zero
#print axioms PT4.Dim.BC.vl
#print axioms PT4.Dim.BC.vlo
#print axioms PT4.Dim.crs_BC
#print axioms PT4.Dim.col_three
