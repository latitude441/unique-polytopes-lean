/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.LocalSystems.Layout
public import Library.LocalSystems.PointsOfClass
public import Library.LocalSystems.SquareForm

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-! # An arithmetic system for each isolated zero

HAND PROOF. Take the normal form of the equations, with the solution ζ, and the layout of the columns and the caps. The caps are those of the printed list: three for each name p_a, r_a, κ; four for each other name; one for κ_(J-1) and κ; one for each linear equation; and the square caps. Their number is in `card_caps`.
(A4) Let points α_x of the plane be given as in (A4). Integer columns are good, different columns have different points, and good points with different points have different values. The printed chords hold. So all columns are good and their values come from a solution z of the linear equations. If a column x is strictly between the integers n and n+1, then its value is between n and n+1,
because the determinant of the three points (n, n²), (v, v²), (n+1, (n+1)²) is (v-n)(n+1-v) and it is positive. So the value of each name differs from its number by less than 1. For the names κ + K p_a this gives K |z_a - ζ_a| < 1. The square caps give r_a = p_a²/2. So z is a solution near ζ, z = ζ, and each column has its own number as its value.
(Families) Let A be a test ring. A solution over A with the residue ζ gives the good points with the values of the names; all chord caps can be lifted because their equations hold at solutions, and the square caps because r = p²/2. Different solutions give different families, since the values of the columns of the unknowns are different.
Conversely let a family be given. The chord caps say that the chords are parallel, and values with different residues differ by a unit. So all columns are good with the values of a solution z of the linear equations, and the square caps give r = p²/2. The residue of z is ζ. So the family comes from z. All steps are compatible with homomorphisms.
(Fields) The coordinates of ζ are values of monomials and sums at c plus a rational number, and the numbers of the names are values of expressions with integer coefficients at ζ and 1/J. So a field that contains the coordinates of c contains all columns. For c = 0 the columns are rational.

FIDELITY. `System` and `A5` are the definitions of an arithmetic system and of (A5); `IsoZ g c` says that c is an isolated real zero of the polynomials g; `Zr g c L` is the set of the zeros of g over A with the residue c; `Fam` is the set of the families in the statement about the class of the polytope. -/

open PT4.Arith PT4.PapLay PT4.LocSch PT4.LocSco PT4.LocShp

namespace PT4.LocSys

/-- a column between two neighbouring integers has its value between them -/
theorem between {N1 : ℕ} {Y : Finset ℝ} (hg : PT4.Arith.Good N1 Y) {α : ℝ → ℝ × ℝ} (cp : ConvexPolygon (nn N1 Y) fun s => α (col N1 Y s)) (hi : ∀ k : ℕ, k ≤ N1 + 100 → α k = ((k : ℝ), (k : ℝ) ^ 2)) {x v : ℝ} (hx : x ∈ ColS N1 Y) {n : ℕ} (hn : n + 1 ≤ N1 + 100)
    (h1 : (n : ℝ) < x) (h2 : x < n + 1) (hv : α x = (v, v ^ 2)) : (n : ℝ) < v ∧ v < n + 1 := by
  have cz : ∀ k : ℕ, k ≤ N1 + 100 → ∃ s, s < nn N1 Y ∧ col N1 Y s = k := fun k h => col_surj hg (Or.inr ⟨k, h, rfl⟩)
  obtain ⟨s0, a0, b0⟩ := cz 0 (by omega); obtain ⟨s1, a1, b1⟩ := cz 1 (by omega); obtain ⟨s2, a2, b2⟩ := cz 2 (by omega)
  obtain ⟨i, ai, bi⟩ := cz n (by omega); obtain ⟨m, am, bm⟩ := cz (n + 1) hn
  obtain ⟨j, aj, bj⟩ := hx
  have ord : ∀ {a b : ℕ}, a < nn N1 Y → col N1 Y a < col N1 Y b → a < b := fun {a b} ha h => by
    by_contra q
    rcases (not_lt.1 q).eq_or_lt with e | e
    · subst e; exact lt_irrefl _ h
    · exact lt_asymm h (col_mono hg e ha)
  have p0 := hi 0 (by omega); have p1 := hi 1 (by omega); have p2 := hi 2 (by omega); have pn := hi n (by omega); have pm := hi (n + 1) hn
  push_cast at p0 p1 p2 b0 b1 b2 pm bm
  have D := positive (fun a b h h' => col_mono hg h h') cp (k := 0) a0 a1 a2 b0 (by rw [b1]; ring) (by rw [b2]; ring) (by simpa [pt] using p0) (by simpa [pt] using p1) (by simpa [pt] using p2) (i := i) (j := j) (l := m)
    (ord ai (by rw [bi, bj]; exact h1)) (ord aj (by rw [bj, bm]; exact h2)) am
  rw [bi, bj, bm, pn, hv, pm] at D
  have D' : 0 < (v - n) * (n + 1 - v) := by simp only [det3] at D; linarith [show (v - n) * ((n + 1 : ℝ) ^ 2 - n ^ 2) - (v ^ 2 - n ^ 2) * (n + 1 - n) = (v - n) * (n + 1 - v) by ring]
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos D' with ⟨q, q'⟩ | ⟨q, q'⟩
  · constructor <;> linarith
  · linarith

section
variable {I K : Type} [Fintype I] {G : NSys I K} {J Kn : ℕ} {l : K → List (Bool × Zt G)} {t : Nm G J Kn l → ℤ} {ζ : Zt G → ℝ} {T M : ℤ} {W : ℤ × ℤ} {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset Ell}

theorem gd_sq {A : Type} [CommRing A] [Algebra ℝ A] (P : Pos (nv (1 / J : ℝ) ζ) t T M W) {α : ℝ → A × A} {k : A} {z : Zt G → A} (gd : ∀ c, Val W c → Gd t ζ α k z c) (hS : ∀ a : {a // a ∈ G.S}, t (.z (.inl a.1)) = t (.neg a) ∧ t (.z (.inr a)) = t (.neg a)) (a : {a // a ∈ G.S}) :
    Sq4 t ζ α a (z (.inl a.1)) (z (.inr a)) := by
  have W0 := P.W0; have W1 := P.W1; have lt := P.lt (.neg a); have ht := P.ht (.neg a); have rm := P.room; have M0 := P.M0
  refine ⟨good_of (gd (.inr (t (.neg a) - 2)) (by constructor <;> omega)) rfl (by simp only [cv]; push_cast; ring), good_of (gd (.inl (.z (.inr a), 0)) (Nat.zero_le _)) rfl (by simp only [cv, nv, (hS a).2]; push_cast; ring),
    good_of (gd (.inl (.z (.inl a.1), 0)) (Nat.zero_le _)) rfl (by simp only [cv, nv, (hS a).1]; push_cast; ring), good_of (gd (.inl (.neg a, 0)) (Nat.zero_le _)) rfl (by simp only [cv, nv]; push_cast; ring)⟩

/-- (A4) -/
theorem lay_A4 (Λ : Lay T W t ζ N1 M1 Y C₁) (P : Pos (nv (1 / J : ℝ) ζ) t T M W) (hJ : 2 ≤ J) (hζ : G.Sol (fun a => ζ (.inl a)) fun a => ζ (.inr a)) (hp : ∀ a, 2 < ζ (.inl a))
    (hl : ∀ e, ∀ {A : Type} [CommRing A] (z : Zt G → A), ls (l e) z = ∑ a, (G.cp e a : A) * z (.inl a) + ∑ a, (G.cr e a : A) * z (.inr a))
    (hS : ∀ a : {a // a ∈ G.S}, t (.z (.inl a.1)) = t (.neg a) ∧ t (.z (.inr a)) = t (.neg a)) {ε : ℝ} (hε : 0 < ε) (hK : 1 < Kn * ε)
    (iso : ∀ z : Zt G → ℝ, G.Sol (fun a => z (.inl a)) (fun a => z (.inr a)) → (∀ a, |z (.inl a) - ζ (.inl a)| < ε) → z = ζ) : A4 N1 M1 Y C₁ := by
  intro α cp hi hF y hy
  have hg : PT4.Arith.Good N1 Y := Λ.hY
  have R : Reg t ζ T W α := by
    refine ⟨fun n h1 h2 => ?_, fun c c' v v' ne y y' e e' => ?_, fun q => ?_⟩
    · obtain ⟨a, b⟩ := Λ.win n h1 h2
      obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le a
      have := hi m (by omega)
      push_cast; exact this
    · refine isUnit_iff_ne_zero.2 (sub_ne_zero.2 fun q => ne ?_)
      obtain ⟨s, hs, q1⟩ := Λ.cl c v; obtain ⟨s', hs', q2⟩ := Λ.cl c' v'
      have := cp.inj (by simp only [nn]; omega) hs hs' (by show α (col N1 Y s) = α (col N1 Y s'); rw [q1, q2, e, e', q])
      rw [← q1, ← q2, this]
    · obtain ⟨q', -, hq, w, hw, h⟩ := Λ.ch q
      exact hq ℝ α (h.2 α (hF w hw))
  obtain ⟨z, gd, lin⟩ := force P R hJ hζ hl
  have near : ∀ i, |nv (algebraMap ℝ ℝ (1 / J)) z i - nv (1 / J : ℝ) ζ i| < 1 := fun i => by
    set x := rc t ζ (.inl (i, 0)) with hx
    have vi : Val (G := G) (J := J) (Kn := Kn) (l := l) W (.inl (i, 0)) := Nat.zero_le _
    obtain ⟨x0, xN, xi⟩ := Λ.hY x ((Λ.memY x).2 ⟨i, 0, Nat.zero_le _, rfl⟩)
    have f1 := Nat.floor_le x0.le; have f2 := Nat.lt_floor_add_one x
    have f1' : (⌊x⌋₊ : ℝ) < x := lt_of_le_of_ne f1 fun e => xi ⌊x⌋₊ (by rw [Int.cast_natCast]; exact e.symm)
    have fN : ⌊x⌋₊ < N1 := by exact_mod_cast (f1.trans_lt xN)
    obtain ⟨b1, b2⟩ := between hg cp hi (Λ.cl _ vi) (n := ⌊x⌋₊) (by omega) f1' f2 (gd _ vi)
    have e1 : x = nv (1 / J : ℝ) ζ i + t i + ((0 : ℕ) : ℝ) := rfl
    have e2 : cv t (algebraMap ℝ ℝ (1 / J)) z (.inl (i, 0)) = nv (algebraMap ℝ ℝ (1 / J)) z i + t i + ((0 : ℕ) : ℝ) := rfl
    rw [e2] at b1 b2
    rw [abs_lt]; constructor <;> linarith
  have zz : z = ζ := by
    refine iso z ⟨fun a => ?_, lin⟩ fun a => ?_
    · obtain ⟨w, hw, h⟩ := Λ.sq a
      refine h.2 α _ _ (gd_sq P gd hS a) (fun q => ?_) (hF w hw)
      have n1 := near (.z (.inr a))
      have r := hζ.1 a
      have p2 := hp a.1
      have r : ζ (.inr a) = 1 / 2 * ζ (.inl a.1) ^ 2 := r
      simp only [nv] at n1
      rw [abs_lt] at n1
      nlinarith [n1.1]
    · have K0 : (0 : ℝ) < Kn := by by_contra q; have := le_antisymm (not_lt.1 q) (Nat.cast_nonneg _); rw [this] at hK; linarith
      have K1 : 0 < Kn := by exact_mod_cast K0
      have K2 : ((Kn - 1 : ℕ) : ℝ) + 1 = Kn := by exact_mod_cast Nat.sub_add_cancel K1
      have n1 := near (.kp a ⟨Kn - 1, by omega⟩)
      have e : nv (algebraMap ℝ ℝ (1 / J)) z (.kp a ⟨Kn - 1, by omega⟩ : Nm G J Kn l) - nv (1 / J : ℝ) ζ (.kp a ⟨Kn - 1, by omega⟩ : Nm G J Kn l) = Kn * (z (.inl a) - ζ (.inl a)) := by
        simp only [nv, Algebra.algebraMap_self, RingHom.id_apply, K2]; ring
      rw [e, abs_mul, abs_of_pos K0] at n1
      exact lt_of_mul_lt_mul_left (n1.trans hK) K0.le
  obtain ⟨i, e, he, rfl⟩ := (Λ.memY y).1 hy
  have := gd (.inl (i, e)) he
  rw [zz] at this
  exact this

/-- the family of a solution -/
noncomputable def famOf {A : Type} [CommRing A] [Algebra ℝ A] (Λ : Lay T W t ζ N1 M1 Y C₁) (z : Zt G → A) (y : {y // y ∈ Y}) : A × A :=
  let c : Cl' G J Kn l := .inl (((Λ.memY y.1).1 y.2).choose, ((Λ.memY y.1).1 y.2).choose_spec.choose)
  (cv t (algebraMap ℝ A (1 / J)) z c, cv t (algebraMap ℝ A (1 / J)) z c ^ 2)

theorem famOf_gd {A : Type} [CommRing A] [Algebra ℝ A] (Λ : Lay T W t ζ N1 M1 Y C₁) (P : Pos (nv (1 / J : ℝ) ζ) t T M W) (z : Zt G → A) (c : Cl' G J Kn l) (hc : Val W c) : Gd t ζ (ext (famOf Λ z)) (algebraMap ℝ A (1 / J)) z c := by
  rcases c with ⟨i, e⟩ | n
  · have hy : rc t ζ (.inl (i, e)) ∈ Y := (Λ.memY _).2 ⟨i, e, hc, rfl⟩
    have h := (Λ.memY _).1 hy
    obtain ⟨he, q⟩ := h.choose_spec.choose_spec
    have e1 : h.choose = i := by by_contra ne; exact nm_ne P ne he hc q
    have e2 : h.choose_spec.choose = e := by
      have q' : nv (1 / J : ℝ) ζ h.choose + t h.choose + (h.choose_spec.choose : ℝ) = nv (1 / J : ℝ) ζ i + t i + (e : ℝ) := q
      have a1 := congrArg (nv (1 / J : ℝ) ζ) e1
      have a2 : (t h.choose : ℝ) = t i := congrArg (fun j => (t j : ℝ)) e1
      have : (h.choose_spec.choose : ℝ) = e := by linarith
      exact_mod_cast this
    unfold Gd
    refine (ext_mem (famOf Λ z) ⟨_, hy⟩).trans ?_
    have : (.inl (h.choose, h.choose_spec.choose) : Cl' G J Kn l) = .inl (i, e) := by rw [Sum.inl.injEq, Prod.mk.injEq]; exact ⟨e1, e2⟩
    show (cv t (algebraMap ℝ A (1 / J)) z (.inl (h.choose, h.choose_spec.choose)), cv t (algebraMap ℝ A (1 / J)) z (.inl (h.choose, h.choose_spec.choose)) ^ 2) = _
    rw [this]
  · have hy : (n : ℝ) ∉ Y := fun h => (Λ.hY _ h).2.2 n rfl
    unfold Gd
    refine (ext_not (famOf Λ z) hy).trans ?_
    simp [ptA, cv]

theorem pi_cv {A : Type} [CommRing A] [Algebra ℝ A] (L : Loc A) {z : Zt G → A} (h : ∀ i, L.π (z i) = ζ i) (c : Cl' G J Kn l) : L.π (cv t (algebraMap ℝ A (1 / J)) z c) = rc t ζ c := by
  have hls : ∀ l : List (Bool × Zt G), L.π (ls l z) = ls l ζ := fun l => by
    induction l with
    | nil => simp [ls]
    | cons q l ih =>
      have e : ∀ {B : Type} [CommRing B] (y : Zt G → B), ls (q :: l) y = sg q.1 * y q.2 + ls l y := fun y => by simp [ls]
      rw [e, e, map_add, ih, map_mul, h]
      congr 2; cases q.1 <;> simp [sg]
  rcases c with ⟨i, e⟩ | n
  · simp only [rc, cv, map_add, map_intCast, map_natCast]
    congr 2
    cases i <;> simp [nv, h, hls]
  · simp [rc, cv]

theorem map_cv {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (φ : A →ₐ[ℝ] B) (z : Zt G → A) (c : Cl' G J Kn l) : φ (cv t (algebraMap ℝ A (1 / J)) z c) = cv t (algebraMap ℝ B (1 / J)) (fun i => φ (z i)) c := by
  have hls : ∀ l : List (Bool × Zt G), φ (ls l z) = ls l fun i => φ (z i) := fun l => by
    induction l with
    | nil => simp [ls]
    | cons q l ih =>
      have e : ∀ {B : Type} [CommRing B] (y : Zt G → B), ls (q :: l) y = sg q.1 * y q.2 + ls l y := fun y => by simp [ls]
      rw [e, e, map_add, ih, map_mul]
      congr 2; cases q.1 <;> simp [sg]
  rcases c with ⟨i, e⟩ | n
  · simp only [cv, map_add, map_intCast, map_natCast]
    congr 2
    cases i <;> simp only [nv, map_add, map_mul, map_neg, map_one, map_natCast, AlgHom.commutes, hls]
  · simp [cv]

theorem cv_mem (S : Subfield ℝ) (h : ∀ i, ζ i ∈ S) (c : Cl' G J Kn l) : rc t ζ c ∈ S := by
  have hk : (1 / J : ℝ) ∈ S := div_mem (one_mem _) (natCast_mem S J)
  have hls : ∀ l : List (Bool × Zt G), ls l ζ ∈ S := fun l => by
    refine list_sum_mem fun x hx => ?_
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hx
    refine mul_mem ?_ (h _)
    cases q.1
    · exact neg_mem (one_mem _)
    · exact one_mem _
  rcases c with ⟨i, e⟩ | n
  · refine add_mem (add_mem ?_ (intCast_mem S _)) (natCast_mem S _)
    cases i with
    | z i => exact h i
    | kap => exact hk
    | neg a => exact neg_mem (h _)
    | kj j => exact mul_mem (add_mem (natCast_mem S _) (one_mem _)) hk
    | kp a m => exact add_mem hk (mul_mem (add_mem (natCast_mem S _) (one_mem _)) (h _))
    | ps e j => exact add_mem hk (hls _)
  · exact intCast_mem S n

variable {ζp : I → ℝ} {ζr : {a // a ∈ G.S} → ℝ}

theorem lay_famP {A : Type} [CommRing A] [Algebra ℝ A] {L : Loc A} (Λ : Lay T W t ζ N1 M1 Y C₁) (P : Pos (nv (1 / J : ℝ) ζ) t T M W) (hS : ∀ a : {a // a ∈ G.S}, t (.z (.inl a.1)) = t (.neg a) ∧ t (.z (.inr a)) = t (.neg a))
    {z : Zt G → A} (hz : ∀ i, L.π (z i) = ζ i) (sol : G.Sol (fun a => z (.inl a)) fun a => z (.inr a)) : FamP N1 M1 C₁ L (famOf Λ z) := by
  have gd := famOf_gd Λ P z
  have r0 : ∀ y, L.π (famOf Λ z y).1 = y.1 ∧ L.π (famOf Λ z y).2 = y.1 ^ 2 := fun y => by
    obtain ⟨i, e, he, q⟩ := (Λ.memY y.1).1 y.2
    have g := gd (.inl (i, e)) he
    unfold Gd at g
    rw [q, ext_mem] at g
    rw [g]; simp only [map_pow, pi_cv L hz, q, and_self]
  have R := ext_res r0
  refine ⟨r0, fun w hw => ?_⟩
  rcases Λ.all w hw with ⟨c₁, c₂, c₃, c₄, h, k⟩ | ⟨a, k⟩
  · rw [k.1 A L _ R]
    have h12 : rc t ζ c₁ ≠ rc t ζ c₂ := by have := h.h13; have := h.h34; have := h.hs; intro e; linarith
    exact (good_mult L h12 h.h34.ne (R _) (R _) (R _) (R _) (gd _ h.v₁) (gd _ h.v₂) (gd _ h.v₃) (gd _ h.v₄)).2 (h.sn A _ z ⟨rfl, sol⟩)
  · rw [k.1 A L _ _ _ (hz _) (hz _) (gd_sq P gd hS a)]
    exact sol.1 a

/-- each family comes from exactly one solution -/
theorem lay_surj {A : Type} [CommRing A] [Algebra ℝ A] {L : Loc A} (Λ : Lay T W t ζ N1 M1 Y C₁) (P : Pos (nv (1 / J : ℝ) ζ) t T M W) (hJ : 2 ≤ J) (hζ : G.Sol (fun a => ζ (.inl a)) fun a => ζ (.inr a))
    (hl : ∀ e, ∀ {A : Type} [CommRing A] (z : Zt G → A), ls (l e) z = ∑ a, (G.cp e a : A) * z (.inl a) + ∑ a, (G.cr e a : A) * z (.inr a))
    (hS : ∀ a : {a // a ∈ G.S}, t (.z (.inl a.1)) = t (.neg a) ∧ t (.z (.inr a)) = t (.neg a)) {α : {y // y ∈ Y} → A × A} (h : FamP N1 M1 C₁ L α) :
    ∃ z : Zt G → A, (∀ i, L.π (z i) = ζ i) ∧ G.Sol (fun a => z (.inl a)) (fun a => z (.inr a)) ∧ famOf Λ z = α := by
  have R := ext_res h.1
  have Rg : Reg t ζ T W (ext α) := by
    refine ⟨fun n h1 h2 => ?_, fun c c' v v' ne y y' e e' => ?_, fun q₀ => ?_⟩
    · rw [ext_not α fun h => (Λ.hY _ h).2.2 n rfl]; simp [ptA]
    · have a := (R (rc t ζ c)).1; have b := (R (rc t ζ c')).1
      rw [e] at a; rw [e'] at b
      exact pi_ne (L := L) (by rw [a, b]; exact ne)
    · obtain ⟨q', q, hq, w, hw, k⟩ := Λ.ch q₀
      refine hq A _ ?_
      have m := (k.1 A L _ R).1 (h.2 w hw)
      have h12 : rc t ζ q'.2.1 ≠ rc t ζ q'.1 := by have := q.h13; have := q.h34; have := q.hs; intro e; linarith
      exact (mult_iff (pi_ne (by rw [(R _).1, (R _).1]; exact h12)) (pi_ne (by rw [(R _).1, (R _).1]; exact q.h34.ne'))).1 m
  obtain ⟨z, gd, lin⟩ := force P Rg hJ hζ hl
  have hz : ∀ i, L.π (z i) = ζ i := fun i => by
    have a := (R (rc t ζ (.inl (.z i, 0)))).1
    rw [gd (.inl (.z i, 0)) (Nat.zero_le _)] at a
    have a : L.π (z i + (t (.z i) : A) + ((0 : ℕ) : A)) = ζ i + (t (.z i) : ℝ) + ((0 : ℕ) : ℝ) := a
    simpa using a
  refine ⟨z, hz, ⟨fun a => ?_, lin⟩, funext fun y => ?_⟩
  · obtain ⟨w, hw, k⟩ := Λ.sq a
    exact (k.1 A L _ _ _ (hz _) (hz _) (gd_sq P gd hS a)).1 (h.2 w hw)
  · obtain ⟨i, e, he, q⟩ := (Λ.memY y.1).1 y.2
    have g := gd (.inl (i, e)) he
    have g' := famOf_gd Λ P z (.inl (i, e)) he
    unfold Gd at g g'
    rw [q, ext_mem] at g g'
    rw [g, g']

theorem famOf_inj {A : Type} [CommRing A] [Algebra ℝ A] (Λ : Lay T W t ζ N1 M1 Y C₁) (P : Pos (nv (1 / J : ℝ) ζ) t T M W) {z z' : Zt G → A} (h : famOf Λ z = famOf Λ z') : z = z' := by
  funext i
  have g := famOf_gd Λ P z (.inl (.z i, 0)) (Nat.zero_le _)
  have g' := famOf_gd Λ P z' (.inl (.z i, 0)) (Nat.zero_le _)
  unfold Gd at g g'
  rw [h] at g
  have e := congrArg Prod.fst (g.symm.trans g')
  have e : z i + (t (.z i) : A) + ((0 : ℕ) : A) = z' i + (t (.z i) : A) + ((0 : ℕ) : A) := e
  exact add_right_cancel (add_right_cancel e)

end

/-- THE ARITHMETIC SYSTEM OF AN ISOLATED ZERO, WITH THE PRINTED LIST OF CAPS. For all polynomials g with rational coefficients, each isolated real zero c of g and each N there are a system G of squares r_a = ½p_a² (a in S) and linear equations with a real zero ζ, a form ε₁z_{i₁} + … + ε_q z_{i_q} = n₀ of each linear equation (the list `l e`, of length q_e), integers J ≥ 2 and K ≥ 1 (`Kn`), and an arithmetic system (N₁, M₁, Y, C₁) such that:
(1) Y and C₁ are the columns and the caps of the printed list of names (`Lay`), and the number of the caps is 3(m + |S| + 1) + 4(|S| + (J - 1) + mK + Σ_e (q_e - 1)) + 1 + #{e : q_e ≥ 2} + |S|, where m is the number of the unknowns p_a;
(2) (A5) holds, N₁ ≥ N, the extra columns are in each field that contains the coordinates of c, and for each test ring A there is a bijection of the set of the zeros of g over A with the residue c onto the set of the families of the system over A; the bijections are natural.
Printed words: "We use the following names: the unknowns p_a, r_a, the name κ, and -p_a for a ∈ S; κ_1,…,κ_(J-1) with κ_1=κ+0 and κ_j=κ_(j-1)+κ; κ+p_a, κ+2p_a, …, κ+Kp_a for each a …; for each equation the names s_j=s_(j-1)+ε_j z_(i_j) for 1≤j≤q-1, where s_0=κ." and "For the names s=p_a, r_a, κ: the caps for {j-1,s°+1},{j,s°} with three integers j<s°. For a name s=u+v: the four caps … For a name s=u-v: the four caps … One cap for {κ_(J-1)°,κ°},{n,n'} … For each equation …: one cap … For a∈S we also take the translate of the square cap".
HAND PROOF. See the heading, and `card_caps` for the number. FIDELITY. See the heading. An equation with q_e < 2 is 0 = 0, and the paper leaves it out. -/
theorem arithmetic_system_counted {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) (hc : IsoZ g c) (N : ℕ) :
    ∃ (I K : Type) (_ : Fintype I) (_ : Fintype K) (G : NSys I K) (ζ : Zt G → ℝ) (l : K → List (Bool × Zt G)) (J Kn N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset Ell),
      (G.Sol (fun a => ζ (.inl a)) (fun a => ζ (.inr a)) ∧ (∀ e, ∀ z : Zt G → ℝ, ls (l e) z = ∑ a, (G.cp e a : ℝ) * z (.inl a) + ∑ a, (G.cr e a : ℝ) * z (.inr a)) ∧ 2 ≤ J ∧ 1 ≤ Kn ∧
        (∃ (T : ℤ) (W : ℤ × ℤ) (t : Nm G J Kn l → ℤ), Lay T W t ζ N1 M1 Y C₁) ∧
        C₁.card = 3 * (Fintype.card I + G.S.card + 1) + 4 * (G.S.card + (J - 1) + Fintype.card I * Kn + ∑ e, ((l e).length - 1)) + 1 + (Finset.univ.filter fun e : K => 2 ≤ (l e).length).card + G.S.card) ∧
      N ≤ N1 ∧ System N1 M1 Y C₁ ∧ A5 N1 M1 Y C₁ ∧ (∀ S : Subfield ℝ, (∀ i, c i ∈ S) → ∀ y ∈ Y, y ∈ S) ∧
      ∃ F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Zr g c L → Fam N1 M1 Y C₁ L,
        (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (F A L)) ∧
        ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Zr g c LA),
          F B LB (zrMap g c φ hφ x) = famMap φ hφ (F A LA x) := by
  classical
  obtain ⟨I, K, _, _, _, G, ζp, ζr, sol, ⟨ε, hε, iso⟩, h1, h2, hF, F, Fb, Fn⟩ := square_form g c hc
  let ζ : Zt G → ℝ := Sum.elim ζp ζr
  choose l hl0 using fun e : K => exists_ls (U := Zt G) (Sum.elim (G.cp e) (G.cr e))
  have hl : ∀ e, ∀ {A : Type} [CommRing A] (z : Zt G → A), ls (l e) z = ∑ a, (G.cp e a : A) * z (.inl a) + ∑ a, (G.cr e a : A) * z (.inr a) := fun e A _ z => by
    rw [hl0]; simp [Fintype.sum_sum_type]
  obtain ⟨Kn, hKn⟩ := exists_nat_gt (1 / ε)
  have hK : 1 < Kn * ε := by rwa [div_lt_iff₀ hε] at hKn
  let F0 : Set ℝ := {0} ∪ Set.range (fun q : I × Fin Kn => ((q.2 : ℕ) + 1) * ζp q.1) ∪ Set.range fun q : Σ e : K, Fin ((l e).length - 1) => ls ((l q.1).take (q.2 + 1)) ζ
  obtain ⟨J, hJ, nJ⟩ := exists_J (F := F0) (((Set.finite_singleton _).union (Set.finite_range _)).union (Set.finite_range _))
  have J0 : (0 : ℝ) < J := by have : 0 < J := by omega
                              exact_mod_cast this
  have ni : ∀ i : Nm G J Kn l, NI (nv (1 / J : ℝ) ζ i) := by
    rintro ((a | a) | _ | a | j | ⟨a, m⟩ | ⟨e, j⟩)
    · exact (h1 a).2
    · exact (h2 a).2.1
    · have := nJ 0 (Or.inl (Or.inl rfl)); rwa [add_zero] at this
    · exact (h1 a.1).2.neg
    · intro k e
      have e : ((j : ℕ) + 1 : ℝ) * (1 / J) = k := e
      have b : ((j : ℕ) + 1 : ℝ) < J := by have := j.isLt; have : (j : ℕ) + 1 < J := by omega
                                           exact_mod_cast this
      have p1 : (0 : ℝ) < k := by rw [← e]; positivity
      have p2 : (k : ℝ) < 1 := by rw [← e, mul_one_div, div_lt_one J0]; exact b
      have p1 : 0 < k := by exact_mod_cast p1
      have p2 : k < 1 := by exact_mod_cast p2
      omega
    · exact nJ _ (Or.inl (Or.inr ⟨(a, m), rfl⟩))
    · exact nJ _ (Or.inr ⟨⟨e, j⟩, rfl⟩)
  obtain ⟨t, T, M, P, hT, hS⟩ := exists_pos ni (fun a => h2 a) (fun a => (h1 a.1).2) N
  obtain ⟨N1, M1, Y, C₁, hN, Λ⟩ := exists_lay P N hT sol hl (fun a => sol.1 a) (fun a => (h1 a).1) (fun a => ⟨(h2 a).2.2.1, (h2 a).2.2.2.1⟩) hS
  have hS' : ∀ a : {a // a ∈ G.S}, t (.z (.inl a.1)) = t (.neg a) ∧ t (.z (.inr a)) = t (.neg a) := fun a => ⟨(hS a).2.1, (hS a).2.2.1⟩
  have a4 := lay_A4 Λ P hJ sol (fun a => (h1 a).1) hl hS' hε hK fun z hz h => by
    obtain ⟨e1, e2⟩ := iso _ _ hz h
    funext i; rcases i with a | a
    · exact congrFun e1 a
    · exact congrFun e2 a
  have hz : ∀ {A : Type} [CommRing A] [Algebra ℝ A] {L : Loc A} (x : G.Zs ζp ζr L), ∀ i, L.π ((Sum.elim x.1.1 x.1.2 : Zt G → A) i) = ζ i := fun x i => by
    rcases i with a | a
    · exact x.2.1 a
    · exact x.2.2.1 a
  have fld : ∀ S : Subfield ℝ, (∀ i, c i ∈ S) → ∀ y ∈ Y, y ∈ S := fun S hS y hy => by
    obtain ⟨i, e, -, rfl⟩ := (Λ.memY y).1 hy
    refine cv_mem S (fun u => ?_) _
    rcases u with a | a
    · exact hF S hS a
    · have : ζr a = (1 / 2 : ℝ) * ζp a.1 ^ 2 := sol.1 a
      show ζr a ∈ S
      rw [this]; exact mul_mem (div_mem (one_mem _) (ofNat_mem S 2)) (pow_mem (hF S hS a.1) 2)
  have Kn1 : 1 ≤ Kn := by
    rcases Nat.eq_zero_or_pos Kn with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hK; exact absurd hK (by norm_num)
    · exact h
  refine ⟨I, K, inferInstance, inferInstance, G, ζ, l, J, Kn, N1, M1, Y, C₁, ⟨sol, fun e z => hl e z, hJ, Kn1, ⟨T, _, t, Λ⟩, card_caps Λ hJ⟩, hN, Λ.sys a4, Λ.a5, fld, fun A _ _ L x => ⟨famOf Λ (Sum.elim (F A L x).1.1 (F A L x).1.2), lay_famP Λ P hS' (hz _) (F A L x).2.2.2⟩, fun A _ _ L => ⟨fun x x' h => ?_, fun α => ?_⟩, fun A B _ _ _ _ LA LB φ hφ x => ?_⟩
  · have e := famOf_inj Λ P (congrArg Subtype.val h)
    refine (Fb A L).1 (Subtype.ext (Prod.ext ?_ ?_))
    · funext a; exact congrFun e (.inl a)
    · funext a; exact congrFun e (.inr a)
  · obtain ⟨z, z1, z2, z3⟩ := lay_surj Λ P hJ sol hl hS' α.2
    obtain ⟨x, hx⟩ := (Fb A L).2 ⟨(fun a => z (.inl a), fun a => z (.inr a)), fun a => z1 _, fun a => z1 _, z2⟩
    refine ⟨x, Subtype.ext ?_⟩
    show famOf Λ (Sum.elim (F A L x).1.1 (F A L x).1.2) = α.1
    rw [hx, ← z3]; congr 1
    funext i; rcases i with a | a <;> rfl
  · refine Subtype.ext (funext fun y => ?_)
    show famOf Λ (Sum.elim (F B LB (zrMap g c φ hφ x)).1.1 (F B LB (zrMap g c φ hφ x)).1.2) y = (φ (famOf Λ (Sum.elim (F A LA x).1.1 (F A LA x).1.2) y).1, φ (famOf Λ (Sum.elim (F A LA x).1.1 (F A LA x).1.2) y).2)
    rw [Fn]
    have e : (Sum.elim (G.zsMap ζp ζr φ hφ (F A LA x)).1.1 (G.zsMap ζp ζr φ hφ (F A LA x)).1.2 : Zt G → B) = fun i => φ ((Sum.elim (F A LA x).1.1 (F A LA x).1.2 : Zt G → A) i) := by
      funext i; rcases i with a | a <;> rfl
    rw [e]
    simp only [famOf, map_pow, map_cv]

/-- THE ARITHMETIC SYSTEM OF AN ISOLATED ZERO. For all polynomials g with rational coefficients, each isolated real zero c of g and each N there is an arithmetic system with (A5) and N₁ ≥ N, whose extra columns are in each field that contains the coordinates of c, and for each test ring A a bijection of the set of the zeros of g over A with the residue c onto the set of the families of the system over A; the bijections are natural.
Printed words: "For g_1,…,g_r and c as in Theorem [local structure](a) there are arithmetic systems with (A5) and with N₁ as large as we want, for which the families (eq:lift) correspond bijectively and naturally to the solutions of g_1=…=g_r=0 over A with the residue c."
HAND PROOF. This is `arithmetic_system_counted` without the list of the caps. FIDELITY. See the heading. -/
theorem arithmetic_system {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) (hc : IsoZ g c) (N : ℕ) :
    ∃ (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset Ell), N ≤ N1 ∧ System N1 M1 Y C₁ ∧ A5 N1 M1 Y C₁ ∧ (∀ S : Subfield ℝ, (∀ i, c i ∈ S) → ∀ y ∈ Y, y ∈ S) ∧
      ∃ F : ∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Zr g c L → Fam N1 M1 Y C₁ L,
        (∀ (A : Type) [CommRing A] [Algebra ℝ A] (L : Loc A), Function.Bijective (F A L)) ∧
        ∀ (A B : Type) [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (LA : Loc A) (LB : Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ a, LB.π (φ a) = LA.π a) (x : Zr g c LA),
          F B LB (zrMap g c φ hφ x) = famMap φ hφ (F A LA x) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, N1, M1, Y, C₁, -, h⟩ := arithmetic_system_counted g c hc N
  exact ⟨N1, M1, Y, C₁, h⟩

end PT4.LocSys
