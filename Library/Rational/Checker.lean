/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Rational.BasicFunctions

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Rational.Checker

A Boolean check on integer lists and the proof that it gives `Has v`. The tables are in `Library.Rational.Tables`.

CREDIT. The integer grid, the quadratic functions with a centre, the five special functions and the main steps of the reconstruction are due to A. S. Ziegler,
*Infinitely many projectively unique polytopes in every dimension at least four*, preprint, version 1, 27 December 2026, doi:10.5281/zenodo.25697872, Sections 2 and 3.
There the points of the grid are the vertices. Here, as in Section 14 of the paper, the functions are the vertices and the points of the grid are linear forms.
-/

namespace RatPU

/-! ### Lists -/
/-- the sites, column by column: `(x, [z, ...])` -/
abbrev Rows := List (ℤ × List ℤ)
abbrev F5 := ℤ × ℤ × ℤ × ℤ × ℤ
/-- a further form with four zeros; a zero `(x, z)` with `x < 0` is a ray -/
abbrev Cert := F5 × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ)

def memB (R : Rows) (x z : ℤ) : Bool := R.any fun r => r.1 == x && r.2.any fun t => t == z
def Sof (R : Rows) : Set (ℤ × ℤ) := {s | memB R s.1 s.2 = true}
def allS (R : Rows) (p : ℤ → ℤ → Bool) : Bool := R.all fun r => r.2.all fun z => p r.1 z
def allR (a : ℤ) (k : ℕ) (p : ℤ → Bool) : Bool := (List.range k).all fun i => p (a + (i : ℤ))
def anyR (a : ℤ) (k : ℕ) (p : ℤ → Bool) : Bool := (List.range k).any fun i => p (a + (i : ℤ))

theorem allS_spec {R : Rows} {p : ℤ → ℤ → Bool} (h : allS R p = true) : ∀ s ∈ Sof R, p s.1 s.2 = true := by
  rintro ⟨x, z⟩ hs
  simp only [Sof, Set.mem_ofPred_eq, memB, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hs
  obtain ⟨r, hr, rfl, t, ht, rfl⟩ := hs
  simp only [allS, List.all_eq_true] at h
  exact h r hr t ht
theorem allR_spec {a : ℤ} {k : ℕ} {p : ℤ → Bool} (h : allR a k p = true) (x : ℤ) (h1 : a ≤ x) (h2 : x < a + k) : p x = true := by
  simp only [allR, List.all_eq_true, List.mem_range] at h
  have := h (x - a).toNat (by omega)
  rwa [show a + (((x - a).toNat : ℕ) : ℤ) = x by omega] at this
theorem anyR_spec {a : ℤ} {k : ℕ} {p : ℤ → Bool} (h : anyR a k p = true) : ∃ x, p x = true := by
  simp only [anyR, List.any_eq_true] at h
  obtain ⟨i, -, hi⟩ := h
  exact ⟨_, hi⟩

/-! ### The check of `Adm` -/
def sg : List (ℤ × ℤ) := [(1, 1), (1, -1), (-1, 1), (-1, -1)]
def threeB (R : Rows) (a b u v : ℤ) : Bool :=
  sg.any fun q => sg.all fun r => r == q || memB R ((a + r.1 * u) / 2) ((b + r.2 * v) / 2)
/-- a mixed form as `(a, b, A, B, L)` -/
def mv (t : F5) (x z : ℤ) : ℤ := t.2.2.1 * ((2 * x - t.1) * (2 * x - t.1)) + t.2.2.2.1 * ((2 * z - t.2.1) * (2 * z - t.2.1)) - t.2.2.2.2
def ordM (c : ℤ × ℤ) : F5 := (c.1, c.2, dl c.2, dl c.1, dl c.2 * rr c.1 ^ 2 + dl c.1 * rr c.2 ^ 2 + dl c.2 * dl c.1)
def specM (m n : ℤ) : List F5 :=
  [(1, -1, 5, 1, 126), (2 * m - 2, -1, 5, 4, 504), (-1, 17, 1, 5, 126), (-1, 2 * n - 2, 4, 5, 504), (2 * m + 1, 2 * n + 1, 1, 1, 130)]
def mx (m n : ℤ) (O : List (ℤ × ℤ)) : List F5 := O.map ordM ++ specM m n
def mxZ (t : F5) : Z5 := mixed t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2

def admB (m n : ℕ) (O : List (ℤ × ℤ)) (R : Rows) : Bool :=
  decide (11 ≤ m) && decide (11 ≤ n) && allS R (fun x z => decide (0 ≤ x) && decide (x ≤ m) && decide (0 ≤ z) && decide (z ≤ n)) &&
  allR 0 (m + 1) (fun x => anyR 0 (n + 1) fun z => memB R x z) && allR 0 (n + 1) (fun z => anyR 0 (m + 1) fun x => memB R x z) &&
  O.all (fun c => decide (3 ≤ c.1) && decide (c.1 ≤ 2 * m - 3) && decide (3 ≤ c.2) && decide (c.2 ≤ 2 * n - 3)) &&
  allR 3 (2 * m - 5) (fun a => O.any fun c => c.1 == a) && allR 3 (2 * n - 5) (fun b => O.any fun c => c.2 == b) &&
  O.all (fun c => threeB R c.1 c.2 (rr c.1) (rr c.2 + 2)) && O.all (fun c => threeB R c.1 c.2 (rr c.1 + 2) (rr c.2)) &&
  (req m n).all (fun s => memB R s.1 s.2) && (mx m n O).all fun t => allS R fun x z => decide (0 ≤ mv t x z)

theorem threeB_spec {R : Rows} {a b u v : ℤ} (h : threeB R a b u v = true) : Three (Sof R) a b u v := by
  simp only [threeB, List.any_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨q, hq, H⟩ := h
  have hs : ∀ σ τ : ℤ, (σ = 1 ∨ σ = -1) → (τ = 1 ∨ τ = -1) → (σ, τ) ∈ sg := by
    rintro σ τ (rfl | rfl) (rfl | rfl) <;> decide
  have hq' : (q.1 = 1 ∨ q.1 = -1) ∧ (q.2 = 1 ∨ q.2 = -1) := by
    simp only [sg, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> decide
  exact ⟨q.1, q.2, hq'.1, hq'.2, fun σ τ h1 h2 hne => (H _ (hs σ τ h1 h2)).resolve_left hne⟩

theorem mv_eq (t : F5) (s : ℤ × ℤ) : mxZ t ⬝ᵥ site s = mv t s.1 s.2 := by unfold mxZ mv; rw [ev_mixed]; ring

theorem spec_mx {m n : ℤ} {f : Z5} (hf : f ∈ spec m n) (O : List (ℤ × ℤ)) : ∃ t ∈ mx m n O, f = mxZ t := by
  simp only [spec, Set.mem_insert_iff, Set.mem_singleton_iff] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl
  · exact ⟨(1, -1, 5, 1, 126), by simp [mx, specM], rfl⟩
  · exact ⟨(2 * m - 2, -1, 5, 4, 504), by simp [mx, specM], rfl⟩
  · exact ⟨(-1, 17, 1, 5, 126), by simp [mx, specM], rfl⟩
  · exact ⟨(-1, 2 * n - 2, 4, 5, 504), by simp [mx, specM], rfl⟩
  · exact ⟨(2 * m + 1, 2 * n + 1, 1, 1, 130), by simp [mx, specM], rfl⟩

theorem ord_mx {m n : ℤ} {O : List (ℤ × ℤ)} {c : ℤ × ℤ} (hc : c ∈ O) : ∃ t ∈ mx m n O, ord c = mxZ t :=
  ⟨ordM c, List.mem_append_left _ (List.mem_map_of_mem hc), rfl⟩

theorem admB_spec {m n : ℕ} {O : List (ℤ × ℤ)} {R : Rows} (h : admB m n O R = true) : Adm m n O.toFinset (Sof R) := by
  simp only [admB, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hm, hn⟩, bx⟩, cl⟩, rw'⟩, ce⟩, cA⟩, cB⟩, r1⟩, r2⟩, sp⟩, nn⟩ := h
  have hm := of_decide_eq_true hm
  have hn := of_decide_eq_true hn
  rw [List.all_eq_true] at ce r1 r2 sp nn
  have NN : ∀ t ∈ mx m n O, ∀ s ∈ Sof R, 0 ≤ mxZ t ⬝ᵥ site s := fun t ht s hs => by
    rw [mv_eq]; exact of_decide_eq_true (allS_spec (nn t ht) s hs)
  refine ⟨by omega, by omega, fun s hs => ?_, fun x h1 h2 => ?_, fun z h1 h2 => ?_, fun c hc => ?_, fun a h1 h2 => ?_, fun b h1 h2 => ?_,
    fun c hc => threeB_spec (r1 c (List.mem_toFinset.1 hc)), fun c hc => threeB_spec (r2 c (List.mem_toFinset.1 hc)), fun s hs => sp s hs,
    fun c hc s hs => ?_, fun f hf s hs => ?_⟩
  · have := allS_spec bx s hs
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  · exact anyR_spec (allR_spec cl x h1 (by push_cast; omega))
  · exact anyR_spec (allR_spec rw' z h1 (by push_cast; omega))
  · have := ce c (List.mem_toFinset.1 hc)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.1.1.1, this.1.1.2, this.1.2, this.2⟩
  · have := allR_spec cA a h1 (by omega)
    simp only [List.any_eq_true, beq_iff_eq] at this
    obtain ⟨c, hc, rfl⟩ := this
    exact ⟨c.2, List.mem_toFinset.2 hc⟩
  · have := allR_spec cB b h1 (by omega)
    simp only [List.any_eq_true, beq_iff_eq] at this
    obtain ⟨c, hc, rfl⟩ := this
    exact ⟨c.1, List.mem_toFinset.2 hc⟩
  · obtain ⟨t, ht, e⟩ := ord_mx (m := m) (n := n) (List.mem_toFinset.1 hc)
    rw [e]; exact NN t ht s hs
  · obtain ⟨t, ht, e⟩ := spec_mx hf O
    rw [e]; exact NN t ht s hs

/-! ### The check of the further forms -/
def toZ (f : F5) : Z5 := ![f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2]
def dt (f p : F5) : ℤ := f.1 * p.1 + f.2.1 * p.2.1 + f.2.2.1 * p.2.2.1 + f.2.2.2.1 * p.2.2.2.1 + f.2.2.2.2 * p.2.2.2.2
def pv (m n : ℕ) (p : ℤ × ℤ) : F5 :=
  if 0 ≤ p.1 then (1, p.1, p.1 * p.1, p.2, p.2 * p.2) else if p.2 = 0 then (0, -1, 1, 0, 0) else if p.2 = 1 then (0, 1, 2 * m + 1, 0, 0)
  else if p.2 = 2 then (0, 0, 0, -1, 1) else (0, 0, 0, 1, 2 * n + 1)
def pin (R : Rows) (p : ℤ × ℤ) : Bool := decide (p.1 < 0) || memB R p.1 p.2
def d3 (a b c d e f g h i : ℤ) : ℤ := a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
/-- the determinant of the entries 0, 1, 3, 4 of four vectors -/
def det4 (p q r s : F5) : ℤ :=
  p.1 * d3 q.2.1 q.2.2.2.1 q.2.2.2.2 r.2.1 r.2.2.2.1 r.2.2.2.2 s.2.1 s.2.2.2.1 s.2.2.2.2 -
  q.1 * d3 p.2.1 p.2.2.2.1 p.2.2.2.2 r.2.1 r.2.2.2.1 r.2.2.2.2 s.2.1 s.2.2.2.1 s.2.2.2.2 +
  r.1 * d3 p.2.1 p.2.2.2.1 p.2.2.2.2 q.2.1 q.2.2.2.1 q.2.2.2.2 s.2.1 s.2.2.2.1 s.2.2.2.2 -
  s.1 * d3 p.2.1 p.2.2.2.1 p.2.2.2.2 q.2.1 q.2.2.2.1 q.2.2.2.2 r.2.1 r.2.2.2.1 r.2.2.2.2

def okF (m n : ℕ) (R : Rows) (c : Cert) : Bool :=
  decide (0 < c.1.2.2.1) && decide (0 < c.1.2.2.2.2) &&
  decide (0 ≤ dt c.1 (pv m n (-1, 0))) && decide (0 ≤ dt c.1 (pv m n (-1, 1))) && decide (0 ≤ dt c.1 (pv m n (-1, 2))) &&
  decide (0 ≤ dt c.1 (pv m n (-1, 3))) &&
  (pin R c.2.1 && pin R c.2.2.1 && pin R c.2.2.2.1 && pin R c.2.2.2.2) &&
  (dt c.1 (pv m n c.2.1) == 0 && dt c.1 (pv m n c.2.2.1) == 0 && dt c.1 (pv m n c.2.2.2.1) == 0 && dt c.1 (pv m n c.2.2.2.2) == 0) &&
  det4 (pv m n c.2.1) (pv m n c.2.2.1) (pv m n c.2.2.2.1) (pv m n c.2.2.2.2) != 0 &&
  allS R fun x z => decide (0 ≤ c.1.1 + x * (c.1.2.1 + x * c.1.2.2.1) + z * (c.1.2.2.2.1 + z * c.1.2.2.2.2))

theorem dt_eq (f p : F5) : toZ f ⬝ᵥ toZ p = dt f p := by simp [dotProduct, Fin.sum_univ_five, toZ, dt]
theorem dtR (y : Fin 5 → ℝ) (p : F5) :
    y ⬝ᵥ toR (toZ p) = y 0 * p.1 + y 1 * p.2.1 + y 2 * p.2.2.1 + y 3 * p.2.2.2.1 + y 4 * p.2.2.2.2 := by
  simp [dotProduct, Fin.sum_univ_five, toZ, toR]

theorem pv_mem {m n : ℕ} {R : Rows} {p : ℤ × ℤ} (h : pin R p = true) : toZ (pv m n p) ∈ pts m n (Sof R) := by
  unfold pv
  split_ifs with h0 h1 h2 h3
  · refine Or.inl ⟨p, ?_, ?_⟩
    · simp only [pin, Bool.or_eq_true, decide_eq_true_eq] at h
      exact h.resolve_left (by omega)
    · simp only [site, toZ, sq]
  · exact mUm
  · exact mUp
  · exact mVm
  · exact mVp

theorem cramer (p q r s : F5) (h : det4 p q r s ≠ 0) (a b c d : ℝ)
    (e1 : a * p.1 + b * p.2.1 + c * p.2.2.2.1 + d * p.2.2.2.2 = 0) (e2 : a * q.1 + b * q.2.1 + c * q.2.2.2.1 + d * q.2.2.2.2 = 0)
    (e3 : a * r.1 + b * r.2.1 + c * r.2.2.2.1 + d * r.2.2.2.2 = 0) (e4 : a * s.1 + b * s.2.1 + c * s.2.2.2.1 + d * s.2.2.2.2 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  obtain ⟨p0, p1, p2, p3, p4⟩ := p
  obtain ⟨q0, q1, q2, q3, q4⟩ := q
  obtain ⟨r0, r1, r2, r3, r4⟩ := r
  obtain ⟨s0, s1, s2, s3, s4⟩ := s
  dsimp only at e1 e2 e3 e4
  let M : Matrix (Fin 4) (Fin 4) ℤ := !![p0, p1, p3, p4; q0, q1, q3, q4; r0, r1, r3, r4; s0, s1, s3, s4]
  have hM : M.det = det4 (p0, p1, p2, p3, p4) (q0, q1, q2, q3, q4) (r0, r1, r2, r3, r4) (s0, s1, s2, s3, s4) := by
    simp [M, Matrix.det_succ_column_zero, Fin.sum_univ_succ, det4, d3, Fin.succAbove]; ring
  have hR : (M.map (Int.castRingHom ℝ)).det ≠ 0 := by
    have : (M.map (Int.castRingHom ℝ)).det = ((M.det : ℤ) : ℝ) := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
    rw [this, hM]; exact_mod_cast h
  have := Matrix.eq_zero_of_mulVec_eq_zero hR (v := ![a, b, c, d]) (by
    funext i
    fin_cases i <;> simp [M, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> linarith)
  exact ⟨congrFun this 0, congrFun this 1, congrFun this 2, congrFun this 3⟩

/-- what the check says about one further form -/
def Fine (m n : ℕ) (R : Rows) (f : F5) : Prop :=
  0 < f.2.2.1 ∧ 0 < f.2.2.2.2 ∧ (∀ x ∈ pts m n (Sof R), 0 ≤ toZ f ⬝ᵥ x) ∧ (∃ x ∈ pts m n (Sof R), 0 < toZ f ⬝ᵥ x) ∧
    ∀ y : Fin 5 → ℝ, (∀ x ∈ pts m n (Sof R), toZ f ⬝ᵥ x = 0 → y ⬝ᵥ toR x = 0) → ∃ t : ℝ, y = t • toR (toZ f)

theorem okF_spec {m n : ℕ} {R : Rows} {c : Cert} (h : okF m n R c = true) : Fine m n R c.1 := by
  obtain ⟨f, p, q, r, s⟩ := c
  simp only [okF, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h2, h4⟩, a1⟩, a2⟩, a3⟩, a4⟩, ⟨⟨m1, m2⟩, m3⟩, m4⟩, ⟨⟨z1, z2⟩, z3⟩, z4⟩, hd⟩, nn⟩ := h
  have b1 : 0 ≤ toZ f ⬝ᵥ Um := by
    rw [← dt_eq, show toZ (pv m n (-1, 0)) = Um by simp [pv, toZ, Um]] at a1; exact a1
  have b2 : 0 ≤ toZ f ⬝ᵥ Up m := by
    rw [← dt_eq, show toZ (pv m n (-1, 1)) = Up m by simp [pv, toZ, Up]] at a2; exact a2
  have b3 : 0 ≤ toZ f ⬝ᵥ Vm := by
    rw [← dt_eq, show toZ (pv m n (-1, 2)) = Vm by simp [pv, toZ, Vm]] at a3; exact a3
  have b4 : 0 ≤ toZ f ⬝ᵥ Vp n := by
    rw [← dt_eq, show toZ (pv m n (-1, 3)) = Vp n by simp [pv, toZ, Vp]] at a4; exact a4
  refine ⟨h2, h4, pts_all (fun t ht => ?_) b1 b2 b3 b4, ?_, fun y hy => ?_⟩
  · have := of_decide_eq_true (allS_spec nn t ht)
    have e : toZ f ⬝ᵥ site t = f.1 + t.1 * (f.2.1 + t.1 * f.2.2.1) + t.2 * (f.2.2.2.1 + t.2 * f.2.2.2.2) := by
      simp [dotProduct, Fin.sum_univ_five, toZ, site]; ring
    rw [e]; exact this
  · change ∃ x ∈ pts m n (Sof R), 0 < toZ f ⬝ᵥ x
    by_contra hc
    push Not at hc
    have c1 := hc _ mUm
    have c2 := hc _ mUp
    have e : toZ f ⬝ᵥ Um + toZ f ⬝ᵥ Up m = f.2.2.1 * (2 * m + 2) := by
      simp [dotProduct, Fin.sum_univ_five, toZ, Um, Up]; ring
    have : 0 < f.2.2.1 * (2 * (m : ℤ) + 2) := by positivity
    omega
  · have Y : ∀ u : ℤ × ℤ, pin R u = true → dt f (pv m n u) = 0 → y ⬝ᵥ toR (toZ (pv m n u)) = 0 := fun u hu hz =>
      hy _ (pv_mem hu) ((dt_eq f _).trans hz)
    have h2' : (f.2.2.1 : ℝ) ≠ 0 := by exact_mod_cast h2.ne'
    have K : ∀ u : ℤ × ℤ, pin R u = true → dt f (pv m n u) = 0 →
        (y 0 - y 2 / f.2.2.1 * f.1) * (pv m n u).1 + (y 1 - y 2 / f.2.2.1 * f.2.1) * (pv m n u).2.1 +
          (y 3 - y 2 / f.2.2.1 * f.2.2.2.1) * (pv m n u).2.2.2.1 + (y 4 - y 2 / f.2.2.1 * f.2.2.2.2) * (pv m n u).2.2.2.2 = 0 := by
      intro u hu hz
      have k1 := Y u hu hz
      rw [dtR] at k1
      have k2 : (f.1 * (pv m n u).1 + f.2.1 * (pv m n u).2.1 + f.2.2.1 * (pv m n u).2.2.1 + f.2.2.2.1 * (pv m n u).2.2.2.1 +
        f.2.2.2.2 * (pv m n u).2.2.2.2 : ℝ) = 0 := by unfold dt at hz; exact_mod_cast hz
      have k3 : y 2 / f.2.2.1 * f.2.2.1 = y 2 := div_mul_cancel₀ _ h2'
      linear_combination k1 - y 2 / f.2.2.1 * k2 + ((pv m n u).2.2.1 : ℝ) * k3
    obtain ⟨w0, w1, w3, w4⟩ := cramer _ _ _ _ hd _ _ _ _ (K p m1 z1) (K q m2 z2) (K r m3 z3) (K s m4 z4)
    refine ⟨y 2 / f.2.2.1, ?_⟩
    funext i
    fin_cases i <;> simp [toR, toZ]
    · linarith
    · linarith
    · field_simp
    · linarith
    · linarith

/-! ### The check that no two forms are proportional -/
def npF (f g : F5) : Bool :=
  f.2.1 * g.2.2.1 != f.2.2.1 * g.2.1 || f.2.2.2.1 * g.2.2.2.2 != f.2.2.2.2 * g.2.2.2.1 || f.2.2.1 * g.2.2.2.2 != f.2.2.2.2 * g.2.2.1 ||
    f.1 * g.2.2.1 != f.2.2.1 * g.1
def mxF (t : F5) : F5 :=
  (t.2.2.1 * t.1 ^ 2 + t.2.2.2.1 * t.2.1 ^ 2 - t.2.2.2.2, -(4 * t.2.2.1 * t.1), 4 * t.2.2.1, -(4 * t.2.2.2.1 * t.2.1), 4 * t.2.2.2.1)
def pwB : List F5 → Bool
  | [] => true
  | f :: l => l.all (npF f) && pwB l
def npB (m n : ℕ) (O : List (ℤ × ℤ)) (L : List Cert) : Bool :=
  decide O.Nodup && pwB (L.map Prod.fst) && ((mx m n O).map mxF).all fun g => (L.map Prod.fst).all (npF g)

theorem npF_spec {f g : F5} (h : npF f g = true) : ¬ ∀ i j : Fin 5, toZ f i * toZ g j = toZ f j * toZ g i := by
  intro E
  simp only [npF, Bool.or_eq_true, bne_iff_ne] at h
  rcases h with ((h | h) | h) | h
  · exact h (E 1 2)
  · exact h (E 3 4)
  · exact h (E 2 4)
  · exact h (E 0 2)

theorem pwB_spec : ∀ {l : List F5}, pwB l = true → l.Pairwise fun f g => npF f g = true
  | [], _ => List.Pairwise.nil
  | f :: l, h => by
    simp only [pwB, Bool.and_eq_true, List.all_eq_true] at h
    exact List.Pairwise.cons h.1 (pwB_spec h.2)

/-- a further form is not proportional to a selected form -/
theorem np_sel {m n : ℕ} {O : List (ℤ × ℤ)} {L : List Cert} (h : npB m n O L = true) {f : F5} (hf : f ∈ L.map Prod.fst) (h2 : 0 < f.2.2.1)
    (h4 : 0 < f.2.2.2.2) {g : Z5} (hg : g ∈ sel m n O.toFinset) : ¬ ∀ i j : Fin 5, g i * toZ f j = g j * toZ f i := by
  simp only [npB, Bool.and_eq_true, List.all_eq_true] at h
  have M : ∀ t ∈ mx m n O, g = mxZ t → ¬ ∀ i j : Fin 5, g i * toZ f j = g j * toZ f i := fun t ht e => by
    have := npF_spec (h.2 (mxF t) (List.mem_map_of_mem ht) f hf)
    rw [e]; exact this
  rcases kinds hg with rfl | ⟨s, -, -, rfl⟩ | ⟨s, -, -, rfl⟩ | ⟨c, hc, rfl⟩ | hs
  · intro E
    have := E 0 2
    simp [ht, toZ] at this; omega
  · intro E
    have := E 2 4
    simp [Hf, toZ] at this; omega
  · intro E
    have := E 2 4
    simp [Kf, toZ] at this; omega
  · obtain ⟨t, ht, e⟩ := ord_mx (m := m) (n := n) (List.mem_toFinset.1 hc)
    exact M t ht e
  · obtain ⟨t, ht, e⟩ := spec_mx hs O
    exact M t ht e

theorem cross_symm {f g : Z5} (E : ∀ i j : Fin 5, g i * f j = g j * f i) : ∀ i j : Fin 5, f i * g j = f j * g i := fun i j => by
  linarith [E i j]

theorem pw_all : ∀ {l : List Z5}, (l.Pairwise fun f g => ¬ ∀ i j : Fin 5, f i * g j = f j * g i) →
    ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ¬ ∀ i j : Fin 5, a i * b j = a j * b i
  | [], _ => by simp
  | c :: l, h => by
    rw [List.pairwise_cons] at h
    intro a ha b hb hne E
    rcases List.mem_cons.1 ha with ea | ha' <;> rcases List.mem_cons.1 hb with eb | hb'
    · exact hne (ea.trans eb.symm)
    · exact h.1 b hb' (ea ▸ E)
    · exact h.1 a ha' (cross_symm (eb ▸ E))
    · exact pw_all h.2 a ha' b hb' hne E

/-- THE FINITE CHECK. If the lists pass the three Boolean checks, each number from `m + n + 10 + |O|` to that number plus `|L|` occurs.

Hand proof. The admissible set is the set of listed sites; `admB` tests each clause of `Adm`. `H` is the set of the selected forms (`B0_adm`)
with the first `j` further forms. A further form `f` has `f2 > 0`, so its values on `U-` and `U+` have the sum `(2m+2) f2 > 0` and one is
positive. Rank: if `y` vanishes on four listed zeros of `f`, then `y - (y2/f2) f` does too and has entry 2 equal to zero, and the determinant
of the other four entries of the zeros is not 0. No two forms of `H` are proportional: `B0_adm` for two selected forms, the cross products for the
other pairs. So the number of forms is the sum of the two numbers. -/
theorem has_of (m n : ℕ) (O : List (ℤ × ℤ)) (R : Rows) (L : List Cert) (h1 : admB m n O R = true) (h2 : L.all (okF m n R) = true)
    (h3 : npB m n O L = true) (j : ℕ) (hj : j ≤ L.length) : Has (m + n + 10 + O.length + j) := by
  have hA := admB_spec h1
  have hc := selF_card hA
  rw [List.all_eq_true] at h2
  have h3' := h3
  simp only [npB, Bool.and_eq_true, decide_eq_true_eq] at h3'
  have PW := pwB_spec h3'.1.2
  let T : List F5 := (L.map Prod.fst).take j
  have hT : ∀ f ∈ T, f ∈ L.map Prod.fst := fun f hf => List.mem_of_mem_take hf
  have PT : T.Pairwise fun f g => npF f g = true := PW.sublist (List.take_sublist _ _)
  have ok : ∀ f ∈ T, Fine m n R f := fun f hf => by
    obtain ⟨c, hcL, rfl⟩ := List.mem_map.1 (hT f hf)
    exact okF_spec (h2 c hcL)
  have np : ∀ f ∈ T, ∀ g ∈ sel m n O.toFinset, ¬ ∀ i j : Fin 5, g i * toZ f j = g j * toZ f i := fun f hf g hg =>
    np_sel h3 (hT f hf) (ok f hf).1 (ok f hf).2.1 hg
  have PZ : (T.map toZ).Pairwise fun f g => ¬ ∀ i j : Fin 5, f i * g j = f j * g i :=
    List.pairwise_map.2 (PT.imp fun h => npF_spec h)
  have ND : (T.map toZ).Nodup := PZ.imp fun h e => h (by subst e; intro i j; ring)
  let H : Finset Z5 := selF m n O.toFinset ∪ (T.map toZ).toFinset
  have hH : ∀ f, f ∈ H → f ∈ sel m n O.toFinset ∨ ∃ t ∈ T, f = toZ t := fun f hf => by
    rcases Finset.mem_union.1 hf with h | h
    · exact Or.inl (mem_selF.1 h)
    · obtain ⟨t, ht, e⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
      exact Or.inr ⟨t, ht, e.symm⟩
  have hS : sel m n O.toFinset ⊆ (H : Set Z5) := fun f hf => Finset.mem_coe.2 (Finset.mem_union_left _ (mem_selF.2 hf))
  refine ⟨m, n, O.toFinset, Sof R, H, hA, ⟨fun f hf => hS hf, fun f hf => ?_, fun f hf => ?_, fun f hf => ?_, fun f hf g hg c e => ?_,
    sel_span hA hS⟩, ?_⟩
  · rcases hH f hf with h | ⟨t, ht, rfl⟩
    · exact sel_nonneg hA h
    · exact (ok t ht).2.2.1
  · rcases hH f hf with h | ⟨t, ht, rfl⟩
    · exact sel_pos hA h
    · exact (ok t ht).2.2.2.1
  · rcases hH f hf with h | ⟨t, ht, rfl⟩
    · exact sel_rank hA h
    · exact (ok t ht).2.2.2.2
  · have E := cross e
    rcases hH f hf with h | ⟨t, ht, rfl⟩ <;> rcases hH g hg with h' | ⟨t', ht', rfl⟩
    · exact sel_indep hA h h' E
    · exact absurd (cross_symm E) (np t' ht' f h)
    · exact absurd E (np t ht g h')
    · by_contra hne
      exact pw_all PZ _ (List.mem_map_of_mem ht') _ (List.mem_map_of_mem ht) hne E
  · have dj : Disjoint (selF m n O.toFinset) (T.map toZ).toFinset := by
      rw [Finset.disjoint_left]
      intro f hf hf'
      obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hf')
      exact np t ht _ (mem_selF.1 hf) fun i j => by ring
    rw [Finset.card_union_of_disjoint dj, List.toFinset_card_of_nodup ND, List.length_map, List.length_take, List.length_map,
      min_eq_left hj]
    rw [List.toFinset_card_of_nodup h3'.1.1] at hc
    omega

end RatPU
