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

This is the short proof of Proposition 11.2.

For K = Q take no column in Y and no cap. All conditions hold, and N_1 is free. Now let K be larger than Q.

1. The generator. Choose a primitive element θ of K. Add an integer, so that θ > 2. Choose a polynomial G = g_0 + g_1 t + ... that is not 0, has integer coefficients and is 0 at θ. Choose a positive integer m so large that the interval from n_0 / m to (n_0 + 1) / m contains no other root of G. Here n_0 is the integer part of m θ. This is possible, because G has finitely many roots.

2. Names. Start with θ and the integers, and form a finite list of names by sums, differences and H(p) = p^2 / 2 for p > 2. Before H(p), form -p = 0 - p. Each name s keeps the polynomial pi_s(t) that we get if t replaces θ. The list contains m θ and σ = g_1 θ + g_2 θ^2 + ... = -g_0, with the polynomials m t and G(t) - g_0. This is possible: u v = H(u + v) - H(u) - H(v) for u, v > 2 gives the powers of θ, and sums and differences give the rest.

3. Five translates. For each name s take the five columns s + k, k = 0, ..., 4. Under the hypotheses of (A4), a column x is good with the value x' if alpha_x = (x', x'^2). We choose caps such that s + k is good with the value pi_s(t) + k, where t is the value of θ.
 (a) s = u + v or s = u - v. Let x = s + k. Choose i in {0, ..., 4} with a = u + i ≠ x. For l in {0, ..., 4} let the pair (y, b) be (i + l - k, v + l) for the sum and (v + l, k + l - i) for the difference. Then x + y = a + b. The four columns x, y, a, b are different if y is not x, not a and not 2a - x. This excludes at most three l. Take the chord caps for {x, y} and {a, b} for two of the other l. In both cases a' + b' - y' is equal to pi_s(t) + k. The two chords through the point of x have different directions, because the two partners y are different. By Lemma 11.1 (c) the column x is good with this value.
 (b) s = θ or s = H(p). If s is an integer, s + k is good with the value s + k. If not, take the three caps of Lemma 11.1 (b) for three integers j < s. They give a number s' such that s and s + 1 are good with the values s' and s' + 1. For k = 2, 3, 4 use the rule (a) for s = s + 0 with i = 0. This uses only s and integers. For s = H(p) take also the square cap for p.

4. The placement. The region w <= 0 of each cap is bounded. Choose integer centre rows so that the vertical projections of these regions are disjoint and lie in (0, M_1). The rims of the caps show that the needed rows lie in these projections. Translate all columns by one integer, so that all columns and all horizontal projections lie in (0, N_1). Here N_1 can be as large as we want. Fill in the integer columns and add the two margins. The columns that are not integers form Y.
 (A1) holds, because outside the projections the caps are positive. (A2) holds, because each hole contains the named cell and different caps have disjoint vertical projections. (A3) holds, because chord caps and square caps are rigid. The names are in K, and one column of Y is an integer translate of θ. So Q(Y) = K.

5. Condition (A4). Undo the translation, and let t be the value of θ. By induction on the names, s + k is good with the value pi_s(t) + k. For sums and differences this is 3 (a). For s = H(p) the names p and -p give the values 1 + pi_p(t) and 1 - pi_p(t) at the columns p + 1 and 1 - p. By Lemma 11.1 (d) the value of s is pi_p(t)^2 / 2.
 The column σ is the integer -g_0, so its value is -g_0. This gives G(t) - g_0 = -g_0, and G(t) = 0.
 The number θ is not rational, so n_0 < m θ < n_0 + 1. The points of the columns n_0, m θ, n_0 + 1 have the orientation of three increasing integer columns. The determinant of the points (n_0, n_0^2), (m t, m^2 t^2), (n_0 + 1, (n_0 + 1)^2) is (m t - n_0)(n_0 + 1 - m t), so this product is positive. So t lies between n_0 / m and (n_0 + 1) / m, and t = θ by the choice of m. Hence each column s + k has the value pi_s(θ) + k = s + k, and (A4) holds.

## Fidelity statement

The printed statement (Proposition 11.2):

Let $K$ be a real number field. There are arithmetic systems with $\mathbb Q(Y)=K$ in which $N_1$ is as large as we want.

The Lean statement and all differences:

- `prop_system_short` has the statement of `UniquePolytopes.prop_system`, word for word. The last line of this file checks this.
- A real number field is a subfield `K` of the real numbers of finite degree over the rational numbers.
- "In which N_1 is as large as we want" says that for each `N0` there is a system with `N1 >= N0`.
- `System N1 M1 Y C₁` is Definition 10.1 with its four conditions. (A2) is split into three lines: no hole is empty, the holes are disjoint, and no rim cell lies in a hole.
- `IntermediateField.adjoin ℚ Y = K` is Q(Y) = K.
- AI reader verdict: SAME.

## Results used

Facts from other parts of the library: the chord caps and the square caps with their holes, rims and rigidity, Lemma 11.1 (stated for a finite list of caps and a finite set of columns), and the bounds for the regions w <= 0 of finitely many caps.
-/

namespace ShortProofs.FieldSystem

open Polynomial PT4.PapSys
open PT4.Fld (pt Ell OK sqc aff sh sh_pt sh_inj list_bound far_row far_col)

variable {K : IntermediateField ℚ ℝ} {θ u v : ℝ} {f g : ℝ → ℝ}

private theorem together (hu : D1 K θ u f) (hv : D1 K θ v g) :
    ∃ S B, PT4.PapSys.Inv K θ S B ∧ u ∈ B ∧ Ev θ S B u f ∧ v ∈ B ∧ Ev θ S B v g := by
  obtain ⟨-, S, B, I, b, e⟩ := hu
  obtain ⟨-, T, D, J, d, e'⟩ := hv
  exact ⟨S ++ T, B ∪ D, I.union J, .inl b,
    e.mono (List.subset_append_left _ _) Set.subset_union_left, .inr d,
    e'.mono (List.subset_append_right _ _) Set.subset_union_right⟩

private theorem withInts {S : List Ell} {B : Set ℝ} (I : PT4.PapSys.Inv K θ S B) (i j : ℤ) :
    PT4.PapSys.Inv K θ S (B ∪ {(i : ℝ), (j : ℝ)}) := by
  have J : PT4.PapSys.Inv K θ (S ++ []) (B ∪ {(i : ℝ), (j : ℝ)}) := by
    refine I.extend (by simp) (by simp) ?_
    rintro x (rfl | hx)
    · exact ⟨intCast_mem K i, _, rfl, Ev.int _ i (.inr (.inl rfl))⟩
    · obtain rfl := hx
      exact ⟨intCast_mem K j, _, rfl, Ev.int _ j (.inr (.inr rfl))⟩
  simpa only [List.append_nil] using J

-- The name u with the function f, together with its five translates.
private def Five (K : IntermediateField ℚ ℝ) (θ u : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ k : ℕ, k ≤ 4 → D1 K θ (u + k) (fun t => f t + k)

private theorem Five.zero (h : Five K θ u f) : D1 K θ u f :=
  (h 0 (by omega)).congr (by simp) (fun t => by simp)

private theorem Five.congr {u' : ℝ} {f' : ℝ → ℝ} (h : Five K θ u f) (hu : u = u')
    (hf : ∀ t, f t = f' t) : Five K θ u' f' := by
  obtain rfl : f = f' := funext hf
  subst hu
  exact h

private theorem Five.int (i : ℤ) : Five K θ i (fun _ => i) := fun k _ =>
  (D1.int (i + k)).congr (by push_cast; ring) (fun t => by push_cast; ring)

-- Three excluded values leave at least two of the five offsets.
private theorem twoOffsets (y p q r : ℝ) : ∃ i j : ℕ, i ≤ 4 ∧ j ≤ 4 ∧ i ≠ j ∧
    (y + i ≠ p ∧ y + i ≠ q ∧ y + i ≠ r) ∧ (y + j ≠ p ∧ y + j ≠ q ∧ y + j ≠ r) := by
  classical
  let bad := (Finset.range 5).filter (fun l : ℕ => y + l ∈ ({p, q, r} : Finset ℝ))
  have hb : bad.card ≤ 3 := by
    refine (Finset.card_le_card_of_injOn (fun l : ℕ => y + (l : ℝ))
      (t := ({p, q, r} : Finset ℝ)) ?_ ?_).trans Finset.card_le_three
    · intro l hl
      exact (Finset.mem_filter.mp hl).2
    · intro c _ d _ h
      exact_mod_cast add_left_cancel h
  have hg : 1 < (Finset.range 5 \ bad).card := by
    have h := Finset.le_card_sdiff bad (Finset.range 5)
    rw [Finset.card_range] at h
    omega
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hg
  have ok : ∀ l ∈ Finset.range 5 \ bad, l ≤ 4 ∧ y + l ≠ p ∧ y + l ≠ q ∧ y + l ≠ r := by
    intro l hl
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hl
    have h3 : ¬ (y + l ∈ ({p, q, r} : Finset ℝ)) := fun h => h2 (Finset.mem_filter.mpr ⟨h1, h⟩)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h3
    exact ⟨by have := Finset.mem_range.mp h1; omega, h3⟩
  exact ⟨i, j, (ok i hi).1, (ok j hj).1, hij, (ok i hi).2, (ok j hj).2⟩

-- The two chord caps for {x, y}, {a, b} with b = x + y - a, for two of the offsets of y.
private theorem viaTwo {x a y : ℝ} {φ ψ η : ℝ → ℝ} (ha : D1 K θ a ψ) (hne : a ≠ x)
    (hy : ∀ l : ℕ, l ≤ 4 → D1 K θ (y + l) (fun t => η t + l))
    (hb : ∀ l : ℕ, l ≤ 4 → D1 K θ (x + (y + l) - a) (fun t => φ t + (η t + l) - ψ t)) :
    D1 K θ x φ := by
  obtain ⟨i, j, hi, hj, hij, ⟨p1, p2, p3⟩, q1, q2, q3⟩ := twoOffsets y x a (2 * a - x)
  refine D1.chord (hy i hi) ha (hb i hi) (hy j hj) ha (hb j hj) (by ring) (by ring)
    p1.symm (fun e => p3 (by linarith)) hne.symm (fun e => p2 (by linarith))
    q1.symm (fun e => q3 (by linarith)) hne.symm (fun e => q2 (by linarith))
    (fun e => hij (by exact_mod_cast add_left_cancel e)) (fun t => by ring) (fun t => by ring)

-- The translate a = u + i of the first name that differs from the wanted column.
private theorem firstOther (u x : ℝ) : ∃ i : ℕ, i ≤ 4 ∧ u + i ≠ x := by
  by_cases h : u + (0 : ℕ) = x
  · exact ⟨1, by omega, fun e => by
      have : ((0 : ℕ) : ℝ) = (1 : ℕ) := add_left_cancel (h.trans e.symm)
      simp at this⟩
  · exact ⟨0, by omega, h⟩

private theorem Five.add (hu : Five K θ u f) (hv : Five K θ v g) :
    Five K θ (u + v) (fun t => f t + g t) := by
  intro k _
  obtain ⟨i, hi, hne⟩ := firstOther u (u + v + k)
  refine viaTwo (y := i - k) (η := fun _ => i - k) (hu i hi) hne (fun l _ => ?_) (fun l hl => ?_)
  · exact (D1.int ((i : ℤ) - k + l)).congr (by push_cast; ring) (fun t => by push_cast; ring)
  · exact (hv l hl).congr (by ring) (fun t => by ring)

private theorem Five.sub (hu : Five K θ u f) (hv : Five K θ v g) :
    Five K θ (u - v) (fun t => f t - g t) := by
  intro k _
  obtain ⟨i, hi, hne⟩ := firstOther u (u - v + k)
  refine viaTwo (y := v) (η := g) (hu i hi) hne hv (fun l _ => ?_)
  exact (D1.int ((k : ℤ) + l - i)).congr (by push_cast; ring) (fun t => by push_cast; ring)

-- The columns s and s + 1 give s + 2, s + 3, s + 4 by the addition rule for s = s + 0 with i = 0.
private theorem Five.ofPair (h0 : D1 K θ u f) (h1 : D1 K θ (u + 1) (fun t => f t + 1)) :
    Five K θ u f := by
  intro k _
  by_cases k0 : k = 0
  · subst k0
    exact h0.congr (by simp) (fun t => by simp)
  by_cases k1 : k = 1
  · subst k1
    exact h1.congr (by simp) (fun t => by simp)
  have kp : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero k0
  refine viaTwo (y := -k) (η := fun _ => -k) h0 (by linarith) (fun l _ => ?_) (fun l _ => ?_)
  · exact (D1.int (-(k : ℤ) + l)).congr (by push_cast; ring) (fun t => by push_cast; ring)
  · exact (D1.int (l : ℤ)).congr (by push_cast; ring) (fun t => by push_cast; ring)

private theorem Five.base (hθ : θ ∈ K) : Five K θ θ (fun t => t) := by
  refine Five.ofPair (D1.base hθ) ⟨rfl, [], {θ, θ + 1}, ⟨by simp, by simp, fun x hx => ?_⟩,
    by simp, fun A a t _ _ h => h⟩
  rcases hx with rfl | hx
  · exact ⟨hθ, id, rfl, fun A a t _ h _ => h⟩
  · obtain rfl := hx
    exact ⟨add_mem hθ (one_mem K), fun t => t + 1, rfl, fun A a t _ _ h => h⟩

private theorem Five.neg (hv : Five K θ v g) : Five K θ (-v) (fun t => -g t) :=
  ((Five.int 0).sub hv).congr (by simp) (fun t => by simp)

-- The square cap for u > 2, and the three caps for u²/2 when this number is not an integer.
-- The columns u²/2 and u²/2 + 1 get their values at the same time.
private theorem squarePair (hu : Five K θ u f) (hu2 : 2 < u) :
    D1 K θ (u ^ 2 / 2) (fun t => f t ^ 2 / 2) ∧
    D1 K θ (u ^ 2 / 2 + 1) (fun t => f t ^ 2 / 2 + 1) := by
  have hf : f θ = u := hu.zero.1
  have plus : D1 K θ (u + 1) (fun t => f t + 1) := by
    simpa using hu 1 (by omega)
  have minus : D1 K θ (-u + 1) (fun t => -f t + 1) := by
    simpa using hu.neg 1 (by omega)
  obtain ⟨S, B, I, bp, ep, bm, em⟩ := together plus minus
  have uk : u ∈ K := by simpa using sub_mem (I.2.2 _ bp).1 (one_mem K)
  have rk : u ^ 2 / 2 ∈ K := div_mem (pow_mem uk 2) (by exact_mod_cast intCast_mem K 2)
  obtain ⟨T, D, fd, ok, r0, r1, cover, pair⟩ := newpt rk
  have pos : 0 < u * (u ^ 2 - 4) := mul_pos (by linarith) (by nlinarith)
  obtain ⟨n, hn⟩ := PT4.Fld.exists_far (sqc u) (by simp only [sqc]; positivity)
    (by simp [sqc])
  let E : Set ℝ := B ∪ {(-1 : ℝ), (n : ℝ)}
  have J : PT4.PapSys.Inv K θ S E := by simpa only [Int.cast_neg, Int.cast_one] using withInts I (-1) n
  have rim : ({-1, u ^ 2 / 2 + 1, u + 1, -u + 1, (n : ℝ)} : Set ℝ) ⊆ E ∪ D := by
    rintro x (rfl | rfl | rfl | rfl | rfl)
    · exact .inl (.inr (.inl rfl))
    · exact .inr r1
    · exact .inl (.inl bp)
    · exact .inl (.inl bm)
    · exact .inl (.inr (.inr rfl))
  let L := sqc u :: T
  have vals : ∀ A a t, Hyp (S ++ L) (E ∪ D) A a → a θ = pt t →
      a (θ + 1) = pt (t + 1) →
      a (u ^ 2 / 2) = pt (f t ^ 2 / 2) ∧
      a (u ^ 2 / 2 + 1) = pt (f t ^ 2 / 2 + 1) := by
    intro A a t H ht ht'
    have Hs : Hyp S B A a := H.mono (List.subset_append_left _ _) (fun _ b => .inl (.inl b))
    have Hd : Hyp T D A a := H.mono (fun w hw => by simp [L, hw]) Set.subset_union_right
    obtain ⟨r, ar, ar1⟩ := pair A a Hd
    have m1 : (-1 : ℝ) ∈ A := H.1 (rim (by simp))
    have am := H.2.2.1 (-1) (by push_cast; exact m1)
    push_cast at am
    have ne : r + 1 ≠ -1 := by
      intro eq
      have bad := H.2.1.1 (Hd.1 r1) m1 (by rw [ar1, eq, am])
      nlinarith
    have incl : ({-1, u ^ 2 / 2 + 1, u + 1, -u + 1} : Set ℝ) ⊆ A := by
      intro x hx
      apply H.1
      apply rim
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      tauto
    have er := sqc_relW hu2 incl (H.2.2.2 (sqc u) (by simp [L])) am ar1
      (ep A a t Hs ht ht') (em A a t Hs ht ht') ne
    rw [← er]
    exact ⟨ar, ar1⟩
  have J' : PT4.PapSys.Inv K θ (S ++ L) (E ∪ D) := by
    refine J.extend fd ?_ ?_
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact PT4.Fld.sqc_ok hu2 hn rim
      · exact (ok w hw).mono Set.subset_union_right
    · intro x hx
      refine ⟨(cover x hx).1, ?_⟩
      rcases (cover x hx).2 with rfl | rfl | ⟨i, rfl⟩
      · exact ⟨fun t => f t ^ 2 / 2, by simp only [hf],
          fun A a t H h h' => (vals A a t H h h').1⟩
      · exact ⟨fun t => f t ^ 2 / 2 + 1, by simp only [hf],
          fun A a t H h h' => (vals A a t H h h').2⟩
      · exact ⟨_, rfl, Ev.int _ i (.inr hx)⟩
  exact ⟨⟨by simp only [hf], _, _, J', .inr r0, fun A a t H h h' => (vals A a t H h h').1⟩,
    ⟨by simp only [hf], _, _, J', .inr r1, fun A a t H h h' => (vals A a t H h h').2⟩⟩

private theorem Five.half (hu : Five K θ u f) (hu2 : 2 < u) :
    Five K θ (u ^ 2 / 2) (fun t => f t ^ 2 / 2) :=
  Five.ofPair (squarePair hu hu2).1 (squarePair hu hu2).2

-- u v = H(u + v) - H(u) - H(v) with H(p) = p²/2.
private theorem Five.mul (hu : Five K θ u f) (hv : Five K θ v g)
    (pu : 2 < u) (pv : 2 < v) : Five K θ (u * v) (fun t => f t * g t) :=
  ((((hu.add hv).half (by linarith)).sub (hu.half pu)).sub (hv.half pv)).congr
    (by ring) (fun t => by ring)

private theorem Five.nsmul (hu : Five K θ u f) (m : ℕ) :
    Five K θ (m * u) (fun t => m * f t) := by
  induction m with
  | zero => exact (Five.int 0).congr (by simp) (by simp)
  | succ m ih =>
    exact (ih.add hu).congr (by push_cast; ring) (fun t => by push_cast; ring)

private theorem Five.zsmul (hu : Five K θ u f) (c : ℤ) :
    Five K θ (c * u) (fun t => c * f t) := by
  rcases Int.eq_nat_or_neg c with ⟨m, rfl | rfl⟩
  · exact (hu.nsmul m).congr (by simp) (fun t => by simp)
  · exact (hu.nsmul m).neg.congr (by simp) (fun t => by simp)

private theorem positivePower (hθ : θ ∈ K) (pθ : 2 < θ) (i : ℕ) :
    Five K θ (θ ^ (i + 1)) (fun t => t ^ (i + 1)) ∧ 2 < θ ^ (i + 1) := by
  induction i with
  | zero =>
    exact ⟨(Five.base hθ).congr (by simp) (fun t => by simp), by simpa using pθ⟩
  | succ i ih =>
    refine ⟨(ih.1.mul (Five.base hθ) ih.2 pθ).congr ?_ ?_, ?_⟩
    · exact (pow_succ θ (i + 1)).symm
    · intro t
      exact (pow_succ t (i + 1)).symm
    · rw [pow_succ θ (i + 1)]
      nlinarith [ih.2, mul_pos (sub_pos.mpr ih.2) (sub_pos.mpr pθ)]

private theorem polynomialCol (hθ : θ ∈ K) (pθ : 2 < θ) (G : ℤ[X]) :
    Five K θ (aeval θ G - (G.coeff 0 : ℝ)) (fun t => aeval t G - (G.coeff 0 : ℝ)) := by
  induction G using Polynomial.induction_on' with
  | add p q hp hq =>
    exact (hp.add hq).congr (by simp only [map_add, coeff_add, Int.cast_add]; ring)
      (fun t => by simp only [map_add, coeff_add, Int.cast_add]; ring)
  | monomial n c =>
    cases n with
    | zero =>
      refine (Five.int 0).congr ?_ ?_ <;>
        simp only [aeval_monomial, coeff_monomial] <;> simp
    | succ i =>
      refine ((positivePower hθ pθ i).1.zsmul c).congr ?_ ?_ <;>
        simp only [aeval_monomial, coeff_monomial] <;> simp

-- One scale for the entire finite set, chosen before any caps are placed.
private theorem commonScale (θ : ℝ) (R : Finset ℝ) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ t ∈ R, t ≠ θ → 1 < (m : ℝ) * |t - θ| := by
  classical
  induction R using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, by simp⟩
  | insert b R _ ih =>
    obtain ⟨m, hm, sep⟩ := ih
    by_cases hb : b = θ
    · refine ⟨m, hm, ?_⟩
      intro t ht ne
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact (ne hb).elim
      · exact sep t ht ne
    have pos : 0 < |b - θ| := abs_pos.mpr (sub_ne_zero.mpr hb)
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / |b - θ|)
    have bk : 1 < (k : ℝ) * |b - θ| := (div_lt_iff₀ pos).mp hk
    refine ⟨m + k, by omega, ?_⟩
    intro t ht ne
    rw [Nat.cast_add, add_mul]
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact lt_of_lt_of_le bk (le_add_of_nonneg_left (by positivity))
    · exact lt_of_lt_of_le (sep t ht ne) (le_add_of_nonneg_right (by positivity))

-- For the two integer endpoints the third Vandermonde factor is one.
private theorem inUnit {S : List Ell} {B A : Set ℝ} {a : ℝ → ℝ × ℝ}
    (H : Hyp S B A a) {i : ℤ} {x y : ℝ} (hi : (i : ℝ) ∈ A)
    (hj : (i : ℝ) + 1 ∈ A) (hx : x ∈ A) (val : a x = pt y)
    (lo : (i : ℝ) ≤ x) (up : x < (i : ℝ) + 1) : |y - x| < 1 := by
  have left := H.2.2.1 i hi
  have right := H.2.2.1 (i + 1) (by push_cast; exact hj)
  push_cast at right
  rcases lo.lt_or_eq with lt | eq
  · have orient := H.2.1.2 _ hi _ hx _ hj lt up
    rw [left, val, right] at orient
    have det : PT4.PapLay.det3 (pt i) (pt y) (pt ((i : ℝ) + 1)) =
        (y - i) * ((i : ℝ) + 1 - y) := by
      simp only [PT4.PapLay.det3, pt]
      ring
    rw [det] at orient
    have yl : (i : ℝ) < y := by by_contra h; nlinarith
    have yu : y < (i : ℝ) + 1 := by by_contra h; nlinarith
    rw [abs_lt]
    constructor <;> linarith
  · rw [← eq, left] at val
    have e : (i : ℝ) = y := congrArg Prod.fst val
    rw [← eq, ← e]
    simp

private theorem fixedColumns (hθ : θ ∈ K) (pθ : 2 < θ)
    {G : ℤ[X]} (hn : G ≠ 0) (hz : aeval θ G = 0) :
    ∃ (S : List Ell) (B : Set ℝ), B.Finite ∧ (∀ w ∈ S, OK w B) ∧ B ⊆ (K : Set ℝ) ∧
      θ ∈ B ∧ ∀ A a, Hyp S B A a → ∀ x ∈ B, a x = pt x := by
  classical
  let R := (G.map (Int.castRingHom ℝ)).roots.toFinset
  obtain ⟨m, _, sep⟩ := commonScale θ R
  let i : ℤ := ⌊(m : ℝ) * θ⌋
  have scaled : D1 K θ (m * θ) (fun t => m * t) := ((Five.base hθ).nsmul m).zero
  have label : D1 K θ ((-(G.coeff 0) : ℤ) : ℝ)
      (fun t => aeval t G - (G.coeff 0 : ℝ)) :=
    (polynomialCol hθ pθ G).zero.congr (by simp [hz]) (fun _ => rfl)
  obtain ⟨S, B, I, bm, em, bg, eg⟩ := together scaled label
  let E : Set ℝ := B ∪ {(i : ℝ), ((i + 1 : ℤ) : ℝ)}
  have J : PT4.PapSys.Inv K θ S E := withInts I i (i + 1)
  -- Supply the initial pair independently of its later uses.
  obtain ⟨T, D, fd, ok, dθ, _, cover, pair⟩ := newpt hθ
  refine ⟨S ++ T, E ∪ D, J.1.union fd, ?_, ?_, .inr dθ, ?_⟩
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact (J.2.1 w hw).mono Set.subset_union_left
    · exact (ok w hw).mono Set.subset_union_right
  · rintro x (hx | hx)
    · exact (J.2.2 x hx).1
    · exact (cover x hx).1
  intro A a H
  have Hs : Hyp S B A a := H.mono (List.subset_append_left _ _) (fun _ b => .inl (.inl b))
  have Hd : Hyp T D A a := H.mono (List.subset_append_right _ _) Set.subset_union_right
  obtain ⟨t, ht, ht'⟩ := pair A a Hd
  have root : aeval t G = 0 := by
    have eq := eg A a t Hs ht ht'
    rw [H.2.2.1 (-(G.coeff 0)) (Hs.1 bg)] at eq
    have eq' : ((-(G.coeff 0) : ℤ) : ℝ) = aeval t G - (G.coeff 0 : ℝ) :=
      congrArg Prod.fst eq
    push_cast at eq'
    linarith
  have mem : t ∈ R := by
    unfold R
    rw [Multiset.mem_toFinset, mem_roots']
    refine ⟨(Polynomial.map_ne_zero_iff (RingHom.injective_int _)).mpr hn, ?_⟩
    rw [IsRoot, eval_map]
    exact root
  have lo : (i : ℝ) ∈ A := H.1 (.inl (.inr (.inl rfl)))
  have up : ((i + 1 : ℤ) : ℝ) ∈ A := H.1 (.inl (.inr (.inr rfl)))
  push_cast at up
  have close : |(m : ℝ) * t - m * θ| < 1 :=
    inUnit H lo up (Hs.1 bm) (em A a t Hs ht ht')
      (Int.floor_le _) (Int.lt_floor_add_one _)
  have same : t = θ := by
    by_contra ne
    rw [← mul_sub, abs_mul, Nat.abs_cast] at close
    exact (not_lt_of_ge (sep t mem ne).le) close
  subst t
  rintro x (hx | hx)
  · obtain ⟨_, ψ, atθ, forced⟩ := J.2.2 x hx
    have He : Hyp S E A a := H.mono (List.subset_append_left _ _) Set.subset_union_left
    rw [forced A a θ He ht ht', atθ]
  · rcases (cover x hx).2 with rfl | rfl | ⟨j, rfl⟩
    · exact ht
    · exact ht'
    · exact H.2.2.1 j (Hd.1 hx)


/- The placement of the caps. The centres get the rows (2i+1)H with a common integer H, so the bounded regions
   w <= 0 have disjoint vertical projections. All columns are translated by one integer T, the integer columns are
   filled in, and both margins are appended. Then (A1)-(A3) hold, and (A4) follows from the hypothesis on the list. -/
private theorem shift_det (T : ℝ) (p q r : ℝ × ℝ) :
    PT4.PapLay.det3 (sh T p) (sh T q) (sh T r) = PT4.PapLay.det3 p q r := by
  simp only [PT4.PapLay.det3, sh]
  ring

private theorem placement {S : List Ell} {B : Set ℝ} (hf : B.Finite) (ok : ∀ w ∈ S, OK w B) (rig : ∀ (A : Set ℝ) (a : ℝ → ℝ × ℝ), Hyp S B A a → ∀ x ∈ B, a x = pt x)
    (N0 : ℕ) (h1N : 1 ≤ N0) : ∃ (T N1 M1 : ℕ) (X : Finset ℝ) (C : Finset PT4.Arith.Ell), N0 ≤ N1 ∧ N0 ≤ M1 ∧ PT4.PapLay.System N1 M1 X C ∧
      ∀ x, x ∈ X ↔ ∃ b ∈ B, (∀ k : ℤ, b ≠ k) ∧ b + T = x := by
  classical
  obtain ⟨H, hH⟩ := list_bound S (fun w => w.rho / w.mu + 1)
  obtain ⟨R, hR⟩ := list_bound S (fun w => w.rho / w.la + 1 + w.c)
  obtain ⟨lo, hlo⟩ := hf.bddBelow
  obtain ⟨up, hup⟩ := hf.bddAbove
  obtain ⟨T, hT⟩ := exists_nat_gt (-lo)
  obtain ⟨U, hU⟩ := exists_nat_gt up
  have hB1 : ∀ x ∈ B, 0 < x + T := fun x hx => by linarith [hlo hx]
  have hB2 : ∀ x ∈ B, x < U := fun x hx => by linarith [hup hx]
  let n := S.length
  let N1 : ℕ := N0 + R + T + U
  let M1 : ℕ := 2 * n * H + N0
  let X : Finset ℝ := (hf.toFinset.filter (fun b : ℝ => ∀ k : ℤ, b ≠ k)).image (fun b : ℝ => b + T)
  let D : Fin n → ℝ := fun i => (2 * (i : ℝ) + 1) * H
  let C : Fin n → PT4.Arith.Ell := fun i => ⟨(S.get i).la, (S.get i).mu, (S.get i).rho, (S.get i).c + T, D i⟩
  have hN1 : (N1 : ℝ) = N0 + R + T + U := by simp [N1]
  have hM1 : (M1 : ℝ) = 2 * n * H + N0 := by simp [M1]
  have n0 : (0 : ℝ) ≤ N0 := Nat.cast_nonneg _
  have n1 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have n2 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have n3 : (0 : ℝ) ≤ U := Nat.cast_nonneg _
  have n4 : (0 : ℝ) ≤ H := Nat.cast_nonneg _
  have okS : ∀ i : Fin n, OK (S.get i) B := fun i => ok _ (List.get_mem S i)
  have hHS : ∀ i : Fin n, (S.get i).rho / (S.get i).mu + 1 ≤ H := fun i => hH _ (List.get_mem S i)
  have hRS : ∀ i : Fin n, (S.get i).rho / (S.get i).la + 1 + (S.get i).c ≤ R := fun i => hR _ (List.get_mem S i)
  have CF : ∀ (i : Fin n) (x z : ℝ), (C i).F x z = (S.get i).F (x - T) (z - D i) := by
    intro i x z
    simp only [C, PT4.Arith.Ell.F, PT4.Fld.Ell.F, (okS i).d]; ring
  have hXm : ∀ x, x ∈ X ↔ ∃ b ∈ B, (∀ k : ℤ, b ≠ k) ∧ b + T = x := by
    intro x
    simp only [X, Finset.mem_image, Finset.mem_filter, Set.Finite.mem_toFinset, and_assoc]
  have colB : ∀ b ∈ B, b + T ∈ PT4.Arith.Cols (N1 + 100) X := by
    intro b hb
    by_cases h : ∀ k : ℤ, b ≠ k
    · exact .inl ((hXm _).mpr ⟨b, hb, h, rfl⟩)
    · push Not at h
      obtain ⟨k, rfl⟩ := h
      have h1 : (0 : ℤ) < k + T := by exact_mod_cast hB1 _ hb
      have h2 : (k : ℤ) < U := by exact_mod_cast hB2 _ hb
      refine .inr ⟨(k + T).toNat, by simp only [N1]; omega, ?_⟩
      have : (((k + T).toNat : ℤ) : ℝ) = ((k + T : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg h1.le]
      push_cast at this; linarith
  have small : ∀ (i : Fin n) (x z : ℝ), (S.get i).F x z ≤ 0 → |z| < H := by
    intro i x z h
    by_contra hc
    push Not at hc
    have : (H : ℝ) ^ 2 ≤ z ^ 2 := by rw [← sq_abs z]; exact pow_le_pow_left₀ n4 hc 2
    linarith [far_row (okS i) (hHS i) (x := x) this]
  have big : ∀ (i : Fin n) (x z : ℝ), (H : ℝ) ≤ |z| → 0 < (S.get i).F x z := by
    intro i x z h
    by_contra hc
    exact absurd (small i x z (not_lt.mp hc)) (not_lt.mpr h)
  have row : ∀ (i : Fin n) (m : ℤ), |(m : ℝ)| < H → ∃ k : ℕ, k < PT4.Arith.mm M1 ∧ (k : ℝ) = D i + m := by
    intro i m hm
    have h1 : |m| < (H : ℤ) := by exact_mod_cast hm
    obtain ⟨h2, h3⟩ := abs_lt.mp h1
    have h4 : (i : ℕ) + 1 ≤ n := i.2
    have h5 : (2 * ((i : ℕ) : ℤ) + 2) * H ≤ 2 * n * H := by
      apply mul_le_mul_of_nonneg_right _ (Int.natCast_nonneg H); omega
    have h6 : (0 : ℤ) ≤ ((i : ℕ) : ℤ) * H := by positivity
    have h7 : 0 ≤ (2 * ((i : ℕ) : ℤ) + 1) * H + m := by linarith
    refine ⟨((2 * ((i : ℕ) : ℤ) + 1) * H + m).toNat, ?_, ?_⟩
    · have : (((2 * ((i : ℕ) : ℤ) + 1) * H + m).toNat : ℤ) ≤ (M1 : ℤ) := by
        rw [Int.toNat_of_nonneg h7]; simp only [M1]; push_cast; linarith [Int.natCast_nonneg N0]
      have : ((2 * ((i : ℕ) : ℤ) + 1) * H + m).toNat ≤ M1 := by exact_mod_cast this
      simp only [PT4.Arith.mm]; omega
    · have : ((((2 * ((i : ℕ) : ℤ) + 1) * H + m).toNat : ℤ) : ℝ) = (((2 * ((i : ℕ) : ℤ) + 1) * H + m : ℤ) : ℝ) := by rw [Int.toNat_of_nonneg h7]
      push_cast at this; simp only [D]; linarith
  have sep : ∀ i j : Fin n, i ≠ j → ∀ z : ℝ, |z - D i| < H → (H : ℝ) ≤ |z - D j| := by
    intro i j hij z hz
    obtain ⟨h1, h2⟩ := abs_lt.mp hz
    rcases lt_or_gt_of_ne hij with h | h
    · have h3 : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast h
      have h4 : D i + 2 * H ≤ D j := by simp only [D]; nlinarith
      rw [abs_sub_comm]; exact le_trans (by linarith) (le_abs_self _)
    · have h3 : ((j : ℕ) : ℝ) + 1 ≤ ((i : ℕ) : ℝ) := by exact_mod_cast h
      have h4 : D j + 2 * H ≤ D i := by simp only [D]; nlinarith
      exact le_trans (by linarith) (le_abs_self _)
  have Hpos : ∀ i : Fin n, (0 : ℝ) < H := by
    intro i
    have h1 : 0 < (S.get i).rho / (S.get i).mu := div_pos (okS i).rho (okS i).mu
    linarith [hHS i]
  have hg : PT4.Arith.Good N1 X := by
    intro x hx
    obtain ⟨b, hb, h1, rfl⟩ := (hXm x).mp hx
    refine ⟨hB1 b hb, by linarith [hB2 b hb], fun k hk => h1 (k - T) (by push_cast; linarith)⟩
  have mem : ∀ {w}, w ∈ Finset.univ.image C → ∃ i, C i = w := by
    intro w hw
    obtain ⟨i, -, h⟩ := Finset.mem_image.1 hw
    exact ⟨i, h⟩
  have I1 : ∀ i, ∀ x z : ℝ, (N1 : ℝ) ≤ x ∨ (M1 : ℝ) ≤ z → 0 < (C i).F x z := by
    intro i x z h
    rw [CF]
    rcases h with h | h
    · exact far_col (okS i) (by linarith [hRS i])
    · refine big i _ _ (le_trans ?_ (le_abs_self _))
      have h4 : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
      have : D i + H ≤ 2 * n * H := by simp only [D]; nlinarith
      linarith
  refine ⟨T, N1, M1, X, Finset.univ.image C, by simp only [N1]; omega, by simp only [M1]; omega,
    ⟨by simp only [N1]; omega, by simp only [M1]; omega, hg, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hXm⟩
  · intro w hw
    obtain ⟨i, rfl⟩ := mem hw
    exact ⟨(okS i).la, (okS i).mu, (okS i).rho⟩
  · intro w hw
    obtain ⟨i, rfl⟩ := mem hw
    exact I1 i
  · intro w hw
    obtain ⟨i, rfl⟩ := mem hw
    obtain ⟨x, hx, h⟩ := (okS i).hole
    obtain ⟨t, ht, et⟩ := PT4.Arith.col_surj hg (colB x hx)
    obtain ⟨r, hr, er⟩ := row i 0 (by simpa using Hpos i)
    refine ⟨t, ht, r, hr, ?_⟩
    rw [CF, et, PT4.PapLay.row, er]; simpa using h
  · intro w hw w' hw' ne t _ r _ h
    obtain ⟨i, rfl⟩ := mem hw
    obtain ⟨j, rfl⟩ := mem hw'
    have hij : i ≠ j := fun e => ne (by rw [e])
    rw [CF, CF] at h
    exact absurd h.2 (not_lt.2 (big j _ _ (sep i j hij _ (small i _ _ h.1.le))).le)
  · intro w hw w' hw' t _ r _ h h'
    obtain ⟨i, rfl⟩ := mem hw
    obtain ⟨j, rfl⟩ := mem hw'
    by_cases hij : i = j
    · subst hij; rw [h] at h'; exact lt_irrefl _ h'
    · rw [CF] at h h'
      exact absurd h' (not_lt.2 (big j _ _ (sep i j hij _ (small i _ _ h.le))).le)
  · intro w hw e he
    obtain ⟨i, rfl⟩ := mem hw
    obtain ⟨k, hk⟩ := (okS i).rank ![e 0 + e 1 * T + e 2 * T ^ 2 + e 3 * D i + e 4 * D i ^ 2, e 1 + 2 * T * e 2, e 2, e 3 + 2 * D i * e 4, e 4]
      (fun x hx m hm => by
        obtain ⟨t, ht, et⟩ := PT4.Arith.col_surj hg (colB x hx)
        obtain ⟨r, hr, er⟩ := row i m (small i _ _ hm.le)
        have h1 := he t ht r hr (by rw [CF, et, PT4.PapLay.row, er]; simpa using hm)
        rw [et, PT4.PapLay.row, er] at h1
        simp only [PT4.PapLay.ev] at h1
        simp only [Matrix.cons_val]
        linear_combination h1)
    refine ⟨k, fun x z => ?_⟩
    have := hk (x - T) (z - D i)
    simp only [Matrix.cons_val] at this
    rw [CF, ← this, PT4.PapLay.ev]; ring
  · -- (A4): undo the translation and apply the hypothesis on the list
    intro α conv hint fit x hx
    let A : Set ℝ := {x | x + T ∈ PT4.Arith.Cols (N1 + 100) X}
    have hn3 : 3 ≤ PT4.Arith.nn N1 X := by simp only [PT4.Arith.nn]; omega
    have mono : ∀ a b, a < b → b < PT4.Arith.nn N1 X → PT4.Arith.col N1 X a < PT4.Arith.col N1 X b := fun a b h h' => PT4.Arith.col_mono hg h h'
    have intcol : ∀ k : ℕ, k ≤ N1 + 100 → ∃ t < PT4.Arith.nn N1 X, PT4.Arith.col N1 X t = k := by
      intro k hk
      obtain ⟨t, ht, e⟩ := PT4.Arith.col_surj hg (x := (k : ℝ)) (Or.inr ⟨k, hk, rfl⟩)
      exact ⟨t, ht, e⟩
    obtain ⟨t0, ht0, e0⟩ := intcol 0 (by omega)
    obtain ⟨t1, ht1, e1⟩ := intcol 1 (by omega)
    obtain ⟨t2, ht2, e2⟩ := intcol 2 (by omega)
    have ori : ∀ i j l, i < j → j < l → l < PT4.Arith.nn N1 X →
        0 < PT4.PapLay.det3 (α (PT4.Arith.col N1 X i)) (α (PT4.Arith.col N1 X j)) (α (PT4.Arith.col N1 X l)) := fun i j l h h' h'' =>
      PT4.PapLay.positive mono conv (k := 0) ht0 ht1 ht2 (by simpa using e0) (by simpa using e1) (by simpa using e2)
        (by have := hint 0 (by omega); simpa [PT4.Arith.pt] using this) (by have := hint 1 (by omega); simpa [PT4.Arith.pt] using this)
        (by have := hint 2 (by omega); simpa [PT4.Arith.pt] using this) h h' h''
    have hyp : Hyp S B A (fun x => sh T (α (x + T))) := by
      refine ⟨fun b hb => colB b hb, ⟨?_, ?_⟩, ?_, ?_⟩
      · intro x hx y hy hxy
        obtain ⟨t, ht, e⟩ := PT4.Arith.col_surj hg hx
        obtain ⟨t', ht', e'⟩ := PT4.Arith.col_surj hg hy
        have q := sh_inj T hxy
        rw [← e, ← e'] at q
        have := conv.inj hn3 ht ht' q
        rw [this, e'] at e
        linarith
      · intro x hx y hy y' hy' h h'
        obtain ⟨i, hi, e⟩ := PT4.Arith.col_surj hg hx
        obtain ⟨j, hj, e'⟩ := PT4.Arith.col_surj hg hy
        obtain ⟨l, hl, e''⟩ := PT4.Arith.col_surj hg hy'
        have lt : ∀ {a b}, a < PT4.Arith.nn N1 X → b < PT4.Arith.nn N1 X → PT4.Arith.col N1 X a < PT4.Arith.col N1 X b → a < b :=
          fun ha hb h => (PT4.Arith.col_lt_iff hg ha hb).1 h
        rw [shift_det, ← e, ← e', ← e'']
        exact ori i j l (lt hi hj (by rw [e, e']; linarith)) (lt hj hl (by rw [e', e'']; linarith)) hl
      · intro k hk
        rcases hk with hk | ⟨j, hj, hk⟩
        · obtain ⟨b, _, h1, h2⟩ := (hXm _).mp hk
          exact absurd (by linarith : b = k) (h1 k)
        · show sh T (α (k + T)) = pt k
          rw [hk, hint j hj, show ((j : ℝ), (j : ℝ) ^ 2) = pt (j : ℝ) from rfl, sh_pt, ← hk]; congr 1; ring
      · intro w hw
        obtain ⟨i, rfl⟩ := List.get_of_mem hw
        obtain ⟨f, g, h1, t, ht, r, hr, h2⟩ := fit (C i) (Finset.mem_image_of_mem C (Finset.mem_univ i))
        refine ⟨![f 0 + f 1 * T + f 2 * T ^ 2 + g 0 + g 1 * D i + g 2 * D i ^ 2, f 1 + 2 * T * f 2, f 2], g 1 + 2 * D i * g 2, g 2, ?_, ?_⟩
        · intro x hx m hm
          obtain ⟨t, ht, et⟩ := PT4.Arith.col_surj hg hx
          obtain ⟨r, hr, er⟩ := row i m (small i _ _ hm.le)
          have h3 := h1 t ht r hr (by rw [CF, et, PT4.PapLay.row, er]; simpa using hm)
          rw [et, PT4.PapLay.row, er] at h3
          simp only [aff, PT4.Arith.aff, sh, Matrix.cons_val] at h3 ⊢
          linear_combination h3
        · have eT : PT4.Arith.col N1 X t - T + T = PT4.Arith.col N1 X t := by ring
          refine ⟨PT4.Arith.col N1 X t - T, ?_, (r : ℤ) - (2 * ((i : ℕ) : ℤ) + 1) * H, fun h3 => h2 ?_⟩
          · show PT4.Arith.col N1 X t - T + T ∈ PT4.Arith.Cols (N1 + 100) X
            rw [eT]; exact PT4.Arith.col_mem hg ht
          · simp only [eT] at h3
            simp only [aff, PT4.Arith.aff, sh, Matrix.cons_val, D, PT4.PapLay.row] at h3 ⊢
            push_cast at h3
            linear_combination h3
    obtain ⟨b, hb, _, rfl⟩ := (hXm x).mp hx
    have := rig A _ hyp b hb
    apply sh_inj T
    rw [show ((b + T : ℝ), (b + T : ℝ) ^ 2) = pt (b + T) from rfl, sh_pt, this]; congr 1; ring

/-- **Proposition 11.2.** Arithmetic systems for each real number field. -/
theorem prop_system_short (K : IntermediateField ℚ ℝ) [FiniteDimensional ℚ K] (N0 : ℕ) : ∃ (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset PT4.Arith.Ell),
    N0 ≤ N1 ∧ PT4.PapLay.System N1 M1 Y C₁ ∧ IntermediateField.adjoin ℚ (Y : Set ℝ) = K := by
  by_cases trivialField : K = ⊥
  · refine ⟨N0 + 1, 1, ∅, ∅, by omega, ?_, ?_⟩
    · refine ⟨by omega, le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp [PT4.PapLay.A4]
    · rw [trivialField]
      refine le_antisymm ?_ bot_le
      rw [IntermediateField.adjoin_le_iff]
      simp
  obtain ⟨b, gen⟩ := Field.exists_primitive_element ℚ K
  have generated : IntermediateField.adjoin ℚ {(b : ℝ)} = K := by
    have e := congrArg (IntermediateField.map K.val) gen
    rw [IntermediateField.adjoin_map] at e
    simpa [← AlgHom.fieldRange_eq_map] using e
  obtain ⟨k, hk⟩ := exists_nat_gt (2 - (b : ℝ))
  let α : ℝ := (b : ℝ) + k
  have ha : α ∈ K := add_mem b.2 (natCast_mem K k)
  have large : 2 < α := by unfold α; linarith
  have generates : ∀ L : IntermediateField ℚ ℝ, α ∈ L → K ≤ L := by
    intro L h
    rw [← generated, IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    simpa [α] using sub_mem h (natCast_mem L k)
  have nonint : ∀ j : ℤ, α ≠ j := by
    intro j hj
    apply trivialField
    exact le_antisymm (generates ⊥ (by rw [hj]; exact intCast_mem _ j)) bot_le
  have alg : IsAlgebraic ℤ α := by
    let x : K := ⟨α, ha⟩
    have hx : IsAlgebraic ℚ x := Algebra.IsAlgebraic.isAlgebraic x
    have hq : IsAlgebraic ℚ α := hx.algebraMap (A := ℝ)
    exact (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mpr hq
  obtain ⟨G, hn, hz⟩ := alg
  obtain ⟨S, B, fin, ok, sub, member, fixed⟩ := fixedColumns ha large hn hz
  obtain ⟨T, N1, M1, Y, C₁, hN, _, system, cols⟩ :=
    placement fin ok fixed (N0 + 1) (by omega)
  refine ⟨N1, M1, Y, C₁, by omega, system, le_antisymm ?_ ?_⟩
  · rw [IntermediateField.adjoin_le_iff]
    intro y hy
    obtain ⟨x, hx, _, rfl⟩ := (cols y).mp hy
    exact add_mem (show x ∈ K from sub hx) (natCast_mem K T)
  · apply generates
    have h : α + T ∈ IntermediateField.adjoin ℚ (Y : Set ℝ) :=
      IntermediateField.subset_adjoin _ _ ((cols _).mpr ⟨α, member, nonint, rfl⟩)
    simpa using sub_mem h (natCast_mem (IntermediateField.adjoin ℚ (Y : Set ℝ)) T)

end ShortProofs.FieldSystem

/-! Lean checks here that this is the statement of the theorem of `Statements.lean`, word for word. -/

example : type_of% @UniquePolytopes.prop_system := @ShortProofs.FieldSystem.prop_system_short
