# Verification guide, third part: the other definitions

This file belongs to [VERIFY.md](VERIFY.md), release `unique-polytopes-v2.4`.

The definitions of the project that only the statements in `VERIFY-STATEMENTS.md` and `VERIFY-ADDED.md` use, by file. The text is what Lean prints for the compiled definition. `SpecificationAudit.md` compares the main ones with the literature and gives examples on which you can test them.

### File `Library/Caps/Defs.lean`

<a id="def-pt4-cap-e5"></a>
**`PT4.Cap.E5`** (line 37). The space `ℝ^5`, as the functions on five indices.

```lean
@[reducible] def PT4.Cap.E5 : Type :=
Fin 5 → ℝ
```

<a id="def-pt4-cap-cl"></a>
**`PT4.Cap.Cl`** (line 39). The cells: pairs of residues modulo `n`.

```lean
@[reducible] def PT4.Cap.Cl : ℕ → Type :=
fun (n : ℕ) ↦ ZMod n × ZMod n
```

<a id="def-pt4-cap-th"></a>
**`PT4.Cap.th`** (line 42). The angle `θ = 2π/n`.

```lean
def PT4.Cap.th : ℕ → ℝ :=
fun (n : ℕ) ↦ 2 * Real.pi / ↑n
```

<a id="def-pt4-cap-ang"></a>
**`PT4.Cap.ang`** (line 44). The angle of a residue.

```lean
def PT4.Cap.ang : {n : ℕ} → ZMod n → ℝ :=
fun {n : ℕ} (t : ZMod n) ↦ ↑t.val * PT4.Cap.th n
```

Uses: [`PT4.Cap.th`](#def-pt4-cap-th).

<a id="def-pt4-cap-t"></a>
**`PT4.Cap.T`** (line 47). The linear form on `ℝ^5` that belongs to a cell.

```lean
def PT4.Cap.T : {n : ℕ} → PT4.Cap.Cl n → Module.Dual ℝ PT4.Cap.E5 :=
fun {n : ℕ} (s : PT4.Cap.Cl n) ↦
  LinearMap.proj 4 - Real.cos (PT4.Cap.ang s.1) • LinearMap.proj 0 - Real.sin (PT4.Cap.ang s.1) • LinearMap.proj 1 -
      Real.cos (PT4.Cap.ang s.2) • LinearMap.proj 2 -
    Real.sin (PT4.Cap.ang s.2) • LinearMap.proj 3
```

Uses: [`PT4.Cap.Cl`](#def-pt4-cap-cl), [`PT4.Cap.ang`](#def-pt4-cap-ang), [`PT4.Cap.E5`](#def-pt4-cap-e5).

<a id="def-pt4-cap-ve"></a>
**`PT4.Cap.VE`** (line 56). The vector of the vertex `v_i` in the first plane: `(v_i, 0, 1)` times `cos(θ/2)`, with the coordinate that makes it homogeneous in the last place.

```lean
def PT4.Cap.VE : {n : ℕ} → ZMod n → PT4.Cap.E5 :=
fun {n : ℕ} (i : ZMod n) ↦
  ![Real.cos (PT4.Cap.ang i + PT4.Cap.th n / 2), Real.sin (PT4.Cap.ang i + PT4.Cap.th n / 2), 0, 0,
    Real.cos (PT4.Cap.th n / 2)]
```

Uses: [`PT4.Cap.th`](#def-pt4-cap-th), [`PT4.Cap.ang`](#def-pt4-cap-ang), [`PT4.Cap.E5`](#def-pt4-cap-e5).

<a id="def-pt4-cap-vc"></a>
**`PT4.Cap.VC`** (line 58). The vector `(a_i, 0, cos θ)`: the point `a_i` of the first plane divided by `cos θ`, in homogeneous form.

```lean
def PT4.Cap.VC : {n : ℕ} → ZMod n → PT4.Cap.E5 :=
fun {n : ℕ} (i : ZMod n) ↦ ![Real.cos (PT4.Cap.ang i), Real.sin (PT4.Cap.ang i), 0, 0, Real.cos (PT4.Cap.th n)]
```

Uses: [`PT4.Cap.th`](#def-pt4-cap-th), [`PT4.Cap.ang`](#def-pt4-cap-ang), [`PT4.Cap.E5`](#def-pt4-cap-e5).

<a id="def-pt4-cap-ue"></a>
**`PT4.Cap.UE`** (line 60). The vector of the vertex `u_j` in the second plane: `(0, v_j, 1)` times `cos(θ/2)`, with the coordinate that makes it homogeneous in the last place.

```lean
def PT4.Cap.UE : {n : ℕ} → ZMod n → PT4.Cap.E5 :=
fun {n : ℕ} (j : ZMod n) ↦
  ![0, 0, Real.cos (PT4.Cap.ang j + PT4.Cap.th n / 2), Real.sin (PT4.Cap.ang j + PT4.Cap.th n / 2),
    Real.cos (PT4.Cap.th n / 2)]
```

Uses: [`PT4.Cap.th`](#def-pt4-cap-th), [`PT4.Cap.ang`](#def-pt4-cap-ang), [`PT4.Cap.E5`](#def-pt4-cap-e5).

<a id="def-pt4-cap-uc"></a>
**`PT4.Cap.UC`** (line 62). The vector `(0, a_j, cos θ)`: the point `a_j` of the second plane divided by `cos θ`, in homogeneous form.

```lean
def PT4.Cap.UC : {n : ℕ} → ZMod n → PT4.Cap.E5 :=
fun {n : ℕ} (j : ZMod n) ↦ ![0, 0, Real.cos (PT4.Cap.ang j), Real.sin (PT4.Cap.ang j), Real.cos (PT4.Cap.th n)]
```

Uses: [`PT4.Cap.th`](#def-pt4-cap-th), [`PT4.Cap.ang`](#def-pt4-cap-ang), [`PT4.Cap.E5`](#def-pt4-cap-e5).

<a id="def-pt4-cap-ctr"></a>
**`PT4.Cap.ctr`** (line 64). The common centre.

```lean
def PT4.Cap.ctr : PT4.Cap.E5 :=
![0, 0, 0, 0, 1]
```

Uses: [`PT4.Cap.E5`](#def-pt4-cap-e5).

<a id="def-pt4-cap-p"></a>
**`PT4.Cap.p`** (line 73). The number `1 - cos θ`.

```lean
def PT4.Cap.p : ℕ → ℝ :=
fun (n : ℕ) ↦ 1 - Real.cos (PT4.Cap.th n)
```

Uses: [`PT4.Cap.th`](#def-pt4-cap-th).

<a id="def-pt4-cap-q"></a>
**`PT4.Cap.q`** (line 75). The number `cos θ - cos 2θ`.

```lean
def PT4.Cap.q : ℕ → ℝ :=
fun (n : ℕ) ↦ Real.cos (PT4.Cap.th n) - Real.cos (2 * PT4.Cap.th n)
```

Uses: [`PT4.Cap.th`](#def-pt4-cap-th).

<a id="def-pt4-cap-q"></a>
**`PT4.Cap.Q`** (line 77). The number `cos(θ/2) - cos(3θ/2)`.

```lean
def PT4.Cap.Q : ℕ → ℝ :=
fun (n : ℕ) ↦ Real.cos (PT4.Cap.th n / 2) - Real.cos (3 * PT4.Cap.th n / 2)
```

Uses: [`PT4.Cap.th`](#def-pt4-cap-th).

<a id="def-pt4-cap-kind"></a>
**`PT4.Cap.Kind`** (line 80). The five kinds of caps of Section 3: `D`, `D'`, `X`, `X'` and `O`.

```lean
inductive PT4.Cap.Kind : Type
number of parameters: 0
constructors:
PT4.Cap.Kind.D : PT4.Cap.Kind
PT4.Cap.Kind.D' : PT4.Cap.Kind
PT4.Cap.Kind.X : PT4.Cap.Kind
PT4.Cap.Kind.X' : PT4.Cap.Kind
PT4.Cap.Kind.O : PT4.Cap.Kind
```

<a id="def-pt4-cap-cap"></a>
**`PT4.Cap.cap`** (line 105). The vertex of a cap.

```lean
def PT4.Cap.cap : {n : ℕ} → PT4.Cap.Kind → PT4.Cap.Cl n → PT4.Cap.E5 :=
fun {n : ℕ} (x : PT4.Cap.Kind) (x_1 : PT4.Cap.Cl n) ↦
  match x, x_1 with
  | PT4.Cap.Kind.D, c => PT4.Cap.p n • PT4.Cap.VE c.1 + PT4.Cap.Q n • PT4.Cap.UC c.2
  | PT4.Cap.Kind.D', c => PT4.Cap.Q n • PT4.Cap.VC c.1 + PT4.Cap.p n • PT4.Cap.UE c.2
  | PT4.Cap.Kind.X, c => PT4.Cap.p n • PT4.Cap.VC c.1 + PT4.Cap.q n • PT4.Cap.UC c.2
  | PT4.Cap.Kind.X', c => PT4.Cap.q n • PT4.Cap.VC c.1 + PT4.Cap.p n • PT4.Cap.UC c.2
  | PT4.Cap.Kind.O, c => PT4.Cap.VC c.1 + PT4.Cap.UC c.2 + PT4.Cap.p n • PT4.Cap.ctr
```

Uses: [`PT4.Cap.VC`](#def-pt4-cap-vc), [`PT4.Cap.Cl`](#def-pt4-cap-cl), [`PT4.Cap.VE`](#def-pt4-cap-ve), [`PT4.Cap.UC`](#def-pt4-cap-uc), [`PT4.Cap.UE`](#def-pt4-cap-ue), [`PT4.Cap.q`](#def-pt4-cap-q), [`PT4.Cap.ctr`](#def-pt4-cap-ctr), [`PT4.Cap.p`](#def-pt4-cap-p), [`PT4.Cap.Kind`](#def-pt4-cap-kind), [`PT4.Cap.Q`](#def-pt4-cap-q), [`PT4.Cap.E5`](#def-pt4-cap-e5).

### File `Library/ComplexSolutions/LocalDimension.lean`

<a id="def-pl-f2-locdim"></a>
**`PL.F2.LocDim`** (line 38). The local dimension at the point p of the complex solution set of the ideal I: the Krull dimension of the local ring O_p / I O_p.

```lean
def PL.F2.LocDim : {σ : Type} → Ideal (MvPolynomial σ ℂ) → (σ → ℂ) → WithBot ℕ∞ :=
fun {σ : Type} (I : Ideal (MvPolynomial σ ℂ)) (p : σ → ℂ) ↦
  ringKrullDim
    (Localization.AtPrime (MvPolynomial.vanishingIdeal ℂ {p}) ⧸
      Ideal.map (algebraMap (MvPolynomial σ ℂ) (Localization.AtPrime (MvPolynomial.vanishingIdeal ℂ {p}))) I)
```

### File `Library/ComplexSolutions/NearPoint.lean`

<a id="def-pl-f2-lin"></a>
**`PL.F2.lin`** (line 58). The form with the coefficients c.

```lean
def PL.F2.lin : {d : ℕ} → PT4Fin.Eh d → Module.Dual ℝ (PT4Fin.Eh d) :=
fun {d : ℕ} (c : PT4Fin.Eh d) ↦
  c.1 • LinearMap.fst ℝ ℝ (Fin d → ℝ) + ∑ k : Fin d, c.2 k • LinearMap.proj k ∘ₗ LinearMap.snd ℝ ℝ (Fin d → ℝ)
```

Uses: [`PT4Fin.Eh`](#def-pt4fin-eh).

### File `Library/ComplexSolutions/NormalizedSystem.lean`

<a id="def-pl-f2-vars"></a>
**`PL.F2.Vars`** (line 81). The coordinates of the vectors of the vertices and of the forms of the facets.

```lean
@[reducible] def PL.F2.Vars : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Type :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦ (ι ⊕ PT4Fin.Fct v) × Fin (d + 1)
```

Uses: [`PT4Fin.Fct`](#def-pt4fin-fct).

<a id="def-pl-f2-base"></a>
**`PL.F2.base`** (line 84). The base point: the vectors (1, v i) and the forms (b F, a F).

```lean
def PL.F2.base : {ι : Type} →
  {d : ℕ} → (v : ι → Fin d → ℝ) → (PT4Fin.Fct v → ℝ) → (PT4Fin.Fct v → Fin d → ℝ) → PL.F2.Vars v → ℝ :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (b : PT4Fin.Fct v → ℝ) (a : PT4Fin.Fct v → Fin d → ℝ) (s : PL.F2.Vars v) ↦
  Sum.elim (fun (i : ι) ↦ Fin.cons 1 (v i)) (fun (F : PT4Fin.Fct v) ↦ Fin.cons (b F) (a F)) s.1 s.2
```

Uses: [`PT4Fin.Fct`](#def-pt4fin-fct), [`PL.F2.Vars`](#def-pl-f2-vars).

<a id="def-pl-f2-toc"></a>
**`PL.F2.toC`** (line 88). A real point as a complex point.

```lean
def PL.F2.toC : {σ : Type} → (σ → ℝ) → σ → ℂ :=
fun {σ : Type} (z : σ → ℝ) (s : σ) ↦ ↑(z s)
```

<a id="def-pl-f2-eqs"></a>
**`PL.F2.Eqs`** (line 91). The names of the equations: incident pairs, coordinates of the d+1 fixed vertices, edges of the tree.

```lean
@[reducible] def PL.F2.Eqs : {ι : Type} → {d : ℕ} → (v : ι → Fin d → ℝ) → SimpleGraph (ι ⊕ PT4Fin.Fct v) → Type :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (T : SimpleGraph (ι ⊕ PT4Fin.Fct v)) ↦
  { p : PT4Fin.Fct v × ι // p.2 ∈ ↑p.1 } ⊕ Fin (d + 1) × Fin (d + 1) ⊕ ↑T.edgeSet
```

Uses: [`PT4Fin.hom`](#def-pt4fin-hom), [`PU6.IsFace`](#def-pu6-isface), [`PT4Fin.Fct`](#def-pt4fin-fct), [`PT4Fin.Eh`](#def-pt4fin-eh).

<a id="def-pl-f2-sys"></a>
**`PL.F2.sys`** (line 95). The normalized complex system.

```lean
def PL.F2.sys : {ι : Type} →
  {d : ℕ} →
    (v : ι → Fin d → ℝ) →
      (PT4Fin.Fct v → ℝ) →
        (PT4Fin.Fct v → Fin d → ℝ) →
          (Fin (d + 1) → ι) → (T : SimpleGraph (ι ⊕ PT4Fin.Fct v)) → PL.F2.Eqs v T → MvPolynomial (PL.F2.Vars v) ℂ :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (b : PT4Fin.Fct v → ℝ) (a : PT4Fin.Fct v → Fin d → ℝ) (B : Fin (d + 1) → ι)
    (T : SimpleGraph (ι ⊕ PT4Fin.Fct v)) ↦
  Sum.elim (fun (p : { p : PT4Fin.Fct v × ι // p.2 ∈ ↑p.1 }) ↦ PT4FlagC.val (↑p).1 (↑p).2)
    (Sum.elim
      (fun (q : Fin (d + 1) × Fin (d + 1)) ↦
        MvPolynomial.X (Sum.inl (B q.1), q.2) - MvPolynomial.C (PT4FlagP.cx v (B q.1) q.2))
      fun (e : ↑T.edgeSet) ↦
      PT4FlagC.edgePoly (PT4FlagP.cx v) (fun (F : PT4Fin.Fct v) ↦ PT4FlagP.cf (b F) (a F)) (Quot.out ↑e).1
        (Quot.out ↑e).2)
```

Uses: [`PT4FlagC.edgePoly`](#def-pt4flagc-edgepoly), [`PT4FlagC.val`](#def-pt4flagc-val), [`PL.F2.Eqs`](#def-pl-f2-eqs), [`PT4Fin.hom`](#def-pt4fin-hom), [`PU6.IsFace`](#def-pu6-isface), [`PT4Fin.Fct`](#def-pt4fin-fct), [`PT4Fin.Eh`](#def-pt4fin-eh), [`PT4FlagP.cx`](#def-pt4flagp-cx), [`PT4FlagP.cf`](#def-pt4flagp-cf), [`PL.F2.Vars`](#def-pl-f2-vars).

<a id="def-pl-f2-isnorm"></a>
**`PL.F2.IsNorm`** (line 101). A normalization: d+1 independent vertex vectors, and a spanning tree of the graph of the non-incident pairs.

```lean
structure PL.F2.IsNorm {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (B : Fin (d + 1) → ι)
  (T : SimpleGraph (ι ⊕ PT4Fin.Fct v)) : Prop
number of parameters: 5
fields:
  PL.F2.IsNorm.indep : LinearIndependent ℝ (PT4Fin.hom v ∘ B)
  PL.F2.IsNorm.tree : T.IsTree
  PL.F2.IsNorm.edge : ∀ (u w : ι ⊕ PT4Fin.Fct v),
      T.Adj u w → ∃ (i : ι) (F : PT4Fin.Fct v), (u = Sum.inl i ∧ w = Sum.inr F ∨ w = Sum.inl i ∧ u = Sum.inr F) ∧ i ∉ ↑F
constructor:
  PL.F2.IsNorm.mk {ι : Type} {d : ℕ} {v : ι → Fin d → ℝ} {B : Fin (d + 1) → ι} {T : SimpleGraph (ι ⊕ PT4Fin.Fct v)}
    (indep : LinearIndependent ℝ (PT4Fin.hom v ∘ B)) (tree : T.IsTree)
    (edge :
      ∀ (u w : ι ⊕ PT4Fin.Fct v),
        T.Adj u w →
          ∃ (i : ι) (F : PT4Fin.Fct v), (u = Sum.inl i ∧ w = Sum.inr F ∨ w = Sum.inl i ∧ u = Sum.inr F) ∧ i ∉ ↑F) :
    PL.F2.IsNorm v B T
```

Uses: [`PT4Fin.hom`](#def-pt4fin-hom), [`PU6.IsFace`](#def-pu6-isface), [`PT4Fin.Fct`](#def-pt4fin-fct), [`PT4Fin.Eh`](#def-pt4fin-eh).

<a id="def-pl-f2-vecs"></a>
**`PL.F2.vecs`** (line 156). The vectors of a real point.

```lean
def PL.F2.vecs : {ι : Type} → {d : ℕ} → {v : ι → Fin d → ℝ} → (PL.F2.Vars v → ℝ) → ι → PT4Fin.Eh d :=
fun {ι : Type} {d : ℕ} {v : ι → Fin d → ℝ} (z : PL.F2.Vars v → ℝ) (i : ι) ↦
  (z (Sum.inl i, 0), fun (k : Fin d) ↦ z (Sum.inl i, k.succ))
```

Uses: [`PT4Fin.Fct`](#def-pt4fin-fct), [`PT4Fin.Eh`](#def-pt4fin-eh), [`PL.F2.Vars`](#def-pl-f2-vars).

<a id="def-pl-f2-forms"></a>
**`PL.F2.forms`** (line 159). The forms of a real point.

```lean
def PL.F2.forms : {ι : Type} →
  {d : ℕ} → {v : ι → Fin d → ℝ} → (PL.F2.Vars v → ℝ) → PT4Fin.Fct v → Module.Dual ℝ (PT4Fin.Eh d) :=
fun {ι : Type} {d : ℕ} {v : ι → Fin d → ℝ} (z : PL.F2.Vars v → ℝ) (F : PT4Fin.Fct v) ↦
  PL.F2.lin (z (Sum.inr F, 0), fun (k : Fin d) ↦ z (Sum.inr F, k.succ))
```

Uses: [`PT4Fin.Fct`](#def-pt4fin-fct), [`PT4Fin.Eh`](#def-pt4fin-eh), [`PL.F2.lin`](#def-pl-f2-lin), [`PL.F2.Vars`](#def-pl-f2-vars).

### File `Library/ComplexSolutions/SlackIdeal.lean`

<a id="def-pl-f2-ni"></a>
**`PL.F2.NI`** (line 62). The non-incident pairs (facet, vertex): the variables of the slack ideal.

```lean
@[reducible] def PL.F2.NI : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Type :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦ { p : PT4Fin.Fct v × ι // p.2 ∉ ↑p.1 }
```

Uses: [`PT4Fin.hom`](#def-pt4fin-hom), [`PU6.IsFace`](#def-pu6-isface), [`PT4Fin.Fct`](#def-pt4fin-fct), [`PT4Fin.Eh`](#def-pt4fin-eh).

<a id="def-pl-f2-symslack"></a>
**`PL.F2.symSlack`** (line 66). The symbolic slack matrix.

```lean
def PL.F2.symSlack : {ι : Type} →
  {d : ℕ} → (v : ι → Fin d → ℝ) → Matrix (PT4Fin.Fct v) ι (MvPolynomial (PL.F2.NI v) ℂ) :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (F : PT4Fin.Fct v) (i : ι) ↦
  if h : i ∉ ↑F then MvPolynomial.X ⟨(F, i), h⟩ else 0
```

Uses: [`PL.F2.NI`](#def-pl-f2-ni), [`PT4Fin.hom`](#def-pt4fin-hom), [`PU6.IsFace`](#def-pu6-isface), [`PT4Fin.Fct`](#def-pt4fin-fct), [`PT4Fin.Eh`](#def-pt4fin-eh).

<a id="def-pl-f2-minorideal"></a>
**`PL.F2.minorIdeal`** (line 69). The ideal of the (d+2)-minors of the symbolic slack matrix.

```lean
def PL.F2.minorIdeal : {ι : Type} → {d : ℕ} → (v : ι → Fin d → ℝ) → Ideal (MvPolynomial (PL.F2.NI v) ℂ) :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  Ideal.span
    {f : MvPolynomial (PL.F2.NI v) ℂ |
      ∃ (r : Fin (d + 2) → PT4Fin.Fct v) (c : Fin (d + 2) → ι), f = ((PL.F2.symSlack v).submatrix r c).det}
```

Uses: [`PL.F2.NI`](#def-pl-f2-ni), [`PT4Fin.Fct`](#def-pt4fin-fct), [`PL.F2.symSlack`](#def-pl-f2-symslack).

<a id="def-pl-f2-slackideal"></a>
**`PL.F2.slackIdeal`** (line 73). **the slack ideal**: the saturation by the product of all variables.

```lean
def PL.F2.slackIdeal : {ι : Type} → {d : ℕ} → (v : ι → Fin d → ℝ) → Ideal (MvPolynomial (PL.F2.NI v) ℂ) :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  {
    carrier :=
      {f : MvPolynomial (PL.F2.NI v) ℂ |
        ∃ (k : ℕ), (∏ᶠ (p : PL.F2.NI v), MvPolynomial.X p) ^ k * f ∈ PL.F2.minorIdeal v},
    add_mem' := @PL.F2.slackIdeal._proof_1 ι d v, zero_mem' := PL.F2.slackIdeal._proof_2 v,
    smul_mem' := PL.F2.slackIdeal._proof_3 v }
```

Uses: [`PL.F2.NI`](#def-pl-f2-ni), [`PL.F2.minorIdeal`](#def-pl-f2-minorideal).

<a id="def-pl-f2-istoric"></a>
**`PL.F2.IsToric`** (line 97). A toric ideal: the kernel of a map x_j -> t^(A_j) into a Laurent polynomial ring.

```lean
def PL.F2.IsToric : {σ : Type} → Ideal (MvPolynomial σ ℂ) → Prop :=
fun {σ : Type} (I : Ideal (MvPolynomial σ ℂ)) ↦
  ∃ (n : ℕ) (A : σ → Fin n → ℤ), I = RingHom.ker (MvPolynomial.aeval fun (j : σ) ↦ AddMonoidAlgebra.single (A j) 1)
```

### File `Library/DimSix/Main.lean`

<a id="def-pu6-ispolytope"></a>
**`PU6.IsPolytope`** (line 54). `v` lists, without repetition, the vertices of a `d`-dimensional convex polytope in `ℝ^d`.

```lean
def PU6.IsPolytope : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦ affineSpan ℝ (Set.range v) = ⊤ ∧ ConvexIndependent ℝ v
```

<a id="def-pu6-isface"></a>
**`PU6.IsFace`** (line 58). `Z` is the vertex set of a face of the polytope with vertices `v`: the set where a valid affine inequality is tight.

```lean
def PU6.IsFace : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Set ι → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) ↦
  ∃ (b : ℝ) (a : Fin d → ℝ),
    (∀ (i : ι), 0 ≤ b + ∑ k : Fin d, a k * v i k) ∧ Z = {i : ι | b + ∑ k : Fin d, a k * v i k = 0}
```

<a id="def-pu6-iscombiso"></a>
**`PU6.IsCombIso`** (line 62). The bijection `σ` of the vertices is an isomorphism of the face lattices: it carries faces to faces, in both directions.

```lean
def PU6.IsCombIso : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → ι ≃ κ → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) ↦
  ∀ (Z : Set ι), PU6.IsFace v Z ↔ PU6.IsFace w (⇑σ '' Z)
```

Uses: [`PU6.IsFace`](#def-pu6-isface).

<a id="def-pu6-combequiv"></a>
**`PU6.CombEquiv`** (line 66). Combinatorial equivalence.

```lean
def PU6.CombEquiv : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) ↦ ∃ (σ : ι ≃ κ), PU6.IsCombIso v w σ
```

Uses: [`PU6.IsCombIso`](#def-pu6-iscombiso).

<a id="def-pu6-isprojiso"></a>
**`PU6.IsProjIso`** (line 70). A projective transformation carries each vertex `v i` to the vertex `w (σ i)`: an invertible linear map of `ℝ × ℝ^d` carries the homogenized vertex `(1, v i)` to a positive multiple of the homogenized vertex `(1, w (σ i))`, for each `i`.

```lean
def PU6.IsProjIso : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → ι ≃ κ → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) (σ : ι ≃ κ) ↦
  ∃ (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)) (k : ι → ℝ), ∀ (i : ι), 0 < k i ∧ g (1, v i) = k i • (1, w (σ i))
```

<a id="def-pu6-projequiv"></a>
**`PU6.ProjEquiv`** (line 76). Projective equivalence: some bijection of the vertices is induced by a projective map.

```lean
def PU6.ProjEquiv : {ι κ : Type} → {d : ℕ} → (ι → Fin d → ℝ) → (κ → Fin d → ℝ) → Prop :=
fun {ι κ : Type} {d : ℕ} (v : ι → Fin d → ℝ) (w : κ → Fin d → ℝ) ↦ ∃ (σ : ι ≃ κ), PU6.IsProjIso v w σ
```

Uses: [`PU6.IsProjIso`](#def-pu6-isprojiso).

<a id="def-pu6-projectivelyunique"></a>
**`PU6.ProjectivelyUnique`** (line 80). A polytope is projectively unique when the projective transformations act transitively on its realizations with labelled vertices: for each polytope `w` and each isomorphism `σ` of the face lattices, a projective transformation carries `v i` to `w (σ i)` for all `i`.

```lean
def PU6.ProjectivelyUnique : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  ∀ (κ : Type) [Fintype κ] (w : κ → Fin d → ℝ),
    PU6.IsPolytope w → ∀ (σ : ι ≃ κ), PU6.IsCombIso v w σ → PU6.IsProjIso v w σ
```

Uses: [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PU6.IsProjIso`](#def-pu6-isprojiso), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-pu6-hpu"></a>
**`PU6.HPU`** (line 96). Homogeneous projective uniqueness (strong form: only one direction of the face correspondence is used).

```lean
def PU6.HPU : {ι E : Type} → [inst : AddCommGroup E] → [_root_.Module ℝ E] → (ι → E) → Prop :=
fun {ι E : Type} [AddCommGroup E] [_root_.Module ℝ E] (x : ι → E) ↦
  ∀ (E' : Type) [inst_2 : AddCommGroup E'] [inst_3 : _root_.Module ℝ E'] [FiniteDimensional ℝ E'],
    Module.finrank ℝ E' = Module.finrank ℝ E →
      ∀ (x' : ι → E'),
        (∀ (H : Module.Dual ℝ E),
            (∀ (i : ι), 0 ≤ H (x i)) →
              ∃ (H' : Module.Dual ℝ E'), ∀ (i : ι), 0 ≤ H' (x' i) ∧ (H' (x' i) = 0 ↔ H (x i) = 0)) →
          ∃ (g : E ≃ₗ[ℝ] E') (k : ι → ℝ), ∀ (i : ι), 0 < k i ∧ x' i = k i • g (x i)
```

<a id="def-pu6-hpoly"></a>
**`PU6.HPoly`** (line 103). Homogeneous polytopes: the vectors span, lie in an open half-space, and each of them is an exposed ray.

```lean
structure PU6.HPoly {ι E : Type} [AddCommGroup E] [_root_.Module ℝ E] (x : ι → E) : Prop
number of parameters: 5
fields:
  PU6.HPoly.span : Submodule.span ℝ (Set.range x) = ⊤
  PU6.HPoly.pos : ∃ (l : Module.Dual ℝ E), ∀ (i : ι), 0 < l (x i)
  PU6.HPoly.vert : ∀ (i : ι), ∃ (H : Module.Dual ℝ E), H (x i) = 0 ∧ ∀ (j : ι), j ≠ i → 0 < H (x j)
constructor:
  PU6.HPoly.mk {ι E : Type} [AddCommGroup E] [_root_.Module ℝ E] {x : ι → E} (span : Submodule.span ℝ (Set.range x) = ⊤)
    (pos : ∃ (l : Module.Dual ℝ E), ∀ (i : ι), 0 < l (x i))
    (vert : ∀ (i : ι), ∃ (H : Module.Dual ℝ E), H (x i) = 0 ∧ ∀ (j : ι), j ≠ i → 0 < H (x j)) : PU6.HPoly x
```

### File `Library/FinitelyManyFacets/Main.lean`

<a id="def-pt4fin-eh"></a>
**`PT4Fin.Eh`** (line 85). The space `ℝ × ℝ^d`, in which the point `x` of `ℝ^d` is the vector `(1, x)`.

```lean
@[reducible] def PT4Fin.Eh : ℕ → Type :=
fun (d : ℕ) ↦ ℝ × (Fin d → ℝ)
```

<a id="def-pt4fin-isfacet"></a>
**`PT4Fin.IsFacet`** (line 409). `Z` is the vertex set of a facet: a maximal proper face.

```lean
def PT4Fin.IsFacet : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Set ι → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) ↦
  PU6.IsFace v Z ∧ Z ≠ Set.univ ∧ ∀ (Z' : Set ι), PU6.IsFace v Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ
```

Uses: [`PU6.IsFace`](#def-pu6-isface).

<a id="def-pt4fin-hom"></a>
**`PT4Fin.hom`** (line 414). The homogenized vertices.

```lean
@[reducible] def PT4Fin.hom : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → ι → PT4Fin.Eh d :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (i : ι) ↦ (1, v i)
```

Uses: [`PT4Fin.Eh`](#def-pt4fin-eh).

<a id="def-pt4fin-fct"></a>
**`PT4Fin.Fct`** (line 420). The faces of rank `d` (affine dimension `d - 1`).

```lean
@[reducible] def PT4Fin.Fct : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Type :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  { Z : Set ι // PU6.IsFace v Z ∧ Module.finrank ℝ ↥(Submodule.span ℝ (PT4Fin.hom v '' Z)) = d }
```

Uses: [`PT4Fin.hom`](#def-pt4fin-hom), [`PU6.IsFace`](#def-pu6-isface), [`PT4Fin.Eh`](#def-pt4fin-eh).

### File `Library/FlagCounterexample/End.lean`

<a id="def-pt4-acn-co"></a>
**`PT4.Acn.co`** (line 80). The coefficients of the six caps of the gadget.

```lean
def PT4.Acn.co : Fin 6 → Fin 5 → ℤ :=
![![17, 78, 201, -612, 1444], ![19, 81, 39, -1047, 3212], ![7, 8, -41, 30, 52], ![18, 5, 84, 19, 66],
  ![120, 289, -240, -1141, 12], ![40, 21, 0, -105, -4]]
```

<a id="def-pt4-acn-pz"></a>
**`PT4.Acn.Pz`** (line 84). The value of the cap with the number `κ` of the gadget at a grid point with integer coordinates: the polynomial with the coefficients `co κ`.

```lean
def PT4.Acn.Pz : Fin 6 → ℤ → ℤ → ℤ :=
fun (κ : Fin 6) (x z : ℤ) ↦
  PT4.Acn.co κ 0 * x ^ 2 + PT4.Acn.co κ 1 * z ^ 2 + PT4.Acn.co κ 2 * x + PT4.Acn.co κ 3 * z + PT4.Acn.co κ 4
```

Uses: [`PT4.Acn.co`](#def-pt4-acn-co).

<a id="def-pt4-acn-mk"></a>
**`PT4.Acn.mk`** (line 90). The cap with the coefficients `co κ`, moved by (x0, z0).

```lean
def PT4.Acn.mk : Fin 6 → ℝ → ℝ → PT4.Arith.Ell :=
fun (κ : Fin 6) (x0 z0 : ℝ) ↦
  { la := ↑(PT4.Acn.co κ 0), mu := ↑(PT4.Acn.co κ 1),
    rho :=
      ↑(PT4.Acn.co κ 2) ^ 2 / (4 * ↑(PT4.Acn.co κ 0)) + ↑(PT4.Acn.co κ 3) ^ 2 / (4 * ↑(PT4.Acn.co κ 1)) -
        ↑(PT4.Acn.co κ 4),
    c := x0 - ↑(PT4.Acn.co κ 2) / (2 * ↑(PT4.Acn.co κ 0)), d := z0 - ↑(PT4.Acn.co κ 3) / (2 * ↑(PT4.Acn.co κ 1)) }
```

Uses: [`PT4.Acn.co`](#def-pt4-acn-co), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-acn-sk"></a>
**`PT4.Acn.sk`** (line 167). The first grid coordinates of the seven points of the gadget, each plus 2, so that no number is negative (this file lists the points in another order than Table 12.1).

```lean
def PT4.Acn.sk : Fin 7 → ℕ :=
![2, 0, 3, 0, 1, 3, 0]
```

<a id="def-pt4-acn-sr"></a>
**`PT4.Acn.sr`** (line 169). The second grid coordinates of the seven points of the gadget (this file lists the points in another order than Table 12.1).

```lean
def PT4.Acn.sr : Fin 7 → ℕ :=
![0, 3, 4, 4, 5, 0, 1]
```

<a id="def-pt4-acn-s1"></a>
**`PT4.Acn.s1`** (line 171). The number of the first cap that has the value 0 at each of the seven points; the numbers 0 to 5 stand for the caps `R_1, R_2, R_3, R_4, W_1, W_2`.

```lean
def PT4.Acn.s1 : Fin 7 → Fin 6 :=
![4, 4, 4, 0, 1, 2, 3]
```

<a id="def-pt4-acn-s2"></a>
**`PT4.Acn.s2`** (line 173). The number of the second cap that has the value 0 at each of the seven points, with the same numbers for the caps.

```lean
def PT4.Acn.s2 : Fin 7 → Fin 6 :=
![5, 5, 5, 5, 5, 4, 4]
```

<a id="def-pt4-acn-gi"></a>
**`PT4.Acn.Gi`** (line 189). The names of the caps of `P(a,b)`: a copy `(i,j)` of the gadget and one of its six caps.

```lean
@[reducible] def PT4.Acn.Gi : ℕ → ℕ → Type :=
fun (a b : ℕ) ↦ Fin a × Fin b × Fin 6
```

<a id="def-pt4-acn-gs"></a>
**`PT4.Acn.Gs`** (line 191). The names of the special points of `P(a,b)`: a copy `(i,j)` of the gadget and one of its seven points.

```lean
@[reducible] def PT4.Acn.Gs : ℕ → ℕ → Type :=
fun (a b : ℕ) ↦ Fin a × Fin b × Fin 7
```

<a id="def-pt4-acn-gad"></a>
**`PT4.Acn.gad`** (line 193). The caps of the `a·b` copies of the gadget.

```lean
def PT4.Acn.gad : (a b : ℕ) → PT4.Acn.Gi a b → PT4.Arith.Ell :=
fun (a b : ℕ) (g : PT4.Acn.Gi a b) ↦ PT4.Acn.mk g.2.2 (12 + 17 * ↑↑g.1) (6 + 14 * ↑↑g.2.1)
```

Uses: [`PT4.Acn.mk`](#def-pt4-acn-mk), [`PT4.Acn.Gi`](#def-pt4-acn-gi), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-acn-pk"></a>
**`PT4.Acn.pk`** (line 335). The column of the special point: `10 + 17i` plus its column in the gadget (`sk`), for the copy `(i,j)`.

```lean
def PT4.Acn.pk : {a b : ℕ} → PT4.Acn.Gs a b → ℕ :=
fun {a b : ℕ} (s : PT4.Acn.Gs a b) ↦ 10 + 17 * ↑s.1 + PT4.Acn.sk s.2.2
```

Uses: [`PT4.Acn.Gs`](#def-pt4-acn-gs), [`PT4.Acn.sk`](#def-pt4-acn-sk).

<a id="def-pt4-acn-pr"></a>
**`PT4.Acn.pr`** (line 337). The row of the special point: `6 + 14j` plus its row in the gadget (`sr`), for the copy `(i,j)`.

```lean
def PT4.Acn.pr : {a b : ℕ} → PT4.Acn.Gs a b → ℕ :=
fun {a b : ℕ} (s : PT4.Acn.Gs a b) ↦ 6 + 14 * ↑s.2.1 + PT4.Acn.sr s.2.2
```

Uses: [`PT4.Acn.Gs`](#def-pt4-acn-gs), [`PT4.Acn.sr`](#def-pt4-acn-sr).

<a id="def-pt4-acn-p1"></a>
**`PT4.Acn.p1`** (line 339). The first of the two caps that have the value 0 at the special point, in the same copy of the gadget.

```lean
def PT4.Acn.p1 : {a b : ℕ} → PT4.Acn.Gs a b → PT4.Acn.Gi a b :=
fun {a b : ℕ} (s : PT4.Acn.Gs a b) ↦ (s.1, s.2.1, PT4.Acn.s1 s.2.2)
```

Uses: [`PT4.Acn.s1`](#def-pt4-acn-s1), [`PT4.Acn.Gs`](#def-pt4-acn-gs), [`PT4.Acn.Gi`](#def-pt4-acn-gi).

<a id="def-pt4-acn-p2"></a>
**`PT4.Acn.p2`** (line 341). The second of the two caps that have the value 0 at the special point, in the same copy of the gadget.

```lean
def PT4.Acn.p2 : {a b : ℕ} → PT4.Acn.Gs a b → PT4.Acn.Gi a b :=
fun {a b : ℕ} (s : PT4.Acn.Gs a b) ↦ (s.1, s.2.1, PT4.Acn.s2 s.2.2)
```

Uses: [`PT4.Acn.s2`](#def-pt4-acn-s2), [`PT4.Acn.Gs`](#def-pt4-acn-gs), [`PT4.Acn.Gi`](#def-pt4-acn-gi).

<a id="def-pt4-acn-acn"></a>
**`PT4.Acn.acn`** (line 628). THE POLYTOPE P(a,b): the host on the grid 0..17a+101, 0..14b+101 with a*b acnode gadgets.

```lean
def PT4.Acn.acn : (a b : ℕ) → PT4.Arith.Vtx (PT4.Acn.Gi a b) (17 * a + 1) (14 * b + 1) ∅ → Fin 4 → ℝ :=
fun (a b : ℕ) ↦ PT4.Arith.pol (17 * a + 1) (14 * b + 1) ∅ (PT4.Acn.gad a b)
```

Uses: [`PT4.Acn.gad`](#def-pt4-acn-gad), [`PT4.Arith.Vtx`](#def-pt4-arith-vtx), [`PT4.Arith.pol`](#def-pt4-arith-pol), [`PT4.Acn.Gi`](#def-pt4-acn-gi).

### File `Library/FlagCounterexample/Poly.lean`

<a id="def-pt4-acn-si"></a>
**`PT4.Acn.SI`** (line 388). The vertices on the facet of the special point s: the sides v_k, u_(r-1), u_r and two caps.

```lean
def PT4.Acn.SI : {ι : Type} →
  {N1 M1 : ℕ} → {σ : Type} → (σ → ℕ) → (σ → ℕ) → (σ → ι) → (σ → ι) → σ → PT4.Arith.Vtx ι N1 M1 ∅ → Prop :=
fun {ι : Type} {N1 M1 : ℕ} {σ : Type} (k r : σ → ℕ) (c₁ c₂ : σ → ι) (s : σ) (x : PT4.Arith.Vtx ι N1 M1 ∅) ↦
  match x with
  | Sum.inl i => i.val = k s
  | Sum.inr (Sum.inl j) => j.val + 1 = r s ∨ j.val = r s
  | Sum.inr (Sum.inr (Sum.inl i)) => i = c₁ s ∨ i = c₂ s
  | Sum.inr (Sum.inr (Sum.inr val)) => False
```

Uses: [`PT4.Arith.mm`](#def-pt4-arith-mm), [`PT4.Arith.Vtx`](#def-pt4-arith-vtx), [`PT4.Arith.Ix0.Ok`](#def-pt4-arith-ix0-ok), [`PT4.Arith.Ix0`](#def-pt4-arith-ix0), [`PT4.Arith.nn`](#def-pt4-arith-nn).

### File `Library/FlagInequality/Core.lean`

<a id="def-pt4flagc-pt"></a>
**`PT4FlagC.pt`** (line 136). The coordinates of all points and all forms.

```lean
def PT4FlagC.pt : {ι Φ : Type} → {r : ℕ} → (ι → Fin r → ℂ) → (Φ → Fin r → ℂ) → (ι ⊕ Φ) × Fin r → ℂ :=
fun {ι Φ : Type} {r : ℕ} (x : ι → Fin r → ℂ) (a : Φ → Fin r → ℂ) (s : (ι ⊕ Φ) × Fin r) ↦ Sum.elim x a s.1 s.2
```

<a id="def-pt4flagc-equivalent"></a>
**`PT4FlagC.Equivalent`** (line 139). Points and forms are equivalent: one linear isomorphism and one factor for each point and each form.

```lean
def PT4FlagC.Equivalent : {ι Φ : Type} →
  {r : ℕ} → (ι → Fin r → ℂ) → (Φ → Fin r → ℂ) → (ι → Fin r → ℂ) → (Φ → Fin r → ℂ) → Prop :=
fun {ι Φ : Type} {r : ℕ} (x : ι → Fin r → ℂ) (a : Φ → Fin r → ℂ) (x' : ι → Fin r → ℂ) (a' : Φ → Fin r → ℂ) ↦
  ∃ (g : (Fin r → ℂ) ≃ₗ[ℂ] Fin r → ℂ) (c : ι → ℂ) (d : Φ → ℂ),
    (∀ (i : ι), c i ≠ 0 ∧ x' i = c i • g (x i)) ∧ ∀ (F : Φ), d F ≠ 0 ∧ ∀ (y : Fin r → ℂ), a' F ⬝ᵥ g y = d F * a F ⬝ᵥ y
```

<a id="def-pt4flagc-val"></a>
**`PT4FlagC.val`** (line 151). The value of a form at a point, as a polynomial.

```lean
def PT4FlagC.val : {ι Φ : Type} → {r : ℕ} → Φ → ι → MvPolynomial ((ι ⊕ Φ) × Fin r) ℂ :=
fun {ι Φ : Type} {r : ℕ} (F : Φ) (i : ι) ↦ ∑ k : Fin r, MvPolynomial.X (Sum.inr F, k) * MvPolynomial.X (Sum.inl i, k)
```

<a id="def-pt4flagc-edgepoly"></a>
**`PT4FlagC.edgePoly`** (line 158). The normalizing equation of an edge.

```lean
def PT4FlagC.edgePoly : {ι Φ : Type} →
  {r : ℕ} → (ι → Fin r → ℂ) → (Φ → Fin r → ℂ) → ι ⊕ Φ → ι ⊕ Φ → MvPolynomial ((ι ⊕ Φ) × Fin r) ℂ :=
fun {ι Φ : Type} {r : ℕ} (x : ι → Fin r → ℂ) (a : Φ → Fin r → ℂ) (x_1 x_2 : ι ⊕ Φ) ↦
  match x_1, x_2 with
  | Sum.inl i, Sum.inr F => PT4FlagC.val F i - MvPolynomial.C (a F ⬝ᵥ x i)
  | Sum.inr F, Sum.inl i => PT4FlagC.val F i - MvPolynomial.C (a F ⬝ᵥ x i)
  | x, x_3 => 0
```

Uses: [`PT4FlagC.val`](#def-pt4flagc-val).

### File `Library/FlagInequality/Main.lean`

<a id="def-pt4flagp-ispyramid"></a>
**`PT4FlagP.IsPyramid`** (line 91). `v` is a pyramid: some facet contains all vertices but one.

```lean
def PT4FlagP.IsPyramid : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦ ∃ (i : ι), PT4Fin.IsFacet v {j : ι | j ≠ i}
```

Uses: [`PT4Fin.IsFacet`](#def-pt4fin-isfacet).

<a id="def-pt4flagp-cx"></a>
**`PT4FlagP.cx`** (line 211). The homogeneous coordinates `(1, v i)` of the vertices, as complex vectors.

```lean
def PT4FlagP.cx : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → ι → Fin (d + 1) → ℂ :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (i : ι) ↦ Fin.cons 1 fun (k : Fin d) ↦ ↑(v i k)
```

<a id="def-pt4flagp-cf"></a>
**`PT4FlagP.cf`** (line 214). The coefficients `(b, a)` of the affine form `b + ∑ a_k y_k`, as a complex vector.

```lean
def PT4FlagP.cf : {d : ℕ} → ℝ → (Fin d → ℝ) → Fin (d + 1) → ℂ :=
fun {d : ℕ} (b : ℝ) (a : Fin d → ℝ) ↦ Fin.cons ↑b fun (k : Fin d) ↦ ↑(a k)
```

<a id="def-pt4flagp-facetforms"></a>
**`PT4FlagP.FacetForms`** (line 221). `b F + ∑ a_F y >= 0` are the inequalities of the facets of `v`.

```lean
def PT4FlagP.FacetForms : {ι : Type} →
  {d : ℕ} → (v : ι → Fin d → ℝ) → (PT4Fin.Fct v → ℝ) → (PT4Fin.Fct v → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (b : PT4Fin.Fct v → ℝ) (a : PT4Fin.Fct v → Fin d → ℝ) ↦
  ∀ (F : PT4Fin.Fct v) (i : ι), 0 ≤ b F + ∑ k : Fin d, a F k * v i k ∧ (b F + ∑ k : Fin d, a F k * v i k = 0 ↔ i ∈ ↑F)
```

Uses: [`PT4Fin.hom`](#def-pt4fin-hom), [`PU6.IsFace`](#def-pu6-isface), [`PT4Fin.Fct`](#def-pt4fin-fct), [`PT4Fin.Eh`](#def-pt4fin-eh).

<a id="def-pt4flagp-complexisolated"></a>
**`PT4FlagP.ComplexIsolated`** (line 225). **Isolated over the complex numbers.** There is a polynomial `h` in the coordinates of the points and forms, not zero at the vertices and facet forms of `v`, such that all complex points `x'` and forms `a'` with the incidences of `v` and with `h ≠ 0` are equivalent to those of `v` (one linear isomorphism, one factor for each point and each form).

```lean
def PT4FlagP.ComplexIsolated : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  ∃ (b : PT4Fin.Fct v → ℝ) (a : PT4Fin.Fct v → Fin d → ℝ),
    PT4FlagP.FacetForms v b a ∧
      ∃ (h : MvPolynomial ((ι ⊕ PT4Fin.Fct v) × Fin (d + 1)) ℂ),
        (MvPolynomial.eval (PT4FlagC.pt (PT4FlagP.cx v) fun (F : PT4Fin.Fct v) ↦ PT4FlagP.cf (b F) (a F))) h ≠ 0 ∧
          ∀ (x' : ι → Fin (d + 1) → ℂ) (a' : PT4Fin.Fct v → Fin (d + 1) → ℂ),
            (∀ (F : PT4Fin.Fct v), ∀ i ∈ ↑F, a' F ⬝ᵥ x' i = 0) →
              (MvPolynomial.eval (PT4FlagC.pt x' a')) h ≠ 0 →
                PT4FlagC.Equivalent (PT4FlagP.cx v) (fun (F : PT4Fin.Fct v) ↦ PT4FlagP.cf (b F) (a F)) x' a'
```

Uses: [`PT4FlagC.Equivalent`](#def-pt4flagc-equivalent), [`PT4FlagP.FacetForms`](#def-pt4flagp-facetforms), [`PT4FlagC.pt`](#def-pt4flagc-pt), [`PT4Fin.hom`](#def-pt4fin-hom), [`PU6.IsFace`](#def-pu6-isface), [`PT4Fin.Fct`](#def-pt4fin-fct), [`PT4Fin.Eh`](#def-pt4fin-eh), [`PT4FlagP.cx`](#def-pt4flagp-cx), [`PT4FlagP.cf`](#def-pt4flagp-cf).

### File `Library/GridForms/EdgeFacets.lean`

<a id="def-pt4-papform-ccab"></a>
**`PT4.PapForm.CCab`** (line 40). The set C of caps of P(a,b).

```lean
def PT4.PapForm.CCab : ℕ → ℕ → Set PT4.Arith.Ell :=
fun (a b : ℕ) ↦ PT4.PapForm.C0 (17 * a + 1) (14 * b + 1) ∅ ∪ Set.range (PT4.Acn.gad a b)
```

Uses: [`PT4.Acn.gad`](#def-pt4-acn-gad), [`PT4.Acn.Gi`](#def-pt4-acn-gi), [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.PapForm.C0`](#def-pt4-papform-c0).

<a id="def-pt4-papform-cpy"></a>
**`PT4.PapForm.cpy`** (line 92). A cap of the copy (i,j) as an element of C.

```lean
def PT4.PapForm.cpy : {a b : ℕ} → Fin a → Fin b → Fin 6 → ↑(PT4.PapForm.CCab a b) :=
fun {a b : ℕ} (i : Fin a) (j : Fin b) (κ : Fin 6) ↦ ⟨PT4.Acn.gad a b (i, j, κ), PT4.PapForm.cpy._proof_1 i j κ⟩
```

Uses: [`PT4.Acn.gad`](#def-pt4-acn-gad), [`PT4.PapForm.CCab`](#def-pt4-papform-ccab), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

### File `Library/GridForms/Facets.lean`

<a id="def-pt4-papform-isfacet"></a>
**`PT4.PapForm.IsFacet`** (line 28). Z is the vertex set of a facet of the polytope with the vertices v: a face whose affine span has dimension d - 1.

```lean
def PT4.PapForm.IsFacet : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → Set ι → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (Z : Set ι) ↦
  PU6.IsFace v Z ∧ Module.finrank ℝ ↥(vectorSpan ℝ (v '' Z)) + 1 = d
```

Uses: [`PU6.IsFace`](#def-pu6-isface).

### File `Library/GridForms/FiveVertices.lean`

<a id="def-pt4-papform-edgeval"></a>
**`PT4.PapForm.edgeVal`** (line 43). (12.4): the value F[e] at the point e = (k + tau, l) inside the grid edge of (k,l), (k+1,l).

```lean
def PT4.PapForm.edgeVal : ℝ → ℝ → ℝ → (ℝ → ℝ → ℝ) → ℝ :=
fun (k τ l : ℝ) (F : ℝ → ℝ → ℝ) ↦ (1 - τ) * F k l + τ * F (k + 1) l
```

<a id="def-pt4-papform-kk"></a>
**`PT4.PapForm.kk`** (line 46). The first grid coordinates `k` of the seven points `s_1, …, s_7` of Table 12.1; the point is `(k + τ, l)`.

```lean
def PT4.PapForm.kk : Fin 7 → ℤ :=
![0, -2, 1, 1, -2, -2, -1]
```

<a id="def-pt4-papform-nt"></a>
**`PT4.PapForm.nt`** (line 49). The positions of the seven points of Table 12.1 inside their grid edges, in twentieths.

```lean
def PT4.PapForm.nt : Fin 7 → ℤ :=
![2, 5, 8, 18, 4, 12, 18]
```

<a id="def-pt4-papform-tt"></a>
**`PT4.PapForm.tt`** (line 51). The positions `τ` of the seven points `s_1, …, s_7` of Table 12.1 inside their grid edges: the numbers `nt` divided by 20.

```lean
def PT4.PapForm.tt : Fin 7 → ℝ :=
fun (ν : Fin 7) ↦ ↑(PT4.PapForm.nt ν) / 20
```

Uses: [`PT4.PapForm.nt`](#def-pt4-papform-nt).

<a id="def-pt4-papform-ll"></a>
**`PT4.PapForm.ll`** (line 53). The second grid coordinates `l` of the seven points of Table 12.1.

```lean
def PT4.PapForm.ll : Fin 7 → ℤ :=
![0, 3, 4, 0, 1, 4, 5]
```

<a id="def-pt4-papform-z1"></a>
**`PT4.PapForm.z1`** (line 55). The first of the two caps that have the value 0 at the point `s_ν`; the numbers 0 to 5 stand for the caps `R_1, R_2, R_3, R_4, W_1, W_2`.

```lean
def PT4.PapForm.z1 : Fin 7 → Fin 6 :=
![4, 4, 4, 2, 3, 0, 1]
```

<a id="def-pt4-papform-z2"></a>
**`PT4.PapForm.z2`** (line 58). The second of the two caps that have the value 0 at the point `s_ν`; the numbers 0 to 5 stand for the caps `R_1, R_2, R_3, R_4, W_1, W_2`.

```lean
def PT4.PapForm.z2 : Fin 7 → Fin 6 :=
![5, 5, 5, 4, 4, 5, 5]
```

<a id="def-pt4-papform-kc"></a>
**`PT4.PapForm.kC`** (line 71). The first grid coordinate of the point `s_ν` in the copy `(i,j)` of the gadget: `12 + 17i` plus its value in the gadget.

```lean
def PT4.PapForm.kC : {a : ℕ} → Fin a → Fin 7 → ℤ :=
fun {a : ℕ} (i : Fin a) (ν : Fin 7) ↦ 12 + 17 * ↑↑i + PT4.PapForm.kk ν
```

Uses: [`PT4.PapForm.kk`](#def-pt4-papform-kk).

<a id="def-pt4-papform-lc"></a>
**`PT4.PapForm.lC`** (line 74). The second grid coordinate of the point `s_ν` in the copy `(i,j)` of the gadget: `6 + 14j` plus its value in the gadget.

```lean
def PT4.PapForm.lC : {b : ℕ} → Fin b → Fin 7 → ℤ :=
fun {b : ℕ} (j : Fin b) (ν : Fin 7) ↦ 6 + 14 * ↑↑j + PT4.PapForm.ll ν
```

Uses: [`PT4.PapForm.ll`](#def-pt4-papform-ll).

### File `Library/GridForms/Grid.lean`

<a id="def-pt4-papform-fn"></a>
**`PT4.PapForm.fn`** (line 37). The function f(x) + g(z) with the coefficients e of 1, x, x^2, z, z^2.

```lean
def PT4.PapForm.fn : (Fin 5 → ℝ) → ℝ → ℝ → ℝ :=
fun (e : Fin 5 → ℝ) (x z : ℝ) ↦ e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2
```

<a id="def-pt4-papform-iscap"></a>
**`PT4.PapForm.IsCap`** (line 44). A cap: the three factors are positive.

```lean
def PT4.PapForm.IsCap : PT4.Arith.Ell → Prop :=
fun (w : PT4.Arith.Ell) ↦ 0 < w.la ∧ 0 < w.mu ∧ 0 < w.rho
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-papform-openc"></a>
**`PT4.PapForm.OpenC`** (line 51). A cell is open if it lies in no hole of a cap of CC.

```lean
def PT4.PapForm.OpenC : (ℕ → ℝ) → (ℕ → ℝ) → Set PT4.Arith.Ell → ℕ → ℕ → Prop :=
fun (x z : ℕ → ℝ) (CC : Set PT4.Arith.Ell) (t r : ℕ) ↦ ∀ w ∈ CC, ¬w.F (x t) (z r) < 0
```

Uses: [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-papform-g1"></a>
**`PT4.PapForm.G1`** (line 54). Condition (G1): the hole of each cap is not empty, the holes of different caps are disjoint, and each rim cell is open.

```lean
def PT4.PapForm.G1 : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Set PT4.Arith.Ell → Prop :=
fun (n m : ℕ) (x z : ℕ → ℝ) (CC : Set PT4.Arith.Ell) ↦
  (∀ w ∈ CC, ∃ (t : ℕ) (r : ℕ), t < n ∧ r < m ∧ w.F (x t) (z r) < 0) ∧
    (∀ w ∈ CC, ∀ w' ∈ CC, w ≠ w' → ∀ (t r : ℕ), t < n → r < m → ¬(w.F (x t) (z r) < 0 ∧ w'.F (x t) (z r) < 0)) ∧
      ∀ w ∈ CC, ∀ (t r : ℕ), t < n → r < m → w.F (x t) (z r) = 0 → PT4.PapForm.OpenC x z CC t r
```

Uses: [`PT4.PapForm.OpenC`](#def-pt4-papform-openc), [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-papform-g2"></a>
**`PT4.PapForm.G2`** (line 59). Condition (G2): each row and each column has at least three open cells.

```lean
def PT4.PapForm.G2 : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Set PT4.Arith.Ell → Prop :=
fun (n m : ℕ) (x z : ℕ → ℝ) (CC : Set PT4.Arith.Ell) ↦
  (∀ r < m, 3 ≤ {t : ℕ | t < n ∧ PT4.PapForm.OpenC x z CC t r}.ncard) ∧
    ∀ t < n, 3 ≤ {r : ℕ | r < m ∧ PT4.PapForm.OpenC x z CC t r}.ncard
```

Uses: [`PT4.PapForm.OpenC`](#def-pt4-papform-openc), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-papform-nb"></a>
**`PT4.PapForm.Nb`** (line 62). i and i' are neighbours modulo n.

```lean
def PT4.PapForm.Nb : ℕ → ℕ → ℕ → Prop :=
fun (n i i' : ℕ) ↦ i + 1 ≡ i' [MOD n] ∨ i' + 1 ≡ i [MOD n]
```

<a id="def-pt4-papform-g3r"></a>
**`PT4.PapForm.G3r`** (line 65). Condition (G3) for the rows: for each row that is not the first or the last there are three pairs of neighbouring columns, no two of them equal or neighbours, and for each pair a cap whose rim contains its four cells in the row before and the row after, and these cells are open.

```lean
def PT4.PapForm.G3r : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Set PT4.Arith.Ell → Prop :=
fun (n m : ℕ) (x z : ℕ → ℝ) (CC : Set PT4.Arith.Ell) ↦
  ∀ (r : ℕ),
    1 ≤ r →
      r + 2 ≤ m →
        ∃ (i : Fin 3 → ℕ),
          (∀ (k : Fin 3), i k + 2 ≤ n) ∧
            (∀ (k l : Fin 3), k ≠ l → i k ≠ i l ∧ ¬PT4.PapForm.Nb n (i k) (i l)) ∧
              ∀ (k : Fin 3),
                ∃ w ∈ CC,
                  ∀ (a : ℕ),
                    a = i k ∨ a = i k + 1 →
                      ∀ (b : ℕ), b = r - 1 ∨ b = r + 1 → PT4.PapForm.OpenC x z CC a b ∧ w.F (x a) (z b) = 0
```

Uses: [`PT4.PapForm.Nb`](#def-pt4-papform-nb), [`PT4.PapForm.OpenC`](#def-pt4-papform-openc), [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-papform-g3c"></a>
**`PT4.PapForm.G3c`** (line 69). Condition (G3) for the columns: as for the rows, with rows and columns exchanged.

```lean
def PT4.PapForm.G3c : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Set PT4.Arith.Ell → Prop :=
fun (n m : ℕ) (x z : ℕ → ℝ) (CC : Set PT4.Arith.Ell) ↦
  ∀ (t : ℕ),
    1 ≤ t →
      t + 2 ≤ n →
        ∃ (j : Fin 3 → ℕ),
          (∀ (k : Fin 3), j k + 2 ≤ m) ∧
            (∀ (k l : Fin 3), k ≠ l → j k ≠ j l ∧ ¬PT4.PapForm.Nb m (j k) (j l)) ∧
              ∀ (k : Fin 3),
                ∃ w ∈ CC,
                  ∀ (a : ℕ),
                    a = t - 1 ∨ a = t + 1 →
                      ∀ (b : ℕ), b = j k ∨ b = j k + 1 → PT4.PapForm.OpenC x z CC a b ∧ w.F (x a) (z b) = 0
```

Uses: [`PT4.PapForm.Nb`](#def-pt4-papform-nb), [`PT4.PapForm.OpenC`](#def-pt4-papform-openc), [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-papform-g3"></a>
**`PT4.PapForm.G3`** (line 73). Condition (G3), for the rows and for the columns: for each row that is not the first or the last there are three pairs of neighbouring columns, no two of them equal or neighbours, and for each pair a cap whose rim contains its four cells in the row before and the row after, and these cells are open; the same holds with rows and columns exchanged.

```lean
def PT4.PapForm.G3 : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Set PT4.Arith.Ell → Prop :=
fun (n m : ℕ) (x z : ℕ → ℝ) (CC : Set PT4.Arith.Ell) ↦ PT4.PapForm.G3r n m x z CC ∧ PT4.PapForm.G3c n m x z CC
```

Uses: [`PT4.PapForm.G3c`](#def-pt4-papform-g3c), [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.PapForm.G3r`](#def-pt4-papform-g3r).

<a id="def-pt4-papform-join"></a>
**`PT4.PapForm.Join`** (line 76). Two open cells are joined: one row or one column.

```lean
def PT4.PapForm.Join : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Set PT4.Arith.Ell → ℕ × ℕ → ℕ × ℕ → Prop :=
fun (n m : ℕ) (x z : ℕ → ℝ) (CC : Set PT4.Arith.Ell) (p q : ℕ × ℕ) ↦
  (p.1 < n ∧ p.2 < m ∧ PT4.PapForm.OpenC x z CC p.1 p.2) ∧
    (q.1 < n ∧ q.2 < m ∧ PT4.PapForm.OpenC x z CC q.1 q.2) ∧ (p.1 = q.1 ∨ p.2 = q.2)
```

Uses: [`PT4.PapForm.OpenC`](#def-pt4-papform-openc), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-papform-g4"></a>
**`PT4.PapForm.G4`** (line 79). (G4): the graph of the open cells is connected.

```lean
def PT4.PapForm.G4 : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Set PT4.Arith.Ell → Prop :=
fun (n m : ℕ) (x z : ℕ → ℝ) (CC : Set PT4.Arith.Ell) ↦
  ∀ (p q : ℕ × ℕ),
    p.1 < n ∧ p.2 < m ∧ PT4.PapForm.OpenC x z CC p.1 p.2 →
      q.1 < n ∧ q.2 < m ∧ PT4.PapForm.OpenC x z CC q.1 q.2 → Relation.ReflTransGen (PT4.PapForm.Join n m x z CC) p q
```

Uses: [`PT4.PapForm.OpenC`](#def-pt4-papform-openc), [`PT4.PapForm.Join`](#def-pt4-papform-join), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-papform-rigid"></a>
**`PT4.PapForm.Rigid`** (line 82). w is rigid: each function of F that is 0 on the rim of w is a multiple of w.

```lean
def PT4.PapForm.Rigid : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → PT4.Arith.Ell → Prop :=
fun (n m : ℕ) (x z : ℕ → ℝ) (w : PT4.Arith.Ell) ↦
  ∀ (e : Fin 5 → ℝ),
    (∀ (t r : ℕ), t < n → r < m → w.F (x t) (z r) = 0 → PT4.PapForm.fn e (x t) (z r) = 0) → ∃ (k : ℝ), e = k • w.vec
```

Uses: [`PT4.Arith.Ell.vec`](#def-pt4-arith-ell-vec), [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f), [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.PapForm.fn`](#def-pt4-papform-fn).

### File `Library/GridForms/Host.lean`

<a id="def-pt4-papform-dat"></a>
**`PT4.PapForm.Dat`** (line 56). The conditions of Definition 10.1 on N1, M1, Y and on the finite set C1 of caps, without (A1) to (A4).

```lean
structure PT4.PapForm.Dat (N1 M1 : ℕ) (Y : Finset ℝ) (C1 : Set PT4.Arith.Ell) : Prop
number of parameters: 4
fields:
  PT4.PapForm.Dat.n1 : 1 ≤ N1
  PT4.PapForm.Dat.m1 : 1 ≤ M1
  PT4.PapForm.Dat.y : ∀ y ∈ Y, 0 < y ∧ y < ↑N1 ∧ ∀ (k : ℤ), y ≠ ↑k
  PT4.PapForm.Dat.fin : C1.Finite
  PT4.PapForm.Dat.cap : ∀ w ∈ C1, PT4.PapForm.IsCap w
constructor:
  PT4.PapForm.Dat.mk {N1 M1 : ℕ} {Y : Finset ℝ} {C1 : Set PT4.Arith.Ell} (n1 : 1 ≤ N1) (m1 : 1 ≤ M1)
    (y : ∀ y ∈ Y, 0 < y ∧ y < ↑N1 ∧ ∀ (k : ℤ), y ≠ ↑k) (fin : C1.Finite) (cap : ∀ w ∈ C1, PT4.PapForm.IsCap w) :
    PT4.PapForm.Dat N1 M1 Y C1
```

Uses: [`PT4.PapForm.IsCap`](#def-pt4-papform-iscap), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-papform-a1"></a>
**`PT4.PapForm.A1`** (line 64). Condition (A1): each cap of `C1` is positive where `x ≥ N1` or `z ≥ M1`.

```lean
def PT4.PapForm.A1 : ℕ → ℕ → Set PT4.Arith.Ell → Prop :=
fun (N1 M1 : ℕ) (C1 : Set PT4.Arith.Ell) ↦ ∀ w ∈ C1, ∀ (x z : ℝ), ↑N1 ≤ x ∨ ↑M1 ≤ z → 0 < w.F x z
```

Uses: [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-papform-a2"></a>
**`PT4.PapForm.A2`** (line 67). Condition (A2), on the cells of the system: the hole of each cap in `C1` is not empty, the holes of different caps are disjoint, and no rim cell of a cap in `C1` lies in a hole of a cap in `C1`.

```lean
def PT4.PapForm.A2 : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Set PT4.Arith.Ell → Prop :=
fun (n m : ℕ) (x z : ℕ → ℝ) (C1 : Set PT4.Arith.Ell) ↦
  (∀ w ∈ C1, ∃ (t : ℕ) (r : ℕ), t < n ∧ r < m ∧ w.F (x t) (z r) < 0) ∧
    (∀ w ∈ C1, ∀ w' ∈ C1, w ≠ w' → ∀ (t r : ℕ), t < n → r < m → ¬(w.F (x t) (z r) < 0 ∧ w'.F (x t) (z r) < 0)) ∧
      ∀ w ∈ C1, ∀ w' ∈ C1, ∀ (t r : ℕ), t < n → r < m → ¬(w.F (x t) (z r) = 0 ∧ w'.F (x t) (z r) < 0)
```

Uses: [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-papform-row"></a>
**`PT4.PapForm.row`** (line 72). The rows 0, 1, 2, ..

```lean
def PT4.PapForm.row : ℕ → ℝ :=
fun (r : ℕ) ↦ ↑r
```

### File `Library/GridForms/HostCaps.lean`

<a id="def-pt4-papform-pj"></a>
**`PT4.PapForm.pj`** (line 55). The number of the first column of the block that serves the row `j`: `N1 + 60` for `M1 + 57 ≤ j ≤ M1 + 97`, and `N1` for all other rows.

```lean
def PT4.PapForm.pj : ℕ → ℕ → ℕ → ℕ :=
fun (N1 M1 j : ℕ) ↦ if M1 + 57 ≤ j ∧ j ≤ M1 + 97 then N1 + 60 else N1
```

<a id="def-pt4-papform-qx"></a>
**`PT4.PapForm.qx`** (line 59). The number of the first row of the block that serves the column `x`: `M1 + 60` for `N1 - 3 ≤ x ≤ N1 + 37`, and `M1` for all other columns.

```lean
def PT4.PapForm.qx : ℕ → ℕ → ℝ → ℕ :=
fun (N1 M1 : ℕ) (x : ℝ) ↦ if ↑N1 - 3 ≤ x ∧ x ≤ ↑N1 + 37 then M1 + 60 else M1
```

<a id="def-pt4-papform-dcol"></a>
**`PT4.PapForm.Dcol`** (line 62). The cap `D'_x(j)` of (10.1) for the column with the number `t`.

```lean
def PT4.PapForm.Dcol : ℕ → Finset ℝ → ℕ → ℕ → PT4.Arith.Ell :=
fun (N1 : ℕ) (Y : Finset ℝ) (t j : ℕ) ↦
  PT4.Arith.eC (PT4.Arith.col N1 Y (t - 1)) (PT4.Arith.col N1 Y t) (PT4.Arith.col N1 Y (t + 1)) ↑j
```

Uses: [`PT4.Arith.col`](#def-pt4-arith-col), [`PT4.Arith.eC`](#def-pt4-arith-ec), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-papform-c0"></a>
**`PT4.PapForm.C0`** (line 71). The set C0: row services, column services, level caps.

```lean
def PT4.PapForm.C0 : ℕ → ℕ → Finset ℝ → Set PT4.Arith.Ell :=
fun (N1 M1 : ℕ) (Y : Finset ℝ) ↦
  {w : PT4.Arith.Ell |
    (∃ (j : ℕ),
        1 ≤ j ∧
          j ≤ M1 + 100 - 1 ∧
            ((∃ s < 3, w = PT4.Arith.eD ↑(PT4.PapForm.pj N1 M1 j + (1 + 4 * s + 2 * (j % 2))) ↑j) ∨
              j ≤ M1 + 100 - 2 ∧ w = PT4.Arith.eD' ↑(PT4.PapForm.pj N1 M1 j + 15 + 3 * (j % 3)) ↑j ∨
                2 ≤ j ∧ j ≤ M1 + 100 - 2 ∧ w = PT4.Arith.eX' ↑(PT4.PapForm.pj N1 M1 j + 24 + 3 * (j % 4)) ↑j)) ∨
      (∃ (t : ℕ),
          1 ≤ t ∧
            t + 2 ≤ PT4.Arith.nn N1 Y ∧
              ((∃ s < 3,
                  w =
                    PT4.PapForm.Dcol N1 Y t (PT4.PapForm.qx N1 M1 (PT4.Arith.col N1 Y t) + (1 + 4 * s + 2 * (t % 2)))) ∨
                ∃ (i : ℕ),
                  PT4.Arith.col N1 Y t = ↑i ∧
                    (i ≤ N1 + 100 - 2 ∧ w = PT4.Arith.eD ↑i ↑(PT4.PapForm.qx N1 M1 ↑i + 15 + 3 * (i % 3)) ∨
                      2 ≤ i ∧ i ≤ N1 + 100 - 2 ∧ w = PT4.Arith.eX ↑i ↑(PT4.PapForm.qx N1 M1 ↑i + 24 + 3 * (i % 4))))) ∨
        w = { la := 15, mu := 1, rho := 64, c := ↑N1 + 40, d := ↑M1 + 45 } ∨
          w = { la := 15, mu := 4, rho := 256, c := ↑N1 + 48, d := ↑M1 + 45 } ∨
            w = { la := 1, mu := 15, rho := 64, c := ↑N1 + 47, d := ↑M1 + 56 }}
```

Uses: [`PT4.PapForm.qx`](#def-pt4-papform-qx), [`PT4.Arith.eD`](#def-pt4-arith-ed), [`PT4.PapForm.pj`](#def-pt4-papform-pj), [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.Arith.col`](#def-pt4-arith-col), [`PT4.Arith.eX`](#def-pt4-arith-ex), [`PT4.Arith.eX'`](#def-pt4-arith-ex-prime), [`PT4.Arith.nn`](#def-pt4-arith-nn), [`PT4.Arith.eD'`](#def-pt4-arith-ed-prime), [`PT4.PapForm.Dcol`](#def-pt4-papform-dcol).

### File `Library/GridForms/Model.lean`

<a id="def-pt4-papform-nm"></a>
**`PT4.PapForm.Nm`** (line 66). Names of the vertices: v_t, u_r, caps.

```lean
@[reducible] def PT4.PapForm.Nm : ℕ → ℕ → Set PT4.Arith.Ell → Type :=
fun (n m : ℕ) (CC : Set PT4.Arith.Ell) ↦ ZMod n ⊕ ZMod m ⊕ ↑CC
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-papform-vec8"></a>
**`PT4.PapForm.vec8`** (line 69). The functions `v_t`, `u_r` and the caps, as vectors of their coefficients.

```lean
def PT4.PapForm.vec8 : (n m : ℕ) → (ℕ → ℝ) → (ℕ → ℝ) → (CC : Set PT4.Arith.Ell) → PT4.PapForm.Nm n m CC → Fin 5 → ℝ :=
fun (n m : ℕ) (x z : ℕ → ℝ) (CC : Set PT4.Arith.Ell) (x_1 : PT4.PapForm.Nm n m CC) ↦
  match (motive := PT4.PapForm.Nm n m CC → Fin 5 → ℝ) x_1 with
  | Sum.inl t => ![PT4.Arith.side n x t.val 0, PT4.Arith.side n x t.val 1, PT4.Arith.side n x t.val 2, 0, 0]
  | Sum.inr (Sum.inl r) => ![PT4.Arith.side m z r.val 0, 0, 0, PT4.Arith.side m z r.val 1, PT4.Arith.side m z r.val 2]
  | Sum.inr (Sum.inr w) => (↑w).vec
```

Uses: [`PT4.Arith.side`](#def-pt4-arith-side), [`PT4.Arith.Ell.vec`](#def-pt4-arith-ell-vec), [`PT4.PapForm.Nm`](#def-pt4-papform-nm), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-papform-inc8"></a>
**`PT4.PapForm.Inc8`** (line 75). The vertices named in Lemma 8.1(b) for the cell (t,r): v_(t-1), v_t, u_(r-1), u_r, the caps with the cell in the rim.

```lean
def PT4.PapForm.Inc8 : {n m : ℕ} →
  (ℕ → ℝ) → (ℕ → ℝ) → (CC : Set PT4.Arith.Ell) → ZMod n → ZMod m → PT4.PapForm.Nm n m CC → Prop :=
fun {n m : ℕ} (x z : ℕ → ℝ) (CC : Set PT4.Arith.Ell) (t : ZMod n) (r : ZMod m) (x_1 : PT4.PapForm.Nm n m CC) ↦
  match x_1 with
  | Sum.inl i => i = t - 1 ∨ i = t
  | Sum.inr (Sum.inl j) => j = r - 1 ∨ j = r
  | Sum.inr (Sum.inr w) => (↑w).F (x t.val) (z r.val) = 0
```

Uses: [`PT4.PapForm.Nm`](#def-pt4-papform-nm), [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-papform-ismodel"></a>
**`PT4.PapForm.IsModel`** (line 81). p is the family of the vertices of a polytope P as in Lemma 8.1.

```lean
def PT4.PapForm.IsModel : (n m : ℕ) →
  (ℕ → ℝ) → (ℕ → ℝ) → (CC : Set PT4.Arith.Ell) → (PT4.PapForm.Nm n m CC → Fin 4 → ℝ) → Prop :=
fun (n m : ℕ) (x z : ℕ → ℝ) (CC : Set PT4.Arith.Ell) (p : PT4.PapForm.Nm n m CC → Fin 4 → ℝ) ↦
  PU6.IsPolytope p ∧
    (∃ (Θ : (Fin 5 → ℝ) ≃ₗ[ℝ] ℝ × (Fin 4 → ℝ)) (l : PT4.PapForm.Nm n m CC → ℝ),
        ∀ (y : PT4.PapForm.Nm n m CC), 0 < l y ∧ Θ (PT4.PapForm.vec8 n m x z CC y) = l y • (1, p y)) ∧
      ∀ (t : ZMod n) (r : ZMod m),
        PT4.PapForm.OpenC x z CC t.val r.val →
          (∀ (y : PT4.PapForm.Nm n m CC),
              0 ≤ PT4.PapForm.fn (PT4.PapForm.vec8 n m x z CC y) (x t.val) (z r.val) ∧
                (PT4.PapForm.fn (PT4.PapForm.vec8 n m x z CC y) (x t.val) (z r.val) = 0 ↔
                  PT4.PapForm.Inc8 x z CC t r y)) ∧
            PT4.PapForm.IsFacet p {y : PT4.PapForm.Nm n m CC | PT4.PapForm.Inc8 x z CC t r y}
```

Uses: [`PT4.PapForm.IsFacet`](#def-pt4-papform-isfacet), [`PT4.PapForm.vec8`](#def-pt4-papform-vec8), [`PT4.PapForm.Nm`](#def-pt4-papform-nm), [`PT4.PapForm.OpenC`](#def-pt4-papform-openc), [`PT4.PapForm.Inc8`](#def-pt4-papform-inc8), [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.PapForm.fn`](#def-pt4-papform-fn), [`PU6.IsPolytope`](#def-pu6-ispolytope).

### File `Library/GridForms/Parallel.lean`

<a id="def-pt4-papform-r5"></a>
**`PT4.PapForm.R5`** (line 196). R^5 as R x R^4; a point x of R^4 is the vector (1,x).

```lean
@[reducible] def PT4.PapForm.R5 : Type :=
ℝ × (Fin 4 → ℝ)
```

<a id="def-pt4-papform-open"></a>
**`PT4.PapForm.Open`** (line 202). The cell s is open: it is in no hole of a cap in C.

```lean
def PT4.PapForm.Open : {n : ℕ} → Finset (PT4.Cap.Cl n) → PT4.Cap.Cl n → Prop :=
fun {n : ℕ} (S : Finset (PT4.Cap.Cl n)) (s : PT4.Cap.Cl n) ↦ ∀ w ∈ PT4.PapForm.CapSet S, ¬PT4.PapForm.phi s w < 0
```

Uses: [`PT4.PapForm.phi`](#def-pt4-papform-phi), [`PT4.Cap.Cl`](#def-pt4-cap-cl), [`PT4.PapForm.CapSet`](#def-pt4-papform-capset).

<a id="def-pt4-papform-cellforms"></a>
**`PT4.PapForm.CellForms`** (line 213). psi_s is, for each open cell s, the form of the facet of s of a polytope with the vertices x a (a = name of the vertex of P_{n,T}): it is 0 at v_(t-1), v_t, u_(r-1), u_r and at the caps with s in the rim, and positive at all other vertices.

```lean
def PT4.PapForm.CellForms : {n : ℕ} →
  (S : Finset (PT4.Cap.Cl n)) →
    (PT4.Lnk.Vx n ↥S → PT4.PapForm.R5) → (PT4.Cap.Cl n → Module.Dual ℝ PT4.PapForm.R5) → Prop :=
fun {n : ℕ} (S : Finset (PT4.Cap.Cl n)) (x : PT4.Lnk.Vx n ↥S → PT4.PapForm.R5)
    (ψ : PT4.Cap.Cl n → Module.Dual ℝ PT4.PapForm.R5) ↦
  ∀ (t r : ZMod n),
    PT4.PapForm.Open S (t, r) →
      (∀ (i : ZMod n),
          (t = i ∨ t = i + 1 → (ψ (t, r)) (x (Sum.inl (Sum.inl i))) = 0) ∧
            (¬(t = i ∨ t = i + 1) → 0 < (ψ (t, r)) (x (Sum.inl (Sum.inl i))))) ∧
        (∀ (j : ZMod n),
            (r = j ∨ r = j + 1 → (ψ (t, r)) (x (Sum.inl (Sum.inr j))) = 0) ∧
              (¬(r = j ∨ r = j + 1) → 0 < (ψ (t, r)) (x (Sum.inl (Sum.inr j))))) ∧
          ∀ (c : PT4.Lnk.Cp n ↥S),
            (PT4.PapForm.phi (t, r) (PT4.Lnk.P S (Sum.inr c)) = 0 → (ψ (t, r)) (x (Sum.inr c)) = 0) ∧
              (PT4.PapForm.phi (t, r) (PT4.Lnk.P S (Sum.inr c)) ≠ 0 → 0 < (ψ (t, r)) (x (Sum.inr c)))
```

Uses: [`PT4.PapForm.phi`](#def-pt4-papform-phi), [`PT4.Cap.Cl`](#def-pt4-cap-cl), [`PT4.PapForm.Open`](#def-pt4-papform-open), [`PT4.Lnk.Cp`](#def-pt4-lnk-cp), [`PT4.Lnk.P`](#def-pt4-lnk-p), [`PT4.PapForm.R5`](#def-pt4-papform-r5), [`PT4.Lnk.Vx`](#def-pt4-lnk-vx).

<a id="def-pt4-papform-vv"></a>
**`PT4.PapForm.VV`** (line 220). The space `V`: the span of the vectors with the names `v_i`.

```lean
@[reducible] def PT4.PapForm.VV : {n : ℕ} →
  {S : Finset (PT4.Cap.Cl n)} → (PT4.Lnk.Vx n ↥S → PT4.PapForm.R5) → Submodule ℝ PT4.PapForm.R5 :=
fun {n : ℕ} {S : Finset (PT4.Cap.Cl n)} (x : PT4.Lnk.Vx n ↥S → PT4.PapForm.R5) ↦
  Submodule.span ℝ (Set.range fun (i : ZMod n) ↦ x (Sum.inl (Sum.inl i)))
```

Uses: [`PT4.Cap.Cl`](#def-pt4-cap-cl), [`PT4.Lnk.Cp`](#def-pt4-lnk-cp), [`PT4.PapForm.R5`](#def-pt4-papform-r5), [`PT4.Lnk.Vx`](#def-pt4-lnk-vx).

<a id="def-pt4-papform-uu"></a>
**`PT4.PapForm.UU`** (line 222). The space `U`: the span of the vectors with the names `u_j`.

```lean
@[reducible] def PT4.PapForm.UU : {n : ℕ} →
  {S : Finset (PT4.Cap.Cl n)} → (PT4.Lnk.Vx n ↥S → PT4.PapForm.R5) → Submodule ℝ PT4.PapForm.R5 :=
fun {n : ℕ} {S : Finset (PT4.Cap.Cl n)} (x : PT4.Lnk.Vx n ↥S → PT4.PapForm.R5) ↦
  Submodule.span ℝ (Set.range fun (j : ZMod n) ↦ x (Sum.inl (Sum.inr j)))
```

Uses: [`PT4.Cap.Cl`](#def-pt4-cap-cl), [`PT4.Lnk.Cp`](#def-pt4-lnk-cp), [`PT4.PapForm.R5`](#def-pt4-papform-r5), [`PT4.Lnk.Vx`](#def-pt4-lnk-vx).

<a id="def-pt4-papform-centre42"></a>
**`PT4.PapForm.Centre42`** (line 224). The choice of Lemma 4.2: a vector o of V and U and forms alpha_t on V, beta_r on U with alpha_t(o) = beta_r(o) = 1 that are the restrictions of the forms of the open cells.

```lean
structure PT4.PapForm.Centre42 {n : ℕ} (S : Finset (PT4.Cap.Cl n)) (x : PT4.Lnk.Vx n ↥S → PT4.PapForm.R5)
  (ψ : PT4.Cap.Cl n → Module.Dual ℝ PT4.PapForm.R5) (o : PT4.PapForm.R5)
  (α : ZMod n → Module.Dual ℝ ↥(PT4.PapForm.VV x)) (β : ZMod n → Module.Dual ℝ ↥(PT4.PapForm.UU x)) : Prop
number of parameters: 7
fields:
  PT4.PapForm.Centre42.oV : o ∈ PT4.PapForm.VV x
  PT4.PapForm.Centre42.oU : o ∈ PT4.PapForm.UU x
  PT4.PapForm.Centre42.a1 : ∀ (t : ZMod n), (α t) ⟨o, ⋯⟩ = 1
  PT4.PapForm.Centre42.b1 : ∀ (r : ZMod n), (β r) ⟨o, ⋯⟩ = 1
  PT4.PapForm.Centre42.ra : ∀ (t r : ZMod n), PT4.PapForm.Open S (t, r) → ψ (t, r) ∘ₗ (PT4.PapForm.VV x).subtype = α t
  PT4.PapForm.Centre42.rb : ∀ (t r : ZMod n), PT4.PapForm.Open S (t, r) → ψ (t, r) ∘ₗ (PT4.PapForm.UU x).subtype = β r
constructor:
  PT4.PapForm.Centre42.mk {n : ℕ} {S : Finset (PT4.Cap.Cl n)} {x : PT4.Lnk.Vx n ↥S → PT4.PapForm.R5}
    {ψ : PT4.Cap.Cl n → Module.Dual ℝ PT4.PapForm.R5} {o : PT4.PapForm.R5}
    {α : ZMod n → Module.Dual ℝ ↥(PT4.PapForm.VV x)} {β : ZMod n → Module.Dual ℝ ↥(PT4.PapForm.UU x)}
    (oV : o ∈ PT4.PapForm.VV x) (oU : o ∈ PT4.PapForm.UU x) (a1 : ∀ (t : ZMod n), (α t) ⟨o, oV⟩ = 1)
    (b1 : ∀ (r : ZMod n), (β r) ⟨o, oU⟩ = 1)
    (ra : ∀ (t r : ZMod n), PT4.PapForm.Open S (t, r) → ψ (t, r) ∘ₗ (PT4.PapForm.VV x).subtype = α t)
    (rb : ∀ (t r : ZMod n), PT4.PapForm.Open S (t, r) → ψ (t, r) ∘ₗ (PT4.PapForm.UU x).subtype = β r) :
    PT4.PapForm.Centre42 S x ψ o α β
```

Uses: [`PT4.Cap.Cl`](#def-pt4-cap-cl), [`PT4.PapForm.Open`](#def-pt4-papform-open), [`PT4.PapForm.R5`](#def-pt4-papform-r5), [`PT4.PapForm.VV`](#def-pt4-papform-vv), [`PT4.Lnk.Vx`](#def-pt4-lnk-vx), [`PT4.PapForm.UU`](#def-pt4-papform-uu).

### File `Library/GridForms/Reduction.lean`

<a id="def-pt4-papform-e5"></a>
**`PT4.PapForm.E5`** (line 52). R^5 as R x R^4.

```lean
@[reducible] def PT4.PapForm.E5 : Type :=
ℝ × (Fin 4 → ℝ)
```

<a id="def-pt4-papform-v8"></a>
**`PT4.PapForm.V8`** (line 58). The space `V` of the polytope `Q` in Section 8: the span of the vectors with the names `v_t`.

```lean
@[reducible] def PT4.PapForm.V8 : {n m : ℕ} →
  {CC : Set PT4.Arith.Ell} → (PT4.PapForm.Nm n m CC → PT4.PapForm.E5) → Submodule ℝ PT4.PapForm.E5 :=
fun {n m : ℕ} {CC : Set PT4.Arith.Ell} (X : PT4.PapForm.Nm n m CC → PT4.PapForm.E5) ↦
  Submodule.span ℝ (Set.range fun (t : ZMod n) ↦ X (Sum.inl t))
```

Uses: [`PT4.PapForm.E5`](#def-pt4-papform-e5), [`PT4.PapForm.Nm`](#def-pt4-papform-nm), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-papform-u8"></a>
**`PT4.PapForm.U8`** (line 60). The space `U` of the polytope `Q` in Section 8: the span of the vectors with the names `u_r`.

```lean
@[reducible] def PT4.PapForm.U8 : {n m : ℕ} →
  {CC : Set PT4.Arith.Ell} → (PT4.PapForm.Nm n m CC → PT4.PapForm.E5) → Submodule ℝ PT4.PapForm.E5 :=
fun {n m : ℕ} {CC : Set PT4.Arith.Ell} (X : PT4.PapForm.Nm n m CC → PT4.PapForm.E5) ↦
  Submodule.span ℝ (Set.range fun (r : ZMod m) ↦ X (Sum.inr (Sum.inl r)))
```

Uses: [`PT4.PapForm.E5`](#def-pt4-papform-e5), [`PT4.PapForm.Nm`](#def-pt4-papform-nm), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-papform-cellforms8"></a>
**`PT4.PapForm.CellForms8`** (line 62). For each open cell (t,r), psi t r is the form of the corresponding facet: 0 at the vertices v_(t-1), v_t, u_(r-1), u_r and the caps with the cell in the rim, positive at all other vertices.

```lean
def PT4.PapForm.CellForms8 : {n m : ℕ} →
  {CC : Set PT4.Arith.Ell} →
    (ℕ → ℝ) →
      (ℕ → ℝ) → (PT4.PapForm.Nm n m CC → PT4.PapForm.E5) → (ZMod n → ZMod m → Module.Dual ℝ PT4.PapForm.E5) → Prop :=
fun {n m : ℕ} {CC : Set PT4.Arith.Ell} (x z : ℕ → ℝ) (X : PT4.PapForm.Nm n m CC → PT4.PapForm.E5)
    (ψ : ZMod n → ZMod m → Module.Dual ℝ PT4.PapForm.E5) ↦
  ∀ (t : ZMod n) (r : ZMod m),
    PT4.PapForm.OpenC x z CC t.val r.val →
      ∀ (y : PT4.PapForm.Nm n m CC),
        (PT4.PapForm.Inc8 x z CC t r y → (ψ t r) (X y) = 0) ∧ (¬PT4.PapForm.Inc8 x z CC t r y → 0 < (ψ t r) (X y))
```

Uses: [`PT4.PapForm.E5`](#def-pt4-papform-e5), [`PT4.PapForm.Nm`](#def-pt4-papform-nm), [`PT4.PapForm.OpenC`](#def-pt4-papform-openc), [`PT4.PapForm.Inc8`](#def-pt4-papform-inc8), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-papform-centre8"></a>
**`PT4.PapForm.Centre8`** (line 66). The choice of the point `o` and of the points `α_t`, `β_r` with the equations (4.1), for the polytope `Q` of Section 8.

```lean
structure PT4.PapForm.Centre8 {n m : ℕ} {CC : Set PT4.Arith.Ell} (x z : ℕ → ℝ)
  (X : PT4.PapForm.Nm n m CC → PT4.PapForm.E5) (ψ : ZMod n → ZMod m → Module.Dual ℝ PT4.PapForm.E5) (o : PT4.PapForm.E5)
  (α : ZMod n → Module.Dual ℝ ↥(PT4.PapForm.V8 X)) (β : ZMod m → Module.Dual ℝ ↥(PT4.PapForm.U8 X)) : Prop
number of parameters: 10
fields:
  PT4.PapForm.Centre8.oV : o ∈ PT4.PapForm.V8 X
  PT4.PapForm.Centre8.oU : o ∈ PT4.PapForm.U8 X
  PT4.PapForm.Centre8.a1 : ∀ (t : ZMod n), (α t) ⟨o, ⋯⟩ = 1
  PT4.PapForm.Centre8.b1 : ∀ (r : ZMod m), (β r) ⟨o, ⋯⟩ = 1
  PT4.PapForm.Centre8.ra : ∀ (t : ZMod n) (r : ZMod m),
      PT4.PapForm.OpenC x z CC t.val r.val → ψ t r ∘ₗ (PT4.PapForm.V8 X).subtype = α t
  PT4.PapForm.Centre8.rb : ∀ (t : ZMod n) (r : ZMod m),
      PT4.PapForm.OpenC x z CC t.val r.val → ψ t r ∘ₗ (PT4.PapForm.U8 X).subtype = β r
constructor:
  PT4.PapForm.Centre8.mk {n m : ℕ} {CC : Set PT4.Arith.Ell} {x z : ℕ → ℝ} {X : PT4.PapForm.Nm n m CC → PT4.PapForm.E5}
    {ψ : ZMod n → ZMod m → Module.Dual ℝ PT4.PapForm.E5} {o : PT4.PapForm.E5}
    {α : ZMod n → Module.Dual ℝ ↥(PT4.PapForm.V8 X)} {β : ZMod m → Module.Dual ℝ ↥(PT4.PapForm.U8 X)}
    (oV : o ∈ PT4.PapForm.V8 X) (oU : o ∈ PT4.PapForm.U8 X) (a1 : ∀ (t : ZMod n), (α t) ⟨o, oV⟩ = 1)
    (b1 : ∀ (r : ZMod m), (β r) ⟨o, oU⟩ = 1)
    (ra : ∀ (t : ZMod n) (r : ZMod m), PT4.PapForm.OpenC x z CC t.val r.val → ψ t r ∘ₗ (PT4.PapForm.V8 X).subtype = α t)
    (rb :
      ∀ (t : ZMod n) (r : ZMod m), PT4.PapForm.OpenC x z CC t.val r.val → ψ t r ∘ₗ (PT4.PapForm.U8 X).subtype = β r) :
    PT4.PapForm.Centre8 x z X ψ o α β
```

Uses: [`PT4.PapForm.E5`](#def-pt4-papform-e5), [`PT4.PapForm.Nm`](#def-pt4-papform-nm), [`PT4.PapForm.OpenC`](#def-pt4-papform-openc), [`PT4.PapForm.U8`](#def-pt4-papform-u8), [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.PapForm.V8`](#def-pt4-papform-v8).

<a id="def-pt4-papform-xq"></a>
**`PT4.PapForm.Xq`** (line 75). The vertices of Q as vectors, with the names of the vertices of P.

```lean
def PT4.PapForm.Xq : {n m : ℕ} →
  {CC : Set PT4.Arith.Ell} →
    {κ : Type} → (κ → Fin 4 → ℝ) → PT4.PapForm.Nm n m CC ≃ κ → PT4.PapForm.Nm n m CC → PT4.PapForm.E5 :=
fun {n m : ℕ} {CC : Set PT4.Arith.Ell} {κ : Type} (q : κ → Fin 4 → ℝ) (σ : PT4.PapForm.Nm n m CC ≃ κ)
    (y : PT4.PapForm.Nm n m CC) ↦
  (1, q (σ y))
```

Uses: [`PT4.PapForm.E5`](#def-pt4-papform-e5), [`PT4.PapForm.Nm`](#def-pt4-papform-nm), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

### File `Library/GridForms/SameCap.lean`

<a id="def-pt4-papform-adj"></a>
**`PT4.PapForm.Adj`** (line 42). Two cells are adjacent: they differ by +1 or -1 in exactly one coordinate.

```lean
def PT4.PapForm.Adj : {n : ℕ} → PT4.Cap.Cl n → PT4.Cap.Cl n → Prop :=
fun {n : ℕ} (s s' : PT4.Cap.Cl n) ↦
  s.2 = s'.2 ∧ (s'.1 = s.1 + 1 ∨ s'.1 = s.1 - 1) ∨ s.1 = s'.1 ∧ (s'.2 = s.2 + 1 ∨ s'.2 = s.2 - 1)
```

Uses: [`PT4.Cap.Cl`](#def-pt4-cap-cl).

<a id="def-pt4-papform-phi"></a>
**`PT4.PapForm.phi`** (line 46). (3.1): the affine function of the cell (t,r) at the point w = (y,z).

```lean
def PT4.PapForm.phi : {n : ℕ} → PT4.Cap.Cl n → (Fin 4 → ℝ) → ℝ :=
fun {n : ℕ} (s : PT4.Cap.Cl n) (w : Fin 4 → ℝ) ↦ 1 - PT4.Lnk.a s.1 ⬝ᵥ ![w 0, w 1] - PT4.Lnk.a s.2 ⬝ᵥ ![w 2, w 3]
```

Uses: [`PT4.Cap.Cl`](#def-pt4-cap-cl), [`PT4.Lnk.a`](#def-pt4-lnk-a).

<a id="def-pt4-papform-capset"></a>
**`PT4.PapForm.CapSet`** (line 49). The set `𝒞` of caps of Table 3.2 for the set `S` of optional cells.

```lean
def PT4.PapForm.CapSet : {n : ℕ} → Finset (PT4.Cap.Cl n) → Set (Fin 4 → ℝ) :=
fun {n : ℕ} (S : Finset (PT4.Cap.Cl n)) ↦
  {w : Fin 4 → ℝ |
    ∃ (i : ZMod n) (j : ZMod n),
      i - 5 * j = 0 ∧ w = PT4.Lnk.capPt PT4.Cap.Kind.X (i, j) ∨
        i - 5 * j = 8 ∧ w = PT4.Lnk.capPt PT4.Cap.Kind.X' (i, j) ∨
          (i - 5 * j = 19 ∨ i - 5 * j = 22) ∧ w = PT4.Lnk.capPt PT4.Cap.Kind.D (i, j) ∨
            (i - 5 * j = 16 ∨ i - 5 * j = 31) ∧ w = PT4.Lnk.capPt PT4.Cap.Kind.D' (i, j) ∨
              (i, j) ∈ S ∧ w = PT4.Lnk.capPt PT4.Cap.Kind.O (i, j)}
```

Uses: [`PT4.Cap.Kind`](#def-pt4-cap-kind), [`PT4.Cap.Cl`](#def-pt4-cap-cl), [`PT4.Lnk.capPt`](#def-pt4-lnk-cappt).

### File `Library/GridLayout/CapLemma.lean`

<a id="def-pt4-paplay-setting"></a>
**`PT4.PapLay.Setting`** (line 64). The points alpha_x and the caps of (A4), for the columns x 0 < .. < x (n-1) and the rows z 0, .., z (m-1).

```lean
structure PT4.PapLay.Setting (n m : ℕ) (x z : ℕ → ℝ) (C₁ : Finset PT4.Arith.Ell) (α : ℝ → ℝ × ℝ) : Prop
number of parameters: 6
fields:
  PT4.PapLay.Setting.three : 3 ≤ n
  PT4.PapLay.Setting.mono : ∀ (a b : ℕ), a < b → b < n → x a < x b
  PT4.PapLay.Setting.polygon : PT4.PapLay.ConvexPolygon n fun (t : ℕ) ↦ α (x t)
  PT4.PapLay.Setting.integer : ∀ t < n, ∀ (k : ℤ), x t = ↑k → α ↑k = (↑k, ↑k ^ 2)
  PT4.PapLay.Setting.fits : ∀ w ∈ C₁, PT4.PapLay.Fits n m x z α w
constructor:
  PT4.PapLay.Setting.mk {n m : ℕ} {x z : ℕ → ℝ} {C₁ : Finset PT4.Arith.Ell} {α : ℝ → ℝ × ℝ} (three : 3 ≤ n)
    (mono : ∀ (a b : ℕ), a < b → b < n → x a < x b) (polygon : PT4.PapLay.ConvexPolygon n fun (t : ℕ) ↦ α (x t))
    (integer : ∀ t < n, ∀ (k : ℤ), x t = ↑k → α ↑k = (↑k, ↑k ^ 2)) (fits : ∀ w ∈ C₁, PT4.PapLay.Fits n m x z α w) :
    PT4.PapLay.Setting n m x z C₁ α
```

Uses: [`PT4.PapLay.ConvexPolygon`](#def-pt4-paplay-convexpolygon), [`PT4.PapLay.Fits`](#def-pt4-paplay-fits), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-paplay-iscol"></a>
**`PT4.PapLay.IsCol`** (line 72). `y` is one of the `n` columns `x 0, …, x (n-1)`; the same definition serves for the rows.

```lean
def PT4.PapLay.IsCol : ℕ → (ℕ → ℝ) → ℝ → Prop :=
fun (n : ℕ) (x : ℕ → ℝ) (y : ℝ) ↦ ∃ t < n, x t = y
```

<a id="def-pt4-paplay-good"></a>
**`PT4.PapLay.Good`** (line 75). `y` is a column, and its point is `(v, v²)`.

```lean
def PT4.PapLay.Good : ℕ → (ℕ → ℝ) → (ℝ → ℝ × ℝ) → ℝ → ℝ → Prop :=
fun (n : ℕ) (x : ℕ → ℝ) (α : ℝ → ℝ × ℝ) (y v : ℝ) ↦ PT4.PapLay.IsCol n x y ∧ α y = (v, v ^ 2)
```

Uses: [`PT4.PapLay.IsCol`](#def-pt4-paplay-iscol).

### File `Library/GridLayout/Definitions.lean`

<a id="def-pt4-paplay-ev"></a>
**`PT4.PapLay.ev`** (line 40). The function e0 + e1 x + e2 x^2 + e3 z + e4 z^2.

```lean
def PT4.PapLay.ev : (Fin 5 → ℝ) → ℝ → ℝ → ℝ :=
fun (e : Fin 5 → ℝ) (x z : ℝ) ↦ e 0 + e 1 * x + e 2 * x ^ 2 + e 3 * z + e 4 * z ^ 2
```

<a id="def-pt4-paplay-iscap"></a>
**`PT4.PapLay.IsCap`** (line 43). A cap: la (x-c)^2 + mu (z-d)^2 - rho with la, mu, rho > 0.

```lean
def PT4.PapLay.IsCap : PT4.Arith.Ell → Prop :=
fun (w : PT4.Arith.Ell) ↦ 0 < w.la ∧ 0 < w.mu ∧ 0 < w.rho
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-paplay-vfun"></a>
**`PT4.PapLay.vfun`** (line 46). (8.1): v_t = (y - x_t)(y - x_(t+1)) for t <= n-2, and v_(n-1) = (y - x_0)(x_(n-1) - y).

```lean
def PT4.PapLay.vfun : ℕ → (ℕ → ℝ) → ℕ → ℝ → ℝ :=
fun (n : ℕ) (x : ℕ → ℝ) (t : ℕ) (y : ℝ) ↦ if t + 1 < n then (y - x t) * (y - x (t + 1)) else (y - x 0) * (x (n - 1) - y)
```

<a id="def-pt4-paplay-opn"></a>
**`PT4.PapLay.Opn`** (line 52). The cell (t,r) is open: it lies in no hole.

```lean
def PT4.PapLay.Opn : (ℕ → ℝ) → (ℕ → ℝ) → Finset PT4.Arith.Ell → ℕ → ℕ → Prop :=
fun (x z : ℕ → ℝ) (C : Finset PT4.Arith.Ell) (t r : ℕ) ↦ ∀ w ∈ C, 0 ≤ w.F (x t) (z r)
```

Uses: [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-paplay-rigid"></a>
**`PT4.PapLay.Rigid`** (line 55). The cap w is rigid: each function of the space F that is 0 on the rim of w is a multiple of w.

```lean
def PT4.PapLay.Rigid : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → PT4.Arith.Ell → Prop :=
fun (n m : ℕ) (x z : ℕ → ℝ) (w : PT4.Arith.Ell) ↦
  ∀ (e : Fin 5 → ℝ),
    (∀ t < n, ∀ r < m, w.F (x t) (z r) = 0 → PT4.PapLay.ev e (x t) (z r) = 0) →
      ∃ (k : ℝ), ∀ (y s : ℝ), PT4.PapLay.ev e y s = k * w.F y s
```

Uses: [`PT4.PapLay.ev`](#def-pt4-paplay-ev), [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-paplay-g1"></a>
**`PT4.PapLay.G1`** (line 59). Condition (G1): the hole of each cap is not empty, the holes of different caps are disjoint, and each rim cell is open.

```lean
def PT4.PapLay.G1 : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Finset PT4.Arith.Ell → Prop :=
fun (n m : ℕ) (x z : ℕ → ℝ) (C : Finset PT4.Arith.Ell) ↦
  (∀ w ∈ C, ∃ t < n, ∃ r < m, w.F (x t) (z r) < 0) ∧
    (∀ w ∈ C, ∀ w' ∈ C, w ≠ w' → ∀ t < n, ∀ r < m, ¬(w.F (x t) (z r) < 0 ∧ w'.F (x t) (z r) < 0)) ∧
      ∀ w ∈ C, ∀ t < n, ∀ r < m, w.F (x t) (z r) = 0 → PT4.PapLay.Opn x z C t r
```

Uses: [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f), [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.PapLay.Opn`](#def-pt4-paplay-opn).

<a id="def-pt4-paplay-g2"></a>
**`PT4.PapLay.G2`** (line 65). Condition (G2): each row and each column has at least three open cells.

```lean
def PT4.PapLay.G2 : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Finset PT4.Arith.Ell → Prop :=
fun (n m : ℕ) (x z : ℕ → ℝ) (C : Finset PT4.Arith.Ell) ↦
  (∀ r < m,
      ∃ (t₁ : ℕ) (t₂ : ℕ) (t₃ : ℕ),
        t₁ < t₂ ∧
          t₂ < t₃ ∧ t₃ < n ∧ PT4.PapLay.Opn x z C t₁ r ∧ PT4.PapLay.Opn x z C t₂ r ∧ PT4.PapLay.Opn x z C t₃ r) ∧
    ∀ t < n,
      ∃ (r₁ : ℕ) (r₂ : ℕ) (r₃ : ℕ),
        r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < m ∧ PT4.PapLay.Opn x z C t r₁ ∧ PT4.PapLay.Opn x z C t r₂ ∧ PT4.PapLay.Opn x z C t r₃
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.PapLay.Opn`](#def-pt4-paplay-opn).

<a id="def-pt4-paplay-far"></a>
**`PT4.PapLay.Far`** (line 70). The numbers i, j are not equal and not neighbours modulo n.

```lean
def PT4.PapLay.Far : ℕ → ℕ → ℕ → Prop :=
fun (n i j : ℕ) ↦ i ≠ j ∧ (i + 1) % n ≠ j ∧ (j + 1) % n ≠ i
```

<a id="def-pt4-paplay-g3"></a>
**`PT4.PapLay.G3`** (line 73). Condition (G3), for the rows and for the columns: for each row that is not the first or the last there are three pairs of neighbouring columns, no two of them equal or neighbours, and for each pair a cap whose rim contains its four cells in the row before and the row after, and these cells are open; the same holds with rows and columns exchanged.

```lean
def PT4.PapLay.G3 : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Finset PT4.Arith.Ell → Prop :=
fun (n m : ℕ) (x z : ℕ → ℝ) (C : Finset PT4.Arith.Ell) ↦
  (∀ (r : ℕ),
      1 ≤ r →
        r + 2 ≤ m →
          ∃ (i : Fin 3 → ℕ),
            (∀ (k : Fin 3), i k + 2 ≤ n) ∧
              (∀ (k l : Fin 3), k ≠ l → PT4.PapLay.Far n (i k) (i l)) ∧
                ∀ (k : Fin 3),
                  ∃ w ∈ C,
                    ∀ (t s : ℕ),
                      t = i k ∨ t = i k + 1 → s = r - 1 ∨ s = r + 1 → PT4.PapLay.Opn x z C t s ∧ w.F (x t) (z s) = 0) ∧
    ∀ (t : ℕ),
      1 ≤ t →
        t + 2 ≤ n →
          ∃ (j : Fin 3 → ℕ),
            (∀ (k : Fin 3), j k + 2 ≤ m) ∧
              (∀ (k l : Fin 3), k ≠ l → PT4.PapLay.Far m (j k) (j l)) ∧
                ∀ (k : Fin 3),
                  ∃ w ∈ C,
                    ∀ (s r : ℕ),
                      s = t - 1 ∨ s = t + 1 → r = j k ∨ r = j k + 1 → PT4.PapLay.Opn x z C s r ∧ w.F (x s) (z r) = 0
```

Uses: [`PT4.PapLay.Far`](#def-pt4-paplay-far), [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f), [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.PapLay.Opn`](#def-pt4-paplay-opn).

<a id="def-pt4-paplay-joined"></a>
**`PT4.PapLay.Joined`** (line 80). Two open cells in one row or in one column.

```lean
def PT4.PapLay.Joined : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Finset PT4.Arith.Ell → ℕ × ℕ → ℕ × ℕ → Prop :=
fun (n m : ℕ) (x z : ℕ → ℝ) (C : Finset PT4.Arith.Ell) (p q : ℕ × ℕ) ↦
  (p.1 < n ∧ p.2 < m ∧ PT4.PapLay.Opn x z C p.1 p.2) ∧
    (q.1 < n ∧ q.2 < m ∧ PT4.PapLay.Opn x z C q.1 q.2) ∧ (p.1 = q.1 ∨ p.2 = q.2)
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.PapLay.Opn`](#def-pt4-paplay-opn).

<a id="def-pt4-paplay-g4"></a>
**`PT4.PapLay.G4`** (line 84). (G4): the graph of the open cells is connected.

```lean
def PT4.PapLay.G4 : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Finset PT4.Arith.Ell → Prop :=
fun (n m : ℕ) (x z : ℕ → ℝ) (C : Finset PT4.Arith.Ell) ↦
  ∀ (p q : ℕ × ℕ),
    p.1 < n →
      p.2 < m →
        PT4.PapLay.Opn x z C p.1 p.2 →
          q.1 < n → q.2 < m → PT4.PapLay.Opn x z C q.1 q.2 → Relation.ReflTransGen (PT4.PapLay.Joined n m x z C) p q
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.PapLay.Opn`](#def-pt4-paplay-opn), [`PT4.PapLay.Joined`](#def-pt4-paplay-joined).

<a id="def-pt4-paplay-name"></a>
**`PT4.PapLay.Name`** (line 88). The names of the vertices of P(C): the columns, the rows, the caps.

```lean
@[reducible] def PT4.PapLay.Name : ℕ → ℕ → Finset PT4.Arith.Ell → Type :=
fun (n m : ℕ) (C : Finset PT4.Arith.Ell) ↦ Fin n ⊕ Fin m ⊕ ↥C
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-paplay-fun"></a>
**`PT4.PapLay.fun_`** (line 91). The function that belongs to a name: `v_t`, `u_r` or a cap.

```lean
def PT4.PapLay.fun_ : (n m : ℕ) → (ℕ → ℝ) → (ℕ → ℝ) → (C : Finset PT4.Arith.Ell) → PT4.PapLay.Name n m C → ℝ → ℝ → ℝ :=
fun (n m : ℕ) (x z : ℕ → ℝ) (C : Finset PT4.Arith.Ell) (x_1 : PT4.PapLay.Name n m C) ↦
  match (motive := PT4.PapLay.Name n m C → ℝ → ℝ → ℝ) x_1 with
  | Sum.inl t => fun (y x_2 : ℝ) ↦ PT4.PapLay.vfun n x (↑t) y
  | Sum.inr (Sum.inl r) => fun (x s : ℝ) ↦ PT4.PapLay.vfun m z (↑r) s
  | Sum.inr (Sum.inr w) => (↑w).F
```

Uses: [`PT4.PapLay.Name`](#def-pt4-paplay-name), [`PT4.PapLay.vfun`](#def-pt4-paplay-vfun), [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-paplay-isfacet"></a>
**`PT4.PapLay.IsFacet`** (line 97). Z is the set of the vertices of a facet: a proper face that is in no larger proper face.

```lean
def PT4.PapLay.IsFacet : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Set V → Prop :=
fun {V : Type} {d : ℕ} (p : V → Fin d → ℝ) (Z : Set V) ↦
  PU6.IsFace p Z ∧ Z ≠ Set.univ ∧ ∀ (Z' : Set V), PU6.IsFace p Z' → Z ⊆ Z' → Z' = Z ∨ Z' = Set.univ
```

Uses: [`PU6.IsFace`](#def-pu6-isface).

<a id="def-pt4-paplay-isp"></a>
**`PT4.PapLay.IsP`** (line 101). P is P(C), with named vertices: `poly` and `bij` are part (a) of Lemma 8.1, `facet` is part (b).

```lean
structure PT4.PapLay.IsP (n m : ℕ) (x z : ℕ → ℝ) (C : Finset PT4.Arith.Ell) (p : PT4.PapLay.Name n m C → Fin 4 → ℝ) :
  Prop
number of parameters: 6
fields:
  PT4.PapLay.IsP.poly : PU6.IsPolytope p
  PT4.PapLay.IsP.bij : ∃ (Θ : (Fin 5 → ℝ) ≃ₗ[ℝ] ℝ × (Fin 4 → ℝ)),
      ∀ (i : PT4.PapLay.Name n m C),
        ∃ (e : Fin 5 → ℝ),
          (∀ (y s : ℝ), PT4.PapLay.ev e y s = PT4.PapLay.fun_ n m x z C i y s) ∧ ∃ (k : ℝ), 0 < k ∧ Θ e = k • (1, p i)
  PT4.PapLay.IsP.facet : ∀ t < n,
      ∀ r < m,
        PT4.PapLay.Opn x z C t r →
          PT4.PapLay.IsFacet p {i : PT4.PapLay.Name n m C | PT4.PapLay.fun_ n m x z C i (x t) (z r) = 0}
constructor:
  PT4.PapLay.IsP.mk {n m : ℕ} {x z : ℕ → ℝ} {C : Finset PT4.Arith.Ell} {p : PT4.PapLay.Name n m C → Fin 4 → ℝ}
    (poly : PU6.IsPolytope p)
    (bij :
      ∃ (Θ : (Fin 5 → ℝ) ≃ₗ[ℝ] ℝ × (Fin 4 → ℝ)),
        ∀ (i : PT4.PapLay.Name n m C),
          ∃ (e : Fin 5 → ℝ),
            (∀ (y s : ℝ), PT4.PapLay.ev e y s = PT4.PapLay.fun_ n m x z C i y s) ∧
              ∃ (k : ℝ), 0 < k ∧ Θ e = k • (1, p i))
    (facet :
      ∀ t < n,
        ∀ r < m,
          PT4.PapLay.Opn x z C t r →
            PT4.PapLay.IsFacet p {i : PT4.PapLay.Name n m C | PT4.PapLay.fun_ n m x z C i (x t) (z r) = 0}) :
    PT4.PapLay.IsP n m x z C p
```

Uses: [`PT4.PapLay.fun_`](#def-pt4-paplay-fun), [`PT4.PapLay.Name`](#def-pt4-paplay-name), [`PT4.PapLay.IsFacet`](#def-pt4-paplay-isfacet), [`PT4.PapLay.ev`](#def-pt4-paplay-ev), [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.PapLay.Opn`](#def-pt4-paplay-opn), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-pt4-paplay-convexpolygon"></a>
**`PT4.PapLay.ConvexPolygon`** (line 113). p 0, .., p (n-1) are the vertices of a convex polygon in this cyclic order.

```lean
def PT4.PapLay.ConvexPolygon : ℕ → (ℕ → ℝ × ℝ) → Prop :=
fun (n : ℕ) (p : ℕ → ℝ × ℝ) ↦
  ∀ t < n,
    ∃ (a : ℝ) (b : ℝ) (c : ℝ),
      ∀ s < n, 0 ≤ a + b * (p s).1 + c * (p s).2 ∧ (a + b * (p s).1 + c * (p s).2 = 0 ↔ s = t ∨ s = (t + 1) % n)
```

<a id="def-pt4-paplay-fits"></a>
**`PT4.PapLay.Fits`** (line 117). There are an affine function f and a polynomial g of degree at most 2 with f(alpha_x) + g(z) = 0 at all rim cells of w and not 0 at some cell.

```lean
def PT4.PapLay.Fits : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → (ℝ → ℝ × ℝ) → PT4.Arith.Ell → Prop :=
fun (n m : ℕ) (x z : ℕ → ℝ) (α : ℝ → ℝ × ℝ) (w : PT4.Arith.Ell) ↦
  ∃ (f : Fin 3 → ℝ) (g : Fin 3 → ℝ),
    (∀ t < n, ∀ r < m, w.F (x t) (z r) = 0 → PT4.Arith.aff f (α (x t)) + (g 0 + g 1 * z r + g 2 * z r ^ 2) = 0) ∧
      ∃ t < n, ∃ r < m, PT4.Arith.aff f (α (x t)) + (g 0 + g 1 * z r + g 2 * z r ^ 2) ≠ 0
```

Uses: [`PT4.Arith.aff`](#def-pt4-arith-aff), [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-paplay-row"></a>
**`PT4.PapLay.row`** (line 122). The rows 0, 1, 2, ..

```lean
def PT4.PapLay.row : ℕ → ℝ :=
fun (r : ℕ) ↦ ↑r
```

<a id="def-pt4-paplay-a4"></a>
**`PT4.PapLay.A4`** (line 125). The PRINTED condition (A4); the columns are the integers 0, .., N1 + 100 and the numbers of Y, the rows are 0, .., M1 + 100.

```lean
def PT4.PapLay.A4 : ℕ → ℕ → Finset ℝ → Finset PT4.Arith.Ell → Prop :=
fun (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset PT4.Arith.Ell) ↦
  ∀ (α : ℝ → ℝ × ℝ),
    (PT4.PapLay.ConvexPolygon (PT4.Arith.nn N1 Y) fun (t : ℕ) ↦ α (PT4.Arith.col N1 Y t)) →
      (∀ k ≤ N1 + 100, α ↑k = (↑k, ↑k ^ 2)) →
        (∀ w ∈ C₁, PT4.PapLay.Fits (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row α w) →
          ∀ y ∈ Y, α y = (y, y ^ 2)
```

Uses: [`PT4.Arith.mm`](#def-pt4-arith-mm), [`PT4.PapLay.ConvexPolygon`](#def-pt4-paplay-convexpolygon), [`PT4.PapLay.Fits`](#def-pt4-paplay-fits), [`PT4.Arith.col`](#def-pt4-arith-col), [`PT4.Arith.nn`](#def-pt4-arith-nn), [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.PapLay.row`](#def-pt4-paplay-row).

<a id="def-pt4-paplay-system"></a>
**`PT4.PapLay.System`** (line 130). DEFINITION 10.1: arithmetic systems.

```lean
structure PT4.PapLay.System (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset PT4.Arith.Ell) : Prop
number of parameters: 4
fields:
  PT4.PapLay.System.hN : 1 ≤ N1
  PT4.PapLay.System.hM : 1 ≤ M1
  PT4.PapLay.System.hY : ∀ y ∈ Y, 0 < y ∧ y < ↑N1 ∧ ∀ (k : ℤ), y ≠ ↑k
  PT4.PapLay.System.caps : ∀ w ∈ C₁, PT4.PapLay.IsCap w
  PT4.PapLay.System.A1 : ∀ w ∈ C₁, ∀ (x z : ℝ), ↑N1 ≤ x ∨ ↑M1 ≤ z → 0 < w.F x z
  PT4.PapLay.System.A2hole : ∀ w ∈ C₁,
      ∃ t < PT4.Arith.nn N1 Y, ∃ r < PT4.Arith.mm M1, w.F (PT4.Arith.col N1 Y t) (PT4.PapLay.row r) < 0
  PT4.PapLay.System.A2disj : ∀ w ∈ C₁,
      ∀ w' ∈ C₁,
        w ≠ w' →
          ∀ t < PT4.Arith.nn N1 Y,
            ∀ r < PT4.Arith.mm M1,
              ¬(w.F (PT4.Arith.col N1 Y t) (PT4.PapLay.row r) < 0 ∧ w'.F (PT4.Arith.col N1 Y t) (PT4.PapLay.row r) < 0)
  PT4.PapLay.System.A2rim : ∀ w ∈ C₁,
      ∀ w' ∈ C₁,
        ∀ t < PT4.Arith.nn N1 Y,
          ∀ r < PT4.Arith.mm M1,
            w.F (PT4.Arith.col N1 Y t) (PT4.PapLay.row r) = 0 → ¬w'.F (PT4.Arith.col N1 Y t) (PT4.PapLay.row r) < 0
  PT4.PapLay.System.A3 : ∀ w ∈ C₁,
      PT4.PapLay.Rigid (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row w
  PT4.PapLay.System.A4 : PT4.PapLay.A4 N1 M1 Y C₁
constructor:
  PT4.PapLay.System.mk {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset PT4.Arith.Ell} (hN : 1 ≤ N1) (hM : 1 ≤ M1)
    (hY : ∀ y ∈ Y, 0 < y ∧ y < ↑N1 ∧ ∀ (k : ℤ), y ≠ ↑k) (caps : ∀ w ∈ C₁, PT4.PapLay.IsCap w)
    (A1 : ∀ w ∈ C₁, ∀ (x z : ℝ), ↑N1 ≤ x ∨ ↑M1 ≤ z → 0 < w.F x z)
    (A2hole :
      ∀ w ∈ C₁, ∃ t < PT4.Arith.nn N1 Y, ∃ r < PT4.Arith.mm M1, w.F (PT4.Arith.col N1 Y t) (PT4.PapLay.row r) < 0)
    (A2disj :
      ∀ w ∈ C₁,
        ∀ w' ∈ C₁,
          w ≠ w' →
            ∀ t < PT4.Arith.nn N1 Y,
              ∀ r < PT4.Arith.mm M1,
                ¬(w.F (PT4.Arith.col N1 Y t) (PT4.PapLay.row r) < 0 ∧
                    w'.F (PT4.Arith.col N1 Y t) (PT4.PapLay.row r) < 0))
    (A2rim :
      ∀ w ∈ C₁,
        ∀ w' ∈ C₁,
          ∀ t < PT4.Arith.nn N1 Y,
            ∀ r < PT4.Arith.mm M1,
              w.F (PT4.Arith.col N1 Y t) (PT4.PapLay.row r) = 0 → ¬w'.F (PT4.Arith.col N1 Y t) (PT4.PapLay.row r) < 0)
    (A3 : ∀ w ∈ C₁, PT4.PapLay.Rigid (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row w)
    (A4 : PT4.PapLay.A4 N1 M1 Y C₁) : PT4.PapLay.System N1 M1 Y C₁
```

Uses: [`PT4.Arith.mm`](#def-pt4-arith-mm), [`PT4.PapLay.A4`](#def-pt4-paplay-a4), [`PT4.PapLay.IsCap`](#def-pt4-paplay-iscap), [`PT4.Arith.col`](#def-pt4-arith-col), [`PT4.PapLay.Rigid`](#def-pt4-paplay-rigid), [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f), [`PT4.Arith.nn`](#def-pt4-arith-nn), [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.PapLay.row`](#def-pt4-paplay-row).

<a id="def-pt4-paplay-chordcap"></a>
**`PT4.PapLay.chordCap`** (line 145). (11.1): the chord cap for {x1, x2}, {x3, x4}, centre row d; c = (x1 + x2)/2.

```lean
def PT4.PapLay.chordCap : ℝ → ℝ → ℝ → ℝ → PT4.Arith.Ell :=
fun (x₁ x₂ x₄ d : ℝ) ↦
  { la := 1, mu := (x₂ - (x₁ + x₂) / 2) ^ 2 - (x₄ - (x₁ + x₂) / 2) ^ 2,
    rho := (x₄ - (x₁ + x₂) / 2) ^ 2 + ((x₂ - (x₁ + x₂) / 2) ^ 2 - (x₄ - (x₁ + x₂) / 2) ^ 2), c := (x₁ + x₂) / 2,
    d := d }
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-paplay-chordfor"></a>
**`PT4.PapLay.ChordFor`** (line 153). w is the chord cap for the pairs {p, q} and {r, s} (the order of the two pairs is free), with the centre row d.

```lean
def PT4.PapLay.ChordFor : ℝ → ℝ → ℝ → ℝ → ℝ → PT4.Arith.Ell → Prop :=
fun (p q r s d : ℝ) (w : PT4.Arith.Ell) ↦
  ∃ (x₁ : ℝ) (x₂ : ℝ) (x₃ : ℝ) (x₄ : ℝ),
    x₁ < x₃ ∧
      x₃ < x₄ ∧
        x₄ < x₂ ∧
          x₁ + x₂ = x₃ + x₄ ∧
            w = PT4.PapLay.chordCap x₁ x₂ x₄ d ∧
              ({x₁, x₂} = {p, q} ∧ {x₃, x₄} = {r, s} ∨ {x₁, x₂} = {r, s} ∧ {x₃, x₄} = {p, q})
```

Uses: [`PT4.PapLay.chordCap`](#def-pt4-paplay-chordcap), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-paplay-squarecap"></a>
**`PT4.PapLay.squareCap`** (line 158). (11.2): the square cap for p, with r = p^2/2, la = 48/(p(p^2-4)), rho = la (r/2 + 1)^2 + 25.

```lean
def PT4.PapLay.squareCap : ℝ → ℝ → PT4.Arith.Ell :=
fun (p d : ℝ) ↦
  { la := 48 / (p * (p ^ 2 - 4)), mu := 1, rho := 48 / (p * (p ^ 2 - 4)) * (p ^ 2 / 2 / 2 + 1) ^ 2 + 25,
    c := p ^ 2 / 2 / 2, d := d }
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-paplay-par"></a>
**`PT4.PapLay.Par`** (line 166). The line through a, b and the line through c, d are parallel (the points a, b are different, and c, d are different).

```lean
def PT4.PapLay.Par : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → Prop :=
fun (a b c d : ℝ × ℝ) ↦ a ≠ b ∧ c ≠ d ∧ (b.1 - a.1) * (d.2 - c.2) = (b.2 - a.2) * (d.1 - c.1)
```

### File `Library/LinearSize/Programs.lean`

<a id="def-pt4-sz-prog"></a>
**`PT4.Sz.Prog`** (line 27). A PROGRAM on n real variables.

```lean
structure PT4.Sz.Prog : Type
number of parameters: 0
fields:
  PT4.Sz.Prog.n : ℕ
  PT4.Sz.Prog.add : List (Fin self.n × Fin self.n × Fin self.n)
  PT4.Sz.Prog.mul : List (Fin self.n × Fin self.n × Fin self.n)
  PT4.Sz.Prog.one : List (Fin self.n)
  PT4.Sz.Prog.pos : List (Fin self.n)
constructor:
  PT4.Sz.Prog.mk (n : ℕ) (add mul : List (Fin n × Fin n × Fin n)) (one pos : List (Fin n)) : PT4.Sz.Prog
```

<a id="def-pt4-sz-prog-sol"></a>
**`PT4.Sz.Prog.Sol`** (line 39). The set of the program.

```lean
def PT4.Sz.Prog.Sol : (P : PT4.Sz.Prog) → Set (Fin P.n → ℝ) :=
fun (P : PT4.Sz.Prog) ↦
  {x : Fin P.n → ℝ |
    (∀ e ∈ P.add, x e.1 + x e.2.1 = x e.2.2) ∧
      (∀ e ∈ P.mul, x e.1 * x e.2.1 = x e.2.2) ∧ (∀ a ∈ P.one, x a = 1) ∧ ∀ a ∈ P.pos, 0 < x a}
```

Uses: [`PT4.Sz.Prog`](#def-pt4-sz-prog).

<a id="def-pt4-sz-prog-size"></a>
**`PT4.Sz.Prog.size`** (line 43). The size of the program.

```lean
def PT4.Sz.Prog.size : PT4.Sz.Prog → ℕ :=
fun (P : PT4.Sz.Prog) ↦ P.n + P.add.length + P.mul.length + P.one.length + P.pos.length
```

Uses: [`PT4.Sz.Prog`](#def-pt4-sz-prog).

### File `Library/LinkedCaps/Defs.lean`

<a id="def-pt4-lnk-fam"></a>
**`PT4.Lnk.fam`** (line 33). The six forced families: kind and residue of the place.

```lean
def PT4.Lnk.fam : Fin 6 → PT4.Cap.Kind × ℕ :=
![(PT4.Cap.Kind.D, 19), (PT4.Cap.Kind.D, 22), (PT4.Cap.Kind.D', 16), (PT4.Cap.Kind.D', 31), (PT4.Cap.Kind.X, 0),
  (PT4.Cap.Kind.X', 8)]
```

Uses: [`PT4.Cap.Kind`](#def-pt4-cap-kind).

<a id="def-pt4-lnk-cp"></a>
**`PT4.Lnk.Cp`** (line 36). Forced caps (family, row) and optional caps.

```lean
@[reducible] def PT4.Lnk.Cp : ℕ → Type → Type :=
fun (n : ℕ) (κ : Type) ↦ Fin 6 × ZMod n ⊕ κ
```

<a id="def-pt4-lnk-vx"></a>
**`PT4.Lnk.Vx`** (line 38). vertices: the two polygons and the caps.

```lean
@[reducible] def PT4.Lnk.Vx : ℕ → Type → Type :=
fun (n : ℕ) (κ : Type) ↦ (ZMod n ⊕ ZMod n) ⊕ PT4.Lnk.Cp n κ
```

Uses: [`PT4.Lnk.Cp`](#def-pt4-lnk-cp).

<a id="def-pt4-lnk-kd"></a>
**`PT4.Lnk.kd`** (line 41). The kind of a cap: the kind of its family for a forced cap, and `O` for an optional cap.

```lean
def PT4.Lnk.kd : {n : ℕ} → {κ : Type} → PT4.Lnk.Cp n κ → PT4.Cap.Kind :=
fun {n : ℕ} {κ : Type} (x : PT4.Lnk.Cp n κ) ↦
  match x with
  | Sum.inl a => (PT4.Lnk.fam a.1).1
  | Sum.inr val => PT4.Cap.Kind.O
```

Uses: [`PT4.Lnk.fam`](#def-pt4-lnk-fam), [`PT4.Lnk.Cp`](#def-pt4-lnk-cp), [`PT4.Cap.Kind`](#def-pt4-cap-kind).

<a id="def-pt4-lnk-ce"></a>
**`PT4.Lnk.ce`** (line 44). The place of a cap; `z` lists the places of the optional caps.

```lean
def PT4.Lnk.ce : {n : ℕ} → {κ : Type} → (κ → PT4.Cap.Cl n) → PT4.Lnk.Cp n κ → PT4.Cap.Cl n :=
fun {n : ℕ} {κ : Type} (z : κ → PT4.Cap.Cl n) (x : PT4.Lnk.Cp n κ) ↦
  match x with
  | Sum.inl a => (5 * a.2 + ↑(PT4.Lnk.fam a.1).2, a.2)
  | Sum.inr k => z k
```

Uses: [`PT4.Cap.Cl`](#def-pt4-cap-cl), [`PT4.Lnk.fam`](#def-pt4-lnk-fam), [`PT4.Lnk.Cp`](#def-pt4-lnk-cp), [`PT4.Cap.Kind`](#def-pt4-cap-kind).

<a id="def-pt4-lnk-vx"></a>
**`PT4.Lnk.vx`** (line 52). The vectors of the vertices.

```lean
def PT4.Lnk.vx : {n : ℕ} → {κ : Type} → (κ → PT4.Cap.Cl n) → PT4.Lnk.Vx n κ → PT4.Cap.E5 :=
fun {n : ℕ} {κ : Type} (z : κ → PT4.Cap.Cl n) (x : PT4.Lnk.Vx n κ) ↦
  match x with
  | Sum.inl (Sum.inl i) => PT4.Cap.VE i
  | Sum.inl (Sum.inr j) => PT4.Cap.UE j
  | Sum.inr c => PT4.Cap.cap (PT4.Lnk.kd c) (PT4.Lnk.ce z c)
```

Uses: [`PT4.Lnk.ce`](#def-pt4-lnk-ce), [`PT4.Cap.Cl`](#def-pt4-cap-cl), [`PT4.Cap.VE`](#def-pt4-cap-ve), [`PT4.Lnk.kd`](#def-pt4-lnk-kd), [`PT4.Cap.UE`](#def-pt4-cap-ue), [`PT4.Cap.cap`](#def-pt4-cap-cap), [`PT4.Lnk.Cp`](#def-pt4-lnk-cp), [`PT4.Lnk.Vx`](#def-pt4-lnk-vx), [`PT4.Cap.E5`](#def-pt4-cap-e5).

### File `Library/LinkedCaps/Main.lean`

<a id="def-pt4-lnk-allowed"></a>
**`PT4.Lnk.Allowed`** (line 125). The condition on the set T in the text: the residues t - 5 r of its cells are odd numbers from 37 to n - 11.

```lean
def PT4.Lnk.Allowed : {n : ℕ} → Finset (PT4.Cap.Cl n) → Prop :=
fun {n : ℕ} (T : Finset (PT4.Cap.Cl n)) ↦ ∀ s ∈ T, ∃ (r : ℕ), Odd r ∧ 37 ≤ r ∧ r + 11 ≤ n ∧ s.1 - 5 * s.2 = ↑r
```

Uses: [`PT4.Cap.Cl`](#def-pt4-cap-cl).

<a id="def-pt4-lnk-p"></a>
**`PT4.Lnk.P`** (line 128). The vertices of the polytope P_(n,T) of the text.

```lean
def PT4.Lnk.P : {n : ℕ} → (T : Finset (PT4.Cap.Cl n)) → PT4.Lnk.Vx n ↥T → Fin 4 → ℝ :=
fun {n : ℕ} (T : Finset (PT4.Cap.Cl n)) ↦ PT4.Lnk.pt fun (s : ↥T) ↦ ↑s
```

Uses: [`PT4.Cap.Cl`](#def-pt4-cap-cl), [`PT4.Lnk.pt`](#def-pt4-lnk-pt), [`PT4.Lnk.Vx`](#def-pt4-lnk-vx).

### File `Library/LinkedCaps/Points.lean`

<a id="def-pt4-lnk-a"></a>
**`PT4.Lnk.a`** (line 65). The unit vector a_t = (cos t th, sin t th), th = 2 pi / n.

```lean
def PT4.Lnk.a : {n : ℕ} → ZMod n → Fin 2 → ℝ :=
fun {n : ℕ} (t : ZMod n) ↦ ![Real.cos (PT4.Cap.ang t), Real.sin (PT4.Cap.ang t)]
```

Uses: [`PT4.Cap.ang`](#def-pt4-cap-ang).

<a id="def-pt4-lnk-v"></a>
**`PT4.Lnk.v`** (line 67). The vertex v_t of the regular n-gon {y : a_t . y <= 1 for all t}; see `v_spec`.

```lean
def PT4.Lnk.v : {n : ℕ} → ZMod n → Fin 2 → ℝ :=
fun {n : ℕ} (t : ZMod n) ↦
  ![Real.cos (PT4.Cap.ang t + PT4.Cap.th n / 2) / Real.cos (PT4.Cap.th n / 2),
    Real.sin (PT4.Cap.ang t + PT4.Cap.th n / 2) / Real.cos (PT4.Cap.th n / 2)]
```

Uses: [`PT4.Cap.th`](#def-pt4-cap-th), [`PT4.Cap.ang`](#def-pt4-cap-ang).

<a id="def-pt4-lnk-pr"></a>
**`PT4.Lnk.pr`** (line 69). A point (y,z) of R^4 = R^2 x R^2.

```lean
def PT4.Lnk.pr : (Fin 2 → ℝ) → (Fin 2 → ℝ) → Fin 4 → ℝ :=
fun (y z : Fin 2 → ℝ) ↦ ![y 0, y 1, z 0, z 1]
```

<a id="def-pt4-lnk-cappt"></a>
**`PT4.Lnk.capPt`** (line 72). The caps `D, D', X, X', O` with the place `(i,j)`, as points of `ℝ^4`; the formulas are those of Section 3, with `c = cos θ`.

```lean
def PT4.Lnk.capPt : {n : ℕ} → PT4.Cap.Kind → PT4.Cap.Cl n → Fin 4 → ℝ :=
fun {n : ℕ} (x : PT4.Cap.Kind) (x_1 : PT4.Cap.Cl n) ↦
  match (motive := PT4.Cap.Kind → PT4.Cap.Cl n → Fin 4 → ℝ) x, x_1 with
  | PT4.Cap.Kind.D, s => (1 / (1 + 2 * Real.cos (PT4.Cap.th n))) • PT4.Lnk.pr (PT4.Lnk.v s.1) (2 • PT4.Lnk.a s.2)
  | PT4.Cap.Kind.D', s => (1 / (1 + 2 * Real.cos (PT4.Cap.th n))) • PT4.Lnk.pr (2 • PT4.Lnk.a s.1) (PT4.Lnk.v s.2)
  | PT4.Cap.Kind.X, s =>
    (1 / (2 * Real.cos (PT4.Cap.th n) * (1 + Real.cos (PT4.Cap.th n)))) •
      PT4.Lnk.pr (PT4.Lnk.a s.1) ((1 + 2 * Real.cos (PT4.Cap.th n)) • PT4.Lnk.a s.2)
  | PT4.Cap.Kind.X', s =>
    (1 / (2 * Real.cos (PT4.Cap.th n) * (1 + Real.cos (PT4.Cap.th n)))) •
      PT4.Lnk.pr ((1 + 2 * Real.cos (PT4.Cap.th n)) • PT4.Lnk.a s.1) (PT4.Lnk.a s.2)
  | PT4.Cap.Kind.O, s => (1 / (1 + Real.cos (PT4.Cap.th n))) • PT4.Lnk.pr (PT4.Lnk.a s.1) (PT4.Lnk.a s.2)
```

Uses: [`PT4.Lnk.pr`](#def-pt4-lnk-pr), [`PT4.Cap.Cl`](#def-pt4-cap-cl), [`PT4.Lnk.a`](#def-pt4-lnk-a), [`PT4.Lnk.v`](#def-pt4-lnk-v), [`PT4.Cap.th`](#def-pt4-cap-th), [`PT4.Cap.Kind`](#def-pt4-cap-kind).

<a id="def-pt4-lnk-pt"></a>
**`PT4.Lnk.pt`** (line 80). The vertices: v_i = (v_i, 0), u_j = (0, v_j) and the caps.

```lean
def PT4.Lnk.pt : {n : ℕ} → {κ : Type} → (κ → PT4.Cap.Cl n) → PT4.Lnk.Vx n κ → Fin 4 → ℝ :=
fun {n : ℕ} {κ : Type} (z : κ → PT4.Cap.Cl n) (x : PT4.Lnk.Vx n κ) ↦
  match (motive := PT4.Lnk.Vx n κ → Fin 4 → ℝ) x with
  | Sum.inl (Sum.inl i) => PT4.Lnk.pr (PT4.Lnk.v i) 0
  | Sum.inl (Sum.inr j) => PT4.Lnk.pr 0 (PT4.Lnk.v j)
  | Sum.inr c => PT4.Lnk.capPt (PT4.Lnk.kd c) (PT4.Lnk.ce z c)
```

Uses: [`PT4.Lnk.ce`](#def-pt4-lnk-ce), [`PT4.Lnk.pr`](#def-pt4-lnk-pr), [`PT4.Cap.Cl`](#def-pt4-cap-cl), [`PT4.Lnk.capPt`](#def-pt4-lnk-cappt), [`PT4.Lnk.kd`](#def-pt4-lnk-kd), [`PT4.Lnk.v`](#def-pt4-lnk-v), [`PT4.Lnk.Cp`](#def-pt4-lnk-cp), [`PT4.Lnk.Vx`](#def-pt4-lnk-vx).

<a id="def-pt4-lnk-th"></a>
**`PT4.Lnk.Th`** (line 106). (t, y) in R x R^4 as a vector of R^5, the height at the end.

```lean
def PT4.Lnk.Th : (ℝ × (Fin 4 → ℝ)) ≃ₗ[ℝ] PT4.Cap.E5 :=
{ toFun := fun (p : ℝ × (Fin 4 → ℝ)) ↦ ![p.2 0, p.2 1, p.2 2, p.2 3, p.1], map_add' := PT4.Lnk.Th._proof_2,
  map_smul' := PT4.Lnk.Th._proof_3, invFun := fun (x : PT4.Cap.E5) ↦ (x 4, ![x 0, x 1, x 2, x 3]),
  left_inv := PT4.Lnk.Th._proof_5, right_inv := PT4.Lnk.Th._proof_6 }
```

Uses: [`PT4.Cap.E5`](#def-pt4-cap-e5).

### File `Library/LocalStructure/Equations.lean`

<a id="def-pt4-locsco-isoz"></a>
**`PT4.LocSco.IsoZ`** (line 48). c is an isolated real common zero of g.

```lean
def PT4.LocSco.IsoZ : {n r : ℕ} → (Fin r → MvPolynomial (Fin n) ℚ) → (Fin n → ℝ) → Prop :=
fun {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) ↦
  (∀ (j : Fin r), PT4.LocShp.pev (g j) c = 0) ∧
    ∃ (ε : ℝ),
      0 < ε ∧ ∀ (x : Fin n → ℝ), (∀ (j : Fin r), PT4.LocShp.pev (g j) x = 0) → (∀ (i : Fin n), |x i - c i| < ε) → x = c
```

Uses: [`PT4.LocShp.pev`](#def-pt4-locshp-pev).

### File `Library/LocalStructure/Expressions.lean`

<a id="def-pt4-locshp-pev"></a>
**`PT4.LocShp.pev`** (line 479). The value of a polynomial over ℚ at a point of an ℝ-algebra.

```lean
def PT4.LocShp.pev : {n : ℕ} →
  {A : Type} → [inst : CommRing A] → [Algebra ℝ A] → MvPolynomial (Fin n) ℚ → (Fin n → A) → A :=
fun {n : ℕ} {A : Type} [CommRing A] [Algebra ℝ A] (g : MvPolynomial (Fin n) ℚ) (x : Fin n → A) ↦
  (MvPolynomial.aeval x) ((MvPolynomial.map (algebraMap ℚ ℝ)) g)
```

### File `Library/LocalStructure/Germs.lean`

<a id="def-pt4-locsb-powmap"></a>
**`PT4.LocSb.powMap`** (line 150). A map over ℝ on the elements with y^m = 0.

```lean
def PT4.LocSb.powMap : {A B : Type} →
  [inst : CommRing A] →
    [inst_1 : Algebra ℝ A] →
      [inst_2 : CommRing B] →
        [inst_3 : Algebra ℝ B] → (m : ℕ) → (A →ₐ[ℝ] B) → { y : A // y ^ m = 0 } → { y : B // y ^ m = 0 } :=
fun {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (m : ℕ) (φ : A →ₐ[ℝ] B)
    (y : { y : A // y ^ m = 0 }) ↦
  ⟨φ ↑y, PT4.LocSb.powMap._proof_1 m φ y⟩
```

### File `Library/LocalStructure/IntegerFaces.lean`

<a id="def-pt4-locsch-pta"></a>
**`PT4.LocSch.ptA`** (line 37). The point (x, x^2) of the parabola over A.

```lean
def PT4.LocSch.ptA : {A : Type} → [CommRing A] → A → A × A :=
fun {A : Type} [CommRing A] (x : A) ↦ (x, x ^ 2)
```

### File `Library/LocalStructure/LocalIsomorphism.lean`

<a id="def-pt4-ger-zl"></a>
**`PT4.Ger.Zl`** (line 36). The solutions of G over A with the residue p.

```lean
def PT4.Ger.Zl : {σ κ : Type} →
  (κ → MvPolynomial σ ℝ) →
    (σ → ℝ) → {A : Type} → [inst : CommRing A] → [inst_1 : Algebra ℝ A] → PT4.LocSch.Loc A → Type :=
fun {σ κ : Type} (G : κ → MvPolynomial σ ℝ) (p : σ → ℝ) {A : Type} [CommRing A] [Algebra ℝ A] (L : PT4.LocSch.Loc A) ↦
  { x : σ → A // (∀ (s : σ), L.π (x s) = p s) ∧ ∀ (k : κ), (MvPolynomial.aeval x) (G k) = 0 }
```

Uses: [`PT4.LocSch.Loc`](#def-pt4-locsch-loc).

<a id="def-pt4-ger-zlmap"></a>
**`PT4.Ger.zlMap`** (line 43). The image of a solution under a homomorphism that respects the residues.

```lean
def PT4.Ger.zlMap : {σ κ : Type} →
  (G : κ → MvPolynomial σ ℝ) →
    (p : σ → ℝ) →
      {A B : Type} →
        [inst : CommRing A] →
          [inst_1 : Algebra ℝ A] →
            [inst_2 : CommRing B] →
              [inst_3 : Algebra ℝ B] →
                {LA : PT4.LocSch.Loc A} →
                  {LB : PT4.LocSch.Loc B} →
                    (φ : A →ₐ[ℝ] B) → (∀ (a : A), LB.π (φ a) = LA.π a) → PT4.Ger.Zl G p LA → PT4.Ger.Zl G p LB :=
fun {σ κ : Type} (G : κ → MvPolynomial σ ℝ) (p : σ → ℝ) {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B]
    [Algebra ℝ B] {LA : PT4.LocSch.Loc A} {LB : PT4.LocSch.Loc B} (φ : A →ₐ[ℝ] B) (hφ : ∀ (a : A), LB.π (φ a) = LA.π a)
    (x : PT4.Ger.Zl G p LA) ↦
  ⟨fun (s : σ) ↦ φ (↑x s), PT4.Ger.zlMap._proof_1 G p φ hφ x⟩
```

Uses: [`PT4.Ger.Zl`](#def-pt4-ger-zl), [`PT4.LocSch.Loc`](#def-pt4-locsch-loc).

<a id="def-pt4-ger-lociso"></a>
**`PT4.Ger.LocIso`** (line 48). LOCALLY ISOMORPHIC: there are polynomials D, N_j with D(p) ≠ 0 and E, M_i with E(q) ≠ 0 such that x ↦ N(x)/D(x) and y ↦ M(y)/E(y) take p to q and q to p and are inverse bijections between the solutions of G at which D is a unit and the solutions of H at which E is a unit, over every commutative ℝ-algebra B.

```lean
def PT4.Ger.LocIso : {σ κ τ l : Type} → (κ → MvPolynomial σ ℝ) → (σ → ℝ) → (l → MvPolynomial τ ℝ) → (τ → ℝ) → Prop :=
fun {σ κ τ l : Type} (G : κ → MvPolynomial σ ℝ) (p : σ → ℝ) (H : l → MvPolynomial τ ℝ) (q : τ → ℝ) ↦
  ∃ (D : MvPolynomial σ ℝ) (N : τ → MvPolynomial σ ℝ) (E : MvPolynomial τ ℝ) (M : σ → MvPolynomial τ ℝ),
    (MvPolynomial.aeval p) D ≠ 0 ∧
      (MvPolynomial.aeval q) E ≠ 0 ∧
        (∀ (j : τ), (MvPolynomial.aeval p) (N j) = q j * (MvPolynomial.aeval p) D) ∧
          (∀ (i : σ), (MvPolynomial.aeval q) (M i) = p i * (MvPolynomial.aeval q) E) ∧
            (∀ (B : Type) [inst : CommRing B] [inst_1 : Algebra ℝ B] (x : σ → B) (u : B),
                (∀ (k : κ), (MvPolynomial.aeval x) (G k) = 0) →
                  (MvPolynomial.aeval x) D * u = 1 →
                    (∀ (k : l), (MvPolynomial.aeval fun (j : τ) ↦ (MvPolynomial.aeval x) (N j) * u) (H k) = 0) ∧
                      ∃ (w : B),
                        (MvPolynomial.aeval fun (j : τ) ↦ (MvPolynomial.aeval x) (N j) * u) E * w = 1 ∧
                          ∀ (i : σ),
                            (MvPolynomial.aeval fun (j : τ) ↦ (MvPolynomial.aeval x) (N j) * u) (M i) * w = x i) ∧
              ∀ (B : Type) [inst : CommRing B] [inst_1 : Algebra ℝ B] (y : τ → B) (w : B),
                (∀ (k : l), (MvPolynomial.aeval y) (H k) = 0) →
                  (MvPolynomial.aeval y) E * w = 1 →
                    (∀ (k : κ), (MvPolynomial.aeval fun (i : σ) ↦ (MvPolynomial.aeval y) (M i) * w) (G k) = 0) ∧
                      ∃ (u : B),
                        (MvPolynomial.aeval fun (i : σ) ↦ (MvPolynomial.aeval y) (M i) * w) D * u = 1 ∧
                          ∀ (j : τ), (MvPolynomial.aeval fun (i : σ) ↦ (MvPolynomial.aeval y) (M i) * w) (N j) * u = y j
```

### File `Library/LocalStructure/Naturality.lean`

<a id="def-pt4-locsch-dmap"></a>
**`PT4.LocSch.dmap`** (line 75). THE FUNCTOR Def ON MAPS OVER ℝ.

```lean
def PT4.LocSch.dmap : {A B : Type} →
  [inst : CommRing A] →
    [inst_1 : Algebra ℝ A] →
      [inst_2 : CommRing B] →
        [inst_3 : Algebra ℝ B] →
          {LA : PT4.LocSch.Loc A} →
            {LB : PT4.LocSch.Loc B} →
              (φ : A →ₐ[ℝ] B) →
                (∀ (a : A), LB.π (φ a) = LA.π a) →
                  {V : Type} → {d : ℕ} → (v : V → Fin d → ℝ) → PT4.LocSch.Def LA v → PT4.LocSch.Def LB v :=
fun {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] {LA : PT4.LocSch.Loc A} {LB : PT4.LocSch.Loc B}
    (φ : A →ₐ[ℝ] B) (hφ : ∀ (a : A), LB.π (φ a) = LA.π a) {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  Quotient.map
    (fun (X : { X : V → Fin (d + 1) → A // PT4.LocSch.AReal LA v X }) ↦
      ⟨fun (i : V) (k : Fin (d + 1)) ↦ φ (↑X i k), PT4.LocSch.dmap._proof_1 φ hφ v X⟩)
    (PT4.LocSch.dmap._proof_2 φ hφ v)
```

Uses: [`PT4.LocSch.AReal`](#def-pt4-locsch-areal), [`PT4.LocSch.Loc`](#def-pt4-locsch-loc), [`PT4.LocSch.Def`](#def-pt4-locsch-def), [`PT4.LocSch.setoid`](#def-pt4-locsch-setoid).

### File `Library/LocalStructure/NormalizedSystem.lean`

<a id="def-pt4-ger-norm"></a>
**`PT4.Ger.Norm`** (line 44). A normalization of v: supporting forms a, d + 1 vertices b with independent vectors, a spanning tree T of the non-incidences.

```lean
structure PT4.Ger.Norm {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (a : PT4.GConv.Fac v → Fin (d + 1) → ℝ)
  (b : Fin (d + 1) → V) (T : SimpleGraph (V ⊕ PT4.GConv.Fac v)) : Prop
number of parameters: 6
fields:
  PT4.Ger.Norm.nn : ∀ (Z : PT4.GConv.Fac v) (i : V), 0 ≤ a Z ⬝ᵥ PT4.LocSch.hz (v i)
  PT4.Ger.Norm.inc : ∀ (Z : PT4.GConv.Fac v) (i : V), a Z ⬝ᵥ PT4.LocSch.hz (v i) = 0 ↔ i ∈ ↑Z
  PT4.Ger.Norm.ind : (Matrix.of fun (s : Fin (d + 1)) ↦ PT4.LocSch.hz (v (b s))).det ≠ 0
  PT4.Ger.Norm.sub : T ≤ PT4.GConv.graph v
  PT4.Ger.Norm.tree : T.IsTree
constructor:
  PT4.Ger.Norm.mk {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {a : PT4.GConv.Fac v → Fin (d + 1) → ℝ} {b : Fin (d + 1) → V}
    {T : SimpleGraph (V ⊕ PT4.GConv.Fac v)} (nn : ∀ (Z : PT4.GConv.Fac v) (i : V), 0 ≤ a Z ⬝ᵥ PT4.LocSch.hz (v i))
    (inc : ∀ (Z : PT4.GConv.Fac v) (i : V), a Z ⬝ᵥ PT4.LocSch.hz (v i) = 0 ↔ i ∈ ↑Z)
    (ind : (Matrix.of fun (s : Fin (d + 1)) ↦ PT4.LocSch.hz (v (b s))).det ≠ 0) (sub : T ≤ PT4.GConv.graph v)
    (tree : T.IsTree) : PT4.Ger.Norm v a b T
```

Uses: [`PT4Fin.IsFacet`](#def-pt4fin-isfacet), [`PT4.GConv.graph`](#def-pt4-gconv-graph), [`PT4.GConv.Fac`](#def-pt4-gconv-fac), [`PT4.LocSch.hz`](#def-pt4-locsch-hz).

<a id="def-pt4-ger-vr"></a>
**`PT4.Ger.Vr`** (line 52). The unknowns: the coordinates of the vectors and of the forms.

```lean
@[reducible] def PT4.Ger.Vr : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦ (V ⊕ PT4.GConv.Fac v) × Fin (d + 1)
```

Uses: [`PT4.GConv.Fac`](#def-pt4-gconv-fac).

<a id="def-pt4-ger-eq"></a>
**`PT4.Ger.Eq`** (line 55). The equations: the incidences, the chosen vertices, the edges of the tree.

```lean
@[reducible] def PT4.Ger.Eq : {V : Type} → {d : ℕ} → (v : V → Fin d → ℝ) → SimpleGraph (V ⊕ PT4.GConv.Fac v) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (T : SimpleGraph (V ⊕ PT4.GConv.Fac v)) ↦
  { p : V × PT4.GConv.Fac v // p.1 ∈ ↑p.2 } ⊕
    Fin (d + 1) × Fin (d + 1) ⊕ { p : V × PT4.GConv.Fac v // T.Adj (Sum.inl p.1) (Sum.inr p.2) }
```

Uses: [`PT4Fin.IsFacet`](#def-pt4fin-isfacet), [`PT4.GConv.Fac`](#def-pt4-gconv-fac).

<a id="def-pt4-ger-val"></a>
**`PT4.Ger.val`** (line 59). The value of the unknown form of Z at the unknown vector of i.

```lean
def PT4.Ger.val : {V : Type} → {d : ℕ} → (v : V → Fin d → ℝ) → PT4.GConv.Fac v → V → MvPolynomial (PT4.Ger.Vr v) ℝ :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (Z : PT4.GConv.Fac v) (i : V) ↦
  ∑ k : Fin (d + 1), MvPolynomial.X (Sum.inr Z, k) * MvPolynomial.X (Sum.inl i, k)
```

Uses: [`PT4.GConv.Fac`](#def-pt4-gconv-fac), [`PT4.Ger.Vr`](#def-pt4-ger-vr).

<a id="def-pt4-ger-nsys"></a>
**`PT4.Ger.nsys`** (line 62). The normalized system.

```lean
def PT4.Ger.nsys : {V : Type} →
  {d : ℕ} →
    (v : V → Fin d → ℝ) →
      (PT4.GConv.Fac v → Fin (d + 1) → ℝ) →
        (Fin (d + 1) → V) → (T : SimpleGraph (V ⊕ PT4.GConv.Fac v)) → PT4.Ger.Eq v T → MvPolynomial (PT4.Ger.Vr v) ℝ :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (a : PT4.GConv.Fac v → Fin (d + 1) → ℝ) (b : Fin (d + 1) → V)
    (T : SimpleGraph (V ⊕ PT4.GConv.Fac v)) (x : PT4.Ger.Eq v T) ↦
  match x with
  | Sum.inl p => PT4.Ger.val v (↑p).2 (↑p).1
  | Sum.inr (Sum.inl q) => MvPolynomial.X (Sum.inl (b q.1), q.2) - MvPolynomial.C (PT4.LocSch.hz (v (b q.1)) q.2)
  | Sum.inr (Sum.inr p) => PT4.Ger.val v (↑p).2 (↑p).1 - MvPolynomial.C (a (↑p).2 ⬝ᵥ PT4.LocSch.hz (v (↑p).1))
```

Uses: [`PT4Fin.IsFacet`](#def-pt4fin-isfacet), [`PT4.GConv.Fac`](#def-pt4-gconv-fac), [`PT4.Ger.val`](#def-pt4-ger-val), [`PT4.Ger.Eq`](#def-pt4-ger-eq), [`PT4.Ger.Vr`](#def-pt4-ger-vr), [`PT4.LocSch.hz`](#def-pt4-locsch-hz).

<a id="def-pt4-ger-npt"></a>
**`PT4.Ger.npt`** (line 68). Its base point: the vectors (1, v_i) and the forms a_Z.

```lean
def PT4.Ger.npt : {V : Type} → {d : ℕ} → (v : V → Fin d → ℝ) → (PT4.GConv.Fac v → Fin (d + 1) → ℝ) → PT4.Ger.Vr v → ℝ :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (a : PT4.GConv.Fac v → Fin (d + 1) → ℝ) (x : PT4.Ger.Vr v) ↦
  match x with
  | (Sum.inl i, k) => PT4.LocSch.hz (v i) k
  | (Sum.inr Z, k) => a Z k
```

Uses: [`PT4.GConv.Fac`](#def-pt4-gconv-fac), [`PT4.Ger.Vr`](#def-pt4-ger-vr), [`PT4.LocSch.hz`](#def-pt4-locsch-hz).

<a id="def-pt4-ger-vc"></a>
**`PT4.Ger.vc`** (line 77). The vectors and the forms of a point.

```lean
def PT4.Ger.vc : {V : Type} → {d : ℕ} → {v : V → Fin d → ℝ} → {A : Type} → (PT4.Ger.Vr v → A) → V → Fin (d + 1) → A :=
fun {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {A : Type} (x : PT4.Ger.Vr v → A) (i : V) (k : Fin (d + 1)) ↦
  x (Sum.inl i, k)
```

Uses: [`PT4.GConv.Fac`](#def-pt4-gconv-fac), [`PT4.Ger.Vr`](#def-pt4-ger-vr).

### File `Library/LocalStructure/PolynomialSystems.lean`

<a id="def-pt4-locshp-zr"></a>
**`PT4.LocShp.Zr`** (line 54). The solutions over A with residue c (c real).

```lean
def PT4.LocShp.Zr : {n r : ℕ} →
  (Fin r → MvPolynomial (Fin n) ℚ) →
    (Fin n → ℝ) → {A : Type} → [inst : CommRing A] → [inst_1 : Algebra ℝ A] → PT4.LocSch.Loc A → Type :=
fun {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) {A : Type} [CommRing A] [Algebra ℝ A]
    (L : PT4.LocSch.Loc A) ↦
  { x : Fin n → A // (∀ (i : Fin n), L.π (x i) = c i) ∧ ∀ (j : Fin r), PT4.LocShp.pev (g j) x = 0 }
```

Uses: [`PT4.LocSch.Loc`](#def-pt4-locsch-loc), [`PT4.LocShp.pev`](#def-pt4-locshp-pev).

<a id="def-pt4-locshp-zrmap"></a>
**`PT4.LocShp.zrMap`** (line 58). The map that an algebra homomorphism `φ : A → B`, compatible with the residues, induces on solutions: it sends a solution over `A` with the residue `c` to the solution over `B` with the coordinates `φ(x_i)`.

```lean
def PT4.LocShp.zrMap : {n r : ℕ} →
  (g : Fin r → MvPolynomial (Fin n) ℚ) →
    (c : Fin n → ℝ) →
      {A B : Type} →
        [inst : CommRing A] →
          [inst_1 : Algebra ℝ A] →
            [inst_2 : CommRing B] →
              [inst_3 : Algebra ℝ B] →
                {LA : PT4.LocSch.Loc A} →
                  {LB : PT4.LocSch.Loc B} →
                    (φ : A →ₐ[ℝ] B) → (∀ (a : A), LB.π (φ a) = LA.π a) → PT4.LocShp.Zr g c LA → PT4.LocShp.Zr g c LB :=
fun {n r : ℕ} (g : Fin r → MvPolynomial (Fin n) ℚ) (c : Fin n → ℝ) {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B]
    [Algebra ℝ B] {LA : PT4.LocSch.Loc A} {LB : PT4.LocSch.Loc B} (φ : A →ₐ[ℝ] B) (hφ : ∀ (a : A), LB.π (φ a) = LA.π a)
    (x : PT4.LocShp.Zr g c LA) ↦
  ⟨fun (i : Fin n) ↦ φ (↑x i), PT4.LocShp.zrMap._proof_1 g c φ hφ x⟩
```

Uses: [`PT4.LocSch.Loc`](#def-pt4-locsch-loc), [`PT4.LocShp.pev`](#def-pt4-locshp-pev), [`PT4.LocShp.Zr`](#def-pt4-locshp-zr).

### File `Library/LocalStructure/Polytopes.lean`

<a id="def-pt4-ger-supp"></a>
**`PT4.Ger.Supp`** (line 31). The forms a_Z are supporting forms of the facets: nonnegative at the vertices, and 0 exactly at the vertices of the facet.

```lean
def PT4.Ger.Supp : {V : Type} → {d : ℕ} → (v : V → Fin d → ℝ) → (PT4.GConv.Fac v → Fin (d + 1) → ℝ) → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (a : PT4.GConv.Fac v → Fin (d + 1) → ℝ) ↦
  (∀ (Z : PT4.GConv.Fac v) (i : V), 0 ≤ a Z ⬝ᵥ PT4.LocSch.hz (v i)) ∧
    ∀ (Z : PT4.GConv.Fac v) (i : V), a Z ⬝ᵥ PT4.LocSch.hz (v i) = 0 ↔ i ∈ ↑Z
```

Uses: [`PT4Fin.IsFacet`](#def-pt4fin-isfacet), [`PT4.GConv.Fac`](#def-pt4-gconv-fac), [`PT4.LocSch.hz`](#def-pt4-locsch-hz).

### File `Library/LocalStructure/TestRings.lean`

<a id="def-pt4-locsch-loc"></a>
**`PT4.LocSch.Loc`** (line 32). A TEST RING IN THE WIDE SENSE: a commutative ℝ-algebra with a residue map π to ℝ such that each element with a residue different from 0 is a unit; so A is a local ring with residue field ℝ.

```lean
structure PT4.LocSch.Loc (A : Type) [CommRing A] [Algebra ℝ A] : Type
number of parameters: 3
fields:
  PT4.LocSch.Loc.π : A →ₐ[ℝ] ℝ
  PT4.LocSch.Loc.unt : ∀ (a : A), self.π a ≠ 0 → IsUnit a
constructor:
  PT4.LocSch.Loc.mk {A : Type} [CommRing A] [Algebra ℝ A] (π : A →ₐ[ℝ] ℝ) (unt : ∀ (a : A), π a ≠ 0 → IsUnit a) :
    PT4.LocSch.Loc A
```

<a id="def-pt4-locsch-loc-pv"></a>
**`PT4.LocSch.Loc.pv`** (line 49). The reduction of a vector.

```lean
def PT4.LocSch.Loc.pv : {A : Type} →
  [inst : CommRing A] → [inst_1 : Algebra ℝ A] → PT4.LocSch.Loc A → {n : ℕ} → (Fin n → A) → Fin n → ℝ :=
fun {A : Type} [CommRing A] [Algebra ℝ A] (L : PT4.LocSch.Loc A) {n : ℕ} (x : Fin n → A) (k : Fin n) ↦ L.π (x k)
```

Uses: [`PT4.LocSch.Loc`](#def-pt4-locsch-loc).

<a id="def-pt4-locsch-hz"></a>
**`PT4.LocSch.hz`** (line 52). The homogeneous vector (1, v).

```lean
def PT4.LocSch.hz : {d : ℕ} → (Fin d → ℝ) → Fin (d + 1) → ℝ :=
fun {d : ℕ} (v : Fin d → ℝ) ↦ Fin.cons 1 v
```

<a id="def-pt4-locsch-areal"></a>
**`PT4.LocSch.AReal`** (line 55). AN A-REALIZATION OF THE POLYTOPE v (near v): points X i over A reducing to positive multiples of (1, v i); each facet has a form over A that vanishes on its points and reduces to a supporting form.

```lean
structure PT4.LocSch.AReal {A : Type} [CommRing A] [Algebra ℝ A] (L : PT4.LocSch.Loc A) {V : Type} {d : ℕ}
  (v : V → Fin d → ℝ) (X : V → Fin (d + 1) → A) : Prop
number of parameters: 8
fields:
  PT4.LocSch.AReal.res : ∀ (i : V), ∃ (ρ : ℝ), 0 < ρ ∧ L.pv (X i) = ρ • PT4.LocSch.hz (v i)
  PT4.LocSch.AReal.fac : ∀ (Z : Set V),
      PT4Fin.IsFacet v Z →
        ∃ (α : Fin (d + 1) → A),
          (∀ (i : V), 0 ≤ L.pv α ⬝ᵥ PT4.LocSch.hz (v i)) ∧
            (∀ (i : V), L.pv α ⬝ᵥ PT4.LocSch.hz (v i) = 0 ↔ i ∈ Z) ∧ ∀ i ∈ Z, α ⬝ᵥ X i = 0
constructor:
  PT4.LocSch.AReal.mk {A : Type} [CommRing A] [Algebra ℝ A] {L : PT4.LocSch.Loc A} {V : Type} {d : ℕ}
    {v : V → Fin d → ℝ} {X : V → Fin (d + 1) → A}
    (res : ∀ (i : V), ∃ (ρ : ℝ), 0 < ρ ∧ L.pv (X i) = ρ • PT4.LocSch.hz (v i))
    (fac :
      ∀ (Z : Set V),
        PT4Fin.IsFacet v Z →
          ∃ (α : Fin (d + 1) → A),
            (∀ (i : V), 0 ≤ L.pv α ⬝ᵥ PT4.LocSch.hz (v i)) ∧
              (∀ (i : V), L.pv α ⬝ᵥ PT4.LocSch.hz (v i) = 0 ↔ i ∈ Z) ∧ ∀ i ∈ Z, α ⬝ᵥ X i = 0) :
    PT4.LocSch.AReal L v X
```

Uses: [`PT4Fin.IsFacet`](#def-pt4fin-isfacet), [`PT4.LocSch.Loc.pv`](#def-pt4-locsch-loc-pv), [`PT4.LocSch.Loc`](#def-pt4-locsch-loc), [`PT4.LocSch.hz`](#def-pt4-locsch-hz).

<a id="def-pt4-locsch-eqv"></a>
**`PT4.LocSch.Eqv`** (line 61). EQUIVALENCE: one element of GL over A and factors with positive reduction.

```lean
def PT4.LocSch.Eqv : {A : Type} →
  [inst : CommRing A] →
    [inst_1 : Algebra ℝ A] → PT4.LocSch.Loc A → {V : Type} → {n : ℕ} → (V → Fin n → A) → (V → Fin n → A) → Prop :=
fun {A : Type} [CommRing A] [Algebra ℝ A] (L : PT4.LocSch.Loc A) {V : Type} {n : ℕ} (X Y : V → Fin n → A) ↦
  ∃ (g : (Fin n → A) ≃ₗ[A] Fin n → A) (u : V → A), ∀ (i : V), 0 < L.π (u i) ∧ g (X i) = u i • Y i
```

Uses: [`PT4.LocSch.Loc`](#def-pt4-locsch-loc).

<a id="def-pt4-locsch-setoid"></a>
**`PT4.LocSch.setoid`** (line 84). The setoid and the set of classes Def(v)(A).

```lean
def PT4.LocSch.setoid : {A : Type} →
  [inst : CommRing A] → [inst_1 : Algebra ℝ A] → PT4.LocSch.Loc A → (V : Type) → (n : ℕ) → Setoid (V → Fin n → A) :=
fun {A : Type} [CommRing A] [Algebra ℝ A] (L : PT4.LocSch.Loc A) (V : Type) (n : ℕ) ↦
  { r := PT4.LocSch.Eqv L, iseqv := PT4.LocSch.Eqv.equivalence L V n }
```

Uses: [`PT4.LocSch.Eqv`](#def-pt4-locsch-eqv), [`PT4.LocSch.Loc`](#def-pt4-locsch-loc).

<a id="def-pt4-locsch-def"></a>
**`PT4.LocSch.Def`** (line 87). Def(v)(A): the classes of A-realizations of v.

```lean
def PT4.LocSch.Def : {A : Type} →
  [inst : CommRing A] → [inst_1 : Algebra ℝ A] → PT4.LocSch.Loc A → {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Type :=
fun {A : Type} [CommRing A] [Algebra ℝ A] (L : PT4.LocSch.Loc A) {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  Quotient (Setoid.comap Subtype.val (PT4.LocSch.setoid L V (d + 1)))
```

Uses: [`PT4.LocSch.AReal`](#def-pt4-locsch-areal), [`PT4.LocSch.setoid`](#def-pt4-locsch-setoid), [`PT4.LocSch.Loc`](#def-pt4-locsch-loc).

### File `Library/LocalSystems/Caps.lean`

<a id="def-pt4-locsys-chordb"></a>
**`PT4.LocSys.chordB`** (line 15). The chord cap for {x₁, x₂}, {x₃, x₄} with the row distances 1 and B: (x-c)^2 - (x₄-c)^2 + δ/(B^2-1) ((z-d)^2 - B^2), where c = (x₁+x₂)/2 and δ = (x₂-c)^2 - (x₄-c)^2.

```lean
def PT4.LocSys.chordB : ℝ → ℝ → ℝ → ℝ → ℝ → PT4.Arith.Ell :=
fun (x₁ x₂ x₄ d B : ℝ) ↦
  { la := 1, mu := ((x₂ - (x₁ + x₂) / 2) ^ 2 - (x₄ - (x₁ + x₂) / 2) ^ 2) / (B ^ 2 - 1),
    rho := (x₄ - (x₁ + x₂) / 2) ^ 2 + ((x₂ - (x₁ + x₂) / 2) ^ 2 - (x₄ - (x₁ + x₂) / 2) ^ 2) / (B ^ 2 - 1) * B ^ 2,
    c := (x₁ + x₂) / 2, d := d }
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-locsys-b1"></a>
**`PT4.LocSys.b1`** (line 25). b₁ = |μ^2 - 2μν - ν^2|.

```lean
def PT4.LocSys.b1 : ℤ → ℤ → ℤ :=
fun (μ ν : ℤ) ↦ |μ ^ 2 - 2 * μ * ν - ν ^ 2|
```

<a id="def-pt4-locsys-b2"></a>
**`PT4.LocSys.b2`** (line 27). b₂ = μ^2 + ν^2.

```lean
def PT4.LocSys.b2 : ℤ → ℤ → ℤ :=
fun (μ ν : ℤ) ↦ μ ^ 2 + ν ^ 2
```

<a id="def-pt4-locsys-b3"></a>
**`PT4.LocSys.b3`** (line 29). b₃ = μ^2 + 2μν - ν^2.

```lean
def PT4.LocSys.b3 : ℤ → ℤ → ℤ :=
fun (μ ν : ℤ) ↦ μ ^ 2 + 2 * μ * ν - ν ^ 2
```

<a id="def-pt4-locsys-en"></a>
**`PT4.LocSys.eN`** (line 31). e = 4μν(μ^2 - ν^2).

```lean
def PT4.LocSys.eN : ℤ → ℤ → ℤ :=
fun (μ ν : ℤ) ↦ 4 * μ * ν * (μ ^ 2 - ν ^ 2)
```

<a id="def-pt4-locsys-squareb"></a>
**`PT4.LocSys.squareB`** (line 51). The translate by h of the square cap for p with the row distances b₁, b₂, b₃; here r = p^2/2 and Δ = (p+2)(r-p): (e/Δ)((x-h-r/2)^2 - (r/2+1)^2) + (z-d)^2 - b₂^2.

```lean
def PT4.LocSys.squareB : ℝ → ℝ → ℝ → ℤ → ℤ → PT4.Arith.Ell :=
fun (p h d : ℝ) (μ ν : ℤ) ↦
  { la := ↑(PT4.LocSys.eN μ ν) / ((p + 2) * (p ^ 2 / 2 - p)), mu := 1,
    rho := ↑(PT4.LocSys.eN μ ν) / ((p + 2) * (p ^ 2 / 2 - p)) * (p ^ 2 / 2 / 2 + 1) ^ 2 + ↑(PT4.LocSys.b2 μ ν) ^ 2,
    c := h + p ^ 2 / 2 / 2, d := d }
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.LocSys.eN`](#def-pt4-locsys-en), [`PT4.LocSys.b2`](#def-pt4-locsys-b2).

### File `Library/LocalSystems/Families.lean`

<a id="def-pt4-locsys-ext"></a>
**`PT4.LocSys.ext`** (line 26). The family with α_x = (x, x²) for x ∉ Y.

```lean
def PT4.LocSys.ext : {A : Type} → [inst : CommRing A] → [Algebra ℝ A] → {Y : Finset ℝ} → (↥Y → A × A) → ℝ → A × A :=
fun {A : Type} [CommRing A] [Algebra ℝ A] {Y : Finset ℝ} (α : ↥Y → A × A) (x : ℝ) ↦
  if h : x ∈ Y then α ⟨x, h⟩ else PT4.LocSch.ptA ((algebraMap ℝ A) x)
```

Uses: [`PT4.LocSch.ptA`](#def-pt4-locsch-pta).

### File `Library/LocalSystems/FourVertices.lean`

<a id="def-pt4-locsys-condx"></a>
**`PT4.LocSys.CondX`** (line 378). (X) for a set C of caps: if the ends s = (t,r), s' = (t',r') of a grid edge are in the holes of two different caps w, w', then w' > 0 at the point of this edge where w = 0.

```lean
def PT4.LocSys.CondX : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Finset PT4.Arith.Ell → Prop :=
fun (n m : ℕ) (x z : ℕ → ℝ) (C : Finset PT4.Arith.Ell) ↦
  ∀ w ∈ C,
    ∀ w' ∈ C,
      w ≠ w' →
        ∀ (t r t' r' : ℕ),
          t < n →
            r < m →
              t' < n →
                r' < m →
                  t = t' ∧ (r' = r + 1 ∨ r = r' + 1) ∨ r = r' ∧ (t' = t + 1 ∨ t = t' + 1) →
                    w.F (x t) (z r) < 0 →
                      w'.F (x t') (z r') < 0 →
                        ∀ (θ : ℝ),
                          0 < θ →
                            θ < 1 →
                              (1 - θ) * w.F (x t) (z r) + θ * w.F (x t') (z r') = 0 →
                                0 < (1 - θ) * w'.F (x t) (z r) + θ * w'.F (x t') (z r')
```

Uses: [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-locsys-noborder"></a>
**`PT4.LocSys.NoBorder`** (line 384). No hole cell is in the first or the last column or row.

```lean
def PT4.LocSys.NoBorder : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Finset PT4.Arith.Ell → Prop :=
fun (n m : ℕ) (x z : ℕ → ℝ) (C : Finset PT4.Arith.Ell) ↦
  ∀ w ∈ C, ∀ t < n, ∀ r < m, w.F (x t) (z r) < 0 → t ≠ 0 ∧ t ≠ n - 1 ∧ r ≠ 0 ∧ r ≠ m - 1
```

Uses: [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

### File `Library/LocalSystems/FourVerticesSystem.lean`

<a id="def-pt4-locsys-a5"></a>
**`PT4.LocSys.A5`** (line 22). The PRINTED condition (A5): the regions w ≤ 0 of the caps w in C₁ have disjoint projections to the axis of the rows, and w > 0 at all cells in the first column and in the first row.

```lean
structure PT4.LocSys.A5 (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset PT4.Arith.Ell) : Prop
number of parameters: 4
fields:
  PT4.LocSys.A5.proj : ∀ w ∈ C₁,
      ∀ w' ∈ C₁, w ≠ w' → Disjoint {z : ℝ | ∃ (x : ℝ), w.F x z ≤ 0} {z : ℝ | ∃ (x : ℝ), w'.F x z ≤ 0}
  PT4.LocSys.A5.col0 : ∀ w ∈ C₁, ∀ r < PT4.Arith.mm M1, 0 < w.F (PT4.Arith.col N1 Y 0) (PT4.PapLay.row r)
  PT4.LocSys.A5.row0 : ∀ w ∈ C₁, ∀ t < PT4.Arith.nn N1 Y, 0 < w.F (PT4.Arith.col N1 Y t) (PT4.PapLay.row 0)
constructor:
  PT4.LocSys.A5.mk {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset PT4.Arith.Ell}
    (proj : ∀ w ∈ C₁, ∀ w' ∈ C₁, w ≠ w' → Disjoint {z : ℝ | ∃ (x : ℝ), w.F x z ≤ 0} {z : ℝ | ∃ (x : ℝ), w'.F x z ≤ 0})
    (col0 : ∀ w ∈ C₁, ∀ r < PT4.Arith.mm M1, 0 < w.F (PT4.Arith.col N1 Y 0) (PT4.PapLay.row r))
    (row0 : ∀ w ∈ C₁, ∀ t < PT4.Arith.nn N1 Y, 0 < w.F (PT4.Arith.col N1 Y t) (PT4.PapLay.row 0)) :
    PT4.LocSys.A5 N1 M1 Y C₁
```

Uses: [`PT4.Arith.mm`](#def-pt4-arith-mm), [`PT4.Arith.col`](#def-pt4-arith-col), [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f), [`PT4.Arith.nn`](#def-pt4-arith-nn), [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.PapLay.row`](#def-pt4-paplay-row).

### File `Library/LocalSystems/Layout.lean`

<a id="def-pt4-locsys-cd"></a>
**`PT4.LocSys.Cd`** (line 25). four columns with a chord cap.

```lean
structure PT4.LocSys.Cd {I K : Type} [Fintype I] {G : PT4.LocSys.NSys I K} {J Kn : ℕ}
  {l : K → List (Bool × PT4.LocSys.Zt G)} (W : ℤ × ℤ) (t : PT4.LocSys.Nm G J Kn l → ℤ) (ζ : PT4.LocSys.Zt G → ℝ)
  (c₁ c₂ c₃ c₄ : PT4.LocSys.Cl' G J Kn l) : Prop
number of parameters: 14
fields:
  PT4.LocSys.Cd.v₁ : PT4.LocSys.Val W c₁
  PT4.LocSys.Cd.v₂ : PT4.LocSys.Val W c₂
  PT4.LocSys.Cd.v₃ : PT4.LocSys.Val W c₃
  PT4.LocSys.Cd.v₄ : PT4.LocSys.Val W c₄
  PT4.LocSys.Cd.h13 : PT4.LocSys.rc t ζ c₁ < PT4.LocSys.rc t ζ c₃
  PT4.LocSys.Cd.h34 : PT4.LocSys.rc t ζ c₃ < PT4.LocSys.rc t ζ c₄
  PT4.LocSys.Cd.hs : PT4.LocSys.rc t ζ c₁ + PT4.LocSys.rc t ζ c₂ = PT4.LocSys.rc t ζ c₃ + PT4.LocSys.rc t ζ c₄
  PT4.LocSys.Cd.sn : PT4.LocSys.Snd t c₁ c₂ c₃ c₄
constructor:
  PT4.LocSys.Cd.mk {I K : Type} [Fintype I] {G : PT4.LocSys.NSys I K} {J Kn : ℕ} {l : K → List (Bool × PT4.LocSys.Zt G)}
    {W : ℤ × ℤ} {t : PT4.LocSys.Nm G J Kn l → ℤ} {ζ : PT4.LocSys.Zt G → ℝ} {c₁ c₂ c₃ c₄ : PT4.LocSys.Cl' G J Kn l}
    (v₁ : PT4.LocSys.Val W c₁) (v₂ : PT4.LocSys.Val W c₂) (v₃ : PT4.LocSys.Val W c₃) (v₄ : PT4.LocSys.Val W c₄)
    (h13 : PT4.LocSys.rc t ζ c₁ < PT4.LocSys.rc t ζ c₃) (h34 : PT4.LocSys.rc t ζ c₃ < PT4.LocSys.rc t ζ c₄)
    (hs : PT4.LocSys.rc t ζ c₁ + PT4.LocSys.rc t ζ c₂ = PT4.LocSys.rc t ζ c₃ + PT4.LocSys.rc t ζ c₄)
    (sn : PT4.LocSys.Snd t c₁ c₂ c₃ c₄) : PT4.LocSys.Cd W t ζ c₁ c₂ c₃ c₄
```

Uses: [`PT4.LocSys.Cl'`](#def-pt4-locsys-cl), [`PT4.LocSys.rc`](#def-pt4-locsys-rc), [`PT4.LocSys.Nm`](#def-pt4-locsys-nm), [`PT4.LocSys.Val`](#def-pt4-locsys-val), [`PT4.LocSys.Snd`](#def-pt4-locsys-snd), [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys).

<a id="def-pt4-locsys-chp"></a>
**`PT4.LocSys.ChP`** (line 59). what the chord cap does.

```lean
def PT4.LocSys.ChP : {I K : Type} →
  {G : PT4.LocSys.NSys I K} →
    {J Kn : ℕ} →
      {l : K → List (Bool × PT4.LocSys.Zt G)} →
        ℕ →
          ℕ →
            Finset ℝ →
              (PT4.LocSys.Nm G J Kn l → ℤ) →
                (PT4.LocSys.Zt G → ℝ) →
                  PT4.LocSys.Cl' G J Kn l →
                    PT4.LocSys.Cl' G J Kn l →
                      PT4.LocSys.Cl' G J Kn l → PT4.LocSys.Cl' G J Kn l → PT4.Arith.Ell → Prop :=
fun {I K : Type} {G : PT4.LocSys.NSys I K} {J Kn : ℕ} {l : K → List (Bool × PT4.LocSys.Zt G)} (N1 M1 : ℕ) (Y : Finset ℝ)
    (t : PT4.LocSys.Nm G J Kn l → ℤ) (ζ : PT4.LocSys.Zt G → ℝ) (c₁ c₂ c₃ c₄ : PT4.LocSys.Cl' G J Kn l)
    (w : PT4.Arith.Ell) ↦
  (∀ (A : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] (L : PT4.LocSch.Loc A) (α : ℝ → A × A),
      (∀ (x : ℝ), PT4.LocSys.ResP L α x) →
        (PT4.LocSys.Lifts L (PT4.LocSys.ColS N1 Y) (PT4.LocSys.RowS M1) α w ↔
          PT4.LocSys.Mult (α (PT4.LocSys.rc t ζ c₂) - α (PT4.LocSys.rc t ζ c₁))
            (α (PT4.LocSys.rc t ζ c₄) - α (PT4.LocSys.rc t ζ c₃)))) ∧
    ∀ (α : ℝ → ℝ × ℝ),
      PT4.PapLay.Fits (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row α w →
        PT4.LocSys.Crs (α (PT4.LocSys.rc t ζ c₁)) (α (PT4.LocSys.rc t ζ c₂)) (α (PT4.LocSys.rc t ζ c₃))
          (α (PT4.LocSys.rc t ζ c₄))
```

Uses: [`PT4.Arith.mm`](#def-pt4-arith-mm), [`PT4.LocSys.Crs`](#def-pt4-locsys-crs), [`PT4.LocSys.ColS`](#def-pt4-locsys-cols), [`PT4.LocSys.Cl'`](#def-pt4-locsys-cl), [`PT4.LocSys.rc`](#def-pt4-locsys-rc), [`PT4.LocSys.Lifts`](#def-pt4-locsys-lifts), [`PT4.LocSys.Nm`](#def-pt4-locsys-nm), [`PT4.LocSys.Mult`](#def-pt4-locsys-mult), [`PT4.PapLay.Fits`](#def-pt4-paplay-fits), [`PT4.LocSys.ResP`](#def-pt4-locsys-resp), [`PT4.Arith.col`](#def-pt4-arith-col), [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSch.Loc`](#def-pt4-locsch-loc), [`PT4.LocSys.RowS`](#def-pt4-locsys-rows), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys), [`PT4.Arith.nn`](#def-pt4-arith-nn), [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.PapLay.row`](#def-pt4-paplay-row).

<a id="def-pt4-locsys-sq4"></a>
**`PT4.LocSys.Sq4`** (line 65). the four columns of the square cap are good.

```lean
def PT4.LocSys.Sq4 : {I K : Type} →
  {G : PT4.LocSys.NSys I K} →
    {J Kn : ℕ} →
      {l : K → List (Bool × PT4.LocSys.Zt G)} →
        {A : Type} →
          [CommRing A] → (PT4.LocSys.Nm G J Kn l → ℤ) → (PT4.LocSys.Zt G → ℝ) → (ℝ → A × A) → ↥G.S → A → A → Prop :=
fun {I K : Type} {G : PT4.LocSys.NSys I K} {J Kn : ℕ} {l : K → List (Bool × PT4.LocSys.Zt G)} {A : Type} [CommRing A]
    (t : PT4.LocSys.Nm G J Kn l → ℤ) (ζ : PT4.LocSys.Zt G → ℝ) (α : ℝ → A × A) (a : ↥G.S) (p' r' : A) ↦
  α (PT4.LocSys.rc t ζ (Sum.inr (t (PT4.LocSys.Nm.neg a) - 2))) =
      (↑(t (PT4.LocSys.Nm.neg a)) - 2, (↑(t (PT4.LocSys.Nm.neg a)) - 2) ^ 2) ∧
    α (PT4.LocSys.rc t ζ (Sum.inl (PT4.LocSys.Nm.z (Sum.inr a), 0))) =
        (r' + ↑(t (PT4.LocSys.Nm.neg a)), (r' + ↑(t (PT4.LocSys.Nm.neg a))) ^ 2) ∧
      α (PT4.LocSys.rc t ζ (Sum.inl (PT4.LocSys.Nm.z (Sum.inl ↑a), 0))) =
          (p' + ↑(t (PT4.LocSys.Nm.neg a)), (p' + ↑(t (PT4.LocSys.Nm.neg a))) ^ 2) ∧
        α (PT4.LocSys.rc t ζ (Sum.inl (PT4.LocSys.Nm.neg a, 0))) =
          (-p' + ↑(t (PT4.LocSys.Nm.neg a)), (-p' + ↑(t (PT4.LocSys.Nm.neg a))) ^ 2)
```

Uses: [`PT4.LocSys.Nm`](#def-pt4-locsys-nm), [`PT4.LocSys.rc`](#def-pt4-locsys-rc), [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys).

<a id="def-pt4-locsys-sqp"></a>
**`PT4.LocSys.SqP`** (line 70). what the square cap does.

```lean
def PT4.LocSys.SqP : {I K : Type} →
  {G : PT4.LocSys.NSys I K} →
    {J Kn : ℕ} →
      {l : K → List (Bool × PT4.LocSys.Zt G)} →
        ℕ → ℕ → Finset ℝ → (PT4.LocSys.Nm G J Kn l → ℤ) → (PT4.LocSys.Zt G → ℝ) → ↥G.S → PT4.Arith.Ell → Prop :=
fun {I K : Type} {G : PT4.LocSys.NSys I K} {J Kn : ℕ} {l : K → List (Bool × PT4.LocSys.Zt G)} (N1 M1 : ℕ) (Y : Finset ℝ)
    (t : PT4.LocSys.Nm G J Kn l → ℤ) (ζ : PT4.LocSys.Zt G → ℝ) (a : ↥G.S) (w : PT4.Arith.Ell) ↦
  (∀ (A : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] (L : PT4.LocSch.Loc A) (α : ℝ → A × A) (p' r' : A),
      L.π p' = ζ (Sum.inl ↑a) →
        L.π r' = ζ (Sum.inr a) →
          PT4.LocSys.Sq4 t ζ α a p' r' →
            (PT4.LocSys.Lifts L (PT4.LocSys.ColS N1 Y) (PT4.LocSys.RowS M1) α w ↔
              r' = (algebraMap ℝ A) (1 / 2) * p' ^ 2)) ∧
    ∀ (α : ℝ → ℝ × ℝ) (p' r' : ℝ),
      PT4.LocSys.Sq4 t ζ α a p' r' →
        r' + 2 ≠ 0 →
          PT4.PapLay.Fits (PT4.Arith.nn N1 Y) (PT4.Arith.mm M1) (PT4.Arith.col N1 Y) PT4.PapLay.row α w →
            r' = 1 / 2 * p' ^ 2
```

Uses: [`PT4.Arith.mm`](#def-pt4-arith-mm), [`PT4.LocSys.ColS`](#def-pt4-locsys-cols), [`PT4.LocSch.Loc`](#def-pt4-locsch-loc), [`PT4.LocSys.Lifts`](#def-pt4-locsys-lifts), [`PT4.LocSys.Nm`](#def-pt4-locsys-nm), [`PT4.PapLay.Fits`](#def-pt4-paplay-fits), [`PT4.LocSys.Sq4`](#def-pt4-locsys-sq4), [`PT4.Arith.col`](#def-pt4-arith-col), [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSys.RowS`](#def-pt4-locsys-rows), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys), [`PT4.Arith.nn`](#def-pt4-arith-nn), [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.PapLay.row`](#def-pt4-paplay-row).

<a id="def-pt4-locsys-lay"></a>
**`PT4.LocSys.Lay`** (line 76). the layout: the extra columns, one chord cap for each printed chord, one square cap for each a in S, and no other caps.

```lean
structure PT4.LocSys.Lay {I K : Type} [Fintype I] {G : PT4.LocSys.NSys I K} {J Kn : ℕ}
  {l : K → List (Bool × PT4.LocSys.Zt G)} (T : ℤ) (W : ℤ × ℤ) (t : PT4.LocSys.Nm G J Kn l → ℤ) (ζ : PT4.LocSys.Zt G → ℝ)
  (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset PT4.Arith.Ell) : Prop
number of parameters: 15
fields:
  PT4.LocSys.Lay.hY : ∀ y ∈ Y, 0 < y ∧ y < ↑N1 ∧ ∀ (k : ℤ), y ≠ ↑k
  PT4.LocSys.Lay.memY : ∀ (y : ℝ),
      y ∈ Y ↔ ∃ (i : PT4.LocSys.Nm G J Kn l), ∃ e ≤ 1, PT4.LocSys.rc t ζ (Sum.inl (i, e)) = y
  PT4.LocSys.Lay.win : ∀ (n : ℤ), W.1 ≤ n → n ≤ W.2 → 0 ≤ n ∧ n ≤ ↑N1
  PT4.LocSys.Lay.cl : ∀ (c : PT4.LocSys.Cl' G J Kn l), PT4.LocSys.Val W c → PT4.LocSys.rc t ζ c ∈ PT4.LocSys.ColS N1 Y
  PT4.LocSys.Lay.ch : ∀ (q : PT4.LocSys.Pc G J Kn l),
      ∃ (q' : PT4.LocSys.Qd G J Kn l),
        PT4.LocSys.Cd W t ζ q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 ∧
          (∀ (A : Type) [inst : CommRing A] (α : ℝ → A × A),
              PT4.LocSys.Cr4 t ζ α q' → PT4.LocSys.Cr4 t ζ α (PT4.LocSys.pq t T q)) ∧
            ∃ w ∈ C₁, PT4.LocSys.ChP N1 M1 Y t ζ q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 w
  PT4.LocSys.Lay.sq : ∀ (a : ↥G.S), ∃ w ∈ C₁, PT4.LocSys.SqP N1 M1 Y t ζ a w
  PT4.LocSys.Lay.all : ∀ w ∈ C₁,
      (∃ (c₁ : PT4.LocSys.Cl' G J Kn l) (c₂ : PT4.LocSys.Cl' G J Kn l) (c₃ : PT4.LocSys.Cl' G J Kn l) (c₄ :
          PT4.LocSys.Cl' G J Kn l), PT4.LocSys.Cd W t ζ c₁ c₂ c₃ c₄ ∧ PT4.LocSys.ChP N1 M1 Y t ζ c₁ c₂ c₃ c₄ w) ∨
        ∃ (a : ↥G.S), PT4.LocSys.SqP N1 M1 Y t ζ a w
  PT4.LocSys.Lay.num : C₁.card = Nat.card (PT4.LocSys.Pc G J Kn l) + G.S.card
  PT4.LocSys.Lay.sys : PT4.PapLay.A4 N1 M1 Y C₁ → PT4.PapLay.System N1 M1 Y C₁
  PT4.LocSys.Lay.a5 : PT4.LocSys.A5 N1 M1 Y C₁
constructor:
  PT4.LocSys.Lay.mk {I K : Type} [Fintype I] {G : PT4.LocSys.NSys I K} {J Kn : ℕ}
    {l : K → List (Bool × PT4.LocSys.Zt G)} {T : ℤ} {W : ℤ × ℤ} {t : PT4.LocSys.Nm G J Kn l → ℤ}
    {ζ : PT4.LocSys.Zt G → ℝ} {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset PT4.Arith.Ell}
    (hY : ∀ y ∈ Y, 0 < y ∧ y < ↑N1 ∧ ∀ (k : ℤ), y ≠ ↑k)
    (memY : ∀ (y : ℝ), y ∈ Y ↔ ∃ (i : PT4.LocSys.Nm G J Kn l), ∃ e ≤ 1, PT4.LocSys.rc t ζ (Sum.inl (i, e)) = y)
    (win : ∀ (n : ℤ), W.1 ≤ n → n ≤ W.2 → 0 ≤ n ∧ n ≤ ↑N1)
    (cl : ∀ (c : PT4.LocSys.Cl' G J Kn l), PT4.LocSys.Val W c → PT4.LocSys.rc t ζ c ∈ PT4.LocSys.ColS N1 Y)
    (ch :
      ∀ (q : PT4.LocSys.Pc G J Kn l),
        ∃ (q' : PT4.LocSys.Qd G J Kn l),
          PT4.LocSys.Cd W t ζ q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 ∧
            (∀ (A : Type) [inst : CommRing A] (α : ℝ → A × A),
                PT4.LocSys.Cr4 t ζ α q' → PT4.LocSys.Cr4 t ζ α (PT4.LocSys.pq t T q)) ∧
              ∃ w ∈ C₁, PT4.LocSys.ChP N1 M1 Y t ζ q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 w)
    (sq : ∀ (a : ↥G.S), ∃ w ∈ C₁, PT4.LocSys.SqP N1 M1 Y t ζ a w)
    (all :
      ∀ w ∈ C₁,
        (∃ (c₁ : PT4.LocSys.Cl' G J Kn l) (c₂ : PT4.LocSys.Cl' G J Kn l) (c₃ : PT4.LocSys.Cl' G J Kn l) (c₄ :
            PT4.LocSys.Cl' G J Kn l), PT4.LocSys.Cd W t ζ c₁ c₂ c₃ c₄ ∧ PT4.LocSys.ChP N1 M1 Y t ζ c₁ c₂ c₃ c₄ w) ∨
          ∃ (a : ↥G.S), PT4.LocSys.SqP N1 M1 Y t ζ a w)
    (num : C₁.card = Nat.card (PT4.LocSys.Pc G J Kn l) + G.S.card)
    (sys : PT4.PapLay.A4 N1 M1 Y C₁ → PT4.PapLay.System N1 M1 Y C₁) (a5 : PT4.LocSys.A5 N1 M1 Y C₁) :
    PT4.LocSys.Lay T W t ζ N1 M1 Y C₁
```

Uses: [`PT4.LocSys.ColS`](#def-pt4-locsys-cols), [`PT4.PapLay.A4`](#def-pt4-paplay-a4), [`PT4.LocSys.Cl'`](#def-pt4-locsys-cl), [`PT4.LocSys.Cd`](#def-pt4-locsys-cd), [`PT4.LocSys.rc`](#def-pt4-locsys-rc), [`PT4.LocSys.Pc`](#def-pt4-locsys-pc), [`PT4.LocSys.Nm`](#def-pt4-locsys-nm), [`PT4.LocSys.Qd`](#def-pt4-locsys-qd), [`PT4.LocSys.SqP`](#def-pt4-locsys-sqp), [`PT4.LocSys.Val`](#def-pt4-locsys-val), [`PT4.PapLay.System`](#def-pt4-paplay-system), [`PT4.LocSys.ChP`](#def-pt4-locsys-chp), [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys), [`PT4.LocSys.Cr4`](#def-pt4-locsys-cr4), [`PT4.LocSys.A5`](#def-pt4-locsys-a5), [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.LocSys.pq`](#def-pt4-locsys-pq).

### File `Library/LocalSystems/LiftedCaps.lean`

<a id="def-pt4-locsys-eva"></a>
**`PT4.LocSys.evA`** (line 28). The value f(α) + g(z) of the function F = F₀ + F₁x + F₂x² + F₃z + F₄z² at the point α of A² and the real row z.

```lean
def PT4.LocSys.evA : {A : Type} → [inst : CommRing A] → [Algebra ℝ A] → (Fin 5 → A) → A × A → ℝ → A :=
fun {A : Type} [CommRing A] [Algebra ℝ A] (F : Fin 5 → A) (α : A × A) (z : ℝ) ↦
  F 0 + F 1 * α.1 + F 2 * α.2 + F 3 * (algebraMap ℝ A) z + F 4 * (algebraMap ℝ A) z ^ 2
```

<a id="def-pt4-locsys-lifts"></a>
**`PT4.LocSys.Lifts`** (line 31). THE PRINTED CONDITION (eq:lift) FOR ONE CAP: the cap w can be lifted.

```lean
def PT4.LocSys.Lifts : {A : Type} →
  [inst : CommRing A] →
    [inst_1 : Algebra ℝ A] → PT4.LocSch.Loc A → Set ℝ → Set ℝ → (ℝ → A × A) → PT4.Arith.Ell → Prop :=
fun {A : Type} [CommRing A] [Algebra ℝ A] (L : PT4.LocSch.Loc A) (cols rows : Set ℝ) (α : ℝ → A × A)
    (w : PT4.Arith.Ell) ↦
  ∃ (F : Fin 5 → A), L.pv F = w.vec ∧ ∀ x ∈ cols, ∀ z ∈ rows, w.F x z = 0 → PT4.LocSys.evA F (α x) z = 0
```

Uses: [`PT4.Arith.Ell.vec`](#def-pt4-arith-ell-vec), [`PT4.LocSch.Loc.pv`](#def-pt4-locsch-loc-pv), [`PT4.LocSys.evA`](#def-pt4-locsys-eva), [`PT4.LocSch.Loc`](#def-pt4-locsch-loc), [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-locsys-resp"></a>
**`PT4.LocSys.ResP`** (line 35). α_x has the residue (x, x²).

```lean
def PT4.LocSys.ResP : {A : Type} →
  [inst : CommRing A] → [inst_1 : Algebra ℝ A] → PT4.LocSch.Loc A → (ℝ → A × A) → ℝ → Prop :=
fun {A : Type} [CommRing A] [Algebra ℝ A] (L : PT4.LocSch.Loc A) (α : ℝ → A × A) (x : ℝ) ↦
  L.π (α x).1 = x ∧ L.π (α x).2 = x ^ 2
```

Uses: [`PT4.LocSch.Loc`](#def-pt4-locsch-loc).

<a id="def-pt4-locsys-good"></a>
**`PT4.LocSys.Good`** (line 38). The column x is good with the value x'.

```lean
def PT4.LocSys.Good : {A : Type} → [CommRing A] → (ℝ → A × A) → ℝ → A → Prop :=
fun {A : Type} [CommRing A] (α : ℝ → A × A) (x : ℝ) (x' : A) ↦ α x = (x', x' ^ 2)
```

<a id="def-pt4-locsys-mult"></a>
**`PT4.LocSys.Mult`** (line 41). Two vectors of A² are multiples of each other.

```lean
def PT4.LocSys.Mult : {A : Type} → [CommRing A] → A × A → A × A → Prop :=
fun {A : Type} [CommRing A] (u v : A × A) ↦ (∃ (t : A), u = t • v) ∧ ∃ (t : A), v = t • u
```

<a id="def-pt4-locsys-capof"></a>
**`PT4.LocSys.CapOf`** (line 300). w is a chord cap for the pairs {a, b}, {c, e} of columns, in one of the possible orders, and it has only its named rim cells.

```lean
def PT4.LocSys.CapOf : Set ℝ → Set ℝ → PT4.Arith.Ell → ℝ → ℝ → ℝ → ℝ → Prop :=
fun (cols rows : Set ℝ) (w : PT4.Arith.Ell) (a b c e : ℝ) ↦
  ∃ (x₁ : ℝ) (x₂ : ℝ) (x₃ : ℝ) (x₄ : ℝ) (d : ℝ) (B : ℝ),
    w = PT4.LocSys.chordB x₁ x₂ x₄ d B ∧
      x₁ < x₃ ∧
        x₃ < x₄ ∧
          x₁ + x₂ = x₃ + x₄ ∧
            1 < B ∧
              x₁ ∈ cols ∧
                x₂ ∈ cols ∧
                  x₃ ∈ cols ∧
                    x₄ ∈ cols ∧
                      d + 1 ∈ rows ∧
                        d + B ∈ rows ∧
                          (∀ x ∈ cols,
                              ∀ z ∈ rows,
                                (PT4.LocSys.chordB x₁ x₂ x₄ d B).F x z = 0 →
                                  (x = x₁ ∨ x = x₂) ∧ (z = d + 1 ∨ z = d - 1) ∨
                                    (x = x₃ ∨ x = x₄) ∧ (z = d + B ∨ z = d - B)) ∧
                            ((x₁ = a ∧ x₂ = b ∨ x₁ = b ∧ x₂ = a) ∧ (x₃ = c ∧ x₄ = e ∨ x₃ = e ∧ x₄ = c) ∨
                              (x₁ = c ∧ x₂ = e ∨ x₁ = e ∧ x₂ = c) ∧ (x₃ = a ∧ x₄ = b ∨ x₃ = b ∧ x₄ = a))
```

Uses: [`PT4.LocSys.chordB`](#def-pt4-locsys-chordb), [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

### File `Library/LocalSystems/LocalCorrespondence.lean`

<a id="def-pt4-locsys-cols"></a>
**`PT4.LocSys.ColS`** (line 31). The columns.

```lean
def PT4.LocSys.ColS : ℕ → Finset ℝ → Set ℝ :=
fun (N1 : ℕ) (Y : Finset ℝ) ↦ {x : ℝ | ∃ t < PT4.Arith.nn N1 Y, PT4.Arith.col N1 Y t = x}
```

Uses: [`PT4.Arith.col`](#def-pt4-arith-col), [`PT4.Arith.nn`](#def-pt4-arith-nn).

<a id="def-pt4-locsys-rows"></a>
**`PT4.LocSys.RowS`** (line 34). The rows.

```lean
def PT4.LocSys.RowS : ℕ → Set ℝ :=
fun (M1 : ℕ) ↦ {z : ℝ | ∃ r < PT4.Arith.mm M1, PT4.PapLay.row r = z}
```

Uses: [`PT4.Arith.mm`](#def-pt4-arith-mm), [`PT4.PapLay.row`](#def-pt4-paplay-row).

<a id="def-pt4-locsys-famp"></a>
**`PT4.LocSys.FamP`** (line 40). The families of the proposition: α_x has the residue (x, x²), and each cap in C₁ can be lifted.

```lean
def PT4.LocSys.FamP : {A : Type} →
  [inst : CommRing A] →
    [inst_1 : Algebra ℝ A] → ℕ → ℕ → {Y : Finset ℝ} → Finset PT4.Arith.Ell → PT4.LocSch.Loc A → (↥Y → A × A) → Prop :=
fun {A : Type} [CommRing A] [Algebra ℝ A] (N1 M1 : ℕ) {Y : Finset ℝ} (C₁ : Finset PT4.Arith.Ell) (L : PT4.LocSch.Loc A)
    (α : ↥Y → A × A) ↦
  (∀ (x : ↥Y), L.π (α x).1 = ↑x ∧ L.π (α x).2 = ↑x ^ 2) ∧
    ∀ w ∈ C₁, PT4.LocSys.Lifts L (PT4.LocSys.ColS N1 Y) (PT4.LocSys.RowS M1) (PT4.LocSys.ext α) w
```

Uses: [`PT4.LocSys.ColS`](#def-pt4-locsys-cols), [`PT4.LocSys.ext`](#def-pt4-locsys-ext), [`PT4.LocSch.Loc`](#def-pt4-locsch-loc), [`PT4.LocSys.Lifts`](#def-pt4-locsys-lifts), [`PT4.LocSys.RowS`](#def-pt4-locsys-rows), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-locsys-fam"></a>
**`PT4.LocSys.Fam`** (line 44). The set of the families.

```lean
def PT4.LocSys.Fam : {A : Type} →
  [inst : CommRing A] → [inst_1 : Algebra ℝ A] → ℕ → ℕ → Finset ℝ → Finset PT4.Arith.Ell → PT4.LocSch.Loc A → Type :=
fun {A : Type} [CommRing A] [Algebra ℝ A] (N1 M1 : ℕ) (Y : Finset ℝ) (C₁ : Finset PT4.Arith.Ell)
    (L : PT4.LocSch.Loc A) ↦
  { α : ↥Y → A × A // PT4.LocSys.FamP N1 M1 C₁ L α }
```

Uses: [`PT4.LocSys.FamP`](#def-pt4-locsys-famp), [`PT4.LocSch.Loc`](#def-pt4-locsch-loc), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

### File `Library/LocalSystems/Names.lean`

<a id="def-pt4-locsys-crs"></a>
**`PT4.LocSys.Crs`** (line 29). the vectors a - b and c - d are parallel.

```lean
def PT4.LocSys.Crs : {A : Type} → [CommRing A] → A × A → A × A → A × A → A × A → Prop :=
fun {A : Type} [CommRing A] (a b c d : A × A) ↦ (b.1 - a.1) * (d.2 - c.2) = (b.2 - a.2) * (d.1 - c.1)
```

<a id="def-pt4-locsys-sg"></a>
**`PT4.LocSys.sg`** (line 69). the sign.

```lean
def PT4.LocSys.sg : {A : Type} → [CommRing A] → Bool → A :=
fun {A : Type} [CommRing A] (b : Bool) ↦ if b = true then 1 else -1
```

<a id="def-pt4-locsys-ls"></a>
**`PT4.LocSys.ls`** (line 72). the value of a list of signed unknowns.

```lean
def PT4.LocSys.ls : {A : Type} → [CommRing A] → {U : Type} → List (Bool × U) → (U → A) → A :=
fun {A : Type} [CommRing A] {U : Type} (l : List (Bool × U)) (z : U → A) ↦
  (List.map (fun (q : Bool × U) ↦ PT4.LocSys.sg q.1 * z q.2) l).sum
```

Uses: [`PT4.LocSys.sg`](#def-pt4-locsys-sg).

<a id="def-pt4-locsys-zt"></a>
**`PT4.LocSys.Zt`** (line 101). the unknowns.

```lean
@[reducible] def PT4.LocSys.Zt : {I K : Type} → PT4.LocSys.NSys I K → Type :=
fun {I K : Type} (G : PT4.LocSys.NSys I K) ↦ I ⊕ ↥G.S
```

Uses: [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys).

<a id="def-pt4-locsys-cn"></a>
**`PT4.LocSys.Cn`** (line 106). the names that are not unknowns and not κ: -p_a for a in S, κ_(j+1) for j < J - 1, κ + (m+1) p_a for m < K, and s_(j+1) for j < q - 1.

```lean
@[reducible] def PT4.LocSys.Cn : {I K : Type} →
  (G : PT4.LocSys.NSys I K) → ℕ → ℕ → (K → List (Bool × PT4.LocSys.Zt G)) → Type :=
fun {I K : Type} (G : PT4.LocSys.NSys I K) (J Kn : ℕ) (l : K → List (Bool × PT4.LocSys.Zt G)) ↦
  ↥G.S ⊕ Fin (J - 1) ⊕ I × Fin Kn ⊕ (e : K) × Fin ((l e).length - 1)
```

Uses: [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys).

<a id="def-pt4-locsys-nm"></a>
**`PT4.LocSys.Nm`** (line 109). the names.

```lean
inductive PT4.LocSys.Nm : {I K : Type} → (G : PT4.LocSys.NSys I K) → ℕ → ℕ → (K → List (Bool × PT4.LocSys.Zt G)) → Type
number of parameters: 6
constructors:
PT4.LocSys.Nm.z : {I K : Type} →
  {G : PT4.LocSys.NSys I K} →
    {J Kn : ℕ} → {l : K → List (Bool × PT4.LocSys.Zt G)} → PT4.LocSys.Zt G → PT4.LocSys.Nm G J Kn l
PT4.LocSys.Nm.kap : {I K : Type} →
  {G : PT4.LocSys.NSys I K} → {J Kn : ℕ} → {l : K → List (Bool × PT4.LocSys.Zt G)} → PT4.LocSys.Nm G J Kn l
PT4.LocSys.Nm.neg : {I K : Type} →
  {G : PT4.LocSys.NSys I K} → {J Kn : ℕ} → {l : K → List (Bool × PT4.LocSys.Zt G)} → ↥G.S → PT4.LocSys.Nm G J Kn l
PT4.LocSys.Nm.kj : {I K : Type} →
  {G : PT4.LocSys.NSys I K} →
    {J Kn : ℕ} → {l : K → List (Bool × PT4.LocSys.Zt G)} → Fin (J - 1) → PT4.LocSys.Nm G J Kn l
PT4.LocSys.Nm.kp : {I K : Type} →
  {G : PT4.LocSys.NSys I K} → {J Kn : ℕ} → {l : K → List (Bool × PT4.LocSys.Zt G)} → I → Fin Kn → PT4.LocSys.Nm G J Kn l
PT4.LocSys.Nm.ps : {I K : Type} →
  {G : PT4.LocSys.NSys I K} →
    {J Kn : ℕ} → {l : K → List (Bool × PT4.LocSys.Zt G)} → (e : K) → Fin ((l e).length - 1) → PT4.LocSys.Nm G J Kn l
```

Uses: [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys).

<a id="def-pt4-locsys-nz"></a>
**`PT4.LocSys.nz`** (line 120). the unknowns and κ as names.

```lean
def PT4.LocSys.nz : {I K : Type} →
  {G : PT4.LocSys.NSys I K} →
    {J Kn : ℕ} → {l : K → List (Bool × PT4.LocSys.Zt G)} → Option (PT4.LocSys.Zt G) → PT4.LocSys.Nm G J Kn l :=
fun {I K : Type} {G : PT4.LocSys.NSys I K} {J Kn : ℕ} {l : K → List (Bool × PT4.LocSys.Zt G)}
    (x : Option (PT4.LocSys.Zt G)) ↦
  match x with
  | none => PT4.LocSys.Nm.kap
  | some i => PT4.LocSys.Nm.z i
```

Uses: [`PT4.LocSys.Nm`](#def-pt4-locsys-nm), [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys).

<a id="def-pt4-locsys-nmc"></a>
**`PT4.LocSys.nmc`** (line 125). the other names.

```lean
def PT4.LocSys.nmc : {I K : Type} →
  {G : PT4.LocSys.NSys I K} →
    {J Kn : ℕ} → {l : K → List (Bool × PT4.LocSys.Zt G)} → PT4.LocSys.Cn G J Kn l → PT4.LocSys.Nm G J Kn l :=
fun {I K : Type} {G : PT4.LocSys.NSys I K} {J Kn : ℕ} {l : K → List (Bool × PT4.LocSys.Zt G)}
    (x : PT4.LocSys.Cn G J Kn l) ↦
  match x with
  | Sum.inl a => PT4.LocSys.Nm.neg a
  | Sum.inr (Sum.inl j) => PT4.LocSys.Nm.kj j
  | Sum.inr (Sum.inr (Sum.inl q)) => PT4.LocSys.Nm.kp q.1 q.2
  | Sum.inr (Sum.inr (Sum.inr q)) => PT4.LocSys.Nm.ps q.fst q.snd
```

Uses: [`PT4.LocSys.Nm`](#def-pt4-locsys-nm), [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys), [`PT4.LocSys.Cn`](#def-pt4-locsys-cn).

<a id="def-pt4-locsys-nv"></a>
**`PT4.LocSys.nv`** (line 147). the value of a name.

```lean
def PT4.LocSys.nv : {I K : Type} →
  {G : PT4.LocSys.NSys I K} →
    {J Kn : ℕ} →
      {l : K → List (Bool × PT4.LocSys.Zt G)} →
        {A : Type} → [CommRing A] → A → (PT4.LocSys.Zt G → A) → PT4.LocSys.Nm G J Kn l → A :=
fun {I K : Type} {G : PT4.LocSys.NSys I K} {J Kn : ℕ} {l : K → List (Bool × PT4.LocSys.Zt G)} {A : Type} [CommRing A]
    (k : A) (z : PT4.LocSys.Zt G → A) (x : PT4.LocSys.Nm G J Kn l) ↦
  match x with
  | PT4.LocSys.Nm.z i => z i
  | PT4.LocSys.Nm.kap => k
  | PT4.LocSys.Nm.neg a => -z (Sum.inl ↑a)
  | PT4.LocSys.Nm.kj j => (↑↑j + 1) * k
  | PT4.LocSys.Nm.kp a m => k + (↑↑m + 1) * z (Sum.inl a)
  | PT4.LocSys.Nm.ps e j => k + PT4.LocSys.ls (List.take (↑j + 1) (l e)) z
```

Uses: [`PT4.LocSys.Nm`](#def-pt4-locsys-nm), [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys), [`PT4.LocSys.ls`](#def-pt4-locsys-ls).

<a id="def-pt4-locsys-fm-type"></a>
**`PT4.LocSys.Fm`** (line 156). how a name is formed: u + v, u - v, u + 0, 0 - v.

```lean
inductive PT4.LocSys.Fm : {I K : Type} → (G : PT4.LocSys.NSys I K) → ℕ → ℕ → (K → List (Bool × PT4.LocSys.Zt G)) → Type
number of parameters: 6
constructors:
PT4.LocSys.Fm.add : {I K : Type} →
  {G : PT4.LocSys.NSys I K} →
    {J Kn : ℕ} →
      {l : K → List (Bool × PT4.LocSys.Zt G)} → PT4.LocSys.Nm G J Kn l → PT4.LocSys.Nm G J Kn l → PT4.LocSys.Fm G J Kn l
PT4.LocSys.Fm.sub : {I K : Type} →
  {G : PT4.LocSys.NSys I K} →
    {J Kn : ℕ} →
      {l : K → List (Bool × PT4.LocSys.Zt G)} → PT4.LocSys.Nm G J Kn l → PT4.LocSys.Nm G J Kn l → PT4.LocSys.Fm G J Kn l
PT4.LocSys.Fm.copy : {I K : Type} →
  {G : PT4.LocSys.NSys I K} →
    {J Kn : ℕ} → {l : K → List (Bool × PT4.LocSys.Zt G)} → PT4.LocSys.Nm G J Kn l → PT4.LocSys.Fm G J Kn l
PT4.LocSys.Fm.neg : {I K : Type} →
  {G : PT4.LocSys.NSys I K} →
    {J Kn : ℕ} → {l : K → List (Bool × PT4.LocSys.Zt G)} → PT4.LocSys.Nm G J Kn l → PT4.LocSys.Fm G J Kn l
```

Uses: [`PT4.LocSys.Nm`](#def-pt4-locsys-nm), [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys).

<a id="def-pt4-locsys-sj"></a>
**`PT4.LocSys.sj`** (line 163). the name s_j; s_0 = κ.

```lean
def PT4.LocSys.sj : {I K : Type} →
  {G : PT4.LocSys.NSys I K} →
    {J Kn : ℕ} →
      {l : K → List (Bool × PT4.LocSys.Zt G)} → (e : K) → (j : ℕ) → j < (l e).length → PT4.LocSys.Nm G J Kn l :=
fun {I K : Type} {G : PT4.LocSys.NSys I K} {J Kn : ℕ} {l : K → List (Bool × PT4.LocSys.Zt G)} (e : K) (x : ℕ)
    (x_1 : x < (l e).length) ↦
  match x, x_1 with
  | 0, x => PT4.LocSys.Nm.kap
  | j.succ, h => PT4.LocSys.Nm.ps e ⟨j, PT4.LocSys.sj._proof_1 e j h⟩
```

Uses: [`PT4.LocSys.Nm`](#def-pt4-locsys-nm), [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys).

<a id="def-pt4-locsys-sgf"></a>
**`PT4.LocSys.sgf`** (line 168). s_j + ε z or s_j - z, by the sign.

```lean
def PT4.LocSys.sgf : {I K : Type} →
  {G : PT4.LocSys.NSys I K} →
    {J Kn : ℕ} →
      {l : K → List (Bool × PT4.LocSys.Zt G)} →
        Bool → PT4.LocSys.Nm G J Kn l → PT4.LocSys.Nm G J Kn l → PT4.LocSys.Fm G J Kn l :=
fun {I K : Type} {G : PT4.LocSys.NSys I K} {J Kn : ℕ} {l : K → List (Bool × PT4.LocSys.Zt G)} (b : Bool)
    (u v : PT4.LocSys.Nm G J Kn l) ↦
  if b = true then PT4.LocSys.Fm.add u v else PT4.LocSys.Fm.sub u v
```

Uses: [`PT4.LocSys.Fm`](#def-pt4-locsys-fm-type), [`PT4.LocSys.Nm`](#def-pt4-locsys-nm), [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys).

<a id="def-pt4-locsys-fm"></a>
**`PT4.LocSys.fm`** (line 171). the printed list: -p_a = 0 - p_a, κ_1 = κ + 0, κ_(j+1) = κ_j + κ, κ + p_a = κ + p_a, κ + (m+1)p_a = (κ + m p_a) + p_a, s_(j+1) = s_j ± z.

```lean
def PT4.LocSys.fm : {I K : Type} →
  {G : PT4.LocSys.NSys I K} →
    {J Kn : ℕ} → {l : K → List (Bool × PT4.LocSys.Zt G)} → PT4.LocSys.Cn G J Kn l → PT4.LocSys.Fm G J Kn l :=
fun {I K : Type} {G : PT4.LocSys.NSys I K} {J Kn : ℕ} {l : K → List (Bool × PT4.LocSys.Zt G)}
    (x : PT4.LocSys.Cn G J Kn l) ↦
  match x with
  | Sum.inl a => PT4.LocSys.Fm.neg (PT4.LocSys.Nm.z (Sum.inl ↑a))
  | Sum.inr (Sum.inl ⟨0, isLt⟩) => PT4.LocSys.Fm.copy PT4.LocSys.Nm.kap
  | Sum.inr (Sum.inl ⟨n.succ, h⟩) =>
    PT4.LocSys.Fm.add (PT4.LocSys.Nm.kj ⟨n, PT4.LocSys.fm._proof_1 n h⟩) PT4.LocSys.Nm.kap
  | Sum.inr (Sum.inr (Sum.inl (a, ⟨0, isLt⟩))) => PT4.LocSys.Fm.add PT4.LocSys.Nm.kap (PT4.LocSys.Nm.z (Sum.inl a))
  | Sum.inr (Sum.inr (Sum.inl (a, ⟨n.succ, h⟩))) =>
    PT4.LocSys.Fm.add (PT4.LocSys.Nm.kp a ⟨n, PT4.LocSys.fm._proof_2 n h⟩) (PT4.LocSys.Nm.z (Sum.inl a))
  | Sum.inr (Sum.inr (Sum.inr ⟨e, j⟩)) =>
    PT4.LocSys.sgf (l e)[↑j].1 (PT4.LocSys.sj e (↑j) (PT4.LocSys.fm._proof_6 e j)) (PT4.LocSys.Nm.z (l e)[↑j].2)
```

Uses: [`PT4.LocSys.Nm`](#def-pt4-locsys-nm), [`PT4.LocSys.Fm`](#def-pt4-locsys-fm-type), [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys), [`PT4.LocSys.Cn`](#def-pt4-locsys-cn), [`PT4.LocSys.sgf`](#def-pt4-locsys-sgf), [`PT4.LocSys.sj`](#def-pt4-locsys-sj).

<a id="def-pt4-locsys-cl"></a>
**`PT4.LocSys.Cl'`** (line 219). the columns: two for each name, and the integers.

```lean
@[reducible] def PT4.LocSys.Cl' : {I K : Type} →
  (G : PT4.LocSys.NSys I K) → ℕ → ℕ → (K → List (Bool × PT4.LocSys.Zt G)) → Type :=
fun {I K : Type} (G : PT4.LocSys.NSys I K) (J Kn : ℕ) (l : K → List (Bool × PT4.LocSys.Zt G)) ↦
  PT4.LocSys.Nm G J Kn l × ℕ ⊕ ℤ
```

Uses: [`PT4.LocSys.Nm`](#def-pt4-locsys-nm), [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys).

<a id="def-pt4-locsys-qd"></a>
**`PT4.LocSys.Qd`** (line 222). four columns {c₁, c₂}, {c₃, c₄}.

```lean
@[reducible] def PT4.LocSys.Qd : {I K : Type} →
  (G : PT4.LocSys.NSys I K) → ℕ → ℕ → (K → List (Bool × PT4.LocSys.Zt G)) → Type :=
fun {I K : Type} (G : PT4.LocSys.NSys I K) (J Kn : ℕ) (l : K → List (Bool × PT4.LocSys.Zt G)) ↦
  PT4.LocSys.Cl' G J Kn l × PT4.LocSys.Cl' G J Kn l × PT4.LocSys.Cl' G J Kn l × PT4.LocSys.Cl' G J Kn l
```

Uses: [`PT4.LocSys.Cl'`](#def-pt4-locsys-cl), [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys).

<a id="def-pt4-locsys-pc"></a>
**`PT4.LocSys.Pc`** (line 225). THE PRINTED LIST OF THE CHORDS: three for each unknown and for κ (none), four for each other name, one for κ_(J-1) and κ, and one for each linear equation with at least two terms.

```lean
@[reducible] def PT4.LocSys.Pc : {I K : Type} →
  (G : PT4.LocSys.NSys I K) → ℕ → ℕ → (K → List (Bool × PT4.LocSys.Zt G)) → Type :=
fun {I K : Type} (G : PT4.LocSys.NSys I K) (J Kn : ℕ) (l : K → List (Bool × PT4.LocSys.Zt G)) ↦
  Option (PT4.LocSys.Zt G) × Fin 3 ⊕
    PT4.LocSys.Cn G J Kn l × Fin 2 × Fin 2 ⊕ { _u : Unit // 2 ≤ J } ⊕ { e : K // 2 ≤ (l e).length }
```

Uses: [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSys.Cn`](#def-pt4-locsys-cn), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys).

<a id="def-pt4-locsys-fq"></a>
**`PT4.LocSys.fq`** (line 230). the four chords of a name i that is formed by f, for ε, δ in {0, 1}: for a sum {i°+ε, n+δ-ε}, {u°, v°+δ} with n = u°+v°-i°; for a difference {i°+ε, v°+δ}, {u°, n+ε+δ} with n = i°+v°-u°. For κ + 0 the integer T is v°, and for 0 - p_a it is u°.

```lean
def PT4.LocSys.fq : {I K : Type} →
  {G : PT4.LocSys.NSys I K} →
    {J Kn : ℕ} →
      {l : K → List (Bool × PT4.LocSys.Zt G)} →
        (PT4.LocSys.Nm G J Kn l → ℤ) →
          ℤ → PT4.LocSys.Nm G J Kn l → ℕ → ℕ → PT4.LocSys.Fm G J Kn l → PT4.LocSys.Qd G J Kn l :=
fun {I K : Type} {G : PT4.LocSys.NSys I K} {J Kn : ℕ} {l : K → List (Bool × PT4.LocSys.Zt G)}
    (t : PT4.LocSys.Nm G J Kn l → ℤ) (T : ℤ) (i : PT4.LocSys.Nm G J Kn l) (ε δ : ℕ) (x : PT4.LocSys.Fm G J Kn l) ↦
  match x with
  | PT4.LocSys.Fm.add u v => (Sum.inl (i, ε), Sum.inr (t u + t v - t i + ↑δ - ↑ε), Sum.inl (u, 0), Sum.inl (v, δ))
  | PT4.LocSys.Fm.sub u v => (Sum.inl (i, ε), Sum.inl (v, δ), Sum.inl (u, 0), Sum.inr (t i + t v - t u + ↑δ + ↑ε))
  | PT4.LocSys.Fm.copy u => (Sum.inl (i, ε), Sum.inr (t u + T - t i + ↑δ - ↑ε), Sum.inl (u, 0), Sum.inr (T + ↑δ))
  | PT4.LocSys.Fm.neg v => (Sum.inl (i, ε), Sum.inl (v, δ), Sum.inr T, Sum.inr (t i + t v - T + ↑δ + ↑ε))
```

Uses: [`PT4.LocSys.Cl'`](#def-pt4-locsys-cl), [`PT4.LocSys.Nm`](#def-pt4-locsys-nm), [`PT4.LocSys.Qd`](#def-pt4-locsys-qd), [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys), [`PT4.LocSys.Fm`](#def-pt4-locsys-fm-type).

<a id="def-pt4-locsys-eqq"></a>
**`PT4.LocSys.eqq`** (line 238). the chord of an equation with the sign b of the last term, u = s_(q-1) and the last unknown v: {κ°, n}, {u°, v°} for the sign +, and {κ°, v°}, {u°, n} for the sign -.

```lean
def PT4.LocSys.eqq : {I K : Type} →
  {G : PT4.LocSys.NSys I K} →
    {J Kn : ℕ} →
      {l : K → List (Bool × PT4.LocSys.Zt G)} →
        (PT4.LocSys.Nm G J Kn l → ℤ) →
          ℤ → Bool → PT4.LocSys.Nm G J Kn l → PT4.LocSys.Nm G J Kn l → PT4.LocSys.Qd G J Kn l :=
fun {I K : Type} {G : PT4.LocSys.NSys I K} {J Kn : ℕ} {l : K → List (Bool × PT4.LocSys.Zt G)}
    (t : PT4.LocSys.Nm G J Kn l → ℤ) (n0 : ℤ) (b : Bool) (u v : PT4.LocSys.Nm G J Kn l) ↦
  if b = true then
    (Sum.inl (PT4.LocSys.Nm.kap, 0), Sum.inr (t u + t v - t PT4.LocSys.Nm.kap + n0), Sum.inl (u, 0), Sum.inl (v, 0))
  else (Sum.inl (PT4.LocSys.Nm.kap, 0), Sum.inl (v, 0), Sum.inl (u, 0), Sum.inr (t PT4.LocSys.Nm.kap + t v - t u - n0))
```

Uses: [`PT4.LocSys.Cl'`](#def-pt4-locsys-cl), [`PT4.LocSys.Nm`](#def-pt4-locsys-nm), [`PT4.LocSys.Qd`](#def-pt4-locsys-qd), [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys).

<a id="def-pt4-locsys-pq"></a>
**`PT4.LocSys.pq`** (line 242). THE FOUR COLUMNS OF EACH PRINTED CHORD.

```lean
def PT4.LocSys.pq : {I K : Type} →
  {G : PT4.LocSys.NSys I K} →
    {J Kn : ℕ} →
      {l : K → List (Bool × PT4.LocSys.Zt G)} →
        (PT4.LocSys.Nm G J Kn l → ℤ) → ℤ → PT4.LocSys.Pc G J Kn l → PT4.LocSys.Qd G J Kn l :=
fun {I K : Type} {G : PT4.LocSys.NSys I K} {J Kn : ℕ} {l : K → List (Bool × PT4.LocSys.Zt G)}
    (t : PT4.LocSys.Nm G J Kn l → ℤ) (T : ℤ) (x : PT4.LocSys.Pc G J Kn l) ↦
  match x with
  | Sum.inl (i, j) =>
    (Sum.inr (T + ↑↑j), Sum.inl (PT4.LocSys.nz i, 1), Sum.inr (T + ↑↑j + 1), Sum.inl (PT4.LocSys.nz i, 0))
  | Sum.inr (Sum.inl (i, ε, δ)) => PT4.LocSys.fq t T (PT4.LocSys.nmc i) (↑ε) (↑δ) (PT4.LocSys.fm i)
  | Sum.inr (Sum.inr (Sum.inl h)) =>
    (Sum.inl (PT4.LocSys.Nm.kj ⟨J - 2, PT4.LocSys.pq._proof_1 h⟩, 0), Sum.inl (PT4.LocSys.Nm.kap, 0), Sum.inr T,
      Sum.inr (t (PT4.LocSys.Nm.kj ⟨J - 2, PT4.LocSys.pq._proof_1 h⟩) + t PT4.LocSys.Nm.kap + 1 - T))
  | Sum.inr (Sum.inr (Sum.inr e)) =>
    PT4.LocSys.eqq t (G.n0 ↑e) (l ↑e)[(l ↑e).length - 1].1
      (PT4.LocSys.Nm.ps ↑e ⟨(l ↑e).length - 2, PT4.LocSys.pq._proof_6 e⟩) (PT4.LocSys.Nm.z (l ↑e)[(l ↑e).length - 1].2)
```

Uses: [`PT4.LocSys.Nm`](#def-pt4-locsys-nm), [`PT4.LocSys.Cl'`](#def-pt4-locsys-cl), [`PT4.LocSys.nmc`](#def-pt4-locsys-nmc), [`PT4.LocSys.Pc`](#def-pt4-locsys-pc), [`PT4.LocSys.Qd`](#def-pt4-locsys-qd), [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSys.fm`](#def-pt4-locsys-fm), [`PT4.LocSys.fq`](#def-pt4-locsys-fq), [`PT4.LocSys.eqq`](#def-pt4-locsys-eqq), [`PT4.LocSys.Cn`](#def-pt4-locsys-cn), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys), [`PT4.LocSys.nz`](#def-pt4-locsys-nz).

<a id="def-pt4-locsys-cv"></a>
**`PT4.LocSys.cv`** (line 249). the value of a column.

```lean
def PT4.LocSys.cv : {I K : Type} →
  {G : PT4.LocSys.NSys I K} →
    {J Kn : ℕ} →
      {l : K → List (Bool × PT4.LocSys.Zt G)} →
        {A : Type} →
          [CommRing A] → (PT4.LocSys.Nm G J Kn l → ℤ) → A → (PT4.LocSys.Zt G → A) → PT4.LocSys.Cl' G J Kn l → A :=
fun {I K : Type} {G : PT4.LocSys.NSys I K} {J Kn : ℕ} {l : K → List (Bool × PT4.LocSys.Zt G)} {A : Type} [CommRing A]
    (t : PT4.LocSys.Nm G J Kn l → ℤ) (k : A) (z : PT4.LocSys.Zt G → A) (x : PT4.LocSys.Cl' G J Kn l) ↦
  match x with
  | Sum.inl (i, e) => PT4.LocSys.nv k z i + ↑(t i) + ↑e
  | Sum.inr n => ↑n
```

Uses: [`PT4.LocSys.Cl'`](#def-pt4-locsys-cl), [`PT4.LocSys.Nm`](#def-pt4-locsys-nm), [`PT4.LocSys.nv`](#def-pt4-locsys-nv), [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys).

<a id="def-pt4-locsys-sol"></a>
**`PT4.LocSys.Sol'`** (line 254). a solution, with κ = 1/J.

```lean
def PT4.LocSys.Sol' : {I K : Type} →
  (G : PT4.LocSys.NSys I K) →
    [Fintype I] → ℕ → {A : Type} → [inst : CommRing A] → [Algebra ℝ A] → A → (PT4.LocSys.Zt G → A) → Prop :=
fun {I K : Type} (G : PT4.LocSys.NSys I K) [Fintype I] (J : ℕ) {A : Type} [CommRing A] [Algebra ℝ A] (k : A)
    (z : PT4.LocSys.Zt G → A) ↦
  k = (algebraMap ℝ A) (1 / ↑J) ∧ G.Sol (fun (a : I) ↦ z (Sum.inl a)) fun (a : ↥G.S) ↦ z (Sum.inr a)
```

Uses: [`PT4.LocSys.NSys.Sol`](#def-pt4-locsys-nsys-sol), [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys).

<a id="def-pt4-locsys-snd"></a>
**`PT4.LocSys.Snd`** (line 257). c₁ + c₂ = c₃ + c₄ holds for the values at each solution.

```lean
def PT4.LocSys.Snd : {I K : Type} →
  {G : PT4.LocSys.NSys I K} →
    {J Kn : ℕ} →
      {l : K → List (Bool × PT4.LocSys.Zt G)} →
        [Fintype I] →
          (PT4.LocSys.Nm G J Kn l → ℤ) →
            PT4.LocSys.Cl' G J Kn l →
              PT4.LocSys.Cl' G J Kn l → PT4.LocSys.Cl' G J Kn l → PT4.LocSys.Cl' G J Kn l → Prop :=
fun {I K : Type} {G : PT4.LocSys.NSys I K} {J Kn : ℕ} {l : K → List (Bool × PT4.LocSys.Zt G)} [Fintype I]
    (t : PT4.LocSys.Nm G J Kn l → ℤ) (c₁ c₂ c₃ c₄ : PT4.LocSys.Cl' G J Kn l) ↦
  ∀ (A : Type) [inst_1 : CommRing A] [inst_2 : Algebra ℝ A] (k : A) (z : PT4.LocSys.Zt G → A),
    PT4.LocSys.Sol' G J k z →
      PT4.LocSys.cv t k z c₁ + PT4.LocSys.cv t k z c₂ = PT4.LocSys.cv t k z c₃ + PT4.LocSys.cv t k z c₄
```

Uses: [`PT4.LocSys.Cl'`](#def-pt4-locsys-cl), [`PT4.LocSys.Nm`](#def-pt4-locsys-nm), [`PT4.LocSys.cv`](#def-pt4-locsys-cv), [`PT4.LocSys.Sol'`](#def-pt4-locsys-sol), [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys).

<a id="def-pt4-locsys-val"></a>
**`PT4.LocSys.Val`** (line 261). the columns that are used: the second number is 0 or 1, and the integers are between W.1 and W.2.

```lean
def PT4.LocSys.Val : {I K : Type} →
  {G : PT4.LocSys.NSys I K} →
    {J Kn : ℕ} → {l : K → List (Bool × PT4.LocSys.Zt G)} → ℤ × ℤ → PT4.LocSys.Cl' G J Kn l → Prop :=
fun {I K : Type} {G : PT4.LocSys.NSys I K} {J Kn : ℕ} {l : K → List (Bool × PT4.LocSys.Zt G)} (W : ℤ × ℤ)
    (x : PT4.LocSys.Cl' G J Kn l) ↦
  match x with
  | Sum.inl (fst, e) => e ≤ 1
  | Sum.inr n => W.1 ≤ n ∧ n ≤ W.2
```

Uses: [`PT4.LocSys.Cl'`](#def-pt4-locsys-cl), [`PT4.LocSys.Nm`](#def-pt4-locsys-nm), [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys).

<a id="def-pt4-locsys-rc"></a>
**`PT4.LocSys.rc`** (line 287). the number of a column.

```lean
@[reducible] def PT4.LocSys.rc : {I K : Type} →
  {G : PT4.LocSys.NSys I K} →
    {J Kn : ℕ} →
      {l : K → List (Bool × PT4.LocSys.Zt G)} →
        (PT4.LocSys.Nm G J Kn l → ℤ) → (PT4.LocSys.Zt G → ℝ) → PT4.LocSys.Cl' G J Kn l → ℝ :=
fun {I K : Type} {G : PT4.LocSys.NSys I K} {J Kn : ℕ} {l : K → List (Bool × PT4.LocSys.Zt G)}
    (t : PT4.LocSys.Nm G J Kn l → ℤ) (ζ : PT4.LocSys.Zt G → ℝ) ↦
  PT4.LocSys.cv t (1 / ↑J) ζ
```

Uses: [`PT4.LocSys.Cl'`](#def-pt4-locsys-cl), [`PT4.LocSys.Nm`](#def-pt4-locsys-nm), [`PT4.LocSys.cv`](#def-pt4-locsys-cv), [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys).

<a id="def-pt4-locsys-cr4"></a>
**`PT4.LocSys.Cr4`** (line 290). the two vectors of the four columns are parallel.

```lean
def PT4.LocSys.Cr4 : {I K : Type} →
  {G : PT4.LocSys.NSys I K} →
    {J Kn : ℕ} →
      {l : K → List (Bool × PT4.LocSys.Zt G)} →
        (PT4.LocSys.Nm G J Kn l → ℤ) →
          (PT4.LocSys.Zt G → ℝ) → {A : Type} → [CommRing A] → (ℝ → A × A) → PT4.LocSys.Qd G J Kn l → Prop :=
fun {I K : Type} {G : PT4.LocSys.NSys I K} {J Kn : ℕ} {l : K → List (Bool × PT4.LocSys.Zt G)}
    (t : PT4.LocSys.Nm G J Kn l → ℤ) (ζ : PT4.LocSys.Zt G → ℝ) {A : Type} [CommRing A] (α : ℝ → A × A)
    (q : PT4.LocSys.Qd G J Kn l) ↦
  PT4.LocSys.Crs (α (PT4.LocSys.rc t ζ q.1)) (α (PT4.LocSys.rc t ζ q.2.1)) (α (PT4.LocSys.rc t ζ q.2.2.1))
    (α (PT4.LocSys.rc t ζ q.2.2.2))
```

Uses: [`PT4.LocSys.Crs`](#def-pt4-locsys-crs), [`PT4.LocSys.Cl'`](#def-pt4-locsys-cl), [`PT4.LocSys.rc`](#def-pt4-locsys-rc), [`PT4.LocSys.Nm`](#def-pt4-locsys-nm), [`PT4.LocSys.Qd`](#def-pt4-locsys-qd), [`PT4.LocSys.Zt`](#def-pt4-locsys-zt), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys).

### File `Library/LocalSystems/PointsOfClass.lean`

<a id="def-pt4-locsys-fmap"></a>
**`PT4.LocSys.fmap`** (line 199). The image of a family.

```lean
def PT4.LocSys.fmap : {Y : Finset ℝ} →
  {A B : Type} →
    [inst : CommRing A] →
      [inst_1 : Algebra ℝ A] →
        [inst_2 : CommRing B] → [inst_3 : Algebra ℝ B] → (A →ₐ[ℝ] B) → (↥Y → A × A) → ↥Y → B × B :=
fun {Y : Finset ℝ} {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B] (φ : A →ₐ[ℝ] B) (α : ↥Y → A × A)
    (x : ↥Y) ↦
  (φ (α x).1, φ (α x).2)
```

<a id="def-pt4-locsys-fammap"></a>
**`PT4.LocSys.famMap`** (line 214). The map of the families for a homomorphism.

```lean
def PT4.LocSys.famMap : {N1 M1 : ℕ} →
  {Y : Finset ℝ} →
    {C₁ : Finset PT4.Arith.Ell} →
      {A B : Type} →
        [inst : CommRing A] →
          [inst_1 : Algebra ℝ A] →
            [inst_2 : CommRing B] →
              [inst_3 : Algebra ℝ B] →
                {LA : PT4.LocSch.Loc A} →
                  {LB : PT4.LocSch.Loc B} →
                    (φ : A →ₐ[ℝ] B) →
                      (∀ (a : A), LB.π (φ a) = LA.π a) → PT4.LocSys.Fam N1 M1 Y C₁ LA → PT4.LocSys.Fam N1 M1 Y C₁ LB :=
fun {N1 M1 : ℕ} {Y : Finset ℝ} {C₁ : Finset PT4.Arith.Ell} {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B]
    [Algebra ℝ B] {LA : PT4.LocSch.Loc A} {LB : PT4.LocSch.Loc B} (φ : A →ₐ[ℝ] B) (hφ : ∀ (a : A), LB.π (φ a) = LA.π a)
    (α : PT4.LocSys.Fam N1 M1 Y C₁ LA) ↦
  ⟨PT4.LocSys.fmap φ ↑α, PT4.LocSys.famMap._proof_1 φ hφ α⟩
```

Uses: [`PT4.LocSch.Loc`](#def-pt4-locsch-loc), [`PT4.LocSys.fmap`](#def-pt4-locsys-fmap), [`PT4.LocSys.FamP`](#def-pt4-locsys-famp), [`PT4.LocSys.Fam`](#def-pt4-locsys-fam), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

### File `Library/LocalSystems/SquareForm.lean`

<a id="def-pt4-locsys-nsys"></a>
**`PT4.LocSys.NSys`** (line 21). A system in the form of the lemma: unknowns p_a (a ∈ I) and r_a (a ∈ S); equations r_a = ½p_a² and linear equations with integer coefficients.

```lean
structure PT4.LocSys.NSys (I K : Type) : Type
number of parameters: 2
fields:
  PT4.LocSys.NSys.S : Finset I
  PT4.LocSys.NSys.cp : K → I → ℤ
  PT4.LocSys.NSys.cr : K → ↥self.S → ℤ
  PT4.LocSys.NSys.n0 : K → ℤ
constructor:
  PT4.LocSys.NSys.mk {I K : Type} (S : Finset I) (cp : K → I → ℤ) (cr : K → ↥S → ℤ) (n0 : K → ℤ) : PT4.LocSys.NSys I K
```

<a id="def-pt4-locsys-nsys-sol"></a>
**`PT4.LocSys.NSys.Sol`** (line 31). (p, r) is a solution over A.

```lean
def PT4.LocSys.NSys.Sol : {I K : Type} →
  [Fintype I] →
    (G : PT4.LocSys.NSys I K) → {A : Type} → [inst : CommRing A] → [Algebra ℝ A] → (I → A) → (↥G.S → A) → Prop :=
fun {I K : Type} [Fintype I] (G : PT4.LocSys.NSys I K) {A : Type} [CommRing A] [Algebra ℝ A] (p : I → A)
    (r : ↥G.S → A) ↦
  (∀ (a : ↥G.S), r a = (algebraMap ℝ A) (1 / 2) * p ↑a ^ 2) ∧
    ∀ (e : K), ∑ a : I, ↑(G.cp e a) * p a + ∑ a : ↥G.S, ↑(G.cr e a) * r a = ↑(G.n0 e)
```

Uses: [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys).

<a id="def-pt4-locsys-nsys-zs"></a>
**`PT4.LocSys.NSys.Zs`** (line 35). The solutions of G over A with the residue (ζ, ρ).

```lean
def PT4.LocSys.NSys.Zs : {I K : Type} →
  [Fintype I] →
    (G : PT4.LocSys.NSys I K) →
      (I → ℝ) → (↥G.S → ℝ) → {A : Type} → [inst : CommRing A] → [inst_1 : Algebra ℝ A] → PT4.LocSch.Loc A → Type :=
fun {I K : Type} [Fintype I] (G : PT4.LocSys.NSys I K) (ζ : I → ℝ) (ρ : ↥G.S → ℝ) {A : Type} [CommRing A] [Algebra ℝ A]
    (L : PT4.LocSch.Loc A) ↦
  { x : (I → A) × (↥G.S → A) // (∀ (a : I), L.π (x.1 a) = ζ a) ∧ (∀ (a : ↥G.S), L.π (x.2 a) = ρ a) ∧ G.Sol x.1 x.2 }
```

Uses: [`PT4.LocSys.NSys.Sol`](#def-pt4-locsys-nsys-sol), [`PT4.LocSch.Loc`](#def-pt4-locsch-loc), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys).

<a id="def-pt4-locsys-nsys-zsmap"></a>
**`PT4.LocSys.NSys.zsMap`** (line 45). The image of a solution under a homomorphism.

```lean
def PT4.LocSys.NSys.zsMap : {I K : Type} →
  [inst : Fintype I] →
    (G : PT4.LocSys.NSys I K) →
      (ζ : I → ℝ) →
        (ρ : ↥G.S → ℝ) →
          {A B : Type} →
            [inst_1 : CommRing A] →
              [inst_2 : Algebra ℝ A] →
                [inst_3 : CommRing B] →
                  [inst_4 : Algebra ℝ B] →
                    {LA : PT4.LocSch.Loc A} →
                      {LB : PT4.LocSch.Loc B} →
                        (φ : A →ₐ[ℝ] B) → (∀ (a : A), LB.π (φ a) = LA.π a) → G.Zs ζ ρ LA → G.Zs ζ ρ LB :=
fun {I K : Type} [Fintype I] (G : PT4.LocSys.NSys I K) (ζ : I → ℝ) (ρ : ↥G.S → ℝ) {A B : Type} [CommRing A]
    [Algebra ℝ A] [CommRing B] [Algebra ℝ B] {LA : PT4.LocSch.Loc A} {LB : PT4.LocSch.Loc B} (φ : A →ₐ[ℝ] B)
    (hφ : ∀ (a : A), LB.π (φ a) = LA.π a) (x : G.Zs ζ ρ LA) ↦
  ⟨(fun (a : I) ↦ φ ((↑x).1 a), fun (a : ↥G.S) ↦ φ ((↑x).2 a)), PT4.LocSys.NSys.zsMap._proof_1 G ζ ρ φ hφ x⟩
```

Uses: [`PT4.LocSys.NSys.Sol`](#def-pt4-locsys-nsys-sol), [`PT4.LocSch.Loc`](#def-pt4-locsch-loc), [`PT4.LocSys.NSys.Zs`](#def-pt4-locsys-nsys-zs), [`PT4.LocSys.NSys`](#def-pt4-locsys-nsys).

<a id="def-pt4-locsys-ni"></a>
**`PT4.LocSys.NI`** (line 52). No integer.

```lean
def PT4.LocSys.NI : ℝ → Prop :=
fun (x : ℝ) ↦ ∀ (k : ℤ), x ≠ ↑k
```

### File `Library/Nineteen/Table.lean`

<a id="def-pt4-r19-tab19"></a>
**`PT4.R19.Tab19`** (line 20). the facets of R19

```lean
def PT4.R19.Tab19 : List (List ℕ) :=
[[0, 2, 3, 4, 5], [0, 3, 4, 7, 8], [1, 2, 3, 8, 11], [0, 2, 3, 10, 11], [0, 4, 5, 10, 11], [1, 3, 6, 8, 12],
  [3, 4, 6, 8, 12, 14], [1, 2, 3, 4, 5, 9, 15], [1, 2, 6, 7, 10, 12, 15], [0, 2, 5, 9, 14, 15], [0, 2, 10, 14, 15],
  [1, 3, 4, 9, 12, 14, 15], [1, 2, 6, 7, 8, 10, 16], [0, 3, 7, 8, 11, 16], [2, 8, 10, 11, 16], [0, 4, 7, 11, 13, 16],
  [7, 10, 12, 13, 15, 16], [4, 6, 8, 9, 14, 17], [0, 5, 9, 10, 14, 17], [6, 7, 12, 13, 14, 17], [4, 5, 7, 8, 9, 13, 18],
  [4, 5, 11, 13, 16, 18], [5, 9, 10, 11, 17, 18], [6, 7, 8, 9, 13, 17, 18], [10, 11, 14, 15, 16, 17, 18],
  [12, 13, 14, 15, 16, 17, 18]]
```

### File `Library/NumberFields/Columns.lean`

<a id="def-pt4-arith-good"></a>
**`PT4.Arith.Good`** (line 71). The condition on the set `X` of extra columns: each of its numbers is between 0 and `N1` and is not an integer.

```lean
def PT4.Arith.Good : ℕ → Finset ℝ → Prop :=
fun (N1 : ℕ) (X : Finset ℝ) ↦ ∀ x ∈ X, 0 < x ∧ x < ↑N1 ∧ ∀ (k : ℤ), x ≠ ↑k
```

### File `Library/NumberFields/Defs.lean`

<a id="def-pt4-arith-ix0-ctoridx"></a>
**`PT4.Arith.Ix0.ctorIdx`** (line None). A technical function that Lean makes for the type `Ix0`: the number of the kind of a name.

```lean
protected def PT4.Arith.Ix0.ctorIdx : PT4.Arith.Ix0 → ℕ :=
fun (x : PT4.Arith.Ix0) ↦
  PT4.Arith.Ix0.casesOn x (fun (z : ℕ) (s : Fin 3) ↦ 0) (fun (j : ℕ) ↦ 1) (fun (j : ℕ) ↦ 2)
    (fun (t : ℕ) (s : Fin 3) ↦ 3) (fun (i : ℕ) ↦ 4) (fun (i : ℕ) ↦ 5) 6 7 8
```

Uses: [`PT4.Arith.Ix0`](#def-pt4-arith-ix0).

<a id="def-pt4-arith-pt"></a>
**`PT4.Arith.pt`** (line 41). The point of the parabola with the parameter t.

```lean
def PT4.Arith.pt : ℝ → ℝ × ℝ :=
fun (t : ℝ) ↦ (t, t ^ 2)
```

<a id="def-pt4-arith-ell"></a>
**`PT4.Arith.Ell`** (line 44). An ellipse F(x,z) = la (x-c)^2 + mu (z-d)^2 - rho.

```lean
structure PT4.Arith.Ell : Type
number of parameters: 0
fields:
  PT4.Arith.Ell.la : ℝ
  PT4.Arith.Ell.mu : ℝ
  PT4.Arith.Ell.rho : ℝ
  PT4.Arith.Ell.c : ℝ
  PT4.Arith.Ell.d : ℝ
constructor:
  PT4.Arith.Ell.mk (la mu rho c d : ℝ) : PT4.Arith.Ell
```

<a id="def-pt4-arith-ell-f"></a>
**`PT4.Arith.Ell.F`** (line 48). The function `F(x,z) = λ(x-c)² + μ(z-d)² - ρ` of a cap.

```lean
def PT4.Arith.Ell.F : PT4.Arith.Ell → ℝ → ℝ → ℝ :=
fun (w : PT4.Arith.Ell) (x z : ℝ) ↦ w.la * (x - w.c) ^ 2 + w.mu * (z - w.d) ^ 2 - w.rho
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-arith-ell-vec"></a>
**`PT4.Arith.Ell.vec`** (line 51). The vector of the coefficients of `1, x, x², z, z²` in the function of a cap.

```lean
def PT4.Arith.Ell.vec : PT4.Arith.Ell → Fin 5 → ℝ :=
fun (w : PT4.Arith.Ell) ↦ ![w.la * w.c ^ 2 + w.mu * w.d ^ 2 - w.rho, -2 * w.la * w.c, w.la, -2 * w.mu * w.d, w.mu]
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-arith-aff"></a>
**`PT4.Arith.aff`** (line 54). An affine function on the plane.

```lean
def PT4.Arith.aff : (Fin 3 → ℝ) → ℝ × ℝ → ℝ :=
fun (f : Fin 3 → ℝ) (p : ℝ × ℝ) ↦ f 0 + f 1 * p.1 + f 2 * p.2
```

<a id="def-pt4-arith-nn"></a>
**`PT4.Arith.nn`** (line 75). The number of the columns of the system.

```lean
@[reducible] def PT4.Arith.nn : ℕ → Finset ℝ → ℕ :=
fun (N1 : ℕ) (X : Finset ℝ) ↦ N1 + X.card + 100 + 1
```

<a id="def-pt4-arith-mm"></a>
**`PT4.Arith.mm`** (line 78). The number of the rows of the system.

```lean
@[reducible] def PT4.Arith.mm : ℕ → ℕ :=
fun (M1 : ℕ) ↦ M1 + 100 + 1
```

<a id="def-pt4-arith-colset"></a>
**`PT4.Arith.colSet`** (line 81). The set of the columns: the integers `0, …, N1 + 100` and the numbers in `X`.

```lean
def PT4.Arith.colSet : ℕ → Finset ℝ → Finset ℝ :=
fun (N1 : ℕ) (X : Finset ℝ) ↦ X ∪ Finset.image (fun (k : ℕ) ↦ ↑k) (Finset.range (N1 + 101))
```

<a id="def-pt4-arith-col"></a>
**`PT4.Arith.col`** (line 84). Column number t, in the order of the real numbers.

```lean
def PT4.Arith.col : ℕ → Finset ℝ → ℕ → ℝ :=
fun (N1 : ℕ) (X : Finset ℝ) (t : ℕ) ↦ ((PT4.Arith.colSet N1 X).sort fun (x1 x2 : ℝ) ↦ x1 ≤ x2).getD t 0
```

Uses: [`PT4.Arith.colSet`](#def-pt4-arith-colset).

<a id="def-pt4-arith-ix0"></a>
**`PT4.Arith.Ix0`** (line 88). Names of the caps C0: rdom z s = domino cap number s in row z; rD j, rX j = the caps D'(.,j), X'(.,j); cdom t s = domino cap number s in column t; cD i, cX i = the caps D(i,.), X(i,.); three level caps.

```lean
inductive PT4.Arith.Ix0 : Type
number of parameters: 0
constructors:
PT4.Arith.Ix0.rdom : ℕ → Fin 3 → PT4.Arith.Ix0
PT4.Arith.Ix0.rD : ℕ → PT4.Arith.Ix0
PT4.Arith.Ix0.rX : ℕ → PT4.Arith.Ix0
PT4.Arith.Ix0.cdom : ℕ → Fin 3 → PT4.Arith.Ix0
PT4.Arith.Ix0.cD : ℕ → PT4.Arith.Ix0
PT4.Arith.Ix0.cX : ℕ → PT4.Arith.Ix0
PT4.Arith.Ix0.L1 : PT4.Arith.Ix0
PT4.Arith.Ix0.L2 : PT4.Arith.Ix0
PT4.Arith.Ix0.L3 : PT4.Arith.Ix0
```

<a id="def-pt4-arith-ix0-ok"></a>
**`PT4.Arith.Ix0.Ok`** (line 100). The ranges of the numbers (k = number of further columns).

```lean
def PT4.Arith.Ix0.Ok : ℕ → ℕ → ℕ → PT4.Arith.Ix0 → Prop :=
fun (N1 M1 k : ℕ) (x : PT4.Arith.Ix0) ↦
  match x with
  | PT4.Arith.Ix0.rdom z s => 1 ≤ z ∧ z ≤ M1 + 99
  | PT4.Arith.Ix0.rD j => 1 ≤ j ∧ j ≤ M1 + 98
  | PT4.Arith.Ix0.rX j => 2 ≤ j ∧ j ≤ M1 + 98
  | PT4.Arith.Ix0.cdom t s => 1 ≤ t ∧ t ≤ N1 + k + 99
  | PT4.Arith.Ix0.cD i => 1 ≤ i ∧ i ≤ N1 + 98
  | PT4.Arith.Ix0.cX i => 2 ≤ i ∧ i ≤ N1 + 98
  | x => True
```

Uses: [`PT4.Arith.Ix0`](#def-pt4-arith-ix0).

<a id="def-pt4-arith-pr"></a>
**`PT4.Arith.PR`** (line 110). First column of the block that serves row z.

```lean
def PT4.Arith.PR : ℕ → ℕ → ℕ → ℕ :=
fun (N1 M1 z : ℕ) ↦ if M1 + 57 ≤ z ∧ z ≤ M1 + 97 then N1 + 60 else N1
```

<a id="def-pt4-arith-pc"></a>
**`PT4.Arith.PC`** (line 113). First row of the block that serves a column with the number (or value) t; e = N1 + k for numbers, e = N1 for values.

```lean
def PT4.Arith.PC : ℕ → ℕ → ℕ → ℕ :=
fun (e M1 t : ℕ) ↦ if e ≤ t + 3 ∧ t ≤ e + 37 then M1 + 60 else M1
```

<a id="def-pt4-arith-ed"></a>
**`PT4.Arith.eD`** (line 116). D(i,j): (x-i)(x-i-1)/2 + (z-j)^2 - 1.

```lean
def PT4.Arith.eD : ℝ → ℝ → PT4.Arith.Ell :=
fun (i j : ℝ) ↦ { la := 1 / 2, mu := 1, rho := 9 / 8, c := i + 1 / 2, d := j }
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-arith-ed-prime"></a>
**`PT4.Arith.eD'`** (line 119). D'(i,j): (x-i)^2 - 1 + (z-j)(z-j-1)/2.

```lean
def PT4.Arith.eD' : ℝ → ℝ → PT4.Arith.Ell :=
fun (i j : ℝ) ↦ { la := 1, mu := 1 / 2, rho := 9 / 8, c := i, d := j + 1 / 2 }
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-arith-ex"></a>
**`PT4.Arith.eX`** (line 122). X(i,j): ((x-i)^2 - 1)/3 + (z-j)^2 - 1.

```lean
def PT4.Arith.eX : ℝ → ℝ → PT4.Arith.Ell :=
fun (i j : ℝ) ↦ { la := 1 / 3, mu := 1, rho := 4 / 3, c := i, d := j }
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-arith-ex-prime"></a>
**`PT4.Arith.eX'`** (line 125). X'(i,j): (x-i)^2 - 1 + ((z-j)^2 - 1)/3.

```lean
def PT4.Arith.eX' : ℝ → ℝ → PT4.Arith.Ell :=
fun (i j : ℝ) ↦ { la := 1, mu := 1 / 3, rho := 4 / 3, c := i, d := j }
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-arith-ec"></a>
**`PT4.Arith.eC`** (line 128). Domino cap in the column y with the neighbours x < y < x': (t-x)(t-x')/((y-x)(x'-y)) + (z-j)(z-j-1)/2.

```lean
def PT4.Arith.eC : ℝ → ℝ → ℝ → ℝ → PT4.Arith.Ell :=
fun (x y x' j : ℝ) ↦
  { la := 1 / ((y - x) * (x' - y)), mu := 1 / 2, rho := (x' - x) ^ 2 / (4 * ((y - x) * (x' - y))) + 1 / 8,
    c := (x + x') / 2, d := j + 1 / 2 }
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-arith-cap0"></a>
**`PT4.Arith.cap0`** (line 132). The caps C0.

```lean
def PT4.Arith.cap0 : ℕ → ℕ → Finset ℝ → PT4.Arith.Ix0 → PT4.Arith.Ell :=
fun (N1 M1 : ℕ) (X : Finset ℝ) (x : PT4.Arith.Ix0) ↦
  match x with
  | PT4.Arith.Ix0.rdom z s => PT4.Arith.eD ↑(PT4.Arith.PR N1 M1 z + 1 + 4 * ↑s + 2 * (z % 2)) ↑z
  | PT4.Arith.Ix0.rD j => PT4.Arith.eD' ↑(PT4.Arith.PR N1 M1 j + 15 + 3 * (j % 3)) ↑j
  | PT4.Arith.Ix0.rX j => PT4.Arith.eX' ↑(PT4.Arith.PR N1 M1 j + 24 + 3 * (j % 4)) ↑j
  | PT4.Arith.Ix0.cdom t s =>
    PT4.Arith.eC (PT4.Arith.col N1 X (t - 1)) (PT4.Arith.col N1 X t) (PT4.Arith.col N1 X (t + 1))
      ↑(PT4.Arith.PC (N1 + X.card) M1 t + 1 + 4 * ↑s + 2 * (t % 2))
  | PT4.Arith.Ix0.cD i => PT4.Arith.eD ↑i ↑(PT4.Arith.PC N1 M1 i + 15 + 3 * (i % 3))
  | PT4.Arith.Ix0.cX i => PT4.Arith.eX ↑i ↑(PT4.Arith.PC N1 M1 i + 24 + 3 * (i % 4))
  | PT4.Arith.Ix0.L1 => { la := 15, mu := 1, rho := 64, c := ↑N1 + 40, d := ↑M1 + 45 }
  | PT4.Arith.Ix0.L2 => { la := 15, mu := 4, rho := 256, c := ↑N1 + 48, d := ↑M1 + 45 }
  | PT4.Arith.Ix0.L3 => { la := 1, mu := 15, rho := 64, c := ↑N1 + 47, d := ↑M1 + 56 }
```

Uses: [`PT4.Arith.PR`](#def-pt4-arith-pr), [`PT4.Arith.eD`](#def-pt4-arith-ed), [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.Arith.col`](#def-pt4-arith-col), [`PT4.Arith.PC`](#def-pt4-arith-pc), [`PT4.Arith.eC`](#def-pt4-arith-ec), [`PT4.Arith.eX`](#def-pt4-arith-ex), [`PT4.Arith.Ix0`](#def-pt4-arith-ix0), [`PT4.Arith.eX'`](#def-pt4-arith-ex-prime), [`PT4.Arith.eD'`](#def-pt4-arith-ed-prime).

<a id="def-pt4-arith-kap"></a>
**`PT4.Arith.Kap`** (line 148). Names of all caps C0 + C1.

```lean
@[reducible] def PT4.Arith.Kap : Type → ℕ → ℕ → Finset ℝ → Type :=
fun (ι : Type) (N1 M1 : ℕ) (X : Finset ℝ) ↦ ι ⊕ { c : PT4.Arith.Ix0 // PT4.Arith.Ix0.Ok N1 M1 X.card c }
```

Uses: [`PT4.Arith.Ix0.Ok`](#def-pt4-arith-ix0-ok), [`PT4.Arith.Ix0`](#def-pt4-arith-ix0).

<a id="def-pt4-arith-cap"></a>
**`PT4.Arith.cap`** (line 151). All caps C1 + C0.

```lean
def PT4.Arith.cap : {ι : Type} →
  (N1 M1 : ℕ) → (X : Finset ℝ) → (ι → PT4.Arith.Ell) → PT4.Arith.Kap ι N1 M1 X → PT4.Arith.Ell :=
fun {ι : Type} (N1 M1 : ℕ) (X : Finset ℝ) (C : ι → PT4.Arith.Ell) (x : PT4.Arith.Kap ι N1 M1 X) ↦
  match x with
  | Sum.inl i => C i
  | Sum.inr c => PT4.Arith.cap0 N1 M1 X ↑c
```

Uses: [`PT4.Arith.Kap`](#def-pt4-arith-kap), [`PT4.Arith.Ix0.Ok`](#def-pt4-arith-ix0-ok), [`PT4.Arith.cap0`](#def-pt4-arith-cap0), [`PT4.Arith.Ix0`](#def-pt4-arith-ix0), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-arith-val"></a>
**`PT4.Arith.val`** (line 156). Value of the cap c at the cell (t,r).

```lean
def PT4.Arith.val : {ι : Type} →
  (N1 M1 : ℕ) →
    (X : Finset ℝ) →
      (ι → PT4.Arith.Ell) → PT4.Arith.Kap ι N1 M1 X → ZMod (PT4.Arith.nn N1 X) → ZMod (PT4.Arith.mm M1) → ℝ :=
fun {ι : Type} (N1 M1 : ℕ) (X : Finset ℝ) (C : ι → PT4.Arith.Ell) (c : PT4.Arith.Kap ι N1 M1 X)
    (t : ZMod (PT4.Arith.nn N1 X)) (r : ZMod (PT4.Arith.mm M1)) ↦
  (PT4.Arith.cap N1 M1 X C c).F (PT4.Arith.col N1 X t.val) ↑r.val
```

Uses: [`PT4.Arith.mm`](#def-pt4-arith-mm), [`PT4.Arith.Kap`](#def-pt4-arith-kap), [`PT4.Arith.cap`](#def-pt4-arith-cap), [`PT4.Arith.col`](#def-pt4-arith-col), [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f), [`PT4.Arith.nn`](#def-pt4-arith-nn), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-arith-ok"></a>
**`PT4.Arith.ok`** (line 159). The cell (t,r) is valid: in no hole.

```lean
def PT4.Arith.ok : {ι : Type} →
  (N1 M1 : ℕ) → (X : Finset ℝ) → (ι → PT4.Arith.Ell) → ZMod (PT4.Arith.nn N1 X) → ZMod (PT4.Arith.mm M1) → Prop :=
fun {ι : Type} (N1 M1 : ℕ) (X : Finset ℝ) (C : ι → PT4.Arith.Ell) (t : ZMod (PT4.Arith.nn N1 X))
    (r : ZMod (PT4.Arith.mm M1)) ↦
  ∀ (c : PT4.Arith.Kap ι N1 M1 X), 0 ≤ PT4.Arith.val N1 M1 X C c t r
```

Uses: [`PT4.Arith.mm`](#def-pt4-arith-mm), [`PT4.Arith.Kap`](#def-pt4-arith-kap), [`PT4.Arith.val`](#def-pt4-arith-val), [`PT4.Arith.nn`](#def-pt4-arith-nn), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-arith-rim"></a>
**`PT4.Arith.rim`** (line 162). The cell (t,r) is in the rim of c.

```lean
def PT4.Arith.rim : {ι : Type} →
  (N1 M1 : ℕ) →
    (X : Finset ℝ) →
      (ι → PT4.Arith.Ell) → PT4.Arith.Kap ι N1 M1 X → ZMod (PT4.Arith.nn N1 X) → ZMod (PT4.Arith.mm M1) → Prop :=
fun {ι : Type} (N1 M1 : ℕ) (X : Finset ℝ) (C : ι → PT4.Arith.Ell) (c : PT4.Arith.Kap ι N1 M1 X)
    (t : ZMod (PT4.Arith.nn N1 X)) (r : ZMod (PT4.Arith.mm M1)) ↦
  PT4.Arith.val N1 M1 X C c t r = 0
```

Uses: [`PT4.Arith.mm`](#def-pt4-arith-mm), [`PT4.Arith.Kap`](#def-pt4-arith-kap), [`PT4.Arith.val`](#def-pt4-arith-val), [`PT4.Arith.nn`](#def-pt4-arith-nn), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-arith-tt"></a>
**`PT4.Arith.TT`** (line 165). The form of the cell (t,r) on R^5.

```lean
def PT4.Arith.TT : (N1 M1 : ℕ) → (X : Finset ℝ) → ZMod (PT4.Arith.nn N1 X) → ZMod (PT4.Arith.mm M1) → (Fin 5 → ℝ) → ℝ :=
fun (N1 M1 : ℕ) (X : Finset ℝ) (t : ZMod (PT4.Arith.nn N1 X)) (r : ZMod (PT4.Arith.mm M1)) (e : Fin 5 → ℝ) ↦
  PT4.Red.T (PT4.Arith.pt (PT4.Arith.col N1 X t.val)) (PT4.Arith.pt ↑r.val) e
```

Uses: [`PT4.Red.T`](#def-pt4-red-t), [`PT4.Arith.mm`](#def-pt4-arith-mm), [`PT4.Arith.pt`](#def-pt4-arith-pt), [`PT4.Arith.col`](#def-pt4-arith-col), [`PT4.Arith.nn`](#def-pt4-arith-nn).

<a id="def-pt4-arith-vtx"></a>
**`PT4.Arith.Vtx`** (line 168). Names of the vertices: the sides of A, the sides of B, the caps.

```lean
@[reducible] def PT4.Arith.Vtx : Type → ℕ → ℕ → Finset ℝ → Type :=
fun (ι : Type) (N1 M1 : ℕ) (X : Finset ℝ) ↦ ZMod (PT4.Arith.nn N1 X) ⊕ ZMod (PT4.Arith.mm M1) ⊕ PT4.Arith.Kap ι N1 M1 X
```

Uses: [`PT4.Arith.mm`](#def-pt4-arith-mm), [`PT4.Arith.Kap`](#def-pt4-arith-kap), [`PT4.Arith.nn`](#def-pt4-arith-nn).

<a id="def-pt4-arith-side"></a>
**`PT4.Arith.side`** (line 171). The side between the numbers f t and f (t+1) (cyclic, n numbers): coefficients of 1, x, x^2.

```lean
def PT4.Arith.side : ℕ → (ℕ → ℝ) → ℕ → Fin 3 → ℝ :=
fun (n : ℕ) (f : ℕ → ℝ) (t : ℕ) ↦
  if t + 1 < n then ![f t * f (t + 1), -(f t + f (t + 1)), 1] else ![-(f t * f 0), f t + f 0, -1]
```

<a id="def-pt4-arith-vec"></a>
**`PT4.Arith.vec`** (line 175). The vertices as vectors of R^5.

```lean
def PT4.Arith.vec : {ι : Type} →
  (N1 M1 : ℕ) → (X : Finset ℝ) → (ι → PT4.Arith.Ell) → PT4.Arith.Vtx ι N1 M1 X → Fin 5 → ℝ :=
fun {ι : Type} (N1 M1 : ℕ) (X : Finset ℝ) (C : ι → PT4.Arith.Ell) (x : PT4.Arith.Vtx ι N1 M1 X) ↦
  match (motive := PT4.Arith.Vtx ι N1 M1 X → Fin 5 → ℝ) x with
  | Sum.inl t =>
    ![PT4.Arith.side (PT4.Arith.nn N1 X) (PT4.Arith.col N1 X) t.val 0,
      PT4.Arith.side (PT4.Arith.nn N1 X) (PT4.Arith.col N1 X) t.val 1,
      PT4.Arith.side (PT4.Arith.nn N1 X) (PT4.Arith.col N1 X) t.val 2, 0, 0]
  | Sum.inr (Sum.inl r) =>
    ![PT4.Arith.side (PT4.Arith.mm M1) (fun (k : ℕ) ↦ ↑k) r.val 0, 0, 0,
      PT4.Arith.side (PT4.Arith.mm M1) (fun (k : ℕ) ↦ ↑k) r.val 1,
      PT4.Arith.side (PT4.Arith.mm M1) (fun (k : ℕ) ↦ ↑k) r.val 2]
  | Sum.inr (Sum.inr c) => (PT4.Arith.cap N1 M1 X C c).vec
```

Uses: [`PT4.Arith.mm`](#def-pt4-arith-mm), [`PT4.Arith.side`](#def-pt4-arith-side), [`PT4.Arith.Kap`](#def-pt4-arith-kap), [`PT4.Arith.Ell.vec`](#def-pt4-arith-ell-vec), [`PT4.Arith.cap`](#def-pt4-arith-cap), [`PT4.Arith.Vtx`](#def-pt4-arith-vtx), [`PT4.Arith.col`](#def-pt4-arith-col), [`PT4.Arith.nn`](#def-pt4-arith-nn), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-arith-hgt"></a>
**`PT4.Arith.hgt`** (line 181). The sum of the forms of all valid cells.

```lean
def PT4.Arith.hgt : {ι : Type} → ℕ → ℕ → Finset ℝ → (ι → PT4.Arith.Ell) → (Fin 5 → ℝ) → ℝ :=
fun {ι : Type} (N1 M1 : ℕ) (X : Finset ℝ) (C : ι → PT4.Arith.Ell) (e : Fin 5 → ℝ) ↦
  ∑ t : ZMod (PT4.Arith.nn N1 X),
    ∑ r : ZMod (PT4.Arith.mm M1), if PT4.Arith.ok N1 M1 X C t r then PT4.Arith.TT N1 M1 X t r e else 0
```

Uses: [`PT4.Arith.mm`](#def-pt4-arith-mm), [`PT4.Arith.TT`](#def-pt4-arith-tt), [`PT4.Arith.ok`](#def-pt4-arith-ok), [`PT4.Arith.nn`](#def-pt4-arith-nn), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-arith-pol"></a>
**`PT4.Arith.pol`** (line 185). THE POLYTOPE: its vertices in R^4.

```lean
def PT4.Arith.pol : {ι : Type} →
  (N1 M1 : ℕ) → (X : Finset ℝ) → (ι → PT4.Arith.Ell) → PT4.Arith.Vtx ι N1 M1 X → Fin 4 → ℝ :=
fun {ι : Type} (N1 M1 : ℕ) (X : Finset ℝ) (C : ι → PT4.Arith.Ell) (i : PT4.Arith.Vtx ι N1 M1 X) (j : Fin 4) ↦
  PT4.Arith.vec N1 M1 X C i j.succ / PT4.Arith.hgt N1 M1 X C (PT4.Arith.vec N1 M1 X C i)
```

Uses: [`PT4.Arith.hgt`](#def-pt4-arith-hgt), [`PT4.Arith.Vtx`](#def-pt4-arith-vtx), [`PT4.Arith.vec`](#def-pt4-arith-vec), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-pt4-arith-inc"></a>
**`PT4.Arith.Inc`** (line 188). The vertices on the facet of the cell (t,r).

```lean
def PT4.Arith.Inc : {ι : Type} →
  (N1 M1 : ℕ) →
    (X : Finset ℝ) →
      (ι → PT4.Arith.Ell) → ZMod (PT4.Arith.nn N1 X) → ZMod (PT4.Arith.mm M1) → PT4.Arith.Vtx ι N1 M1 X → Prop :=
fun {ι : Type} (N1 M1 : ℕ) (X : Finset ℝ) (C : ι → PT4.Arith.Ell) (t : ZMod (PT4.Arith.nn N1 X))
    (r : ZMod (PT4.Arith.mm M1)) (x : PT4.Arith.Vtx ι N1 M1 X) ↦
  match x with
  | Sum.inl i => t = i ∨ t = i + 1
  | Sum.inr (Sum.inl j) => r = j ∨ r = j + 1
  | Sum.inr (Sum.inr c) => PT4.Arith.rim N1 M1 X C c t r
```

Uses: [`PT4.Arith.mm`](#def-pt4-arith-mm), [`PT4.Arith.Kap`](#def-pt4-arith-kap), [`PT4.Arith.Vtx`](#def-pt4-arith-vtx), [`PT4.Arith.nn`](#def-pt4-arith-nn), [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.Arith.rim`](#def-pt4-arith-rim).

### File `Library/NumberFields/Reduct.lean`

<a id="def-pt4-red-t"></a>
**`PT4.Red.T`** (line 561). The form of a cell in coordinates: x = [f,g], f = x0 + x1 p1 + x2 p2, g = x3 q1 + x4 q2.

```lean
def PT4.Red.T : ℝ × ℝ → ℝ × ℝ → (Fin 5 → ℝ) → ℝ :=
fun (p q : ℝ × ℝ) (x : Fin 5 → ℝ) ↦ x 0 + p.1 * x 1 + p.2 * x 2 + q.1 * x 3 + q.2 * x 4
```

### File `Library/PaperForms/AcnodePrinted.lean`

<a id="def-pl-u3-nmp"></a>
**`PL.U3.NmP`** (line 139). The names of the vertices of P(a,b): v_t, u_r and the caps of C.

```lean
@[reducible] def PL.U3.NmP : ℕ → ℕ → Type :=
fun (a b : ℕ) ↦ PT4.PapForm.Nm (PT4.Arith.nn (17 * a + 1) ∅) (PT4.Arith.mm (14 * b + 1)) (PT4.PapForm.CCab a b)
```

Uses: [`PT4.Arith.mm`](#def-pt4-arith-mm), [`PT4.PapForm.Nm`](#def-pt4-papform-nm), [`PT4.PapForm.CCab`](#def-pt4-papform-ccab), [`PT4.Arith.nn`](#def-pt4-arith-nn).

<a id="def-pl-u3-h"></a>
**`PL.U3.H`** (line 201). The sum H of the forms in S: the values at the open cells and the values F[e] at the 7ab points e = s_nu of the copies.

```lean
def PL.U3.H : ℕ → ℕ → (Fin 5 → ℝ) → ℝ :=
fun (a b : ℕ) (e : Fin 5 → ℝ) ↦
  (∑ t : ZMod (PT4.Arith.nn (17 * a + 1) ∅),
      ∑ r : ZMod (PT4.Arith.mm (14 * b + 1)),
        if PT4.PapForm.OpenC (PT4.Arith.col (17 * a + 1) ∅) PT4.PapForm.row (PT4.PapForm.CCab a b) t.val r.val then
          PT4.PapForm.fn e (PT4.Arith.col (17 * a + 1) ∅ t.val) (PT4.PapForm.row r.val)
        else 0) +
    ∑ i : Fin a,
      ∑ j : Fin b,
        ∑ ν : Fin 7,
          PT4.PapForm.edgeVal (↑(PT4.PapForm.kC i ν)) (PT4.PapForm.tt ν) (↑(PT4.PapForm.lC j ν)) (PT4.PapForm.fn e)
```

Uses: [`PT4.Arith.mm`](#def-pt4-arith-mm), [`PT4.PapForm.edgeVal`](#def-pt4-papform-edgeval), [`PT4.PapForm.tt`](#def-pt4-papform-tt), [`PT4.PapForm.row`](#def-pt4-papform-row), [`PT4.PapForm.kC`](#def-pt4-papform-kc), [`PT4.PapForm.OpenC`](#def-pt4-papform-openc), [`PT4.Arith.col`](#def-pt4-arith-col), [`PT4.PapForm.lC`](#def-pt4-papform-lc), [`PT4.PapForm.CCab`](#def-pt4-papform-ccab), [`PT4.Arith.nn`](#def-pt4-arith-nn), [`PT4.PapForm.fn`](#def-pt4-papform-fn).

<a id="def-pl-u3-ispab"></a>
**`PL.U3.IsPab`** (line 206). P is made as in the paper: a linear bijection Θ from the functions to R x R^4 has the first coordinate H, and each element y of L goes to H(y) times (1, P y).

```lean
def PL.U3.IsPab : (a b : ℕ) → (PL.U3.NmP a b → Fin 4 → ℝ) → Prop :=
fun (a b : ℕ) (P : PL.U3.NmP a b → Fin 4 → ℝ) ↦
  ∃ (Θ : (Fin 5 → ℝ) ≃ₗ[ℝ] ℝ × (Fin 4 → ℝ)),
    (∀ (e : Fin 5 → ℝ), (Θ e).1 = PL.U3.H a b e) ∧
      ∀ (y : PT4.PapForm.Nm (PT4.Arith.nn (17 * a + 1) ∅) (PT4.Arith.mm (14 * b + 1)) (PT4.PapForm.CCab a b)),
        Θ
            (PT4.PapForm.vec8 (PT4.Arith.nn (17 * a + 1) ∅) (PT4.Arith.mm (14 * b + 1)) (PT4.Arith.col (17 * a + 1) ∅)
              PT4.PapForm.row (PT4.PapForm.CCab a b) y) =
          PL.U3.H a b
              (PT4.PapForm.vec8 (PT4.Arith.nn (17 * a + 1) ∅) (PT4.Arith.mm (14 * b + 1)) (PT4.Arith.col (17 * a + 1) ∅)
                PT4.PapForm.row (PT4.PapForm.CCab a b) y) •
            (1, P y)
```

Uses: [`PT4.Arith.mm`](#def-pt4-arith-mm), [`PT4.PapForm.row`](#def-pt4-papform-row), [`PT4.PapForm.vec8`](#def-pt4-papform-vec8), [`PT4.PapForm.Nm`](#def-pt4-papform-nm), [`PL.U3.NmP`](#def-pl-u3-nmp), [`PT4.Arith.col`](#def-pt4-arith-col), [`PT4.PapForm.CCab`](#def-pt4-papform-ccab), [`PT4.Arith.nn`](#def-pt4-arith-nn), [`PL.U3.H`](#def-pl-u3-h).

### File `Library/PaperForms/CapTable.lean`

<a id="def-pl-u1-points"></a>
**`PL.U1.Points`** (line 111). The points v_t, u_r and the caps of P_{n,T}.

```lean
def PL.U1.Points : {n : ℕ} → Finset (PT4.Cap.Cl n) → Set (Fin 4 → ℝ) :=
fun {n : ℕ} (S : Finset (PT4.Cap.Cl n)) ↦
  {x : Fin 4 → ℝ |
    (∃ (t : ZMod n), x = PT4.Lnk.pr (PT4.Lnk.v t) 0) ∨
      (∃ (r : ZMod n), x = PT4.Lnk.pr 0 (PT4.Lnk.v r)) ∨ x ∈ PT4.PapForm.CapSet S}
```

Uses: [`PT4.Lnk.pr`](#def-pt4-lnk-pr), [`PT4.Cap.Cl`](#def-pt4-cap-cl), [`PT4.Lnk.v`](#def-pt4-lnk-v), [`PT4.PapForm.CapSet`](#def-pt4-papform-capset).

<a id="def-pl-u1-phil"></a>
**`PL.U1.phiL`** (line 144). The linear form phi_(t,r)(s, y, z) = s - a_t . y - a_r . z on R^5 = R x R^4.

```lean
def PL.U1.phiL : {n : ℕ} → PT4.Cap.Cl n → Module.Dual ℝ (ℝ × (Fin 4 → ℝ)) :=
fun {n : ℕ} (s : PT4.Cap.Cl n) ↦ PT4.Cap.T s ∘ₗ ↑PT4.Lnk.Th
```

Uses: [`PT4.Lnk.Th`](#def-pt4-lnk-th), [`PT4.Cap.Cl`](#def-pt4-cap-cl), [`PT4.Cap.T`](#def-pt4-cap-t), [`PT4.Cap.E5`](#def-pt4-cap-e5).

### File `Library/PaperForms/IntegerPoints.lean`

<a id="def-paperu-fd"></a>
**`PaperU.fD`** (line 92). The function of the cap `D` with the place `(i,j)` in Table 9.1.

```lean
def PaperU.fD : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (i j x z : ℝ) ↦ 1 / 2 * (x - i) * (x - i - 1) + (z - j) ^ 2 - 1
```

<a id="def-paperu-fd-prime"></a>
**`PaperU.fD'`** (line 93). The function of the cap `D'` with the place `(i,j)` in Table 9.1.

```lean
def PaperU.fD' : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (i j x z : ℝ) ↦ (x - i) ^ 2 - 1 + 1 / 2 * (z - j) * (z - j - 1)
```

<a id="def-paperu-fx"></a>
**`PaperU.fX`** (line 94). The function of the cap `X` with the place `(i,j)` in Table 9.1.

```lean
def PaperU.fX : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (i j x z : ℝ) ↦ 1 / 3 * ((x - i) ^ 2 - 1) + (z - j) ^ 2 - 1
```

<a id="def-paperu-fx-prime"></a>
**`PaperU.fX'`** (line 95). The function of the cap `X'` with the place `(i,j)` in Table 9.1.

```lean
def PaperU.fX' : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (i j x z : ℝ) ↦ (x - i) ^ 2 - 1 + 1 / 3 * ((z - j) ^ 2 - 1)
```

<a id="def-paperu-fl1"></a>
**`PaperU.fL1`** (line 96). The function of the cap `L_1` with the place `(i,j)` in Table 9.1.

```lean
def PaperU.fL1 : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (i j x z : ℝ) ↦ 15 * (x - i) ^ 2 + (z - j) ^ 2 - 64
```

<a id="def-paperu-fl2"></a>
**`PaperU.fL2`** (line 97). The function of the cap `L_2` with the place `(i,j)` in Table 9.1.

```lean
def PaperU.fL2 : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (i j x z : ℝ) ↦ 15 * (x - i) ^ 2 + 4 * (z - j) ^ 2 - 256
```

<a id="def-paperu-fl3"></a>
**`PaperU.fL3`** (line 98). The function of the cap `L_3` with the place `(i,j)` in Table 9.1.

```lean
def PaperU.fL3 : ℝ → ℝ → ℝ → ℝ → ℝ :=
fun (i j x z : ℝ) ↦ (x - i) ^ 2 + 15 * (z - j) ^ 2 - 64
```

<a id="def-paperu-cd"></a>
**`PaperU.cD`** (line 100). The points in the third column of Table 9.1 for the cap `D` with the place `(i,j)`.

```lean
def PaperU.cD : ℝ → ℝ → List (ℝ × ℝ) :=
fun (i j : ℝ) ↦ [(i, j + 1), (i, j - 1), (i + 1, j + 1), (i + 1, j - 1), (i - 1, j), (i + 2, j)]
```

<a id="def-paperu-cd-prime"></a>
**`PaperU.cD'`** (line 101). The points in the third column of Table 9.1 for the cap `D'` with the place `(i,j)`.

```lean
def PaperU.cD' : ℝ → ℝ → List (ℝ × ℝ) :=
fun (i j : ℝ) ↦ [(i + 1, j), (i - 1, j), (i + 1, j + 1), (i - 1, j + 1), (i, j - 1), (i, j + 2)]
```

<a id="def-paperu-cx"></a>
**`PaperU.cX`** (line 102). The points in the third column of Table 9.1 for the cap `X` with the place `(i,j)`.

```lean
def PaperU.cX : ℝ → ℝ → List (ℝ × ℝ) :=
fun (i j : ℝ) ↦ [(i + 1, j + 1), (i + 1, j - 1), (i - 1, j + 1), (i - 1, j - 1), (i + 2, j), (i - 2, j)]
```

<a id="def-paperu-cx-prime"></a>
**`PaperU.cX'`** (line 103). The points in the third column of Table 9.1 for the cap `X'` with the place `(i,j)`.

```lean
def PaperU.cX' : ℝ → ℝ → List (ℝ × ℝ) :=
fun (i j : ℝ) ↦ [(i + 1, j + 1), (i + 1, j - 1), (i - 1, j + 1), (i - 1, j - 1), (i, j + 2), (i, j - 2)]
```

<a id="def-paperu-cl1"></a>
**`PaperU.cL1`** (line 104). The points in the third column of Table 9.1 for the cap `L_1` with the place `(i,j)`.

```lean
def PaperU.cL1 : ℝ → ℝ → List (ℝ × ℝ) :=
fun (i j : ℝ) ↦
  [(i, j + 8), (i, j - 8), (i + 1, j + 7), (i + 1, j - 7), (i - 1, j + 7), (i - 1, j - 7), (i + 2, j + 2),
    (i + 2, j - 2), (i - 2, j + 2), (i - 2, j - 2)]
```

<a id="def-paperu-cl2"></a>
**`PaperU.cL2`** (line 105). The points in the third column of Table 9.1 for the cap `L_2` with the place `(i,j)`.

```lean
def PaperU.cL2 : ℝ → ℝ → List (ℝ × ℝ) :=
fun (i j : ℝ) ↦
  [(i, j + 8), (i, j - 8), (i + 2, j + 7), (i + 2, j - 7), (i - 2, j + 7), (i - 2, j - 7), (i + 4, j + 2),
    (i + 4, j - 2), (i - 4, j + 2), (i - 4, j - 2)]
```

<a id="def-paperu-cl3"></a>
**`PaperU.cL3`** (line 106). The points in the third column of Table 9.1 for the cap `L_3` with the place `(i,j)`.

```lean
def PaperU.cL3 : ℝ → ℝ → List (ℝ × ℝ) :=
fun (i j : ℝ) ↦
  [(i + 8, j), (i - 8, j), (i + 7, j + 1), (i + 7, j - 1), (i - 7, j + 1), (i - 7, j - 1), (i + 2, j + 2),
    (i + 2, j - 2), (i - 2, j + 2), (i - 2, j - 2)]
```

<a id="def-paperu-hascap"></a>
**`PaperU.HasCap`** (line 108). CC contains the cap with the function f, all points of the list R are cells, and these cells are open.

```lean
def PaperU.HasCap : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Set PT4.Arith.Ell → (ℝ → ℝ → ℝ) → List (ℝ × ℝ) → Prop :=
fun (n m : ℕ) (x z : ℕ → ℝ) (CC : Set PT4.Arith.Ell) (f : ℝ → ℝ → ℝ) (R : List (ℝ × ℝ)) ↦
  (∃ w ∈ CC, ∀ (a b : ℝ), w.F a b = f a b) ∧
    ∀ p ∈ R, ∃ (t : ℕ) (r : ℕ), t < n ∧ r < m ∧ x t = p.1 ∧ z r = p.2 ∧ PT4.PapForm.OpenC x z CC t r
```

Uses: [`PT4.PapForm.OpenC`](#def-pt4-papform-openc), [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

### File `Library/PaperForms/MainTheorems.lean`

<a id="def-pl-u1-f0"></a>
**`PL.U1.f0`** (line 129). f_0: the number of the vertices.

```lean
def PL.U1.f0 : {ι : Type} → (ι → Fin 4 → ℝ) → ℕ :=
fun {ι : Type} (x : ι → Fin 4 → ℝ) ↦ Nat.card ι
```

<a id="def-pl-u1-f3"></a>
**`PL.U1.f3`** (line 131). f_3: the number of the facets.

```lean
def PL.U1.f3 : {ι : Type} → (ι → Fin 4 → ℝ) → ℕ :=
fun {ι : Type} (v : ι → Fin 4 → ℝ) ↦ Nat.card (PT4Fin.Fct v)
```

Uses: [`PT4Fin.Fct`](#def-pt4fin-fct).

<a id="def-pl-u1-f03"></a>
**`PL.U1.f03`** (line 133). f_03: the number of the pairs of a facet and a vertex on it.

```lean
def PL.U1.f03 : {ι : Type} → (ι → Fin 4 → ℝ) → ℕ :=
fun {ι : Type} (v : ι → Fin 4 → ℝ) ↦ Nat.card { p : PT4Fin.Fct v × ι // p.2 ∈ ↑p.1 }
```

Uses: [`PT4Fin.hom`](#def-pt4fin-hom), [`PU6.IsFace`](#def-pu6-isface), [`PT4Fin.Fct`](#def-pt4fin-fct), [`PT4Fin.Eh`](#def-pt4fin-eh).

### File `Library/PaperForms/Polygon.lean`

<a id="def-paperu-convexgon"></a>
**`PaperU.ConvexGon`** (line 179). The points `α_t` lie in the plane of the forms with the value 1 at `o`, and they are the vertices of a convex polygon in this cyclic order.

```lean
structure PaperU.ConvexGon {n : ℕ} {W : Type} [AddCommGroup W] [_root_.Module ℝ W] (o : W)
  (α : ZMod n → Module.Dual ℝ W) : Prop
number of parameters: 6
fields:
  PaperU.ConvexGon.plane : ∀ (t : ZMod n), (α t) o = 1
  PaperU.ConvexGon.inj : Function.Injective α
  PaperU.ConvexGon.vertices : Set.extremePoints ℝ ((convexHull ℝ) (Set.range α)) = Set.range α
  PaperU.ConvexGon.sides : ∀ (s : ZMod n),
      ∃ (h : Module.Dual ℝ W →ₗ[ℝ] ℝ), ∀ (t : ZMod n), 0 ≤ h (α t) ∧ (h (α t) = 0 ↔ t = s ∨ t = s + 1)
  PaperU.ConvexGon.oneSide : ∀ (s t t' : ZMod n),
      t ≠ s → t ≠ s + 1 → t' ≠ s → t' ≠ s + 1 → line[ℝ, α s, α (s + 1)].SSameSide (α t) (α t')
constructor:
  PaperU.ConvexGon.mk {n : ℕ} {W : Type} [AddCommGroup W] [_root_.Module ℝ W] {o : W} {α : ZMod n → Module.Dual ℝ W}
    (plane : ∀ (t : ZMod n), (α t) o = 1) (inj : Function.Injective α)
    (vertices : Set.extremePoints ℝ ((convexHull ℝ) (Set.range α)) = Set.range α)
    (sides :
      ∀ (s : ZMod n), ∃ (h : Module.Dual ℝ W →ₗ[ℝ] ℝ), ∀ (t : ZMod n), 0 ≤ h (α t) ∧ (h (α t) = 0 ↔ t = s ∨ t = s + 1))
    (oneSide :
      ∀ (s t t' : ZMod n), t ≠ s → t ≠ s + 1 → t' ≠ s → t' ≠ s + 1 → line[ℝ, α s, α (s + 1)].SSameSide (α t) (α t')) :
    PaperU.ConvexGon o α
```

<a id="def-paperu-facetnames"></a>
**`PaperU.FacetNames`** (line 283). The names of the vertices of the facet of the cell (t,r): v_(t-1), v_t, u_(r-1), u_r and the caps with (t,r) in the rim.

```lean
def PaperU.FacetNames : {n : ℕ} → (S : Finset (PT4.Cap.Cl n)) → ZMod n → ZMod n → Set (PT4.Lnk.Vx n ↥S) :=
fun {n : ℕ} (S : Finset (PT4.Cap.Cl n)) (t r : ZMod n) ↦
  {Sum.inl (Sum.inl (t - 1)), Sum.inl (Sum.inl t), Sum.inl (Sum.inr (r - 1)), Sum.inl (Sum.inr r)} ∪
    {b : PT4.Lnk.Vx n ↥S |
      ∃ (c : PT4.Lnk.Cp n ↥S), b = Sum.inr c ∧ PT4.PapForm.phi (t, r) (PT4.Lnk.P S (Sum.inr c)) = 0}
```

Uses: [`PT4.PapForm.phi`](#def-pt4-papform-phi), [`PT4.Cap.Cl`](#def-pt4-cap-cl), [`PT4.Lnk.Cp`](#def-pt4-lnk-cp), [`PT4.Lnk.P`](#def-pt4-lnk-p), [`PT4.Lnk.Vx`](#def-pt4-lnk-vx).

### File `Library/PaperForms/Pyramids.lean`

<a id="def-pl-u1-ispyramidover"></a>
**`PL.U1.IsPyramidOver`** (line 45). `w` is a pyramid over `v`: an injective affine map A of R^d into R^(d+1) carries the vertices of the base to the vertices `some i`, and the apex `none` is not in the hyperplane A(R^d).

```lean
def PL.U1.IsPyramidOver : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → (Option V → Fin (d + 1) → ℝ) → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (w : Option V → Fin (d + 1) → ℝ) ↦
  ∃ (A : (Fin d → ℝ) →ᵃ[ℝ] Fin (d + 1) → ℝ),
    Function.Injective ⇑A ∧ (∀ (i : V), w (some i) = A (v i)) ∧ w none ∉ Set.range ⇑A
```

### File `Library/PaperForms/SixCaps.lean`

<a id="def-pl-u3-ff"></a>
**`PL.U3.FF`** (line 56). The space of functions F(x,z) = f(x) + g(z), f and g polynomials of degree at most 2.

```lean
def PL.U3.FF : (ℝ → ℝ → ℝ) → Prop :=
fun (F : ℝ → ℝ → ℝ) ↦
  ∃ (f : Polynomial ℝ) (g : Polynomial ℝ),
    f.natDegree ≤ 2 ∧ g.natDegree ≤ 2 ∧ ∀ (x z : ℝ), F x z = Polynomial.eval x f + Polynomial.eval z g
```

<a id="def-pl-u3-cap"></a>
**`PL.U3.Cap`** (line 60). The six caps `R_1, R_2, R_3, R_4, W_1, W_2` of the gadget (Lemma 12.2).

```lean
def PL.U3.Cap : Fin 6 → ℝ → ℝ → ℝ :=
![fun (x z : ℝ) ↦ 17 * x ^ 2 + 78 * z ^ 2 + 201 * x - 612 * z + 1444, fun (x z : ℝ) ↦
  19 * x ^ 2 + 81 * z ^ 2 + 39 * x - 1047 * z + 3212, fun (x z : ℝ) ↦ 7 * x ^ 2 + 8 * z ^ 2 - 41 * x + 30 * z + 52,
  fun (x z : ℝ) ↦ 18 * x ^ 2 + 5 * z ^ 2 + 84 * x + 19 * z + 66, fun (x z : ℝ) ↦
  120 * x ^ 2 + 289 * z ^ 2 - 240 * x - 1141 * z + 12, fun (x z : ℝ) ↦ 40 * x ^ 2 + 21 * z ^ 2 - 105 * z - 4]
```

<a id="def-pl-u3-rim"></a>
**`PL.U3.Rim`** (line 69). The rim cells of the six caps in the table of the gadget (Lemma 12.2); the list is empty for `W_1` and `W_2`.

```lean
def PL.U3.Rim : Fin 6 → List (ℤ × ℤ) :=
![[(-10, 3), (-5, 6), (-4, 2), (-2, 5)], [(-4, 7), (-2, 5), (-1, 8), (2, 6)], [(1, -3), (3, -4), (4, 0), (5, -1)],
  [(-4, -2), (-3, 1), (-2, -5), (-1, 0)], [], []]
```

<a id="def-pl-u3-edgeh"></a>
**`PL.U3.edgeH`** (line 73). Value at the point (k+t, l) inside the grid edge (k,l),(k+1,l).

```lean
def PL.U3.edgeH : (ℝ → ℝ → ℝ) → ℤ → ℤ → ℝ → ℝ :=
fun (F : ℝ → ℝ → ℝ) (k l : ℤ) (t : ℝ) ↦ (1 - t) * F ↑k ↑l + t * F (↑k + 1) ↑l
```

<a id="def-pl-u3-edgev"></a>
**`PL.U3.edgeV`** (line 76). Value at the point (k, l+t) inside the grid edge (k,l),(k,l+1).

```lean
def PL.U3.edgeV : (ℝ → ℝ → ℝ) → ℤ → ℤ → ℝ → ℝ :=
fun (F : ℝ → ℝ → ℝ) (k l : ℤ) (t : ℝ) ↦ (1 - t) * F ↑k ↑l + t * F (↑k) (↑l + 1)
```

<a id="def-pl-u3-sk"></a>
**`PL.U3.sK`** (line 79). The first grid coordinates of the seven points `s_1, …, s_7` of Table 12.1; the point is `(sK + sT, sL)`.

```lean
def PL.U3.sK : Fin 7 → ℤ :=
![0, -2, 1, 1, -2, -2, -1]
```

<a id="def-pl-u3-sl"></a>
**`PL.U3.sL`** (line 82). The second grid coordinates of the seven points `s_1, …, s_7` of Table 12.1.

```lean
def PL.U3.sL : Fin 7 → ℤ :=
![0, 3, 4, 0, 1, 4, 5]
```

<a id="def-pl-u3-st"></a>
**`PL.U3.sT`** (line 84). The positions of the seven points `s_1, …, s_7` of Table 12.1 inside their grid edges, as numbers between 0 and 1.

```lean
def PL.U3.sT : Fin 7 → ℝ :=
![1 / 10, 1 / 4, 2 / 5, 9 / 10, 1 / 5, 3 / 5, 9 / 10]
```

<a id="def-pl-u3-val"></a>
**`PL.U3.Val`** (line 86). The values of the six caps at the seven points (Table 12.1): one row for each cap, one column for each point.

```lean
def PL.U3.Val : Fin 6 → Fin 7 → ℝ :=
![![7329 / 5, 27 / 2, 2814 / 5, 9444 / 5, 606, 0, 1578 / 5],
  ![16089 / 5, 1587 / 2, 2082 / 5, 16782 / 5, 11202 / 5, 1536 / 5, 0],
  ![243 / 5, 617 / 2, 258, 0, 938 / 5, 1864 / 5, 2034 / 5], ![381 / 5, 159 / 2, 1896 / 5, 1461 / 5, 0, 144, 1397 / 5],
  ![0, 0, 0, 0, 0, 672, 1568], ![0, 0, 0, 144, 48, 0, 0]]
```

### File `Library/Rational/Checker.lean`

<a id="def-ratpu-rows"></a>
**`RatPU.Rows`** (line 20). the sites, column by column: `(x, [z, ...])`

```lean
@[reducible] def RatPU.Rows : Type :=
List (ℤ × List ℤ)
```

<a id="def-ratpu-f5"></a>
**`RatPU.F5`** (line 22). 

```lean
@[reducible] def RatPU.F5 : Type :=
ℤ × ℤ × ℤ × ℤ × ℤ
```

<a id="def-ratpu-cert"></a>
**`RatPU.Cert`** (line 23). a further form with four zeros; a zero `(x, z)` with `x < 0` is a ray

```lean
@[reducible] def RatPU.Cert : Type :=
RatPU.F5 × (ℤ × ℤ) × (ℤ × ℤ) × (ℤ × ℤ) × ℤ × ℤ
```

Uses: [`RatPU.F5`](#def-ratpu-f5).

<a id="def-ratpu-memb"></a>
**`RatPU.memB`** (line 26). 

```lean
def RatPU.memB : RatPU.Rows → ℤ → ℤ → Bool :=
fun (R : RatPU.Rows) (x z : ℤ) ↦ List.any R fun (r : ℤ × List ℤ) ↦ r.1 == x && r.2.any fun (t : ℤ) ↦ t == z
```

Uses: [`RatPU.Rows`](#def-ratpu-rows).

<a id="def-ratpu-sof"></a>
**`RatPU.Sof`** (line 27). 

```lean
def RatPU.Sof : RatPU.Rows → Set (ℤ × ℤ) :=
fun (R : RatPU.Rows) ↦ {s : ℤ × ℤ | RatPU.memB R s.1 s.2 = true}
```

Uses: [`RatPU.Rows`](#def-ratpu-rows), [`RatPU.memB`](#def-ratpu-memb).

<a id="def-ratpu-alls"></a>
**`RatPU.allS`** (line 28). 

```lean
def RatPU.allS : RatPU.Rows → (ℤ → ℤ → Bool) → Bool :=
fun (R : RatPU.Rows) (p : ℤ → ℤ → Bool) ↦ List.all R fun (r : ℤ × List ℤ) ↦ r.2.all fun (z : ℤ) ↦ p r.1 z
```

Uses: [`RatPU.Rows`](#def-ratpu-rows).

<a id="def-ratpu-allr"></a>
**`RatPU.allR`** (line 29). 

```lean
def RatPU.allR : ℤ → ℕ → (ℤ → Bool) → Bool :=
fun (a : ℤ) (k : ℕ) (p : ℤ → Bool) ↦ (List.range k).all fun (i : ℕ) ↦ p (a + ↑i)
```

<a id="def-ratpu-anyr"></a>
**`RatPU.anyR`** (line 30). 

```lean
def RatPU.anyR : ℤ → ℕ → (ℤ → Bool) → Bool :=
fun (a : ℤ) (k : ℕ) (p : ℤ → Bool) ↦ (List.range k).any fun (i : ℕ) ↦ p (a + ↑i)
```

<a id="def-ratpu-sg"></a>
**`RatPU.sg`** (line 48). 

```lean
def RatPU.sg : List (ℤ × ℤ) :=
[(1, 1), (1, -1), (-1, 1), (-1, -1)]
```

<a id="def-ratpu-threeb"></a>
**`RatPU.threeB`** (line 49). 

```lean
def RatPU.threeB : RatPU.Rows → ℤ → ℤ → ℤ → ℤ → Bool :=
fun (R : RatPU.Rows) (a b u v : ℤ) ↦
  RatPU.sg.any fun (q : ℤ × ℤ) ↦
    RatPU.sg.all fun (r : ℤ × ℤ) ↦ r == q || RatPU.memB R ((a + r.1 * u) / 2) ((b + r.2 * v) / 2)
```

Uses: [`RatPU.Rows`](#def-ratpu-rows), [`RatPU.memB`](#def-ratpu-memb), [`RatPU.sg`](#def-ratpu-sg).

<a id="def-ratpu-mv"></a>
**`RatPU.mv`** (line 51). a mixed form as `(a, b, A, B, L)`

```lean
def RatPU.mv : RatPU.F5 → ℤ → ℤ → ℤ :=
fun (t : RatPU.F5) (x z : ℤ) ↦
  t.2.2.1 * ((2 * x - t.1) * (2 * x - t.1)) + t.2.2.2.1 * ((2 * z - t.2.1) * (2 * z - t.2.1)) - t.2.2.2.2
```

Uses: [`RatPU.F5`](#def-ratpu-f5).

<a id="def-ratpu-ordm"></a>
**`RatPU.ordM`** (line 53). 

```lean
def RatPU.ordM : ℤ × ℤ → RatPU.F5 :=
fun (c : ℤ × ℤ) ↦
  (c.1, c.2, RatPU.dl c.2, RatPU.dl c.1,
    RatPU.dl c.2 * RatPU.rr c.1 ^ 2 + RatPU.dl c.1 * RatPU.rr c.2 ^ 2 + RatPU.dl c.2 * RatPU.dl c.1)
```

Uses: [`RatPU.F5`](#def-ratpu-f5), [`RatPU.rr`](#def-ratpu-rr), [`RatPU.dl`](#def-ratpu-dl).

<a id="def-ratpu-specm"></a>
**`RatPU.specM`** (line 54). 

```lean
def RatPU.specM : ℤ → ℤ → List RatPU.F5 :=
fun (m n : ℤ) ↦
  [(1, -1, 5, 1, 126), (2 * m - 2, -1, 5, 4, 504), (-1, 17, 1, 5, 126), (-1, 2 * n - 2, 4, 5, 504),
    (2 * m + 1, 2 * n + 1, 1, 1, 130)]
```

Uses: [`RatPU.F5`](#def-ratpu-f5).

<a id="def-ratpu-mx"></a>
**`RatPU.mx`** (line 56). 

```lean
def RatPU.mx : ℤ → ℤ → List (ℤ × ℤ) → List RatPU.F5 :=
fun (m n : ℤ) (O : List (ℤ × ℤ)) ↦ List.map RatPU.ordM O ++ RatPU.specM m n
```

Uses: [`RatPU.ordM`](#def-ratpu-ordm), [`RatPU.F5`](#def-ratpu-f5), [`RatPU.specM`](#def-ratpu-specm).

<a id="def-ratpu-admb"></a>
**`RatPU.admB`** (line 59). 

```lean
def RatPU.admB : ℕ → ℕ → List (ℤ × ℤ) → RatPU.Rows → Bool :=
fun (m n : ℕ) (O : List (ℤ × ℤ)) (R : RatPU.Rows) ↦
  (((((((((decide (11 ≤ m) && decide (11 ≤ n) &&
                      RatPU.allS R fun (x z : ℤ) ↦
                        decide (0 ≤ x) && decide (x ≤ ↑m) && decide (0 ≤ z) && decide (z ≤ ↑n)) &&
                    RatPU.allR 0 (m + 1) fun (x : ℤ) ↦ RatPU.anyR 0 (n + 1) fun (z : ℤ) ↦ RatPU.memB R x z) &&
                  RatPU.allR 0 (n + 1) fun (z : ℤ) ↦ RatPU.anyR 0 (m + 1) fun (x : ℤ) ↦ RatPU.memB R x z) &&
                O.all fun (c : ℤ × ℤ) ↦
                  decide (3 ≤ c.1) && decide (c.1 ≤ 2 * ↑m - 3) && decide (3 ≤ c.2) && decide (c.2 ≤ 2 * ↑n - 3)) &&
              RatPU.allR 3 (2 * m - 5) fun (a : ℤ) ↦ O.any fun (c : ℤ × ℤ) ↦ c.1 == a) &&
            RatPU.allR 3 (2 * n - 5) fun (b : ℤ) ↦ O.any fun (c : ℤ × ℤ) ↦ c.2 == b) &&
          O.all fun (c : ℤ × ℤ) ↦ RatPU.threeB R c.1 c.2 (RatPU.rr c.1) (RatPU.rr c.2 + 2)) &&
        O.all fun (c : ℤ × ℤ) ↦ RatPU.threeB R c.1 c.2 (RatPU.rr c.1 + 2) (RatPU.rr c.2)) &&
      (RatPU.req ↑m ↑n).all fun (s : ℤ × ℤ) ↦ RatPU.memB R s.1 s.2) &&
    (RatPU.mx (↑m) (↑n) O).all fun (t : RatPU.F5) ↦ RatPU.allS R fun (x z : ℤ) ↦ decide (0 ≤ RatPU.mv t x z)
```

Uses: [`RatPU.threeB`](#def-ratpu-threeb), [`RatPU.mx`](#def-ratpu-mx), [`RatPU.anyR`](#def-ratpu-anyr), [`RatPU.mv`](#def-ratpu-mv), [`RatPU.allR`](#def-ratpu-allr), [`RatPU.F5`](#def-ratpu-f5), [`RatPU.rr`](#def-ratpu-rr), [`RatPU.Rows`](#def-ratpu-rows), [`RatPU.req`](#def-ratpu-req), [`RatPU.allS`](#def-ratpu-alls), [`RatPU.memB`](#def-ratpu-memb).

<a id="def-ratpu-toz"></a>
**`RatPU.toZ`** (line 124). 

```lean
def RatPU.toZ : RatPU.F5 → RatPU.Z5 :=
fun (f : RatPU.F5) ↦ ![f.1, f.2.1, f.2.2.1, f.2.2.2.1, f.2.2.2.2]
```

Uses: [`RatPU.F5`](#def-ratpu-f5), [`RatPU.Z5`](#def-ratpu-z5).

<a id="def-ratpu-dt"></a>
**`RatPU.dt`** (line 125). 

```lean
def RatPU.dt : RatPU.F5 → RatPU.F5 → ℤ :=
fun (f p : RatPU.F5) ↦ f.1 * p.1 + f.2.1 * p.2.1 + f.2.2.1 * p.2.2.1 + f.2.2.2.1 * p.2.2.2.1 + f.2.2.2.2 * p.2.2.2.2
```

Uses: [`RatPU.F5`](#def-ratpu-f5).

<a id="def-ratpu-pv"></a>
**`RatPU.pv`** (line 126). 

```lean
def RatPU.pv : ℕ → ℕ → ℤ × ℤ → RatPU.F5 :=
fun (m n : ℕ) (p : ℤ × ℤ) ↦
  if 0 ≤ p.1 then (1, p.1, p.1 * p.1, p.2, p.2 * p.2)
  else
    if p.2 = 0 then (0, -1, 1, 0, 0)
    else if p.2 = 1 then (0, 1, 2 * ↑m + 1, 0, 0) else if p.2 = 2 then (0, 0, 0, -1, 1) else (0, 0, 0, 1, 2 * ↑n + 1)
```

Uses: [`RatPU.F5`](#def-ratpu-f5).

<a id="def-ratpu-pin"></a>
**`RatPU.pin`** (line 129). 

```lean
def RatPU.pin : RatPU.Rows → ℤ × ℤ → Bool :=
fun (R : RatPU.Rows) (p : ℤ × ℤ) ↦ decide (p.1 < 0) || RatPU.memB R p.1 p.2
```

Uses: [`RatPU.Rows`](#def-ratpu-rows), [`RatPU.memB`](#def-ratpu-memb).

<a id="def-ratpu-d3"></a>
**`RatPU.d3`** (line 130). 

```lean
def RatPU.d3 : ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ → ℤ :=
fun (a b c d e f g h i : ℤ) ↦ a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)
```

<a id="def-ratpu-det4"></a>
**`RatPU.det4`** (line 131). the determinant of the entries 0, 1, 3, 4 of four vectors

```lean
def RatPU.det4 : RatPU.F5 → RatPU.F5 → RatPU.F5 → RatPU.F5 → ℤ :=
fun (p q r s : RatPU.F5) ↦
  p.1 * RatPU.d3 q.2.1 q.2.2.2.1 q.2.2.2.2 r.2.1 r.2.2.2.1 r.2.2.2.2 s.2.1 s.2.2.2.1 s.2.2.2.2 -
        q.1 * RatPU.d3 p.2.1 p.2.2.2.1 p.2.2.2.2 r.2.1 r.2.2.2.1 r.2.2.2.2 s.2.1 s.2.2.2.1 s.2.2.2.2 +
      r.1 * RatPU.d3 p.2.1 p.2.2.2.1 p.2.2.2.2 q.2.1 q.2.2.2.1 q.2.2.2.2 s.2.1 s.2.2.2.1 s.2.2.2.2 -
    s.1 * RatPU.d3 p.2.1 p.2.2.2.1 p.2.2.2.2 q.2.1 q.2.2.2.1 q.2.2.2.2 r.2.1 r.2.2.2.1 r.2.2.2.2
```

Uses: [`RatPU.d3`](#def-ratpu-d3), [`RatPU.F5`](#def-ratpu-f5).

<a id="def-ratpu-okf"></a>
**`RatPU.okF`** (line 138). 

```lean
def RatPU.okF : ℕ → ℕ → RatPU.Rows → RatPU.Cert → Bool :=
fun (m n : ℕ) (R : RatPU.Rows) (c : RatPU.Cert) ↦
  decide (0 < c.1.2.2.1) && decide (0 < c.1.2.2.2.2) && decide (0 ≤ RatPU.dt c.1 (RatPU.pv m n (-1, 0))) &&
                decide (0 ≤ RatPU.dt c.1 (RatPU.pv m n (-1, 1))) &&
              decide (0 ≤ RatPU.dt c.1 (RatPU.pv m n (-1, 2))) &&
            decide (0 ≤ RatPU.dt c.1 (RatPU.pv m n (-1, 3))) &&
          (RatPU.pin R c.2.1 && RatPU.pin R c.2.2.1 && RatPU.pin R c.2.2.2.1 && RatPU.pin R c.2.2.2.2) &&
        (RatPU.dt c.1 (RatPU.pv m n c.2.1) == 0 && RatPU.dt c.1 (RatPU.pv m n c.2.2.1) == 0 &&
            RatPU.dt c.1 (RatPU.pv m n c.2.2.2.1) == 0 &&
          RatPU.dt c.1 (RatPU.pv m n c.2.2.2.2) == 0) &&
      RatPU.det4 (RatPU.pv m n c.2.1) (RatPU.pv m n c.2.2.1) (RatPU.pv m n c.2.2.2.1) (RatPU.pv m n c.2.2.2.2) != 0 &&
    RatPU.allS R fun (x z : ℤ) ↦
      decide (0 ≤ c.1.1 + x * (c.1.2.1 + x * c.1.2.2.1) + z * (c.1.2.2.2.1 + z * c.1.2.2.2.2))
```

Uses: [`RatPU.pin`](#def-ratpu-pin), [`RatPU.F5`](#def-ratpu-f5), [`RatPU.dt`](#def-ratpu-dt), [`RatPU.Cert`](#def-ratpu-cert), [`RatPU.det4`](#def-ratpu-det4), [`RatPU.Rows`](#def-ratpu-rows), [`RatPU.pv`](#def-ratpu-pv), [`RatPU.allS`](#def-ratpu-alls).

<a id="def-ratpu-fine"></a>
**`RatPU.Fine`** (line 185). what the check says about one further form

```lean
def RatPU.Fine : ℕ → ℕ → RatPU.Rows → RatPU.F5 → Prop :=
fun (m n : ℕ) (R : RatPU.Rows) (f : RatPU.F5) ↦
  0 < f.2.2.1 ∧
    0 < f.2.2.2.2 ∧
      (∀ x ∈ RatPU.pts (↑m) (↑n) (RatPU.Sof R), 0 ≤ RatPU.toZ f ⬝ᵥ x) ∧
        (∃ x ∈ RatPU.pts (↑m) (↑n) (RatPU.Sof R), 0 < RatPU.toZ f ⬝ᵥ x) ∧
          ∀ (y : Fin 5 → ℝ),
            (∀ x ∈ RatPU.pts (↑m) (↑n) (RatPU.Sof R), RatPU.toZ f ⬝ᵥ x = 0 → y ⬝ᵥ RatPU.toR x = 0) →
              ∃ (t : ℝ), y = t • RatPU.toR (RatPU.toZ f)
```

Uses: [`RatPU.Sof`](#def-ratpu-sof), [`RatPU.toR`](#def-ratpu-tor), [`RatPU.F5`](#def-ratpu-f5), [`RatPU.Z5`](#def-ratpu-z5), [`RatPU.pts`](#def-ratpu-pts), [`RatPU.Rows`](#def-ratpu-rows), [`RatPU.toZ`](#def-ratpu-toz).

<a id="def-ratpu-npf"></a>
**`RatPU.npF`** (line 240). 

```lean
def RatPU.npF : RatPU.F5 → RatPU.F5 → Bool :=
fun (f g : RatPU.F5) ↦
  f.2.1 * g.2.2.1 != f.2.2.1 * g.2.1 || f.2.2.2.1 * g.2.2.2.2 != f.2.2.2.2 * g.2.2.2.1 ||
      f.2.2.1 * g.2.2.2.2 != f.2.2.2.2 * g.2.2.1 ||
    f.1 * g.2.2.1 != f.2.2.1 * g.1
```

Uses: [`RatPU.F5`](#def-ratpu-f5).

<a id="def-ratpu-mxf"></a>
**`RatPU.mxF`** (line 243). 

```lean
def RatPU.mxF : RatPU.F5 → RatPU.F5 :=
fun (t : RatPU.F5) ↦
  (t.2.2.1 * t.1 ^ 2 + t.2.2.2.1 * t.2.1 ^ 2 - t.2.2.2.2, -(4 * t.2.2.1 * t.1), 4 * t.2.2.1, -(4 * t.2.2.2.1 * t.2.1),
    4 * t.2.2.2.1)
```

Uses: [`RatPU.F5`](#def-ratpu-f5).

<a id="def-ratpu-pwb"></a>
**`RatPU.pwB`** (line 245). 

```lean
def RatPU.pwB : List RatPU.F5 → Bool :=
fun (x : List RatPU.F5) ↦ List.brecOn x RatPU.pwB._f
```

Uses: [`RatPU.F5`](#def-ratpu-f5).

<a id="def-ratpu-npb"></a>
**`RatPU.npB`** (line 248). 

```lean
def RatPU.npB : ℕ → ℕ → List (ℤ × ℤ) → List RatPU.Cert → Bool :=
fun (m n : ℕ) (O : List (ℤ × ℤ)) (L : List RatPU.Cert) ↦
  decide O.Nodup && RatPU.pwB (List.map Prod.fst L) &&
    (List.map RatPU.mxF (RatPU.mx (↑m) (↑n) O)).all fun (g : RatPU.F5) ↦ (List.map Prod.fst L).all (RatPU.npF g)
```

Uses: [`RatPU.mxF`](#def-ratpu-mxf), [`RatPU.mx`](#def-ratpu-mx), [`RatPU.pwB`](#def-ratpu-pwb), [`RatPU.F5`](#def-ratpu-f5), [`RatPU.Cert`](#def-ratpu-cert), [`RatPU.npF`](#def-ratpu-npf).

### File `Library/Rational/Defs.lean`

<a id="def-ratpu-z5"></a>
**`RatPU.Z5`** (line 28). 

```lean
@[reducible] def RatPU.Z5 : Type :=
Fin 5 → ℤ
```

<a id="def-ratpu-tor"></a>
**`RatPU.toR`** (line 30). the real vector of an integer vector

```lean
def RatPU.toR : RatPU.Z5 → Fin 5 → ℝ :=
fun (f : RatPU.Z5) (i : Fin 5) ↦ ↑(f i)
```

Uses: [`RatPU.Z5`](#def-ratpu-z5).

<a id="def-ratpu-site"></a>
**`RatPU.site`** (line 34). 

```lean
def RatPU.site : ℤ × ℤ → RatPU.Z5 :=
fun (s : ℤ × ℤ) ↦ ![1, s.1, s.1 ^ 2, s.2, s.2 ^ 2]
```

Uses: [`RatPU.Z5`](#def-ratpu-z5).

<a id="def-ratpu-um"></a>
**`RatPU.Um`** (line 35). 

```lean
def RatPU.Um : RatPU.Z5 :=
![0, -1, 1, 0, 0]
```

Uses: [`RatPU.Z5`](#def-ratpu-z5).

<a id="def-ratpu-up"></a>
**`RatPU.Up`** (line 36). 

```lean
def RatPU.Up : ℤ → RatPU.Z5 :=
fun (m : ℤ) ↦ ![0, 1, 2 * m + 1, 0, 0]
```

Uses: [`RatPU.Z5`](#def-ratpu-z5).

<a id="def-ratpu-vm"></a>
**`RatPU.Vm`** (line 37). 

```lean
def RatPU.Vm : RatPU.Z5 :=
![0, 0, 0, -1, 1]
```

Uses: [`RatPU.Z5`](#def-ratpu-z5).

<a id="def-ratpu-vp"></a>
**`RatPU.Vp`** (line 38). 

```lean
def RatPU.Vp : ℤ → RatPU.Z5 :=
fun (n : ℤ) ↦ ![0, 0, 0, 1, 2 * n + 1]
```

Uses: [`RatPU.Z5`](#def-ratpu-z5).

<a id="def-ratpu-pts"></a>
**`RatPU.pts`** (line 39). the vertices of `P(m, n, S)`, not scaled to a section

```lean
def RatPU.pts : ℤ → ℤ → Set (ℤ × ℤ) → Set RatPU.Z5 :=
fun (m n : ℤ) (S : Set (ℤ × ℤ)) ↦ RatPU.site '' S ∪ {RatPU.Um, RatPU.Up m, RatPU.Vm, RatPU.Vp n}
```

Uses: [`RatPU.Vp`](#def-ratpu-vp), [`RatPU.Z5`](#def-ratpu-z5), [`RatPU.site`](#def-ratpu-site), [`RatPU.Um`](#def-ratpu-um), [`RatPU.Vm`](#def-ratpu-vm), [`RatPU.Up`](#def-ratpu-up).

<a id="def-ratpu-ht"></a>
**`RatPU.ht`** (line 43). 

```lean
def RatPU.ht : RatPU.Z5 :=
![1, 0, 0, 0, 0]
```

Uses: [`RatPU.Z5`](#def-ratpu-z5).

<a id="def-ratpu-hf"></a>
**`RatPU.Hf`** (line 44). 

```lean
def RatPU.Hf : ℤ → RatPU.Z5 :=
fun (s : ℤ) ↦ ![s * (s + 1), -(2 * s + 1), 1, 0, 0]
```

Uses: [`RatPU.Z5`](#def-ratpu-z5).

<a id="def-ratpu-kf"></a>
**`RatPU.Kf`** (line 45). 

```lean
def RatPU.Kf : ℤ → RatPU.Z5 :=
fun (s : ℤ) ↦ ![s * (s + 1), 0, 0, -(2 * s + 1), 1]
```

Uses: [`RatPU.Z5`](#def-ratpu-z5).

<a id="def-ratpu-mixed"></a>
**`RatPU.mixed`** (line 46). `A(2x-a)² + B(2z-b)² - L`

```lean
def RatPU.mixed : ℤ → ℤ → ℤ → ℤ → ℤ → RatPU.Z5 :=
fun (a b A B L : ℤ) ↦ ![A * a ^ 2 + B * b ^ 2 - L, -(4 * A * a), 4 * A, -(4 * B * b), 4 * B]
```

Uses: [`RatPU.Z5`](#def-ratpu-z5).

<a id="def-ratpu-rr"></a>
**`RatPU.rr`** (line 48). 

```lean
def RatPU.rr : ℤ → ℤ :=
fun (t : ℤ) ↦ 2 - t % 2
```

<a id="def-ratpu-dl"></a>
**`RatPU.dl`** (line 49). 

```lean
def RatPU.dl : ℤ → ℤ :=
fun (t : ℤ) ↦ (RatPU.rr t + 2) ^ 2 - RatPU.rr t ^ 2
```

Uses: [`RatPU.rr`](#def-ratpu-rr).

<a id="def-ratpu-ord"></a>
**`RatPU.ord`** (line 50). the ordinary form with centre `(a,b)`

```lean
def RatPU.ord : ℤ × ℤ → RatPU.Z5 :=
fun (c : ℤ × ℤ) ↦
  RatPU.mixed c.1 c.2 (RatPU.dl c.2) (RatPU.dl c.1)
    (RatPU.dl c.2 * RatPU.rr c.1 ^ 2 + RatPU.dl c.1 * RatPU.rr c.2 ^ 2 + RatPU.dl c.2 * RatPU.dl c.1)
```

Uses: [`RatPU.mixed`](#def-ratpu-mixed), [`RatPU.Z5`](#def-ratpu-z5), [`RatPU.rr`](#def-ratpu-rr), [`RatPU.dl`](#def-ratpu-dl).

<a id="def-ratpu-x1"></a>
**`RatPU.X1`** (line 52). 

```lean
def RatPU.X1 : RatPU.Z5 :=
RatPU.mixed 1 (-1) 5 1 126
```

Uses: [`RatPU.mixed`](#def-ratpu-mixed), [`RatPU.Z5`](#def-ratpu-z5).

<a id="def-ratpu-x2"></a>
**`RatPU.X2`** (line 53). 

```lean
def RatPU.X2 : ℤ → RatPU.Z5 :=
fun (m : ℤ) ↦ RatPU.mixed (2 * m - 2) (-1) 5 4 504
```

Uses: [`RatPU.mixed`](#def-ratpu-mixed), [`RatPU.Z5`](#def-ratpu-z5).

<a id="def-ratpu-y1"></a>
**`RatPU.Y1`** (line 54). 

```lean
def RatPU.Y1 : RatPU.Z5 :=
RatPU.mixed (-1) 17 1 5 126
```

Uses: [`RatPU.mixed`](#def-ratpu-mixed), [`RatPU.Z5`](#def-ratpu-z5).

<a id="def-ratpu-y2"></a>
**`RatPU.Y2`** (line 55). 

```lean
def RatPU.Y2 : ℤ → RatPU.Z5 :=
fun (n : ℤ) ↦ RatPU.mixed (-1) (2 * n - 2) 4 5 504
```

Uses: [`RatPU.mixed`](#def-ratpu-mixed), [`RatPU.Z5`](#def-ratpu-z5).

<a id="def-ratpu-zf"></a>
**`RatPU.Zf`** (line 56). 

```lean
def RatPU.Zf : ℤ → ℤ → RatPU.Z5 :=
fun (m n : ℤ) ↦ RatPU.mixed (2 * m + 1) (2 * n + 1) 1 1 130
```

Uses: [`RatPU.mixed`](#def-ratpu-mixed), [`RatPU.Z5`](#def-ratpu-z5).

<a id="def-ratpu-spec"></a>
**`RatPU.spec`** (line 57). the five special forms

```lean
def RatPU.spec : ℤ → ℤ → Set RatPU.Z5 :=
fun (m n : ℤ) ↦ {RatPU.X1, RatPU.X2 m, RatPU.Y1, RatPU.Y2 n, RatPU.Zf m n}
```

Uses: [`RatPU.X1`](#def-ratpu-x1), [`RatPU.Zf`](#def-ratpu-zf), [`RatPU.Z5`](#def-ratpu-z5), [`RatPU.Y1`](#def-ratpu-y1), [`RatPU.X2`](#def-ratpu-x2), [`RatPU.Y2`](#def-ratpu-y2).

<a id="def-ratpu-sel"></a>
**`RatPU.sel`** (line 59). the selected forms, that is, the basic functions of the paper: `m + n + 10 + |O|` of them

```lean
def RatPU.sel : ℤ → ℤ → Finset (ℤ × ℤ) → Set RatPU.Z5 :=
fun (m n : ℤ) (O : Finset (ℤ × ℤ)) ↦
  {RatPU.ht} ∪ RatPU.Hf '' Set.Icc (-1) m ∪ RatPU.Kf '' Set.Icc (-1) n ∪ RatPU.ord '' ↑O ∪ RatPU.spec m n
```

Uses: [`RatPU.ht`](#def-ratpu-ht), [`RatPU.Kf`](#def-ratpu-kf), [`RatPU.spec`](#def-ratpu-spec), [`RatPU.Z5`](#def-ratpu-z5), [`RatPU.Hf`](#def-ratpu-hf), [`RatPU.ord`](#def-ratpu-ord).

<a id="def-ratpu-three"></a>
**`RatPU.Three`** (line 63). at least three of the four sites `(2x, 2z) = (a ± u, b ± v)` are in `S`: all but at most the one with signs `(σ, τ)`

```lean
def RatPU.Three : Set (ℤ × ℤ) → ℤ → ℤ → ℤ → ℤ → Prop :=
fun (S : Set (ℤ × ℤ)) (a b u v : ℤ) ↦
  ∃ (σ : ℤ) (τ : ℤ),
    (σ = 1 ∨ σ = -1) ∧
      (τ = 1 ∨ τ = -1) ∧
        ∀ (σ' τ' : ℤ),
          σ' = 1 ∨ σ' = -1 → τ' = 1 ∨ τ' = -1 → (σ', τ') ≠ (σ, τ) → ((a + σ' * u) / 2, (b + τ' * v) / 2) ∈ S
```

<a id="def-ratpu-req"></a>
**`RatPU.req`** (line 68). the twenty required sites of the table of special forms

```lean
def RatPU.req : ℤ → ℤ → List (ℤ × ℤ) :=
fun (m n : ℤ) ↦
  [(0, 5), (1, 5), (2, 4), (3, 0), (m, 5), (m - 2, 5), (m - 4, 4), (m - 6, 0), (5, 8), (5, 9), (4, 10), (0, 11), (5, n),
    (5, n - 2), (4, n - 4), (0, n - 6), (m - 1, n - 5), (m - 3, n - 4), (m - 4, n - 3), (m - 5, n - 1)]
```

<a id="def-ratpu-adm"></a>
**`RatPU.Adm`** (line 74). `S` is admissible for `m`, `n` and the centres `O`

```lean
structure RatPU.Adm (m n : ℤ) (O : Finset (ℤ × ℤ)) (S : Set (ℤ × ℤ)) : Prop
number of parameters: 4
fields:
  RatPU.Adm.hm : 11 ≤ m
  RatPU.Adm.hn : 11 ≤ n
  RatPU.Adm.box : ∀ s ∈ S, 0 ≤ s.1 ∧ s.1 ≤ m ∧ 0 ≤ s.2 ∧ s.2 ≤ n
  RatPU.Adm.col : ∀ (x : ℤ), 0 ≤ x → x ≤ m → ∃ (z : ℤ), (x, z) ∈ S
  RatPU.Adm.row : ∀ (z : ℤ), 0 ≤ z → z ≤ n → ∃ (x : ℤ), (x, z) ∈ S
  RatPU.Adm.cen : ∀ c ∈ O, 3 ≤ c.1 ∧ c.1 ≤ 2 * m - 3 ∧ 3 ≤ c.2 ∧ c.2 ≤ 2 * n - 3
  RatPU.Adm.cenA : ∀ (a : ℤ), 3 ≤ a → a ≤ 2 * m - 3 → ∃ (b : ℤ), (a, b) ∈ O
  RatPU.Adm.cenB : ∀ (b : ℤ), 3 ≤ b → b ≤ 2 * n - 3 → ∃ (a : ℤ), (a, b) ∈ O
  RatPU.Adm.rect1 : ∀ c ∈ O, RatPU.Three S c.1 c.2 (RatPU.rr c.1) (RatPU.rr c.2 + 2)
  RatPU.Adm.rect2 : ∀ c ∈ O, RatPU.Three S c.1 c.2 (RatPU.rr c.1 + 2) (RatPU.rr c.2)
  RatPU.Adm.sp : ∀ s ∈ RatPU.req m n, s ∈ S
  RatPU.Adm.nnO : ∀ c ∈ O, ∀ s ∈ S, 0 ≤ RatPU.ord c ⬝ᵥ RatPU.site s
  RatPU.Adm.nnS : ∀ f ∈ RatPU.spec m n, ∀ s ∈ S, 0 ≤ f ⬝ᵥ RatPU.site s
constructor:
  RatPU.Adm.mk {m n : ℤ} {O : Finset (ℤ × ℤ)} {S : Set (ℤ × ℤ)} (hm : 11 ≤ m) (hn : 11 ≤ n)
    (box : ∀ s ∈ S, 0 ≤ s.1 ∧ s.1 ≤ m ∧ 0 ≤ s.2 ∧ s.2 ≤ n) (col : ∀ (x : ℤ), 0 ≤ x → x ≤ m → ∃ (z : ℤ), (x, z) ∈ S)
    (row : ∀ (z : ℤ), 0 ≤ z → z ≤ n → ∃ (x : ℤ), (x, z) ∈ S)
    (cen : ∀ c ∈ O, 3 ≤ c.1 ∧ c.1 ≤ 2 * m - 3 ∧ 3 ≤ c.2 ∧ c.2 ≤ 2 * n - 3)
    (cenA : ∀ (a : ℤ), 3 ≤ a → a ≤ 2 * m - 3 → ∃ (b : ℤ), (a, b) ∈ O)
    (cenB : ∀ (b : ℤ), 3 ≤ b → b ≤ 2 * n - 3 → ∃ (a : ℤ), (a, b) ∈ O)
    (rect1 : ∀ c ∈ O, RatPU.Three S c.1 c.2 (RatPU.rr c.1) (RatPU.rr c.2 + 2))
    (rect2 : ∀ c ∈ O, RatPU.Three S c.1 c.2 (RatPU.rr c.1 + 2) (RatPU.rr c.2)) (sp : ∀ s ∈ RatPU.req m n, s ∈ S)
    (nnO : ∀ c ∈ O, ∀ s ∈ S, 0 ≤ RatPU.ord c ⬝ᵥ RatPU.site s)
    (nnS : ∀ f ∈ RatPU.spec m n, ∀ s ∈ S, 0 ≤ f ⬝ᵥ RatPU.site s) : RatPU.Adm m n O S
```

Uses: [`RatPU.spec`](#def-ratpu-spec), [`RatPU.Z5`](#def-ratpu-z5), [`RatPU.site`](#def-ratpu-site), [`RatPU.rr`](#def-ratpu-rr), [`RatPU.Three`](#def-ratpu-three), [`RatPU.req`](#def-ratpu-req), [`RatPU.ord`](#def-ratpu-ord).

<a id="def-ratpu-rigid"></a>
**`RatPU.Rigid`** (line 90). the strong form of rigidity: zeros and signs of the forms `F` alone fix the labelled vectors `X`, up to a linear map and positive
factors

```lean
def RatPU.Rigid : Set RatPU.Z5 → Set RatPU.Z5 → Prop :=
fun (X F : Set RatPU.Z5) ↦
  ∀ (V : Type) [inst : AddCommGroup V] [inst_1 : _root_.Module ℝ V] [FiniteDimensional ℝ V],
    Module.finrank ℝ V = 5 →
      ∀ (x' : ↑X → V) (f' : ↑F → Module.Dual ℝ V),
        (∀ (f : ↑F) (x : ↑X), 0 ≤ (f' f) (x' x) ∧ ((f' f) (x' x) = 0 ↔ ↑f ⬝ᵥ ↑x = 0)) →
          ∃ (g : (Fin 5 → ℝ) ≃ₗ[ℝ] V) (k : ↑X → ℝ), ∀ (x : ↑X), 0 < k x ∧ x' x = k x • g (RatPU.toR ↑x)
```

Uses: [`RatPU.toR`](#def-ratpu-tor), [`RatPU.Z5`](#def-ratpu-z5).

<a id="def-ratpu-dualdata"></a>
**`RatPU.DualData`** (line 97). what the dual side needs of the list `H` of facet forms: it holds the selected forms `F`, each form is nonnegative on `X`, its zeros in
`X` have rank four, and no two forms are proportional

```lean
structure RatPU.DualData (X F : Set RatPU.Z5) (H : Finset RatPU.Z5) : Prop
number of parameters: 3
fields:
  RatPU.DualData.sub : ∀ f ∈ F, f ∈ H
  RatPU.DualData.nonneg : ∀ h ∈ H, ∀ x ∈ X, 0 ≤ h ⬝ᵥ x
  RatPU.DualData.pos : ∀ h ∈ H, ∃ x ∈ X, 0 < h ⬝ᵥ x
  RatPU.DualData.rank : ∀ h ∈ H,
      ∀ (y : Fin 5 → ℝ), (∀ x ∈ X, h ⬝ᵥ x = 0 → y ⬝ᵥ RatPU.toR x = 0) → ∃ (c : ℝ), y = c • RatPU.toR h
  RatPU.DualData.indep : ∀ h ∈ H, ∀ h' ∈ H, ∀ (c : ℝ), RatPU.toR h' = c • RatPU.toR h → h' = h
  RatPU.DualData.span : Submodule.span ℝ (RatPU.toR '' ↑H) = ⊤
constructor:
  RatPU.DualData.mk {X F : Set RatPU.Z5} {H : Finset RatPU.Z5} (sub : ∀ f ∈ F, f ∈ H)
    (nonneg : ∀ h ∈ H, ∀ x ∈ X, 0 ≤ h ⬝ᵥ x) (pos : ∀ h ∈ H, ∃ x ∈ X, 0 < h ⬝ᵥ x)
    (rank : ∀ h ∈ H, ∀ (y : Fin 5 → ℝ), (∀ x ∈ X, h ⬝ᵥ x = 0 → y ⬝ᵥ RatPU.toR x = 0) → ∃ (c : ℝ), y = c • RatPU.toR h)
    (indep : ∀ h ∈ H, ∀ h' ∈ H, ∀ (c : ℝ), RatPU.toR h' = c • RatPU.toR h → h' = h)
    (span : Submodule.span ℝ (RatPU.toR '' ↑H) = ⊤) : RatPU.DualData X F H
```

Uses: [`RatPU.toR`](#def-ratpu-tor), [`RatPU.Z5`](#def-ratpu-z5).

<a id="def-ratpu-has"></a>
**`RatPU.Has`** (line 107). the data for the vertex number `v`

```lean
def RatPU.Has : ℕ → Prop :=
fun (v : ℕ) ↦
  ∃ (m : ℤ) (n : ℤ) (O : Finset (ℤ × ℤ)) (S : Set (ℤ × ℤ)) (H : Finset RatPU.Z5),
    RatPU.Adm m n O S ∧ RatPU.DualData (RatPU.pts m n S) (RatPU.sel m n O) H ∧ H.card = v
```

Uses: [`RatPU.sel`](#def-ratpu-sel), [`RatPU.DualData`](#def-ratpu-dualdata), [`RatPU.Z5`](#def-ratpu-z5), [`RatPU.pts`](#def-ratpu-pts), [`RatPU.Adm`](#def-ratpu-adm).

<a id="def-ratpu-good"></a>
**`RatPU.Good`** (line 111). the conclusion of both targets

```lean
def RatPU.Good : ℕ → ℕ → Prop :=
fun (d v : ℕ) ↦
  ∃ (p : Fin v → Fin d → ℝ),
    (∀ (i : Fin v) (k : Fin d), ∃ (q : ℚ), p i k = ↑q) ∧ PU6.IsPolytope p ∧ PU6.ProjectivelyUnique p
```

Uses: [`PU6.ProjectivelyUnique`](#def-pu6-projectivelyunique), [`PU6.IsPolytope`](#def-pu6-ispolytope).

### File `Library/Rational/LargeNumbers.lean`

<a id="def-ratpu-tabb"></a>
**`RatPU.tabB`** (line 21). the centre rows of the columns 3 to 134 (the last row of Table 14.2)

```lean
def RatPU.tabB : List ℤ :=
have y :=
  have y :=
    have y :=
      have y :=
        have y := [24, 88, 44, 33, 97];
        57 :: 66 :: 75 :: 15 :: y;
      have y := 85 :: 46 :: 35 :: 111 :: y;
      102 :: 76 :: 20 :: 5 :: y;
    have y :=
      have y := 47 :: 35 :: 111 :: 61 :: y;
      71 :: 26 :: 11 :: 93 :: y;
    have y := 113 :: 80 :: 60 :: 102 :: y;
    19 :: 91 :: 37 :: 46 :: y;
  have y :=
    have y :=
      have y := 56 :: 80 :: 65 :: 104 :: 9 :: y;
      18 :: 95 :: 44 :: 28 :: y;
    have y := 82 :: 70 :: 105 :: 5 :: y;
    96 :: 42 :: 27 :: 55 :: y;
  have y :=
    have y := 73 :: 107 :: 8 :: 17 :: y;
    45 :: 33 :: 54 :: 84 :: y;
  have y := 106 :: 10 :: 20 :: 97 :: y;
  36 :: 88 :: 78 :: 64 :: y;
have y :=
  have y :=
    have y :=
      have y := 108 :: 15 :: 24 :: 97 :: 53 :: y;
      34 :: 81 :: 72 :: 63 :: y;
    have y := 52 :: 25 :: 90 :: 6 :: y;
    74 :: 62 :: 16 :: 109 :: y;
  have y :=
    have y := 32 :: 83 :: 99 :: 43 :: y;
    58 :: 23 :: 110 :: 7 :: y;
  have y := 76 :: 92 :: 49 :: 67 :: y;
  30 :: 14 :: 40 :: 101 :: y;
have y :=
  have y :=
    have y := 66 :: 86 :: 51 :: 111 :: 5 :: y;
    75 :: 21 :: 41 :: 100 :: y;
  have y := 85 :: 31 :: 112 :: 12 :: y;
  103 :: 50 :: 94 :: 3 :: y;
have y :=
  have y := 113 :: 13 :: 22 :: 69 :: y;
  4 :: 89 :: 79 :: 38 :: y;
have y := 59 :: 29 :: 68 :: 98 :: y;
87 :: 77 :: 39 :: 48 :: y
```

<a id="def-ratpu-ixb"></a>
**`RatPU.ixB`** (line 29). 

```lean
def RatPU.ixB : ℤ → ℤ :=
fun (a : ℤ) ↦ if a < 126 then a - 3 else 123 + (a - 126) % 9
```

<a id="def-ratpu-bb"></a>
**`RatPU.bb`** (line 30). the centre row of the column value `a`; period 9 from `a = 126`

```lean
def RatPU.bb : ℤ → ℤ :=
fun (a : ℤ) ↦ RatPU.tabB.getD (RatPU.ixB a).toNat 0
```

Uses: [`RatPU.ixB`](#def-ratpu-ixb), [`RatPU.tabB`](#def-ratpu-tabb).

<a id="def-ratpu-ex"></a>
**`RatPU.Ex`** (line 32). the further centres

```lean
def RatPU.Ex : ℕ → Finset (ℤ × ℤ) :=
fun (j : ℕ) ↦ if j = 0 then ∅ else if j = 1 then {(20, 59)} else {(20, 59), (60, 43)}
```

<a id="def-ratpu-os"></a>
**`RatPU.Os`** (line 34). 

```lean
def RatPU.Os : ℤ → ℕ → Finset (ℤ × ℤ) :=
fun (m : ℤ) (j : ℕ) ↦ Finset.image (fun (a : ℤ) ↦ (a, RatPU.bb a)) (Finset.Icc 3 (2 * m - 3)) ∪ RatPU.Ex j
```

Uses: [`RatPU.Ex`](#def-ratpu-ex), [`RatPU.bb`](#def-ratpu-bb).

<a id="def-ratpu-sm"></a>
**`RatPU.Sm`** (line 195). all grid sites at which no ordinary and no special form is negative

```lean
def RatPU.Sm : ℤ → Finset (ℤ × ℤ) → Set (ℤ × ℤ) :=
fun (m : ℤ) (O : Finset (ℤ × ℤ)) ↦
  {s : ℤ × ℤ |
    (0 ≤ s.1 ∧ s.1 ≤ m ∧ 0 ≤ s.2 ∧ s.2 ≤ 58) ∧
      (∀ c ∈ O, 0 ≤ RatPU.ord c ⬝ᵥ RatPU.site s) ∧ ∀ f ∈ RatPU.spec m 58, 0 ≤ f ⬝ᵥ RatPU.site s}
```

Uses: [`RatPU.spec`](#def-ratpu-spec), [`RatPU.Z5`](#def-ratpu-z5), [`RatPU.site`](#def-ratpu-site), [`RatPU.ord`](#def-ratpu-ord).

### File `Library/Rational/Tables.lean`

<a id="def-ratpu-o25"></a>
**`RatPU.O25`** (line 20). 

```lean
def RatPU.O25 : List (ℤ × ℤ) :=
have y :=
  have y :=
    have y := [(42, 37), (43, 38), (44, 24), (45, 15), (46, 22), (47, 33)];
    (36, 47) :: (37, 5) :: (38, 43) :: (39, 30) :: (40, 17) :: (41, 11) :: y;
  have y := (30, 21) :: (31, 20) :: (32, 10) :: (33, 41) :: (34, 12) :: (35, 28) :: y;
  (25, 6) :: (26, 36) :: (27, 4) :: (28, 45) :: (29, 46) :: y;
have y :=
  have y := (19, 44) :: (20, 23) :: (21, 42) :: (22, 14) :: (23, 29) :: (24, 16) :: y;
  (14, 19) :: (15, 18) :: (16, 9) :: (17, 8) :: (18, 32) :: y;
have y := (8, 13) :: (9, 31) :: (10, 39) :: (11, 40) :: (12, 3) :: (13, 27) :: y;
(3, 34) :: (4, 35) :: (5, 26) :: (6, 25) :: (7, 7) :: y
```

<a id="def-ratpu-r25"></a>
**`RatPU.R25`** (line 26). 

```lean
def RatPU.R25 : RatPU.Rows :=
[(0, [5, 6, 11, 12, 13, 14, 15, 16, 18, 19]), (1, [5, 6, 11, 12, 14, 15, 19]), (2, [4, 5, 6, 11, 15]),
  (3, [0, 1, 2, 5, 15, 16, 19, 20]), (4, [0, 1, 2, 10, 11, 14, 17, 18, 21]),
  (5, [0, 3, 4, 5, 8, 9, 10, 11, 12, 13, 14, 17, 22, 23, 25]),
  (6, [4, 5, 6, 7, 8, 11, 12, 15, 16, 17, 18, 22, 23, 24, 25]),
  (7, [0, 3, 6, 7, 12, 15, 17, 18, 19, 21, 22, 23, 24, 25]),
  (8, [0, 1, 2, 7, 11, 12, 13, 14, 18, 19, 20, 21, 23, 24, 25]), (9, [0, 1, 2, 6, 8, 10, 13, 19, 20, 24, 25]),
  (10, [0, 1, 2, 3, 5, 9, 14, 18, 19, 24, 25]), (11, [0, 1, 2, 4, 10, 13, 17, 19, 23, 24, 25]),
  (12, [0, 1, 5, 11, 12, 13, 16, 20, 22, 23, 24, 25]), (13, [0, 5, 6, 10, 11, 12, 13, 14, 15, 21, 24, 25]),
  (14, [0, 4, 6, 7, 9, 12, 13, 14, 15, 16, 20, 25]), (15, [0, 1, 3, 7, 8, 13, 14, 15, 16, 17, 19, 20, 21, 25]),
  (16, [0, 1, 2, 8, 12, 13, 15, 16, 17, 18, 19, 22, 24, 25]), (17, [0, 1, 2, 3, 9, 11, 12, 16, 17, 18, 19, 22, 25]),
  (18, [0, 1, 4, 8, 9, 10, 11, 12, 16, 17, 18, 19, 20]), (19, [0, 1, 4, 5, 7, 10, 11, 12, 13, 17, 18, 19, 25]),
  (20, [3, 4, 11, 13, 17, 20, 23, 24]), (21, [4, 7, 10, 14, 16, 21, 22]), (22, [5, 6, 9, 15, 16, 17, 21]),
  (23, [5, 6, 14, 15, 18, 20]), (24, [6, 7, 8, 9, 13, 14, 15, 18, 19, 20]),
  (25, [5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19])]
```

Uses: [`RatPU.Rows`](#def-ratpu-rows).

<a id="def-ratpu-l25p0"></a>
**`RatPU.L25p0`** (line 40). 

```lean
def RatPU.L25p0 : List RatPU.Cert :=
[((348, -52, 2, -15, 3), (11, 2), (12, 1), (14, 4), 15, 3), ((-60, 5, 5, 2, 2), (0, 5), (3, 0), (-1, 0), -1, 2),
  ((650, -25, 5, -51, 1), (3, 20), (4, 21), (5, 25), -1, 3), ((456, -2, 2, -118, 7), (0, 6), (1, 6), (4, 10), 5, 8),
  ((584, -12, 4, -150, 9), (1, 6), (2, 6), (4, 10), 5, 8),
  ((584, -66, 3, -30, 1), (10, 14), (11, 13), (11, 17), 12, 16),
  ((4736, -132, 7, -532, 17), (7, 15), (10, 14), (11, 17), 12, 16),
  ((150, 1, 1, -123, 21), (2, 4), (3, 2), (5, 3), -1, 0), ((710, -3, 1, -202, 14), (1, 6), (2, 6), (5, 8), 6, 7),
  ((1020, -1, 1, -290, 20), (0, 6), (1, 6), (5, 8), 6, 7), ((1386, 1, 1, -393, 27), (0, 6), (5, 8), (6, 7), -1, 0),
  ((5760, 1, 1, -680, 20), (0, 16), (0, 18), (4, 17), -1, 0),
  ((1152, -3, 1, -136, 4), (0, 16), (0, 18), (3, 16), 4, 17), ((3040, 7, 7, -255, 5), (0, 19), (5, 25), (-1, 0), -1, 3),
  ((988, 1, 1, -90, 2), (0, 19), (3, 20), (4, 21), -1, 0), ((8930, -1, 17, -774, 16), (0, 19), (3, 20), (4, 21), 5, 25),
  ((186, -24, 4, -25, 1), (2, 11), (3, 15), (4, 11), 4, 14),
  ((270, -120, 20, -21, 1), (2, 11), (3, 15), (4, 10), 4, 11), ((-60, -4, 8, -3, 3), (0, 5), (2, 4), (3, 0), 3, 1),
  ((-60, 5, 5, -3, 3), (0, 5), (3, 0), (3, 1), -1, 0)]
```

Uses: [`RatPU.F5`](#def-ratpu-f5), [`RatPU.Cert`](#def-ratpu-cert).

<a id="def-ratpu-l25p1"></a>
**`RatPU.L25p1`** (line 52). 

```lean
def RatPU.L25p1 : List RatPU.Cert :=
[((3380, -235, 5, -51, 1), (22, 21), (23, 20), (24, 20), -1, 3),
  ((6870, -576, 12, 1, 1), (23, 5), (24, 6), (25, 5), -1, 2), ((2500, -225, 5, 1, 1), (21, 4), (22, 5), (23, 5), -1, 2),
  ((650, -51, 1, -25, 5), (20, 3), (21, 4), (25, 5), -1, 1),
  ((2435, -204, 4, -12, 9), (19, 1), (20, 3), (25, 5), -1, 1),
  ((710, -51, 1, -138, 36), (17, 2), (19, 1), (20, 3), -1, 1),
  ((1125, -46, 1, -110, 5), (20, 11), (21, 10), (25, 10), 25, 12),
  ((4250, -51, 1, -660, 30), (20, 11), (25, 10), (25, 12), -1, 1),
  ((314, -46, 2, -15, 1), (10, 9), (11, 10), (12, 5), 13, 6), ((238, -23, 1, -30, 2), (9, 8), (10, 9), (13, 6), 14, 7),
  ((2435, -12, 9, -204, 4), (1, 19), (3, 20), (5, 25), -1, 3),
  ((6080, -21, 21, -510, 10), (0, 19), (1, 19), (5, 25), -1, 3),
  ((4750, -15, 15, -402, 8), (0, 19), (1, 19), (3, 20), 5, 25),
  ((316, -16, 4, -35, 1), (1, 19), (2, 15), (3, 16), 3, 19), ((440, -80, 20, -39, 1), (1, 19), (2, 15), (3, 19), 3, 20),
  ((824, -290, 74, -51, 1), (1, 19), (2, 15), (3, 20), -1, 3), ((700, -240, 20, 1, 1), (5, 0), (6, 4), (7, 0), -1, 2),
  ((988, -90, 2, 1, 1), (19, 0), (20, 3), (21, 4), -1, 2), ((8930, -774, 16, -1, 17), (19, 0), (20, 3), (21, 4), 25, 5),
  ((4750, -402, 8, -15, 15), (19, 0), (19, 1), (20, 3), 25, 5)]
```

Uses: [`RatPU.F5`](#def-ratpu-f5), [`RatPU.Cert`](#def-ratpu-cert).

<a id="def-ratpu-l25p2"></a>
**`RatPU.L25p2`** (line 64). 

```lean
def RatPU.L25p2 : List RatPU.Cert :=
[((3040, -255, 5, 7, 7), (19, 0), (25, 5), (-1, 1), -1, 2),
  ((6080, -510, 10, -21, 21), (19, 0), (19, 1), (25, 5), -1, 1),
  ((2757, -230, 5, -22, 1), (22, 9), (23, 14), (24, 9), 24, 13),
  ((764, -45, 1, -46, 2), (20, 11), (21, 10), (24, 13), 25, 12),
  ((1138, -90, 2, -23, 1), (21, 10), (22, 9), (23, 14), 24, 13),
  ((4508, -51, 1, -306, 6), (19, 25), (20, 24), (-1, 1), -1, 3),
  ((260, -120, 15, -12, 1), (3, 5), (4, 2), (4, 10), 5, 5), ((126, -46, 8, -17, 1), (2, 6), (2, 11), (3, 5), 4, 10),
  ((588, -293, 49, -40, 2), (2, 11), (3, 5), (3, 15), 4, 10), ((190, -80, 10, -13, 1), (3, 5), (4, 10), (5, 5), 5, 8),
  ((1014, -214, 32, -197, 13), (2, 6), (3, 5), (4, 10), 5, 8),
  ((1696, -20, 1, -212, 7), (7, 15), (10, 14), (12, 16), 13, 15),
  ((1578, -40, 2, -129, 3), (8, 21), (9, 20), (11, 23), 12, 22),
  ((4844, -480, 12, -15, 1), (19, 7), (20, 4), (20, 11), 21, 7),
  ((1232, -120, 3, -12, 1), (19, 5), (19, 7), (20, 4), 21, 7),
  ((504, -40, 1, -36, 3), (19, 5), (19, 7), (21, 7), 22, 6), ((326, -33, 1, -22, 2), (14, 6), (15, 7), (18, 4), 19, 5),
  ((460, -34, 1, -60, 5), (14, 6), (15, 7), (19, 5), 19, 7),
  ((848, -36, 1, -180, 15), (14, 6), (19, 5), (19, 7), 22, 6),
  ((8019, -690, 15, -20, 1), (22, 9), (23, 6), (23, 14), 24, 9)]
```

Uses: [`RatPU.F5`](#def-ratpu-f5), [`RatPU.Cert`](#def-ratpu-cert).

<a id="def-ratpu-l25p3"></a>
**`RatPU.L25p3`** (line 76). 

```lean
def RatPU.L25p3 : List RatPU.Cert :=
[((568, -66, 2, -11, 1), (15, 7), (16, 8), (17, 3), 18, 4),
  ((5586, -491, 13, -88, 2), (18, 20), (19, 19), (19, 25), 20, 23),
  ((10340, -1080, 30, -51, 1), (17, 25), (18, 20), (19, 25), -1, 3),
  ((110, -48, 6, -9, 1), (3, 5), (4, 2), (5, 4), 5, 5), ((856, -80, 4, -43, 1), (9, 20), (10, 19), (10, 24), 11, 23),
  ((3380, -51, 1, -235, 5), (20, 23), (20, 24), (21, 22), -1, 1),
  ((676, -104, 4, -5, 1), (12, 1), (13, 0), (13, 5), 14, 4),
  ((1900, -152, 4, -43, 1), (18, 20), (19, 19), (20, 20), 20, 23),
  ((8704, -32, 1, -736, 16), (12, 23), (16, 22), (16, 24), 20, 23),
  ((2320, -29, 1, -184, 4), (12, 23), (13, 24), (16, 22), 16, 24),
  ((3584, -76, 2, -387, 13), (16, 15), (18, 16), (21, 14), 22, 15),
  ((3220, -72, 2, -367, 13), (15, 14), (16, 15), (19, 13), 21, 14),
  ((966, -37, 1, -87, 3), (16, 15), (18, 16), (19, 13), 21, 14),
  ((1084, -35, 1, -112, 4), (15, 14), (16, 13), (16, 15), 19, 13),
  ((4508, -306, 6, -51, 1), (24, 20), (25, 19), (-1, 1), -1, 3),
  ((1960, -84, 2, -273, 17), (18, 8), (21, 7), (22, 9), 24, 8),
  ((3240, -276, 6, -17, 1), (22, 9), (23, 6), (24, 8), 24, 9),
  ((6870, 1, 1, -576, 12), (5, 23), (5, 25), (6, 24), -1, 0),
  ((1526, -111, 3, -45, 1), (17, 22), (18, 20), (19, 25), 20, 23),
  ((3780, -360, 10, -47, 1), (17, 22), (17, 25), (18, 20), 19, 25)]
```

Uses: [`RatPU.F5`](#def-ratpu-f5), [`RatPU.Cert`](#def-ratpu-cert).

<a id="def-ratpu-l25p4"></a>
**`RatPU.L25p4`** (line 90). 

```lean
def RatPU.L25p4 : List RatPU.Cert :=
[((6608, -33, 1, -552, 12), (16, 22), (16, 24), (17, 22), 20, 23),
  ((8148, -72, 2, -715, 17), (15, 21), (17, 22), (18, 20), 21, 21),
  ((1274, -39, 1, -120, 4), (18, 16), (21, 14), (21, 16), 22, 15),
  ((2500, 1, 1, -225, 5), (4, 21), (5, 22), (5, 23), -1, 0), ((202, -6, 2, -51, 3), (1, 6), (1, 11), (2, 6), 4, 10),
  ((198, -1, 1, -51, 3), (0, 6), (0, 11), (1, 6), 4, 10), ((186, -25, 1, -24, 4), (10, 3), (11, 2), (11, 4), 14, 4),
  ((192, -27, 1, -16, 4), (11, 2), (12, 1), (15, 1), 15, 3),
  ((2555, -220, 5, -24, 1), (21, 10), (21, 14), (22, 9), 23, 14),
  ((775, -120, 5, -16, 1), (11, 10), (12, 5), (12, 11), 13, 6), ((-10, 1, 1, -3, 1), (0, 5), (2, 4), (3, 1), 3, 2),
  ((676, -5, 1, -104, 4), (0, 13), (1, 12), (1, 14), 4, 14), ((270, -64, 4, -9, 1), (7, 3), (7, 6), (8, 2), 9, 6),
  ((357, -22, 1, -70, 5), (8, 7), (9, 6), (9, 8), 13, 6), ((645, -110, 5, -14, 1), (10, 5), (10, 9), (11, 4), 12, 5),
  ((526, -80, 4, -23, 1), (9, 10), (9, 13), (10, 9), 11, 10), ((374, -15, 1, -72, 4), (5, 9), (6, 8), (9, 8), 9, 10),
  ((130, -17, 1, -32, 4), (6, 4), (7, 3), (10, 3), 10, 5), ((140, -48, 4, -3, 1), (5, 0), (5, 3), (6, 4), 7, 0),
  ((1195, -44, 1, -120, 5), (19, 12), (20, 11), (20, 13), 24, 13)]
```

Uses: [`RatPU.F5`](#def-ratpu-f5), [`RatPU.Cert`](#def-ratpu-cert).

<a id="def-ratpu-l25p5"></a>
**`RatPU.L25p5`** (line 103). 

```lean
def RatPU.L25p5 : List RatPU.Cert :=
[((1004, -120, 4, -21, 1), (14, 9), (14, 12), (15, 8), 16, 12),
  ((455, -24, 1, -80, 5), (9, 8), (10, 9), (14, 7), 14, 9), ((634, -31, 1, -80, 4), (13, 10), (14, 9), (17, 9), 17, 11),
  ((1666, -160, 4, -17, 1), (19, 7), (19, 10), (20, 11), 21, 7),
  ((1296, -160, 5, -10, 1), (15, 3), (15, 7), (16, 2), 17, 3),
  ((1780, -26, 1, -180, 5), (10, 18), (11, 17), (11, 19), 15, 17),
  ((280, -56, 4, -19, 1), (6, 8), (6, 11), (7, 7), 8, 11), ((652, -90, 5, -32, 1), (8, 14), (8, 18), (9, 13), 10, 14),
  ((2020, -19, 1, -176, 4), (7, 22), (8, 21), (8, 23), 11, 23),
  ((1868, -21, 1, -168, 4), (8, 21), (9, 20), (12, 20), 12, 22),
  ((1284, -112, 4, -45, 1), (13, 21), (13, 24), (14, 20), 15, 21),
  ((1160, -130, 5, -36, 1), (12, 16), (12, 20), (13, 15), 14, 16),
  ((372, -32, 1, -50, 5), (13, 5), (14, 4), (14, 6), 18, 4),
  ((1900, -43, 1, -152, 4), (19, 19), (20, 20), (23, 18), 23, 20),
  ((1352, -18, 1, -160, 5), (6, 16), (7, 15), (7, 17), 11, 17),
  ((1472, -170, 5, -12, 1), (16, 8), (17, 3), (17, 9), 18, 4),
  ((2100, -168, 4, -37, 1), (20, 17), (20, 20), (21, 16), 22, 17),
  ((474, -40, 4, -39, 1), (4, 18), (4, 21), (5, 17), 6, 18),
  ((1624, -11, 1, -160, 4), (3, 20), (4, 21), (7, 19), 7, 21)]
```

Uses: [`RatPU.F5`](#def-ratpu-f5), [`RatPU.Cert`](#def-ratpu-cert).

<a id="def-ratpu-l25"></a>
**`RatPU.L25`** (line 115). 

```lean
def RatPU.L25 : List RatPU.Cert :=
RatPU.L25p0 ++ RatPU.L25p1 ++ RatPU.L25p2 ++ RatPU.L25p3 ++ RatPU.L25p4 ++ RatPU.L25p5
```

Uses: [`RatPU.L25p5`](#def-ratpu-l25p5), [`RatPU.L25p2`](#def-ratpu-l25p2), [`RatPU.L25p4`](#def-ratpu-l25p4), [`RatPU.Cert`](#def-ratpu-cert), [`RatPU.L25p1`](#def-ratpu-l25p1), [`RatPU.L25p0`](#def-ratpu-l25p0), [`RatPU.L25p3`](#def-ratpu-l25p3).

<a id="def-ratpu-o32"></a>
**`RatPU.O32`** (line 117). 

```lean
def RatPU.O32 : List (ℤ × ℤ) :=
have y :=
  have y :=
    have y :=
      have y := [(58, 28), (59, 16), (60, 41), (61, 50)];
      (54, 45) :: (55, 12) :: (56, 53) :: (57, 38) :: y;
    (47, 60) :: (48, 29) :: (49, 15) :: (50, 7) :: (51, 58) :: (52, 47) :: (53, 23) :: y;
  have y :=
    have y := (43, 40) :: (44, 52) :: (45, 5) :: (46, 21) :: y;
    (39, 26) :: (40, 19) :: (41, 13) :: (42, 54) :: y;
  (32, 49) :: (33, 43) :: (34, 24) :: (35, 35) :: (36, 8) :: (37, 33) :: (38, 61) :: y;
have y :=
  have y :=
    have y := (28, 31) :: (29, 10) :: (30, 17) :: (31, 56) :: y;
    (24, 37) :: (25, 55) :: (26, 3) :: (27, 44) :: y;
  (17, 14) :: (18, 32) :: (19, 4) :: (20, 30) :: (21, 18) :: (22, 39) :: (23, 9) :: y;
have y := (10, 51) :: (11, 22) :: (12, 6) :: (13, 20) :: (14, 57) :: (15, 42) :: (16, 59) :: y;
(3, 48) :: (4, 36) :: (5, 25) :: (6, 11) :: (7, 27) :: (8, 46) :: (9, 34) :: y
```

<a id="def-ratpu-r32"></a>
**`RatPU.R32`** (line 124). 

```lean
def RatPU.R32 : RatPU.Rows :=
have y :=
  have y :=
    have y :=
      [(28, [4, 9, 10, 11, 12, 16, 17, 21, 24, 29]), (29, [5, 10, 11, 17, 22, 23, 24, 28]),
        (30, [5, 6, 10, 11, 12, 16, 17, 18, 23, 27]), (31, [6, 7, 9, 10, 11, 12, 13, 15, 16, 17, 18, 19, 22, 23, 27]),
        (32, [5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 26])];
    (24, [0, 1, 2, 5, 6, 9, 12, 17, 18, 19, 20, 21, 22, 23, 24, 25, 27, 28, 32]) ::
      (25, [0, 1, 6, 9, 10, 11, 12, 13, 16, 17, 18, 19, 20, 21, 22, 25, 26, 27, 31, 32]) ::
        (26, [0, 1, 2, 5, 7, 8, 9, 10, 13, 14, 15, 16, 17, 18, 19, 20, 21, 26, 27, 31, 32]) ::
          (27, [3, 4, 8, 9, 10, 13, 15, 16, 17, 18, 20, 25, 28, 30, 31]) :: y;
  have y :=
    (20, [0, 1, 2, 3, 5, 15, 16, 17, 18, 19, 21, 22, 23, 24, 25, 29, 32]) ::
      (21, [0, 1, 2, 3, 4, 5, 8, 11, 12, 14, 15, 16, 17, 18, 22, 23, 24, 30, 31, 32]) ::
        (22, [0, 1, 4, 5, 6, 7, 8, 9, 12, 13, 14, 15, 16, 17, 18, 22, 23, 29, 31, 32]) ::
          (23, [0, 1, 4, 5, 6, 7, 8, 13, 16, 17, 18, 19, 21, 22, 23, 24, 28, 32]) :: y;
  (16, [0, 1, 2, 3, 6, 7, 10, 14, 15, 16, 17, 18, 19, 20, 30, 31, 32]) ::
    (17, [0, 1, 2, 6, 7, 8, 9, 15, 16, 19, 20, 23, 26, 27, 29, 30, 31, 32]) ::
      (18, [0, 1, 7, 8, 9, 10, 14, 15, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 32]) ::
        (19, [0, 1, 2, 6, 7, 8, 11, 15, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28]) :: y;
have y :=
  have y :=
    (12, [0, 3, 6, 7, 8, 10, 11, 12, 13, 14, 16, 21, 23, 24, 25, 26, 29, 30, 31, 32]) ::
      (13, [4, 6, 7, 8, 9, 10, 11, 12, 13, 14, 17, 20, 24, 25, 26, 29, 30, 31, 32]) ::
        (14, [0, 3, 7, 10, 11, 12, 13, 18, 19, 20, 24, 25, 26, 27, 29, 30, 31, 32]) ::
          (15, [0, 1, 2, 3, 11, 13, 14, 17, 18, 19, 20, 21, 23, 26, 30, 31, 32]) :: y;
  (8, [0, 1, 4, 5, 9, 11, 12, 13, 14, 18, 19, 23, 24, 25, 26, 27, 32]) ::
    (9, [0, 4, 5, 10, 11, 12, 13, 19, 20, 22, 23, 24, 25, 26, 27, 28, 31, 32]) ::
      (10, [0, 4, 5, 6, 11, 12, 18, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]) ::
        (11, [0, 1, 3, 6, 7, 11, 12, 13, 17, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32]) :: y;
have y :=
  (4, [0, 1, 2, 4, 7, 10, 12, 15, 19, 20, 27, 28]) ::
    (5, [0, 1, 5, 6, 7, 8, 9, 13, 14, 15, 19, 20, 21, 28, 29, 30, 32]) ::
      (6, [0, 6, 7, 8, 13, 14, 15, 16, 18, 19, 20, 22, 24, 27, 30, 31, 32]) ::
        (7, [0, 1, 5, 6, 8, 12, 13, 14, 15, 17, 18, 19, 23, 24, 25, 26, 31, 32]) :: y;
(0, [5, 6, 11, 12, 13, 14, 15, 16, 17, 19, 20, 21, 22, 23, 25, 26]) ::
  (1, [5, 6, 11, 12, 13, 14, 15, 16, 20, 21, 22, 26]) ::
    (2, [4, 11, 14, 15, 21, 22, 26]) :: (3, [0, 1, 2, 3, 11, 15, 16, 20, 21, 25, 26, 27]) :: y
```

Uses: [`RatPU.Rows`](#def-ratpu-rows).

<a id="def-ratpu-l32p0"></a>
**`RatPU.L32p0`** (line 154). 

```lean
def RatPU.L32p0 : List RatPU.Cert :=
[((4320, -295, 5, 1, 1), (28, 4), (29, 5), (30, 5), -1, 2),
  ((1187, -36, 1, -102, 3), (16, 17), (17, 16), (19, 18), 20, 17),
  ((3172, -224, 4, -13, 1), (27, 8), (28, 4), (28, 9), 29, 5),
  ((5070, -325, 5, 7, 7), (26, 0), (32, 5), (-1, 1), -1, 2),
  ((1257, -108, 3, -34, 1), (17, 16), (18, 15), (18, 19), 19, 18),
  ((3414, -232, 4, -15, 1), (28, 9), (29, 5), (29, 10), 30, 6),
  ((2526, -171, 3, -28, 2), (27, 8), (28, 9), (29, 5), 30, 6),
  ((3633, -480, 16, -14, 1), (14, 7), (15, 3), (15, 11), 16, 7),
  ((8256, -760, 20, -65, 1), (18, 32), (19, 28), (20, 32), -1, 3),
  ((22134, -101, 17, -2526, 72), (0, 17), (3, 16), (4, 19), 6, 18),
  ((11490, -744, 12, 1, 1), (30, 5), (31, 6), (32, 5), -1, 2),
  ((10140, -650, 10, -21, 21), (26, 0), (26, 1), (32, 5), -1, 1),
  ((1686, -112, 2, -39, 3), (26, 7), (27, 8), (29, 5), 30, 6), ((120, -14, 1, -62, 11), (3, 3), (4, 2), (8, 4), 11, 3),
  ((168, -23, 1, -48, 12), (11, 1), (11, 3), (12, 3), 15, 2),
  ((13566, 1, 1, -1512, 42), (0, 17), (0, 19), (6, 18), -1, 0),
  ((3876, -4, 1, -432, 12), (0, 17), (0, 19), (4, 19), 6, 18),
  ((2730, -360, 12, -13, 1), (14, 7), (15, 3), (16, 6), 16, 7),
  ((1056, -65, 1, -25, 5), (27, 3), (28, 4), (32, 5), -1, 1),
  ((4059, -260, 4, -12, 9), (26, 1), (27, 3), (32, 5), -1, 1)]
```

Uses: [`RatPU.F5`](#def-ratpu-f5), [`RatPU.Cert`](#def-ratpu-cert).

<a id="def-ratpu-l32p1"></a>
**`RatPU.L32p1`** (line 167). 

```lean
def RatPU.L32p1 : List RatPU.Cert :=
[((1026, -65, 1, -18, 6), (26, 1), (26, 2), (27, 3), -1, 1),
  ((15132, -998, 16, -1, 17), (26, 0), (27, 3), (28, 4), 32, 5),
  ((7956, -514, 8, -15, 15), (26, 0), (26, 1), (27, 3), 32, 5),
  ((1716, -118, 2, 1, 1), (26, 0), (27, 3), (28, 4), -1, 2),
  ((4920, -480, 12, -23, 1), (19, 11), (20, 15), (21, 11), 21, 12),
  ((78, -10, 2, -17, 1), (2, 11), (3, 11), (4, 7), 4, 10), ((5070, 7, 7, -325, 5), (0, 26), (5, 32), (-1, 0), -1, 3),
  ((16494, -611, 17, -1794, 72), (15, 13), (18, 14), (19, 11), 21, 12),
  ((408, -40, 2, -51, 3), (8, 9), (9, 10), (11, 7), 12, 8), ((294, -31, 1, -27, 3), (13, 4), (15, 3), (16, 3), 16, 6),
  ((3360, -520, 20, 1, 1), (12, 0), (13, 4), (14, 0), -1, 2),
  ((3738, -232, 4, -39, 1), (28, 21), (29, 17), (29, 22), 30, 18),
  ((2464, -59, 1, -160, 4), (27, 20), (28, 21), (31, 19), 32, 20),
  ((2814, -116, 2, -117, 3), (27, 20), (28, 21), (30, 18), 31, 19),
  ((3402, -177, 3, -80, 2), (28, 21), (29, 22), (30, 18), 31, 19),
  ((1002, -57, 1, -56, 4), (26, 7), (27, 8), (30, 6), 31, 7),
  ((1842, -116, 2, -45, 3), (27, 8), (28, 9), (30, 6), 31, 7),
  ((1650, -43, 1, -240, 12), (18, 10), (21, 11), (22, 9), 25, 10),
  ((1000, -34, 1, -120, 5), (14, 12), (15, 11), (15, 13), 19, 11),
  ((1470, -35, 1, -194, 8), (14, 12), (15, 13), (19, 11), 21, 12)]
```

Uses: [`RatPU.F5`](#def-ratpu-f5), [`RatPU.Cert`](#def-ratpu-cert).

<a id="def-ratpu-l32p2"></a>
**`RatPU.L32p2`** (line 180). 

```lean
def RatPU.L32p2 : List RatPU.Cert :=
[((1050, -39, 1, -104, 4), (18, 14), (21, 12), (21, 14), 22, 13),
  ((1812, -37, 1, -231, 9), (15, 13), (18, 14), (21, 12), 22, 13),
  ((4612, -23, 1, -600, 20), (7, 15), (12, 14), (12, 16), 16, 15),
  ((1216, -20, 1, -150, 5), (7, 15), (8, 14), (12, 14), 12, 16),
  ((564, -19, 1, -62, 2), (7, 15), (8, 14), (11, 17), 12, 16),
  ((466, -80, 4, -17, 1), (9, 10), (10, 6), (10, 11), 11, 7), ((390, -57, 3, -32, 2), (8, 9), (9, 10), (10, 6), 11, 7),
  ((6, 1, 1, -15, 3), (2, 4), (3, 2), (3, 3), -1, 0), ((246, -129, 23, -28, 2), (2, 4), (3, 3), (3, 11), 4, 7),
  ((80, -30, 6, -15, 1), (2, 4), (2, 11), (3, 11), 4, 7), ((512, -6, 1, -78, 3), (1, 13), (2, 14), (4, 12), 5, 13),
  ((414, -38, 2, -31, 1), (8, 14), (9, 13), (10, 18), 11, 17), ((394, -24, 2, -63, 3), (4, 10), (5, 9), (7, 12), 8, 11),
  ((640, -29, 1, -180, 18), (10, 5), (13, 4), (13, 6), 16, 6),
  ((39606, -103, 17, -3378, 72), (0, 23), (2, 22), (3, 25), 6, 24),
  ((2652, -8, 1, -230, 5), (2, 22), (6, 22), (6, 24), 7, 23),
  ((4278, -7, 1, -370, 8), (0, 23), (2, 22), (6, 24), 7, 23),
  ((1056, -25, 5, -65, 1), (3, 27), (4, 28), (5, 32), -1, 3),
  ((15132, -1, 17, -998, 16), (0, 26), (3, 27), (4, 28), 5, 32),
  ((1716, 1, 1, -118, 2), (0, 26), (3, 27), (4, 28), -1, 0)]
```

Uses: [`RatPU.F5`](#def-ratpu-f5), [`RatPU.Cert`](#def-ratpu-cert).

<a id="def-ratpu-l32p3"></a>
**`RatPU.L32p3`** (line 192). 

```lean
def RatPU.L32p3 : List RatPU.Cert :=
[((7350, -390, 6, -65, 1), (31, 27), (32, 26), (-1, 1), -1, 3),
  ((5676, -305, 5, -65, 1), (29, 28), (30, 27), (31, 27), -1, 3),
  ((2812, -53, 1, -184, 4), (24, 23), (25, 22), (28, 24), 29, 23),
  ((10374, -116, 2, -673, 13), (26, 26), (27, 25), (30, 27), 32, 26),
  ((2814, -59, 1, -153, 3), (27, 25), (29, 24), (30, 27), 32, 26),
  ((7168, -61, 1, -500, 10), (27, 25), (29, 24), (32, 24), 32, 26),
  ((19776, -65, 1, -1500, 30), (27, 25), (32, 24), (32, 26), -1, 1),
  ((1860, -43, 1, -106, 2), (19, 26), (20, 25), (23, 28), 24, 27),
  ((24150, 1, 1, -2016, 42), (0, 23), (0, 25), (6, 24), -1, 0),
  ((10350, -3, 1, -864, 18), (0, 23), (0, 25), (3, 25), 6, 24),
  ((1290, -96, 2, -103, 17), (21, 3), (23, 4), (24, 2), 27, 3),
  ((1170, -9, 1, -136, 4), (3, 16), (6, 16), (6, 18), 7, 17),
  ((2652, -7, 1, -309, 9), (0, 17), (3, 16), (6, 18), 7, 17),
  ((2844, -25, 1, -360, 12), (12, 14), (12, 16), (13, 14), 16, 15),
  ((300, -25, 1, -60, 6), (10, 5), (12, 6), (13, 4), 13, 6), ((744, -40, 4, -51, 1), (4, 27), (5, 28), (6, 24), 6, 27),
  ((3156, -159, 3, -92, 2), (25, 22), (26, 21), (27, 25), 28, 24),
  ((6744, -768, 24, -50, 1), (15, 26), (16, 20), (16, 30), 17, 26),
  ((1026, -18, 6, -65, 1), (1, 26), (2, 26), (3, 27), -1, 3),
  ((10140, -21, 21, -650, 10), (0, 26), (1, 26), (5, 32), -1, 3)]
```

Uses: [`RatPU.F5`](#def-ratpu-f5), [`RatPU.Cert`](#def-ratpu-cert).

<a id="def-ratpu-l32p4"></a>
**`RatPU.L32p4`** (line 207). 

```lean
def RatPU.L32p4 : List RatPU.Cert :=
[((4059, -12, 9, -260, 4), (1, 26), (3, 27), (5, 32), -1, 3),
  ((7956, -15, 15, -514, 8), (0, 26), (1, 26), (3, 27), 5, 32),
  ((192, -18, 3, -26, 1), (2, 14), (3, 11), (3, 15), 4, 12), ((84, -17, 1, -15, 3), (8, 1), (8, 4), (9, 4), 11, 3),
  ((4008, -51, 1, -232, 4), (24, 28), (27, 28), (27, 30), 28, 29),
  ((1620, -86, 2, -53, 1), (20, 25), (21, 24), (22, 29), 23, 28),
  ((12252, -100, 2, -757, 13), (22, 29), (24, 28), (27, 30), 28, 29),
  ((3762, -384, 12, -53, 1), (15, 26), (16, 30), (17, 26), 17, 27),
  ((11028, -642, 72, -815, 17), (3, 25), (4, 27), (5, 21), 6, 24),
  ((798, -87, 9, -49, 1), (4, 27), (5, 21), (5, 28), 6, 24),
  ((1570, -23, 1, -152, 4), (9, 19), (10, 18), (13, 20), 14, 19),
  ((1110, -69, 3, -76, 2), (10, 18), (11, 17), (12, 21), 13, 20),
  ((2450, -240, 6, -15, 1), (19, 7), (19, 8), (20, 5), 21, 8),
  ((395, -36, 1, -40, 5), (16, 3), (20, 3), (20, 5), 21, 4),
  ((9675, -960, 24, -20, 1), (19, 11), (20, 5), (20, 15), 21, 11),
  ((465, -34, 1, -92, 11), (13, 4), (16, 3), (20, 5), 21, 4),
  ((1510, -60, 2, -447, 45), (10, 5), (13, 4), (16, 6), 20, 5), ((72, -12, 1, -30, 5), (3, 3), (4, 2), (4, 4), 8, 4),
  ((60, -24, 4, -11, 1), (2, 4), (3, 3), (4, 4), 4, 7), ((340, -19, 1, -64, 4), (7, 8), (8, 9), (11, 7), 12, 8)]
```

Uses: [`RatPU.F5`](#def-ratpu-f5), [`RatPU.Cert`](#def-ratpu-cert).

<a id="def-ratpu-l32p5"></a>
**`RatPU.L32p5`** (line 220). 

```lean
def RatPU.L32p5 : List RatPU.Cert :=
[((322, -36, 2, -45, 3), (7, 8), (8, 9), (10, 6), 11, 7), ((224, -78, 16, -45, 3), (1, 6), (2, 4), (2, 11), 4, 7),
  ((-60, 5, 5, 2, 2), (0, 5), (3, 0), (-1, 0), -1, 2), ((-60, 5, 5, -3, 3), (0, 5), (3, 0), (3, 1), -1, 0),
  ((-60, -4, 8, -3, 3), (0, 5), (2, 4), (3, 0), 3, 1), ((7350, -65, 1, -390, 6), (26, 32), (27, 31), (-1, 1), -1, 3),
  ((5676, -65, 1, -305, 5), (27, 30), (27, 31), (28, 29), -1, 1),
  ((600, -40, 5, -46, 1), (3, 21), (3, 25), (4, 20), 5, 21), ((676, -66, 8, -47, 1), (3, 25), (4, 20), (4, 27), 5, 21),
  ((6006, -29, 1, -528, 12), (11, 22), (15, 21), (15, 23), 18, 22),
  ((1248, -96, 3, -44, 1), (15, 21), (15, 23), (16, 20), 17, 23),
  ((1704, -32, 1, -132, 3), (15, 21), (15, 23), (17, 23), 18, 22),
  ((374, -72, 4, -15, 1), (8, 9), (9, 5), (9, 10), 10, 6), ((248, -48, 4, -21, 1), (5, 9), (6, 8), (6, 13), 7, 12),
  ((9606, -29, 1, -672, 12), (11, 28), (14, 27), (14, 29), 18, 28),
  ((3414, -15, 1, -232, 4), (5, 29), (6, 30), (9, 28), 10, 29),
  ((4320, 1, 1, -295, 5), (4, 28), (5, 29), (5, 30), -1, 0),
  ((11490, 1, 1, -744, 12), (5, 30), (5, 32), (6, 31), -1, 0),
  ((4880, -27, 1, -336, 6), (11, 28), (13, 29), (14, 27), 14, 29),
  ((1842, -45, 3, -116, 2), (6, 30), (7, 31), (8, 27), 9, 28)]
```

Uses: [`RatPU.F5`](#def-ratpu-f5), [`RatPU.Cert`](#def-ratpu-cert).

<a id="def-ratpu-l32p6"></a>
**`RatPU.L32p6`** (line 232). 

```lean
def RatPU.L32p6 : List RatPU.Cert :=
[((3204, -49, 1, -177, 3), (22, 29), (24, 28), (25, 31), 27, 30),
  ((12744, -96, 2, -777, 13), (21, 30), (22, 29), (25, 31), 27, 30),
  ((4146, -47, 1, -240, 4), (21, 30), (22, 29), (22, 31), 25, 31),
  ((428, -21, 1, -72, 4), (8, 9), (9, 10), (12, 8), 12, 10),
  ((966, -120, 4, -17, 1), (14, 7), (14, 10), (15, 11), 16, 7), ((436, -13, 1, -80, 4), (4, 10), (5, 9), (8, 9), 8, 11),
  ((672, -104, 4, -3, 1), (12, 0), (12, 3), (13, 4), 14, 0),
  ((4077, -42, 1, -270, 5), (18, 27), (19, 26), (19, 28), 23, 28),
  ((1120, -59, 1, -64, 4), (27, 8), (28, 9), (31, 7), 31, 9), ((508, -11, 1, -88, 4), (3, 11), (4, 10), (4, 12), 7, 12),
  ((2250, -57, 1, -152, 4), (26, 19), (27, 18), (27, 20), 30, 18),
  ((4014, -240, 4, -41, 1), (29, 22), (30, 18), (30, 23), 31, 19),
  ((3780, -171, 3, -104, 2), (27, 25), (28, 24), (29, 24), 29, 28),
  ((2508, -192, 4, -29, 1), (23, 13), (23, 16), (24, 12), 25, 13),
  ((2220, -184, 4, -21, 1), (22, 9), (22, 12), (23, 8), 24, 9),
  ((1352, -18, 1, -160, 5), (6, 16), (7, 15), (7, 17), 11, 17),
  ((1580, -170, 5, -24, 1), (16, 10), (16, 14), (17, 9), 18, 10),
  ((716, -100, 5, -30, 1), (9, 13), (10, 12), (10, 18), 11, 13),
  ((2056, -43, 1, -160, 4), (19, 20), (20, 19), (20, 21), 23, 19),
  ((3416, -216, 4, -45, 1), (26, 21), (27, 20), (27, 25), 28, 21)]
```

Uses: [`RatPU.F5`](#def-ratpu-f5), [`RatPU.Cert`](#def-ratpu-cert).

<a id="def-ratpu-l32p7"></a>
**`RatPU.L32p7`** (line 246). 

```lean
def RatPU.L32p7 : List RatPU.Cert :=
[((5188, -576, 18, -49, 1), (15, 23), (15, 26), (16, 20), 17, 23),
  ((1812, -58, 1, -140, 5), (26, 14), (27, 13), (27, 15), 31, 13)]
```

Uses: [`RatPU.F5`](#def-ratpu-f5), [`RatPU.Cert`](#def-ratpu-cert).

<a id="def-ratpu-l32"></a>
**`RatPU.L32`** (line 250). 

```lean
def RatPU.L32 : List RatPU.Cert :=
RatPU.L32p0 ++ RatPU.L32p1 ++ RatPU.L32p2 ++ RatPU.L32p3 ++ RatPU.L32p4 ++ RatPU.L32p5 ++ RatPU.L32p6 ++ RatPU.L32p7
```

Uses: [`RatPU.L32p7`](#def-ratpu-l32p7), [`RatPU.L32p3`](#def-ratpu-l32p3), [`RatPU.L32p5`](#def-ratpu-l32p5), [`RatPU.Cert`](#def-ratpu-cert), [`RatPU.L32p4`](#def-ratpu-l32p4), [`RatPU.L32p6`](#def-ratpu-l32p6), [`RatPU.L32p1`](#def-ratpu-l32p1), [`RatPU.L32p0`](#def-ratpu-l32p0), [`RatPU.L32p2`](#def-ratpu-l32p2).

### File `Library/Restrict/Slack.lean`

<a id="def-pt4-gconv-fac"></a>
**`PT4.GConv.Fac`** (line 47). The facets of the polytope v (maximal proper faces).

```lean
def PT4.GConv.Fac : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦ { Z : Set V // PT4Fin.IsFacet v Z }
```

Uses: [`PT4Fin.IsFacet`](#def-pt4fin-isfacet).

<a id="def-pt4-gconv-graph"></a>
**`PT4.GConv.graph`** (line 149). The graph of the places that are not 0: vertex i and facet Z are joined when i is not on Z.

```lean
def PT4.GConv.graph : {V : Type} → {d : ℕ} → (v : V → Fin d → ℝ) → SimpleGraph (V ⊕ PT4.GConv.Fac v) :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  SimpleGraph.fromRel fun (a b : V ⊕ PT4.GConv.Fac v) ↦
    ∃ (i : V) (Z : PT4.GConv.Fac v), a = Sum.inl i ∧ b = Sum.inr Z ∧ i ∉ ↑Z
```

Uses: [`PT4Fin.IsFacet`](#def-pt4fin-isfacet), [`PT4.GConv.Fac`](#def-pt4-gconv-fac).

### File `UniquePolytopes/AsPrinted.lean`

<a id="def-uniquepolytopes-asprinted-ispolytope"></a>
**`UniquePolytopes.AsPrinted.IsPolytope`** (line 39). A `d`-polytope in `ℝ^d`: the convex hull of a finite set, of dimension `d`.

```lean
def UniquePolytopes.AsPrinted.IsPolytope : {d : ℕ} → Set (Fin d → ℝ) → Prop :=
fun {d : ℕ} (P : Set (Fin d → ℝ)) ↦ (∃ (s : Finset (Fin d → ℝ)), P = (convexHull ℝ) ↑s) ∧ affineSpan ℝ P = ⊤
```

<a id="def-uniquepolytopes-asprinted-vertices"></a>
**`UniquePolytopes.AsPrinted.Vertices`** (line 43). The vertices of `P`.

```lean
def UniquePolytopes.AsPrinted.Vertices : {d : ℕ} → Set (Fin d → ℝ) → Set (Fin d → ℝ) :=
fun {d : ℕ} (P : Set (Fin d → ℝ)) ↦ Set.extremePoints ℝ P
```

<a id="def-uniquepolytopes-asprinted-isface"></a>
**`UniquePolytopes.AsPrinted.IsFace`** (line 46). A face: the empty set, or the points of `P` at which a linear function is maximal
(the function `0` gives `P` itself).

```lean
def UniquePolytopes.AsPrinted.IsFace : {d : ℕ} → Set (Fin d → ℝ) → Set (Fin d → ℝ) → Prop :=
fun {d : ℕ} (P F : Set (Fin d → ℝ)) ↦
  F = ∅ ∨ ∃ (l : (Fin d → ℝ) →ₗ[ℝ] ℝ), F = {x : Fin d → ℝ | x ∈ P ∧ ∀ y ∈ P, l y ≤ l x}
```

<a id="def-uniquepolytopes-asprinted-facelattice"></a>
**`UniquePolytopes.AsPrinted.FaceLattice`** (line 51). The face lattice, ordered by inclusion.

```lean
@[reducible] def UniquePolytopes.AsPrinted.FaceLattice : {d : ℕ} → Set (Fin d → ℝ) → Type :=
fun {d : ℕ} (P : Set (Fin d → ℝ)) ↦ { F : Set (Fin d → ℝ) // UniquePolytopes.AsPrinted.IsFace P F }
```

Uses: [`UniquePolytopes.AsPrinted.IsFace`](#def-uniquepolytopes-asprinted-isface).

<a id="def-uniquepolytopes-asprinted-lift"></a>
**`UniquePolytopes.AsPrinted.lift`** (line 54). The vector `(1,x)` of `ℝ^(d+1)`.

```lean
def UniquePolytopes.AsPrinted.lift : {d : ℕ} → (Fin d → ℝ) → Fin (d + 1) → ℝ :=
fun {d : ℕ} (x : Fin d → ℝ) ↦ Fin.cons 1 x
```

<a id="def-uniquepolytopes-asprinted-projmap"></a>
**`UniquePolytopes.AsPrinted.projMap`** (line 57). The value at `x` of the map that the linear bijection `L` of `ℝ^(d+1)` induces.

```lean
def UniquePolytopes.AsPrinted.projMap : {d : ℕ} → ((Fin (d + 1) → ℝ) ≃ₗ[ℝ] Fin (d + 1) → ℝ) → (Fin d → ℝ) → Fin d → ℝ :=
fun {d : ℕ} (L : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] Fin (d + 1) → ℝ) (x : Fin d → ℝ) (i : Fin d) ↦
  L (UniquePolytopes.AsPrinted.lift x) i.succ / L (UniquePolytopes.AsPrinted.lift x) 0
```

Uses: [`UniquePolytopes.AsPrinted.lift`](#def-uniquepolytopes-asprinted-lift).

<a id="def-uniquepolytopes-asprinted-projectivelyunique"></a>
**`UniquePolytopes.AsPrinted.ProjectivelyUnique`** (line 61). Every isomorphism from the face lattice of `P` to that of a `d`-polytope `Q` is induced by a projective map
that is defined at all points of `P` and maps `P` onto `Q`.

```lean
def UniquePolytopes.AsPrinted.ProjectivelyUnique : {d : ℕ} → Set (Fin d → ℝ) → Prop :=
fun {d : ℕ} (P : Set (Fin d → ℝ)) ↦
  ∀ (Q : Set (Fin d → ℝ)),
    UniquePolytopes.AsPrinted.IsPolytope Q →
      ∀ (φ : UniquePolytopes.AsPrinted.FaceLattice P ≃o UniquePolytopes.AsPrinted.FaceLattice Q),
        ∃ (L : (Fin (d + 1) → ℝ) ≃ₗ[ℝ] Fin (d + 1) → ℝ),
          (∀ x ∈ P, L (UniquePolytopes.AsPrinted.lift x) 0 ≠ 0) ∧
            UniquePolytopes.AsPrinted.projMap L '' P = Q ∧
              ∀ (F : UniquePolytopes.AsPrinted.FaceLattice P), UniquePolytopes.AsPrinted.projMap L '' ↑F = ↑(φ F)
```

Uses: [`UniquePolytopes.AsPrinted.FaceLattice`](#def-uniquepolytopes-asprinted-facelattice), [`UniquePolytopes.AsPrinted.lift`](#def-uniquepolytopes-asprinted-lift), [`UniquePolytopes.AsPrinted.IsFace`](#def-uniquepolytopes-asprinted-isface), [`UniquePolytopes.AsPrinted.IsPolytope`](#def-uniquepolytopes-asprinted-ispolytope), [`UniquePolytopes.AsPrinted.projMap`](#def-uniquepolytopes-asprinted-projmap).

<a id="def-uniquepolytopes-asprinted-firstsentence"></a>
**`UniquePolytopes.AsPrinted.FirstSentence`** (line 69). Theorem 1.1, first sentence.

```lean
def UniquePolytopes.AsPrinted.FirstSentence : Prop :=
∀ (d N : ℕ),
  4 ≤ d →
    105 + (d - 4) ≤ N →
      ∃ (P : Set (Fin d → ℝ)),
        UniquePolytopes.AsPrinted.IsPolytope P ∧
          UniquePolytopes.AsPrinted.ProjectivelyUnique P ∧
            (UniquePolytopes.AsPrinted.Vertices P).ncard = N ∧
              ∀ v ∈ UniquePolytopes.AsPrinted.Vertices P, ∀ (i : Fin d), ∃ (q : ℚ), v i = ↑q
```

Uses: [`UniquePolytopes.AsPrinted.ProjectivelyUnique`](#def-uniquepolytopes-asprinted-projectivelyunique), [`UniquePolytopes.AsPrinted.IsPolytope`](#def-uniquepolytopes-asprinted-ispolytope), [`UniquePolytopes.AsPrinted.Vertices`](#def-uniquepolytopes-asprinted-vertices).

<a id="def-uniquepolytopes-asprinted-secondsentence"></a>
**`UniquePolytopes.AsPrinted.SecondSentence`** (line 75). Theorem 1.1, second sentence: infinitely many types, as a sequence of polytopes of pairwise different types.

```lean
def UniquePolytopes.AsPrinted.SecondSentence : Prop :=
∀ (d : ℕ),
  4 ≤ d →
    ∃ (P : ℕ → Set (Fin d → ℝ)),
      (∀ (k : ℕ), UniquePolytopes.AsPrinted.IsPolytope (P k) ∧ UniquePolytopes.AsPrinted.ProjectivelyUnique (P k)) ∧
        ∀ (j k : ℕ),
          j ≠ k → IsEmpty (UniquePolytopes.AsPrinted.FaceLattice (P j) ≃o UniquePolytopes.AsPrinted.FaceLattice (P k))
```

Uses: [`UniquePolytopes.AsPrinted.FaceLattice`](#def-uniquepolytopes-asprinted-facelattice), [`UniquePolytopes.AsPrinted.IsFace`](#def-uniquepolytopes-asprinted-isface), [`UniquePolytopes.AsPrinted.ProjectivelyUnique`](#def-uniquepolytopes-asprinted-projectivelyunique), [`UniquePolytopes.AsPrinted.IsPolytope`](#def-uniquepolytopes-asprinted-ispolytope).

<a id="def-uniquepolytopes-asprinted-section14-fn-capital"></a>
**`UniquePolytopes.AsPrinted.Section14.Fn`** (line 228). The space `𝓕`: `F` is the function `F 0 + F 1 x + F 2 x² + F 3 z + F 4 z²`.

```lean
@[reducible] def UniquePolytopes.AsPrinted.Section14.Fn : Type :=
Fin 5 → ℝ
```

<a id="def-uniquepolytopes-asprinted-section14-ev"></a>
**`UniquePolytopes.AsPrinted.Section14.ev`** (line 230). 

```lean
def UniquePolytopes.AsPrinted.Section14.ev : UniquePolytopes.AsPrinted.Section14.Fn → ℝ → ℝ → ℝ :=
fun (F : UniquePolytopes.AsPrinted.Section14.Fn) (x z : ℝ) ↦ F 0 + F 1 * x + F 2 * x ^ 2 + F 3 * z + F 4 * z ^ 2
```

Uses: [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital).

<a id="def-uniquepolytopes-asprinted-section14-rhom"></a>
**`UniquePolytopes.AsPrinted.Section14.rhoM`** (line 231). the end forms (14.1), as differences of `F` across the ends of the grid

```lean
def UniquePolytopes.AsPrinted.Section14.rhoM : UniquePolytopes.AsPrinted.Section14.Fn → ℝ :=
fun (F : UniquePolytopes.AsPrinted.Section14.Fn) ↦
  UniquePolytopes.AsPrinted.Section14.ev F (-1) 0 - UniquePolytopes.AsPrinted.Section14.ev F 0 0
```

Uses: [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.ev`](#def-uniquepolytopes-asprinted-section14-ev).

<a id="def-uniquepolytopes-asprinted-section14-rhop"></a>
**`UniquePolytopes.AsPrinted.Section14.rhoP`** (line 233). 

```lean
def UniquePolytopes.AsPrinted.Section14.rhoP : ℤ → UniquePolytopes.AsPrinted.Section14.Fn → ℝ :=
fun (m : ℤ) (F : UniquePolytopes.AsPrinted.Section14.Fn) ↦
  UniquePolytopes.AsPrinted.Section14.ev F (↑m + 1) 0 - UniquePolytopes.AsPrinted.Section14.ev F (↑m) 0
```

Uses: [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.ev`](#def-uniquepolytopes-asprinted-section14-ev).

<a id="def-uniquepolytopes-asprinted-section14-sigm"></a>
**`UniquePolytopes.AsPrinted.Section14.sigM`** (line 234). 

```lean
def UniquePolytopes.AsPrinted.Section14.sigM : UniquePolytopes.AsPrinted.Section14.Fn → ℝ :=
fun (F : UniquePolytopes.AsPrinted.Section14.Fn) ↦
  UniquePolytopes.AsPrinted.Section14.ev F 0 (-1) - UniquePolytopes.AsPrinted.Section14.ev F 0 0
```

Uses: [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.ev`](#def-uniquepolytopes-asprinted-section14-ev).

<a id="def-uniquepolytopes-asprinted-section14-sigp"></a>
**`UniquePolytopes.AsPrinted.Section14.sigP`** (line 235). 

```lean
def UniquePolytopes.AsPrinted.Section14.sigP : ℤ → UniquePolytopes.AsPrinted.Section14.Fn → ℝ :=
fun (n : ℤ) (F : UniquePolytopes.AsPrinted.Section14.Fn) ↦
  UniquePolytopes.AsPrinted.Section14.ev F 0 (↑n + 1) - UniquePolytopes.AsPrinted.Section14.ev F 0 ↑n
```

Uses: [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.ev`](#def-uniquepolytopes-asprinted-section14-ev).

<a id="def-uniquepolytopes-asprinted-section14-r"></a>
**`UniquePolytopes.AsPrinted.Section14.r`** (line 237). 

```lean
def UniquePolytopes.AsPrinted.Section14.r : ℤ → ℤ :=
fun (t : ℤ) ↦ if Odd t then 1 else 2
```

<a id="def-uniquepolytopes-asprinted-section14-r-capital"></a>
**`UniquePolytopes.AsPrinted.Section14.R`** (line 238). 

```lean
def UniquePolytopes.AsPrinted.Section14.R : ℤ → ℤ :=
fun (t : ℤ) ↦ UniquePolytopes.AsPrinted.Section14.r t + 2
```

Uses: [`UniquePolytopes.AsPrinted.Section14.r`](#def-uniquepolytopes-asprinted-section14-r).

<a id="def-uniquepolytopes-asprinted-section14-dl"></a>
**`UniquePolytopes.AsPrinted.Section14.Dl`** (line 239). 

```lean
def UniquePolytopes.AsPrinted.Section14.Dl : ℤ → ℤ :=
fun (t : ℤ) ↦ UniquePolytopes.AsPrinted.Section14.R t ^ 2 - UniquePolytopes.AsPrinted.Section14.r t ^ 2
```

Uses: [`UniquePolytopes.AsPrinted.Section14.R`](#def-uniquepolytopes-asprinted-section14-r-capital), [`UniquePolytopes.AsPrinted.Section14.r`](#def-uniquepolytopes-asprinted-section14-r).

<a id="def-uniquepolytopes-asprinted-section14-w"></a>
**`UniquePolytopes.AsPrinted.Section14.w`** (line 240). (14.4)

```lean
def UniquePolytopes.AsPrinted.Section14.w : ℤ × ℤ → ℝ → ℝ → ℝ :=
fun (c : ℤ × ℤ) (x z : ℝ) ↦
  ↑(UniquePolytopes.AsPrinted.Section14.Dl c.2) *
        ((2 * x - ↑c.1) ^ 2 - ↑(UniquePolytopes.AsPrinted.Section14.r c.1) ^ 2) +
      ↑(UniquePolytopes.AsPrinted.Section14.Dl c.1) *
        ((2 * z - ↑c.2) ^ 2 - ↑(UniquePolytopes.AsPrinted.Section14.r c.2) ^ 2) -
    ↑(UniquePolytopes.AsPrinted.Section14.Dl c.1) * ↑(UniquePolytopes.AsPrinted.Section14.Dl c.2)
```

Uses: [`UniquePolytopes.AsPrinted.Section14.r`](#def-uniquepolytopes-asprinted-section14-r), [`UniquePolytopes.AsPrinted.Section14.Dl`](#def-uniquepolytopes-asprinted-section14-dl).

<a id="def-uniquepolytopes-asprinted-section14-q"></a>
**`UniquePolytopes.AsPrinted.Section14.q`** (line 243). Table 14.1: the functions `w₁, …, w₅`

```lean
def UniquePolytopes.AsPrinted.Section14.q : ℤ → ℤ → ℤ → ℤ → ℤ → ℝ → ℝ → ℝ :=
fun (a b A B L : ℤ) (x z : ℝ) ↦ ↑A * (2 * x - ↑a) ^ 2 + ↑B * (2 * z - ↑b) ^ 2 - ↑L
```

<a id="def-uniquepolytopes-asprinted-section14-ws"></a>
**`UniquePolytopes.AsPrinted.Section14.ws`** (line 245). 

```lean
def UniquePolytopes.AsPrinted.Section14.ws : ℤ → ℤ → Fin 5 → ℝ → ℝ → ℝ :=
fun (m n : ℤ) ↦
  ![UniquePolytopes.AsPrinted.Section14.q 1 (-1) 5 1 126,
    UniquePolytopes.AsPrinted.Section14.q (2 * m - 2) (-1) 5 4 504,
    UniquePolytopes.AsPrinted.Section14.q (-1) 17 1 5 126,
    UniquePolytopes.AsPrinted.Section14.q (-1) (2 * n - 2) 4 5 504,
    UniquePolytopes.AsPrinted.Section14.q (2 * m + 1) (2 * n + 1) 1 1 130]
```

Uses: [`UniquePolytopes.AsPrinted.Section14.q`](#def-uniquepolytopes-asprinted-section14-q).

<a id="def-uniquepolytopes-asprinted-section14-contacts"></a>
**`UniquePolytopes.AsPrinted.Section14.contacts`** (line 247). Table 14.1: the contacts

```lean
def UniquePolytopes.AsPrinted.Section14.contacts : ℤ → ℤ → Fin 5 → Fin 4 → ℤ × ℤ :=
fun (m n : ℤ) ↦
  ![![(0, 5), (1, 5), (2, 4), (3, 0)], ![(m, 5), (m - 2, 5), (m - 4, 4), (m - 6, 0)],
    ![(5, 8), (5, 9), (4, 10), (0, 11)], ![(5, n), (5, n - 2), (4, n - 4), (0, n - 6)],
    ![(m - 1, n - 5), (m - 3, n - 4), (m - 4, n - 3), (m - 5, n - 1)]]
```

<a id="def-uniquepolytopes-asprinted-section14-iscentre"></a>
**`UniquePolytopes.AsPrinted.Section14.IsCentre`** (line 251). 

```lean
def UniquePolytopes.AsPrinted.Section14.IsCentre : ℤ → ℤ → ℤ × ℤ → Prop :=
fun (m n : ℤ) (c : ℤ × ℤ) ↦ 3 ≤ c.1 ∧ c.1 ≤ 2 * m - 3 ∧ 3 ≤ c.2 ∧ c.2 ≤ 2 * n - 3
```

<a id="def-uniquepolytopes-asprinted-section14-s"></a>
**`UniquePolytopes.AsPrinted.Section14.S`** (line 252). the set `S(𝓚)`

```lean
def UniquePolytopes.AsPrinted.Section14.S : ℤ → ℤ → Finset (ℤ × ℤ) → Set (ℤ × ℤ) :=
fun (m n : ℤ) (K : Finset (ℤ × ℤ)) ↦
  {s : ℤ × ℤ |
    (0 ≤ s.1 ∧ s.1 ≤ m ∧ 0 ≤ s.2 ∧ s.2 ≤ n) ∧
      (∀ c ∈ K, 0 ≤ UniquePolytopes.AsPrinted.Section14.w c ↑s.1 ↑s.2) ∧
        ∀ (i : Fin 5), 0 ≤ UniquePolytopes.AsPrinted.Section14.ws m n i ↑s.1 ↑s.2}
```

Uses: [`UniquePolytopes.AsPrinted.Section14.w`](#def-uniquepolytopes-asprinted-section14-w), [`UniquePolytopes.AsPrinted.Section14.ws`](#def-uniquepolytopes-asprinted-section14-ws).

<a id="def-uniquepolytopes-asprinted-section14-threecorners"></a>
**`UniquePolytopes.AsPrinted.Section14.ThreeCorners`** (line 255). the four corners `(|2x-a|, |2z-b|) = (u, v)`; at least three of them are in `T`, that is, all but at most one

```lean
def UniquePolytopes.AsPrinted.Section14.ThreeCorners : Set (ℤ × ℤ) → ℤ × ℤ → ℤ → ℤ → Prop :=
fun (T : Set (ℤ × ℤ)) (c : ℤ × ℤ) (u v : ℤ) ↦
  ∃ (s₀ : ℤ × ℤ), ∀ (s : ℤ × ℤ), |2 * s.1 - c.1| = u → |2 * s.2 - c.2| = v → s ≠ s₀ → s ∈ T
```

<a id="def-uniquepolytopes-asprinted-section14-admissible"></a>
**`UniquePolytopes.AsPrinted.Section14.Admissible`** (line 258). Definition 14.1

```lean
structure UniquePolytopes.AsPrinted.Section14.Admissible (m n : ℤ) (K : Finset (ℤ × ℤ)) : Prop
number of parameters: 3
fields:
  UniquePolytopes.AsPrinted.Section14.Admissible.hm : 11 ≤ m
  UniquePolytopes.AsPrinted.Section14.Admissible.hn : 11 ≤ n
  UniquePolytopes.AsPrinted.Section14.Admissible.centres : ∀ c ∈ K, UniquePolytopes.AsPrinted.Section14.IsCentre m n c
  UniquePolytopes.AsPrinted.Section14.Admissible.S1a : ∀ (a : ℤ), 3 ≤ a → a ≤ 2 * m - 3 → ∃ (b : ℤ), (a, b) ∈ K
  UniquePolytopes.AsPrinted.Section14.Admissible.S1b : ∀ (b : ℤ), 3 ≤ b → b ≤ 2 * n - 3 → ∃ (a : ℤ), (a, b) ∈ K
  UniquePolytopes.AsPrinted.Section14.Admissible.S2 : ∀ c ∈ K,
      UniquePolytopes.AsPrinted.Section14.ThreeCorners (UniquePolytopes.AsPrinted.Section14.S m n K) c
          (UniquePolytopes.AsPrinted.Section14.r c.1) (UniquePolytopes.AsPrinted.Section14.R c.2) ∧
        UniquePolytopes.AsPrinted.Section14.ThreeCorners (UniquePolytopes.AsPrinted.Section14.S m n K) c
          (UniquePolytopes.AsPrinted.Section14.R c.1) (UniquePolytopes.AsPrinted.Section14.r c.2)
  UniquePolytopes.AsPrinted.Section14.Admissible.S3 : ∀ (i : Fin 5) (j : Fin 4),
      UniquePolytopes.AsPrinted.Section14.contacts m n i j ∈ UniquePolytopes.AsPrinted.Section14.S m n K
constructor:
  UniquePolytopes.AsPrinted.Section14.Admissible.mk {m n : ℤ} {K : Finset (ℤ × ℤ)} (hm : 11 ≤ m) (hn : 11 ≤ n)
    (centres : ∀ c ∈ K, UniquePolytopes.AsPrinted.Section14.IsCentre m n c)
    (S1a : ∀ (a : ℤ), 3 ≤ a → a ≤ 2 * m - 3 → ∃ (b : ℤ), (a, b) ∈ K)
    (S1b : ∀ (b : ℤ), 3 ≤ b → b ≤ 2 * n - 3 → ∃ (a : ℤ), (a, b) ∈ K)
    (S2 :
      ∀ c ∈ K,
        UniquePolytopes.AsPrinted.Section14.ThreeCorners (UniquePolytopes.AsPrinted.Section14.S m n K) c
            (UniquePolytopes.AsPrinted.Section14.r c.1) (UniquePolytopes.AsPrinted.Section14.R c.2) ∧
          UniquePolytopes.AsPrinted.Section14.ThreeCorners (UniquePolytopes.AsPrinted.Section14.S m n K) c
            (UniquePolytopes.AsPrinted.Section14.R c.1) (UniquePolytopes.AsPrinted.Section14.r c.2))
    (S3 :
      ∀ (i : Fin 5) (j : Fin 4),
        UniquePolytopes.AsPrinted.Section14.contacts m n i j ∈ UniquePolytopes.AsPrinted.Section14.S m n K) :
    UniquePolytopes.AsPrinted.Section14.Admissible m n K
```

Uses: [`UniquePolytopes.AsPrinted.Section14.R`](#def-uniquepolytopes-asprinted-section14-r-capital), [`UniquePolytopes.AsPrinted.Section14.ThreeCorners`](#def-uniquepolytopes-asprinted-section14-threecorners), [`UniquePolytopes.AsPrinted.Section14.contacts`](#def-uniquepolytopes-asprinted-section14-contacts), [`UniquePolytopes.AsPrinted.Section14.S`](#def-uniquepolytopes-asprinted-section14-s), [`UniquePolytopes.AsPrinted.Section14.r`](#def-uniquepolytopes-asprinted-section14-r), [`UniquePolytopes.AsPrinted.Section14.IsCentre`](#def-uniquepolytopes-asprinted-section14-iscentre).

<a id="def-uniquepolytopes-asprinted-section14-basic"></a>
**`UniquePolytopes.AsPrinted.Section14.basic`** (line 267). the basic functions of `𝓚`

```lean
def UniquePolytopes.AsPrinted.Section14.basic : ℤ → ℤ → Finset (ℤ × ℤ) → Set UniquePolytopes.AsPrinted.Section14.Fn :=
fun (m n : ℤ) (K : Finset (ℤ × ℤ)) ↦
  {F : UniquePolytopes.AsPrinted.Section14.Fn |
    (∀ (x z : ℝ), UniquePolytopes.AsPrinted.Section14.ev F x z = 1) ∨
      (∃ (s : ℤ),
          -1 ≤ s ∧ s ≤ m ∧ ∀ (x z : ℝ), UniquePolytopes.AsPrinted.Section14.ev F x z = (x - ↑s) * (x - ↑s - 1)) ∨
        (∃ (s : ℤ),
            -1 ≤ s ∧ s ≤ n ∧ ∀ (x z : ℝ), UniquePolytopes.AsPrinted.Section14.ev F x z = (z - ↑s) * (z - ↑s - 1)) ∨
          (∃ c ∈ K,
              ∀ (x z : ℝ), UniquePolytopes.AsPrinted.Section14.ev F x z = UniquePolytopes.AsPrinted.Section14.w c x z) ∨
            ∃ (i : Fin 5),
              ∀ (x z : ℝ),
                UniquePolytopes.AsPrinted.Section14.ev F x z = UniquePolytopes.AsPrinted.Section14.ws m n i x z}
```

Uses: [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.ev`](#def-uniquepolytopes-asprinted-section14-ev), [`UniquePolytopes.AsPrinted.Section14.w`](#def-uniquepolytopes-asprinted-section14-w), [`UniquePolytopes.AsPrinted.Section14.ws`](#def-uniquepolytopes-asprinted-section14-ws).

<a id="def-uniquepolytopes-asprinted-section14-e"></a>
**`UniquePolytopes.AsPrinted.Section14.E`** (line 272). the set `E(𝓚)` of linear forms, as functions on `𝓕`

```lean
def UniquePolytopes.AsPrinted.Section14.E : ℤ → ℤ → Finset (ℤ × ℤ) → Set (UniquePolytopes.AsPrinted.Section14.Fn → ℝ) :=
fun (m n : ℤ) (K : Finset (ℤ × ℤ)) ↦
  {e : UniquePolytopes.AsPrinted.Section14.Fn → ℝ |
    (∃ s ∈ UniquePolytopes.AsPrinted.Section14.S m n K,
        e = fun (F : UniquePolytopes.AsPrinted.Section14.Fn) ↦ UniquePolytopes.AsPrinted.Section14.ev F ↑s.1 ↑s.2) ∨
      e = UniquePolytopes.AsPrinted.Section14.rhoM ∨
        e = UniquePolytopes.AsPrinted.Section14.rhoP m ∨
          e = UniquePolytopes.AsPrinted.Section14.sigM ∨ e = UniquePolytopes.AsPrinted.Section14.sigP n}
```

Uses: [`UniquePolytopes.AsPrinted.Section14.sigP`](#def-uniquepolytopes-asprinted-section14-sigp), [`UniquePolytopes.AsPrinted.Section14.rhoP`](#def-uniquepolytopes-asprinted-section14-rhop), [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.ev`](#def-uniquepolytopes-asprinted-section14-ev), [`UniquePolytopes.AsPrinted.Section14.sigM`](#def-uniquepolytopes-asprinted-section14-sigm), [`UniquePolytopes.AsPrinted.Section14.S`](#def-uniquepolytopes-asprinted-section14-s), [`UniquePolytopes.AsPrinted.Section14.rhoM`](#def-uniquepolytopes-asprinted-section14-rhom).

<a id="def-uniquepolytopes-asprinted-section14-extreme"></a>
**`UniquePolytopes.AsPrinted.Section14.Extreme`** (line 275). 

```lean
def UniquePolytopes.AsPrinted.Section14.Extreme : ℤ →
  ℤ → Finset (ℤ × ℤ) → UniquePolytopes.AsPrinted.Section14.Fn → Prop :=
fun (m n : ℤ) (K : Finset (ℤ × ℤ)) (F : UniquePolytopes.AsPrinted.Section14.Fn) ↦
  F ≠ 0 ∧
    (∀ e ∈ UniquePolytopes.AsPrinted.Section14.E m n K, 0 ≤ e F) ∧
      ∀ (G : UniquePolytopes.AsPrinted.Section14.Fn),
        (∀ e ∈ UniquePolytopes.AsPrinted.Section14.E m n K, e F = 0 → e G = 0) ↔ ∃ (c : ℝ), G = c • F
```

Uses: [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.E`](#def-uniquepolytopes-asprinted-section14-e).

<a id="def-uniquepolytopes-asprinted-section14-proportional"></a>
**`UniquePolytopes.AsPrinted.Section14.Proportional`** (line 277). 

```lean
def UniquePolytopes.AsPrinted.Section14.Proportional : UniquePolytopes.AsPrinted.Section14.Fn →
  UniquePolytopes.AsPrinted.Section14.Fn → Prop :=
fun (F G : UniquePolytopes.AsPrinted.Section14.Fn) ↦ ∃ (c : ℝ), c ≠ 0 ∧ G = c • F
```

Uses: [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital).

<a id="def-uniquepolytopes-asprinted-section14-notwoproportional"></a>
**`UniquePolytopes.AsPrinted.Section14.NoTwoProportional`** (line 278). 

```lean
def UniquePolytopes.AsPrinted.Section14.NoTwoProportional : Set UniquePolytopes.AsPrinted.Section14.Fn → Prop :=
fun (A : Set UniquePolytopes.AsPrinted.Section14.Fn) ↦
  ∀ F ∈ A, ∀ G ∈ A, F ≠ G → ¬UniquePolytopes.AsPrinted.Section14.Proportional F G
```

Uses: [`UniquePolytopes.AsPrinted.Section14.Proportional`](#def-uniquepolytopes-asprinted-section14-proportional), [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital).

<a id="def-uniquepolytopes-asprinted-section14-count"></a>
**`UniquePolytopes.AsPrinted.Section14.Count`** (line 280). the count after Definition 14.1

```lean
def UniquePolytopes.AsPrinted.Section14.Count : Prop :=
∀ (m n : ℤ) (K : Finset (ℤ × ℤ)),
  UniquePolytopes.AsPrinted.Section14.Admissible m n K →
    ↑(UniquePolytopes.AsPrinted.Section14.basic m n K).ncard = m + n + 10 + ↑K.card
```

Uses: [`UniquePolytopes.AsPrinted.Section14.Admissible`](#def-uniquepolytopes-asprinted-section14-admissible), [`UniquePolytopes.AsPrinted.Section14.basic`](#def-uniquepolytopes-asprinted-section14-basic), [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital).

<a id="def-uniquepolytopes-asprinted-section14-lemma-14-2"></a>
**`UniquePolytopes.AsPrinted.Section14.Lemma_14_2`** (line 282). Lemma 14.2

```lean
def UniquePolytopes.AsPrinted.Section14.Lemma_14_2 : Prop :=
∀ (m n : ℤ) (K : Finset (ℤ × ℤ)),
  UniquePolytopes.AsPrinted.Section14.Admissible m n K →
    (∀ F ∈ UniquePolytopes.AsPrinted.Section14.basic m n K, UniquePolytopes.AsPrinted.Section14.Extreme m n K F) ∧
      UniquePolytopes.AsPrinted.Section14.NoTwoProportional (UniquePolytopes.AsPrinted.Section14.basic m n K)
```

Uses: [`UniquePolytopes.AsPrinted.Section14.Admissible`](#def-uniquepolytopes-asprinted-section14-admissible), [`UniquePolytopes.AsPrinted.Section14.basic`](#def-uniquepolytopes-asprinted-section14-basic), [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.NoTwoProportional`](#def-uniquepolytopes-asprinted-section14-notwoproportional), [`UniquePolytopes.AsPrinted.Section14.Extreme`](#def-uniquepolytopes-asprinted-section14-extreme).

<a id="def-uniquepolytopes-asprinted-section14-theorem-14-3"></a>
**`UniquePolytopes.AsPrinted.Section14.Theorem_14_3`** (line 285). Theorem 14.3

```lean
def UniquePolytopes.AsPrinted.Section14.Theorem_14_3 : Prop :=
∀ (m n : ℤ) (K : Finset (ℤ × ℤ)),
  UniquePolytopes.AsPrinted.Section14.Admissible m n K →
    ∀ (G : Finset UniquePolytopes.AsPrinted.Section14.Fn),
      (∀ F ∈ G, ∀ (i : Fin 5), ∃ (t : ℚ), F i = ↑t) →
        UniquePolytopes.AsPrinted.Section14.basic m n K ⊆ ↑G →
          (∀ F ∈ G, UniquePolytopes.AsPrinted.Section14.Extreme m n K F) →
            UniquePolytopes.AsPrinted.Section14.NoTwoProportional ↑G →
              ∃ (e : UniquePolytopes.AsPrinted.Section14.Fn ≃ₗ[ℝ] Fin 5 → ℝ) (P : Set (Fin 4 → ℝ)),
                UniquePolytopes.AsPrinted.IsPolytope P ∧
                  UniquePolytopes.AsPrinted.ProjectivelyUnique P ∧
                    (UniquePolytopes.AsPrinted.Vertices P).ncard = G.card ∧
                      (∀ v ∈ UniquePolytopes.AsPrinted.Vertices P, ∀ (i : Fin 4), ∃ (t : ℚ), v i = ↑t) ∧
                        ∃ (p : UniquePolytopes.AsPrinted.Section14.Fn → Fin 4 → ℝ),
                          Set.BijOn p (↑G) (UniquePolytopes.AsPrinted.Vertices P) ∧
                            ∀ F ∈ G, ∃ (c : ℝ), 0 < c ∧ e F = c • UniquePolytopes.AsPrinted.lift (p F)
```

Uses: [`UniquePolytopes.AsPrinted.Section14.Admissible`](#def-uniquepolytopes-asprinted-section14-admissible), [`UniquePolytopes.AsPrinted.lift`](#def-uniquepolytopes-asprinted-lift), [`UniquePolytopes.AsPrinted.Section14.basic`](#def-uniquepolytopes-asprinted-section14-basic), [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.ProjectivelyUnique`](#def-uniquepolytopes-asprinted-projectivelyunique), [`UniquePolytopes.AsPrinted.Section14.NoTwoProportional`](#def-uniquepolytopes-asprinted-section14-notwoproportional), [`UniquePolytopes.AsPrinted.IsPolytope`](#def-uniquepolytopes-asprinted-ispolytope), [`UniquePolytopes.AsPrinted.Vertices`](#def-uniquepolytopes-asprinted-vertices), [`UniquePolytopes.AsPrinted.Section14.Extreme`](#def-uniquepolytopes-asprinted-section14-extreme).

<a id="def-uniquepolytopes-asprinted-section14-lemma-14-4"></a>
**`UniquePolytopes.AsPrinted.Section14.Lemma_14_4`** (line 291). Lemma 14.4

```lean
def UniquePolytopes.AsPrinted.Section14.Lemma_14_4 : Prop :=
∀ (m n : ℤ) (F : UniquePolytopes.AsPrinted.Section14.Fn),
  have v := fun (i : Fin 5) (j : Fin 4) ↦
    UniquePolytopes.AsPrinted.Section14.ev F ↑(UniquePolytopes.AsPrinted.Section14.contacts m n i j).1
      ↑(UniquePolytopes.AsPrinted.Section14.contacts m n i j).2;
  2 * UniquePolytopes.AsPrinted.Section14.sigM F = -v 0 0 + 3 * v 0 1 - 3 * v 0 2 + v 0 3 ∧
    2 * UniquePolytopes.AsPrinted.Section14.rhoM F = -v 2 0 + 3 * v 2 1 - 3 * v 2 2 + v 2 3 ∧
      2 * UniquePolytopes.AsPrinted.Section14.rhoP m F = 3 * v 4 0 - 8 * v 4 1 + 6 * v 4 2 - v 4 3 ∧
        2 * UniquePolytopes.AsPrinted.Section14.sigP n F = -v 4 0 + 6 * v 4 1 - 8 * v 4 2 + 3 * v 4 3
```

Uses: [`UniquePolytopes.AsPrinted.Section14.sigP`](#def-uniquepolytopes-asprinted-section14-sigp), [`UniquePolytopes.AsPrinted.Section14.rhoP`](#def-uniquepolytopes-asprinted-section14-rhop), [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.ev`](#def-uniquepolytopes-asprinted-section14-ev), [`UniquePolytopes.AsPrinted.Section14.contacts`](#def-uniquepolytopes-asprinted-section14-contacts), [`UniquePolytopes.AsPrinted.Section14.sigM`](#def-uniquepolytopes-asprinted-section14-sigm), [`UniquePolytopes.AsPrinted.Section14.rhoM`](#def-uniquepolytopes-asprinted-section14-rhom).

<a id="def-uniquepolytopes-asprinted-section14-row25"></a>
**`UniquePolytopes.AsPrinted.Section14.row25`** (line 297). 

A long table of integers; see line 297 of the file.

<a id="def-uniquepolytopes-asprinted-section14-row32"></a>
**`UniquePolytopes.AsPrinted.Section14.row32`** (line 298). 

A long table of integers; see line 298 of the file.

<a id="def-uniquepolytopes-asprinted-section14-row58"></a>
**`UniquePolytopes.AsPrinted.Section14.row58`** (line 299). 

A long table of integers; see line 299 of the file.

<a id="def-uniquepolytopes-asprinted-section14-add25p0"></a>
**`UniquePolytopes.AsPrinted.Section14.add25p0`** (line 300). 

A long table of integers; see line 300 of the file.

<a id="def-uniquepolytopes-asprinted-section14-add25p1"></a>
**`UniquePolytopes.AsPrinted.Section14.add25p1`** (line 321). 

A long table of integers; see line 321 of the file.

<a id="def-uniquepolytopes-asprinted-section14-add25p2"></a>
**`UniquePolytopes.AsPrinted.Section14.add25p2`** (line 342). 

A long table of integers; see line 342 of the file.

<a id="def-uniquepolytopes-asprinted-section14-add25p3"></a>
**`UniquePolytopes.AsPrinted.Section14.add25p3`** (line 363). 

A long table of integers; see line 363 of the file.

<a id="def-uniquepolytopes-asprinted-section14-add25p4"></a>
**`UniquePolytopes.AsPrinted.Section14.add25p4`** (line 384). 

A long table of integers; see line 384 of the file.

<a id="def-uniquepolytopes-asprinted-section14-add25p5"></a>
**`UniquePolytopes.AsPrinted.Section14.add25p5`** (line 405). 

A long table of integers; see line 405 of the file.

<a id="def-uniquepolytopes-asprinted-section14-add25"></a>
**`UniquePolytopes.AsPrinted.Section14.add25`** (line 425). 

```lean
def UniquePolytopes.AsPrinted.Section14.add25 : List (ℤ × ℤ × ℤ × ℤ × ℤ) :=
UniquePolytopes.AsPrinted.Section14.add25p0 ++ UniquePolytopes.AsPrinted.Section14.add25p1 ++
        UniquePolytopes.AsPrinted.Section14.add25p2 ++
      UniquePolytopes.AsPrinted.Section14.add25p3 ++
    UniquePolytopes.AsPrinted.Section14.add25p4 ++
  UniquePolytopes.AsPrinted.Section14.add25p5
```

Uses: [`UniquePolytopes.AsPrinted.Section14.add25p4`](#def-uniquepolytopes-asprinted-section14-add25p4), [`UniquePolytopes.AsPrinted.Section14.add25p2`](#def-uniquepolytopes-asprinted-section14-add25p2), [`UniquePolytopes.AsPrinted.Section14.add25p0`](#def-uniquepolytopes-asprinted-section14-add25p0), [`UniquePolytopes.AsPrinted.Section14.add25p3`](#def-uniquepolytopes-asprinted-section14-add25p3), [`UniquePolytopes.AsPrinted.Section14.add25p5`](#def-uniquepolytopes-asprinted-section14-add25p5), [`UniquePolytopes.AsPrinted.Section14.add25p1`](#def-uniquepolytopes-asprinted-section14-add25p1).

<a id="def-uniquepolytopes-asprinted-section14-add32p0"></a>
**`UniquePolytopes.AsPrinted.Section14.add32p0`** (line 426). 

A long table of integers; see line 426 of the file.

<a id="def-uniquepolytopes-asprinted-section14-add32p1"></a>
**`UniquePolytopes.AsPrinted.Section14.add32p1`** (line 447). 

A long table of integers; see line 447 of the file.

<a id="def-uniquepolytopes-asprinted-section14-add32p2"></a>
**`UniquePolytopes.AsPrinted.Section14.add32p2`** (line 468). 

A long table of integers; see line 468 of the file.

<a id="def-uniquepolytopes-asprinted-section14-add32p3"></a>
**`UniquePolytopes.AsPrinted.Section14.add32p3`** (line 489). 

A long table of integers; see line 489 of the file.

<a id="def-uniquepolytopes-asprinted-section14-add32p4"></a>
**`UniquePolytopes.AsPrinted.Section14.add32p4`** (line 510). 

A long table of integers; see line 510 of the file.

<a id="def-uniquepolytopes-asprinted-section14-add32p5"></a>
**`UniquePolytopes.AsPrinted.Section14.add32p5`** (line 531). 

A long table of integers; see line 531 of the file.

<a id="def-uniquepolytopes-asprinted-section14-add32p6"></a>
**`UniquePolytopes.AsPrinted.Section14.add32p6`** (line 552). 

A long table of integers; see line 552 of the file.

<a id="def-uniquepolytopes-asprinted-section14-add32p7"></a>
**`UniquePolytopes.AsPrinted.Section14.add32p7`** (line 573). 

A long table of integers; see line 573 of the file.

<a id="def-uniquepolytopes-asprinted-section14-add32"></a>
**`UniquePolytopes.AsPrinted.Section14.add32`** (line 576). 

```lean
def UniquePolytopes.AsPrinted.Section14.add32 : List (ℤ × ℤ × ℤ × ℤ × ℤ) :=
UniquePolytopes.AsPrinted.Section14.add32p0 ++ UniquePolytopes.AsPrinted.Section14.add32p1 ++
            UniquePolytopes.AsPrinted.Section14.add32p2 ++
          UniquePolytopes.AsPrinted.Section14.add32p3 ++
        UniquePolytopes.AsPrinted.Section14.add32p4 ++
      UniquePolytopes.AsPrinted.Section14.add32p5 ++
    UniquePolytopes.AsPrinted.Section14.add32p6 ++
  UniquePolytopes.AsPrinted.Section14.add32p7
```

Uses: [`UniquePolytopes.AsPrinted.Section14.add32p6`](#def-uniquepolytopes-asprinted-section14-add32p6), [`UniquePolytopes.AsPrinted.Section14.add32p2`](#def-uniquepolytopes-asprinted-section14-add32p2), [`UniquePolytopes.AsPrinted.Section14.add32p3`](#def-uniquepolytopes-asprinted-section14-add32p3), [`UniquePolytopes.AsPrinted.Section14.add32p5`](#def-uniquepolytopes-asprinted-section14-add32p5), [`UniquePolytopes.AsPrinted.Section14.add32p4`](#def-uniquepolytopes-asprinted-section14-add32p4), [`UniquePolytopes.AsPrinted.Section14.add32p7`](#def-uniquepolytopes-asprinted-section14-add32p7), [`UniquePolytopes.AsPrinted.Section14.add32p1`](#def-uniquepolytopes-asprinted-section14-add32p1), [`UniquePolytopes.AsPrinted.Section14.add32p0`](#def-uniquepolytopes-asprinted-section14-add32p0).

<a id="def-uniquepolytopes-asprinted-section14-centresof"></a>
**`UniquePolytopes.AsPrinted.Section14.centresOf`** (line 577). the centres `(a, b(a))`, `a = 3, 4, …`, of a row of Table 14.2

```lean
def UniquePolytopes.AsPrinted.Section14.centresOf : List ℤ → Finset (ℤ × ℤ) :=
fun (l : List ℤ) ↦ (List.map (fun (p : ℤ × ℕ) ↦ (↑p.2 + 3, p.1)) l.zipIdx).toFinset
```

<a id="def-uniquepolytopes-asprinted-section14-fn"></a>
**`UniquePolytopes.AsPrinted.Section14.fn`** (line 579). 

```lean
def UniquePolytopes.AsPrinted.Section14.fn : ℤ × ℤ × ℤ × ℤ × ℤ → UniquePolytopes.AsPrinted.Section14.Fn :=
fun (f : ℤ × ℤ × ℤ × ℤ × ℤ) ↦ ![↑f.1, ↑f.2.1, ↑f.2.2.1, ↑f.2.2.2.1, ↑f.2.2.2.2]
```

Uses: [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital).

<a id="def-uniquepolytopes-asprinted-section14-isb58"></a>
**`UniquePolytopes.AsPrinted.Section14.IsB58`** (line 580). the third row of Table 14.2: `b(a)` is the printed number for `3 ≤ a ≤ 134`, and `b(a) = b(a-9)` for `a ≥ 135`

```lean
def UniquePolytopes.AsPrinted.Section14.IsB58 : (ℤ → ℤ) → Prop :=
fun (b : ℤ → ℤ) ↦
  (∀ i < 132, b (↑i + 3) = UniquePolytopes.AsPrinted.Section14.row58.getD i 0) ∧ ∀ (a : ℤ), 135 ≤ a → b a = b (a - 9)
```

Uses: [`UniquePolytopes.AsPrinted.Section14.row58`](#def-uniquepolytopes-asprinted-section14-row58).

<a id="def-uniquepolytopes-asprinted-section14-kmj"></a>
**`UniquePolytopes.AsPrinted.Section14.Kmj`** (line 582). `𝓚_{m,j}`

```lean
def UniquePolytopes.AsPrinted.Section14.Kmj : (ℤ → ℤ) → ℤ → ℕ → Finset (ℤ × ℤ) :=
fun (b : ℤ → ℤ) (m : ℤ) (j : ℕ) ↦
  Finset.image (fun (a : ℤ) ↦ (a, b a)) (Finset.Icc 3 (2 * m - 3)) ∪ (List.take j [(20, 59), (60, 43)]).toFinset
```

<a id="def-uniquepolytopes-asprinted-section14-prop-14-5-a"></a>
**`UniquePolytopes.AsPrinted.Section14.Prop_14_5_a`** (line 585). 

```lean
def UniquePolytopes.AsPrinted.Section14.Prop_14_5_a : Prop :=
UniquePolytopes.AsPrinted.Section14.Admissible 25 25
    (UniquePolytopes.AsPrinted.Section14.centresOf UniquePolytopes.AsPrinted.Section14.row25) ∧
  (UniquePolytopes.AsPrinted.Section14.centresOf UniquePolytopes.AsPrinted.Section14.row25).card = 45 ∧
    (UniquePolytopes.AsPrinted.Section14.basic 25 25
            (UniquePolytopes.AsPrinted.Section14.centresOf UniquePolytopes.AsPrinted.Section14.row25)).ncard =
        105 ∧
      UniquePolytopes.AsPrinted.Section14.add25.length = 119 ∧
        (∀ f ∈ UniquePolytopes.AsPrinted.Section14.add25,
            UniquePolytopes.AsPrinted.Section14.Extreme 25 25
              (UniquePolytopes.AsPrinted.Section14.centresOf UniquePolytopes.AsPrinted.Section14.row25)
              (UniquePolytopes.AsPrinted.Section14.fn f)) ∧
          (UniquePolytopes.AsPrinted.Section14.basic 25 25
                    (UniquePolytopes.AsPrinted.Section14.centresOf UniquePolytopes.AsPrinted.Section14.row25) ∪
                  UniquePolytopes.AsPrinted.Section14.fn ''
                    {f : ℤ × ℤ × ℤ × ℤ × ℤ | f ∈ UniquePolytopes.AsPrinted.Section14.add25}).ncard =
              224 ∧
            UniquePolytopes.AsPrinted.Section14.NoTwoProportional
              (UniquePolytopes.AsPrinted.Section14.basic 25 25
                  (UniquePolytopes.AsPrinted.Section14.centresOf UniquePolytopes.AsPrinted.Section14.row25) ∪
                UniquePolytopes.AsPrinted.Section14.fn ''
                  {f : ℤ × ℤ × ℤ × ℤ × ℤ | f ∈ UniquePolytopes.AsPrinted.Section14.add25})
```

Uses: [`UniquePolytopes.AsPrinted.Section14.Admissible`](#def-uniquepolytopes-asprinted-section14-admissible), [`UniquePolytopes.AsPrinted.Section14.basic`](#def-uniquepolytopes-asprinted-section14-basic), [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.centresOf`](#def-uniquepolytopes-asprinted-section14-centresof), [`UniquePolytopes.AsPrinted.Section14.NoTwoProportional`](#def-uniquepolytopes-asprinted-section14-notwoproportional), [`UniquePolytopes.AsPrinted.Section14.add25`](#def-uniquepolytopes-asprinted-section14-add25), [`UniquePolytopes.AsPrinted.Section14.Extreme`](#def-uniquepolytopes-asprinted-section14-extreme), [`UniquePolytopes.AsPrinted.Section14.fn`](#def-uniquepolytopes-asprinted-section14-fn), [`UniquePolytopes.AsPrinted.Section14.row25`](#def-uniquepolytopes-asprinted-section14-row25).

<a id="def-uniquepolytopes-asprinted-section14-prop-14-5-b"></a>
**`UniquePolytopes.AsPrinted.Section14.Prop_14_5_b`** (line 588). 

```lean
def UniquePolytopes.AsPrinted.Section14.Prop_14_5_b : Prop :=
UniquePolytopes.AsPrinted.Section14.Admissible 32 32
    (UniquePolytopes.AsPrinted.Section14.centresOf UniquePolytopes.AsPrinted.Section14.row32) ∧
  (UniquePolytopes.AsPrinted.Section14.centresOf UniquePolytopes.AsPrinted.Section14.row32).card = 59 ∧
    (UniquePolytopes.AsPrinted.Section14.basic 32 32
            (UniquePolytopes.AsPrinted.Section14.centresOf UniquePolytopes.AsPrinted.Section14.row32)).ncard =
        133 ∧
      UniquePolytopes.AsPrinted.Section14.add32.length = 142 ∧
        (∀ f ∈ UniquePolytopes.AsPrinted.Section14.add32,
            UniquePolytopes.AsPrinted.Section14.Extreme 32 32
              (UniquePolytopes.AsPrinted.Section14.centresOf UniquePolytopes.AsPrinted.Section14.row32)
              (UniquePolytopes.AsPrinted.Section14.fn f)) ∧
          (UniquePolytopes.AsPrinted.Section14.basic 32 32
                    (UniquePolytopes.AsPrinted.Section14.centresOf UniquePolytopes.AsPrinted.Section14.row32) ∪
                  UniquePolytopes.AsPrinted.Section14.fn ''
                    {f : ℤ × ℤ × ℤ × ℤ × ℤ | f ∈ UniquePolytopes.AsPrinted.Section14.add32}).ncard =
              275 ∧
            UniquePolytopes.AsPrinted.Section14.NoTwoProportional
              (UniquePolytopes.AsPrinted.Section14.basic 32 32
                  (UniquePolytopes.AsPrinted.Section14.centresOf UniquePolytopes.AsPrinted.Section14.row32) ∪
                UniquePolytopes.AsPrinted.Section14.fn ''
                  {f : ℤ × ℤ × ℤ × ℤ × ℤ | f ∈ UniquePolytopes.AsPrinted.Section14.add32})
```

Uses: [`UniquePolytopes.AsPrinted.Section14.Admissible`](#def-uniquepolytopes-asprinted-section14-admissible), [`UniquePolytopes.AsPrinted.Section14.basic`](#def-uniquepolytopes-asprinted-section14-basic), [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.centresOf`](#def-uniquepolytopes-asprinted-section14-centresof), [`UniquePolytopes.AsPrinted.Section14.NoTwoProportional`](#def-uniquepolytopes-asprinted-section14-notwoproportional), [`UniquePolytopes.AsPrinted.Section14.row32`](#def-uniquepolytopes-asprinted-section14-row32), [`UniquePolytopes.AsPrinted.Section14.add32`](#def-uniquepolytopes-asprinted-section14-add32), [`UniquePolytopes.AsPrinted.Section14.Extreme`](#def-uniquepolytopes-asprinted-section14-extreme), [`UniquePolytopes.AsPrinted.Section14.fn`](#def-uniquepolytopes-asprinted-section14-fn).

<a id="def-uniquepolytopes-asprinted-section14-prop-14-5-c"></a>
**`UniquePolytopes.AsPrinted.Section14.Prop_14_5_c`** (line 591). 

```lean
def UniquePolytopes.AsPrinted.Section14.Prop_14_5_c : Prop :=
∀ (b : ℤ → ℤ),
  UniquePolytopes.AsPrinted.Section14.IsB58 b →
    ∀ (m : ℤ) (j : ℕ),
      71 ≤ m →
        j ≤ 2 →
          UniquePolytopes.AsPrinted.Section14.Admissible m 58 (UniquePolytopes.AsPrinted.Section14.Kmj b m j) ∧
            ↑(UniquePolytopes.AsPrinted.Section14.basic m 58 (UniquePolytopes.AsPrinted.Section14.Kmj b m j)).ncard =
              3 * m + 63 + ↑j
```

Uses: [`UniquePolytopes.AsPrinted.Section14.Admissible`](#def-uniquepolytopes-asprinted-section14-admissible), [`UniquePolytopes.AsPrinted.Section14.IsB58`](#def-uniquepolytopes-asprinted-section14-isb58), [`UniquePolytopes.AsPrinted.Section14.basic`](#def-uniquepolytopes-asprinted-section14-basic), [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.Kmj`](#def-uniquepolytopes-asprinted-section14-kmj).

<a id="def-uniquepolytopes-asprinted-section14-eq-14-1"></a>
**`UniquePolytopes.AsPrinted.Section14.Eq_14_1`** (line 1135). 

```lean
def UniquePolytopes.AsPrinted.Section14.Eq_14_1 : Prop :=
∀ (m n : ℤ) (F : UniquePolytopes.AsPrinted.Section14.Fn),
  (UniquePolytopes.AsPrinted.Section14.rhoM F = F 2 - F 1 ∧
      UniquePolytopes.AsPrinted.Section14.rhoP m F = (2 * ↑m + 1) * F 2 + F 1 ∧
        UniquePolytopes.AsPrinted.Section14.sigM F = F 4 - F 3 ∧
          UniquePolytopes.AsPrinted.Section14.sigP n F = (2 * ↑n + 1) * F 4 + F 3) ∧
    ∀ (t : ℝ),
      UniquePolytopes.AsPrinted.Section14.rhoM F =
          UniquePolytopes.AsPrinted.Section14.ev F (-1) t - UniquePolytopes.AsPrinted.Section14.ev F 0 t ∧
        UniquePolytopes.AsPrinted.Section14.rhoP m F =
            UniquePolytopes.AsPrinted.Section14.ev F (↑m + 1) t - UniquePolytopes.AsPrinted.Section14.ev F (↑m) t ∧
          UniquePolytopes.AsPrinted.Section14.sigM F =
              UniquePolytopes.AsPrinted.Section14.ev F t (-1) - UniquePolytopes.AsPrinted.Section14.ev F t 0 ∧
            UniquePolytopes.AsPrinted.Section14.sigP n F =
              UniquePolytopes.AsPrinted.Section14.ev F t (↑n + 1) - UniquePolytopes.AsPrinted.Section14.ev F t ↑n
```

Uses: [`UniquePolytopes.AsPrinted.Section14.sigP`](#def-uniquepolytopes-asprinted-section14-sigp), [`UniquePolytopes.AsPrinted.Section14.rhoP`](#def-uniquepolytopes-asprinted-section14-rhop), [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.ev`](#def-uniquepolytopes-asprinted-section14-ev), [`UniquePolytopes.AsPrinted.Section14.sigM`](#def-uniquepolytopes-asprinted-section14-sigm), [`UniquePolytopes.AsPrinted.Section14.rhoM`](#def-uniquepolytopes-asprinted-section14-rhom).

<a id="def-uniquepolytopes-asprinted-section14-eq-14-3"></a>
**`UniquePolytopes.AsPrinted.Section14.Eq_14_3`** (line 1137). 

```lean
def UniquePolytopes.AsPrinted.Section14.Eq_14_3 : Prop :=
∀ (m n a b A B L : ℤ) (F : UniquePolytopes.AsPrinted.Section14.Fn),
  (∀ (x z : ℝ), UniquePolytopes.AsPrinted.Section14.ev F x z = UniquePolytopes.AsPrinted.Section14.q a b A B L x z) →
    UniquePolytopes.AsPrinted.Section14.rhoM F = 4 * ↑A * (1 + ↑a) ∧
      UniquePolytopes.AsPrinted.Section14.rhoP m F = 4 * ↑A * (2 * ↑m + 1 - ↑a) ∧
        UniquePolytopes.AsPrinted.Section14.sigM F = 4 * ↑B * (1 + ↑b) ∧
          UniquePolytopes.AsPrinted.Section14.sigP n F = 4 * ↑B * (2 * ↑n + 1 - ↑b)
```

Uses: [`UniquePolytopes.AsPrinted.Section14.sigP`](#def-uniquepolytopes-asprinted-section14-sigp), [`UniquePolytopes.AsPrinted.Section14.rhoP`](#def-uniquepolytopes-asprinted-section14-rhop), [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.ev`](#def-uniquepolytopes-asprinted-section14-ev), [`UniquePolytopes.AsPrinted.Section14.sigM`](#def-uniquepolytopes-asprinted-section14-sigm), [`UniquePolytopes.AsPrinted.Section14.q`](#def-uniquepolytopes-asprinted-section14-q), [`UniquePolytopes.AsPrinted.Section14.rhoM`](#def-uniquepolytopes-asprinted-section14-rhom).

<a id="def-uniquepolytopes-asprinted-section14-eq-14-5"></a>
**`UniquePolytopes.AsPrinted.Section14.Eq_14_5`** (line 1139). 

```lean
def UniquePolytopes.AsPrinted.Section14.Eq_14_5 : Prop :=
∀ (c : ℤ × ℤ) (x z : ℤ), 5 ≤ |2 * x - c.1| ∨ 5 ≤ |2 * z - c.2| → 0 < UniquePolytopes.AsPrinted.Section14.w c ↑x ↑z
```

Uses: [`UniquePolytopes.AsPrinted.Section14.w`](#def-uniquepolytopes-asprinted-section14-w).

<a id="def-uniquepolytopes-asprinted-section14-eq-14-9"></a>
**`UniquePolytopes.AsPrinted.Section14.Eq_14_9`** (line 1140). 

```lean
def UniquePolytopes.AsPrinted.Section14.Eq_14_9 : Prop :=
∀ (m x z : ℤ),
  71 ≤ m →
    0 ≤ x →
      x ≤ m →
        0 ≤ z →
          z ≤ 58 →
            6 ≤ x →
              0 ≤ UniquePolytopes.AsPrinted.Section14.ws m 58 0 ↑x ↑z ∧
                0 ≤ UniquePolytopes.AsPrinted.Section14.ws m 58 2 ↑x ↑z ∧
                  0 ≤ UniquePolytopes.AsPrinted.Section14.ws m 58 3 ↑x ↑z
```

Uses: [`UniquePolytopes.AsPrinted.Section14.ws`](#def-uniquepolytopes-asprinted-section14-ws).

<a id="def-uniquepolytopes-asprinted-section14-eq-14-10"></a>
**`UniquePolytopes.AsPrinted.Section14.Eq_14_10`** (line 1141). 

```lean
def UniquePolytopes.AsPrinted.Section14.Eq_14_10 : Prop :=
∀ (m x z : ℤ),
  71 ≤ m →
    0 ≤ x →
      x ≤ m →
        0 ≤ z →
          z ≤ 58 →
            x ≤ m - 7 ∨ 6 ≤ z ∧ z ≤ 52 →
              0 ≤ UniquePolytopes.AsPrinted.Section14.ws m 58 1 ↑x ↑z ∧
                0 ≤ UniquePolytopes.AsPrinted.Section14.ws m 58 4 ↑x ↑z
```

Uses: [`UniquePolytopes.AsPrinted.Section14.ws`](#def-uniquepolytopes-asprinted-section14-ws).

<a id="def-uniquepolytopes-asprinted-section14-table-14-1"></a>
**`UniquePolytopes.AsPrinted.Section14.Table_14_1`** (line 1142). Table 14.1: zero at the contacts, and zero at exactly the listed end forms, positive at the others

```lean
def UniquePolytopes.AsPrinted.Section14.Table_14_1 : Prop :=
∀ (m n : ℤ),
  11 ≤ m →
    11 ≤ n →
      (∀ (i : Fin 5) (j : Fin 4),
          UniquePolytopes.AsPrinted.Section14.ws m n i ↑(UniquePolytopes.AsPrinted.Section14.contacts m n i j).1
              ↑(UniquePolytopes.AsPrinted.Section14.contacts m n i j).2 =
            0) ∧
        ∀ (i : Fin 5) (F : UniquePolytopes.AsPrinted.Section14.Fn),
          (∀ (x z : ℝ),
              UniquePolytopes.AsPrinted.Section14.ev F x z = UniquePolytopes.AsPrinted.Section14.ws m n i x z) →
            (if i = 2 ∨ i = 3 then UniquePolytopes.AsPrinted.Section14.rhoM F = 0
              else 0 < UniquePolytopes.AsPrinted.Section14.rhoM F) ∧
              (if i = 4 then UniquePolytopes.AsPrinted.Section14.rhoP m F = 0
                else 0 < UniquePolytopes.AsPrinted.Section14.rhoP m F) ∧
                (if i = 0 ∨ i = 1 then UniquePolytopes.AsPrinted.Section14.sigM F = 0
                  else 0 < UniquePolytopes.AsPrinted.Section14.sigM F) ∧
                  if i = 4 then UniquePolytopes.AsPrinted.Section14.sigP n F = 0
                  else 0 < UniquePolytopes.AsPrinted.Section14.sigP n F
```

Uses: [`UniquePolytopes.AsPrinted.Section14.sigP`](#def-uniquepolytopes-asprinted-section14-sigp), [`UniquePolytopes.AsPrinted.Section14.rhoP`](#def-uniquepolytopes-asprinted-section14-rhop), [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.ev`](#def-uniquepolytopes-asprinted-section14-ev), [`UniquePolytopes.AsPrinted.Section14.contacts`](#def-uniquepolytopes-asprinted-section14-contacts), [`UniquePolytopes.AsPrinted.Section14.sigM`](#def-uniquepolytopes-asprinted-section14-sigm), [`UniquePolytopes.AsPrinted.Section14.ws`](#def-uniquepolytopes-asprinted-section14-ws), [`UniquePolytopes.AsPrinted.Section14.rhoM`](#def-uniquepolytopes-asprinted-section14-rhom).

### File `UniquePolytopes/AsPrintedForms.lean`

<a id="def-uniquepolytopes-asprinted-section14-choice"></a>
**`UniquePolytopes.AsPrinted.Section14.Choice`** (line 35). what Theorem 14.3 asks of the finite set `𝓖`

```lean
structure UniquePolytopes.AsPrinted.Section14.Choice (m n : ℤ) (K : Finset (ℤ × ℤ))
  (G : Finset UniquePolytopes.AsPrinted.Section14.Fn) : Prop
number of parameters: 4
fields:
  UniquePolytopes.AsPrinted.Section14.Choice.rational : ∀ F ∈ G, ∀ (i : Fin 5), ∃ (t : ℚ), F i = ↑t
  UniquePolytopes.AsPrinted.Section14.Choice.basic_sub : UniquePolytopes.AsPrinted.Section14.basic m n K ⊆ ↑G
  UniquePolytopes.AsPrinted.Section14.Choice.extreme : ∀ F ∈ G, UniquePolytopes.AsPrinted.Section14.Extreme m n K F
  UniquePolytopes.AsPrinted.Section14.Choice.noTwo : UniquePolytopes.AsPrinted.Section14.NoTwoProportional ↑G
constructor:
  UniquePolytopes.AsPrinted.Section14.Choice.mk {m n : ℤ} {K : Finset (ℤ × ℤ)}
    {G : Finset UniquePolytopes.AsPrinted.Section14.Fn} (rational : ∀ F ∈ G, ∀ (i : Fin 5), ∃ (t : ℚ), F i = ↑t)
    (basic_sub : UniquePolytopes.AsPrinted.Section14.basic m n K ⊆ ↑G)
    (extreme : ∀ F ∈ G, UniquePolytopes.AsPrinted.Section14.Extreme m n K F)
    (noTwo : UniquePolytopes.AsPrinted.Section14.NoTwoProportional ↑G) :
    UniquePolytopes.AsPrinted.Section14.Choice m n K G
```

Uses: [`UniquePolytopes.AsPrinted.Section14.basic`](#def-uniquepolytopes-asprinted-section14-basic), [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.NoTwoProportional`](#def-uniquepolytopes-asprinted-section14-notwoproportional), [`UniquePolytopes.AsPrinted.Section14.Extreme`](#def-uniquepolytopes-asprinted-section14-extreme).

<a id="def-uniquepolytopes-asprinted-section14-ispg"></a>
**`UniquePolytopes.AsPrinted.Section14.IsPG`** (line 42). `P` is the polytope `P(𝓖)`: the linear bijection `e` from `𝓕` to `ℝ⁵` maps each function `F` in `𝓖` to a positive multiple
of the vector `(1, p F)`, and `p` is a bijection from `𝓖` to the vertices of `P`

```lean
structure UniquePolytopes.AsPrinted.Section14.IsPG (G : Finset UniquePolytopes.AsPrinted.Section14.Fn)
  (e : UniquePolytopes.AsPrinted.Section14.Fn ≃ₗ[ℝ] Fin 5 → ℝ) (P : Set (Fin 4 → ℝ))
  (p : UniquePolytopes.AsPrinted.Section14.Fn → Fin 4 → ℝ) : Prop
number of parameters: 4
fields:
  UniquePolytopes.AsPrinted.Section14.IsPG.polytope : UniquePolytopes.AsPrinted.IsPolytope P
  UniquePolytopes.AsPrinted.Section14.IsPG.vertices : Set.BijOn p (↑G) (UniquePolytopes.AsPrinted.Vertices P)
  UniquePolytopes.AsPrinted.Section14.IsPG.multiple : ∀ F ∈ G,
      ∃ (c : ℝ), 0 < c ∧ e F = c • UniquePolytopes.AsPrinted.lift (p F)
constructor:
  UniquePolytopes.AsPrinted.Section14.IsPG.mk {G : Finset UniquePolytopes.AsPrinted.Section14.Fn}
    {e : UniquePolytopes.AsPrinted.Section14.Fn ≃ₗ[ℝ] Fin 5 → ℝ} {P : Set (Fin 4 → ℝ)}
    {p : UniquePolytopes.AsPrinted.Section14.Fn → Fin 4 → ℝ} (polytope : UniquePolytopes.AsPrinted.IsPolytope P)
    (vertices : Set.BijOn p (↑G) (UniquePolytopes.AsPrinted.Vertices P))
    (multiple : ∀ F ∈ G, ∃ (c : ℝ), 0 < c ∧ e F = c • UniquePolytopes.AsPrinted.lift (p F)) :
    UniquePolytopes.AsPrinted.Section14.IsPG G e P p
```

Uses: [`UniquePolytopes.AsPrinted.lift`](#def-uniquepolytopes-asprinted-lift), [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.IsPolytope`](#def-uniquepolytopes-asprinted-ispolytope), [`UniquePolytopes.AsPrinted.Vertices`](#def-uniquepolytopes-asprinted-vertices).

<a id="def-uniquepolytopes-asprinted-section14-signs"></a>
**`UniquePolytopes.AsPrinted.Section14.Signs`** (line 49). (14.6) for the functions `F` in the set `A`, with a vector `F'` in `ℝ⁵` for each `F` and a linear form `ε'` on `ℝ⁵` for each form `ε` in `E(𝓚)`

```lean
def UniquePolytopes.AsPrinted.Section14.Signs : ℤ →
  ℤ →
    Finset (ℤ × ℤ) →
      Set UniquePolytopes.AsPrinted.Section14.Fn →
        (UniquePolytopes.AsPrinted.Section14.Fn → Fin 5 → ℝ) →
          (Module.Dual ℝ UniquePolytopes.AsPrinted.Section14.Fn → Module.Dual ℝ (Fin 5 → ℝ)) → Prop :=
fun (m n : ℤ) (K : Finset (ℤ × ℤ)) (A : Set UniquePolytopes.AsPrinted.Section14.Fn)
    (F' : UniquePolytopes.AsPrinted.Section14.Fn → Fin 5 → ℝ)
    (ε' : Module.Dual ℝ UniquePolytopes.AsPrinted.Section14.Fn → Module.Dual ℝ (Fin 5 → ℝ)) ↦
  ∀ (ε : Module.Dual ℝ UniquePolytopes.AsPrinted.Section14.Fn),
    ⇑ε ∈ UniquePolytopes.AsPrinted.Section14.E m n K →
      ∀ F ∈ A, (ε F = 0 → (ε' ε) (F' F) = 0) ∧ (0 < ε F → 0 < (ε' ε) (F' F))
```

Uses: [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.E`](#def-uniquepolytopes-asprinted-section14-e).

<a id="def-uniquepolytopes-asprinted-section14-eq-14-6"></a>
**`UniquePolytopes.AsPrinted.Section14.Eq_14_6`** (line 53). Formula (14.6) with the sentences before it. `Q` is a polytope and `φ` an isomorphism from the face lattice of `P(𝓖)` to that of `Q`.
The point `q F` is the vertex of `Q` that corresponds to the vertex `p F`, and `F'` is its vector `(1, q F)`. The form `ε'` is non-negative on `Q`, and it
defines the face of `Q` that corresponds to the face of `P(𝓖)` at which `ε` is `0`.

```lean
def UniquePolytopes.AsPrinted.Section14.Eq_14_6 : Prop :=
∀ (m n : ℤ) (K : Finset (ℤ × ℤ)),
  UniquePolytopes.AsPrinted.Section14.Admissible m n K →
    ∀ (G : Finset UniquePolytopes.AsPrinted.Section14.Fn),
      UniquePolytopes.AsPrinted.Section14.Choice m n K G →
        ∀ (e : UniquePolytopes.AsPrinted.Section14.Fn ≃ₗ[ℝ] Fin 5 → ℝ) (P : Set (Fin 4 → ℝ))
          (p : UniquePolytopes.AsPrinted.Section14.Fn → Fin 4 → ℝ),
          UniquePolytopes.AsPrinted.Section14.IsPG G e P p →
            ∀ (Q : Set (Fin 4 → ℝ)),
              UniquePolytopes.AsPrinted.IsPolytope Q →
                ∀ (φ : UniquePolytopes.AsPrinted.FaceLattice P ≃o UniquePolytopes.AsPrinted.FaceLattice Q),
                  ∃ (q : UniquePolytopes.AsPrinted.Section14.Fn → Fin 4 → ℝ),
                    Set.BijOn q (↑G) (UniquePolytopes.AsPrinted.Vertices Q) ∧
                      (∀ F ∈ G, ∃ (A : UniquePolytopes.AsPrinted.FaceLattice P), ↑A = {p F} ∧ ↑(φ A) = {q F}) ∧
                        ∃ (ε' : Module.Dual ℝ UniquePolytopes.AsPrinted.Section14.Fn → Module.Dual ℝ (Fin 5 → ℝ)),
                          UniquePolytopes.AsPrinted.Section14.Signs m n K (↑G)
                              (fun (F : UniquePolytopes.AsPrinted.Section14.Fn) ↦ UniquePolytopes.AsPrinted.lift (q F))
                              ε' ∧
                            ∀ (ε : Module.Dual ℝ UniquePolytopes.AsPrinted.Section14.Fn),
                              ⇑ε ∈ UniquePolytopes.AsPrinted.Section14.E m n K →
                                (∀ y ∈ Q, 0 ≤ (ε' ε) (UniquePolytopes.AsPrinted.lift y)) ∧
                                  ∃ (A : UniquePolytopes.AsPrinted.FaceLattice P),
                                    ↑A = {x : Fin 4 → ℝ | x ∈ P ∧ ε (e.symm (UniquePolytopes.AsPrinted.lift x)) = 0} ∧
                                      ↑(φ A) = {y : Fin 4 → ℝ | y ∈ Q ∧ (ε' ε) (UniquePolytopes.AsPrinted.lift y) = 0}
```

Uses: [`UniquePolytopes.AsPrinted.Section14.Admissible`](#def-uniquepolytopes-asprinted-section14-admissible), [`UniquePolytopes.AsPrinted.FaceLattice`](#def-uniquepolytopes-asprinted-facelattice), [`UniquePolytopes.AsPrinted.lift`](#def-uniquepolytopes-asprinted-lift), [`UniquePolytopes.AsPrinted.Section14.Signs`](#def-uniquepolytopes-asprinted-section14-signs), [`UniquePolytopes.AsPrinted.Section14.IsPG`](#def-uniquepolytopes-asprinted-section14-ispg), [`UniquePolytopes.AsPrinted.Section14.Choice`](#def-uniquepolytopes-asprinted-section14-choice), [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.E`](#def-uniquepolytopes-asprinted-section14-e), [`UniquePolytopes.AsPrinted.IsFace`](#def-uniquepolytopes-asprinted-isface), [`UniquePolytopes.AsPrinted.IsPolytope`](#def-uniquepolytopes-asprinted-ispolytope), [`UniquePolytopes.AsPrinted.Vertices`](#def-uniquepolytopes-asprinted-vertices).

<a id="def-uniquepolytopes-asprinted-section14-eq-14-7"></a>
**`UniquePolytopes.AsPrinted.Section14.Eq_14_7`** (line 66). Formula (14.7). The vectors `F'` and the forms `ε'` are any that satisfy (14.6) for the basic functions. There is a linear bijection `g` from the space of
linear forms on `𝓕` to the space `W` of linear forms on `ℝ⁵` such that `ε'` is a positive multiple of `g ε` for each `ε` in `E(𝓚)`.

```lean
def UniquePolytopes.AsPrinted.Section14.Eq_14_7 : Prop :=
∀ (m n : ℤ) (K : Finset (ℤ × ℤ)),
  UniquePolytopes.AsPrinted.Section14.Admissible m n K →
    ∀ (F' : UniquePolytopes.AsPrinted.Section14.Fn → Fin 5 → ℝ)
      (ε' : Module.Dual ℝ UniquePolytopes.AsPrinted.Section14.Fn → Module.Dual ℝ (Fin 5 → ℝ)),
      UniquePolytopes.AsPrinted.Section14.Signs m n K (UniquePolytopes.AsPrinted.Section14.basic m n K) F' ε' →
        ∃ (g : Module.Dual ℝ UniquePolytopes.AsPrinted.Section14.Fn ≃ₗ[ℝ] Module.Dual ℝ (Fin 5 → ℝ)),
          ∀ (ε : Module.Dual ℝ UniquePolytopes.AsPrinted.Section14.Fn),
            ⇑ε ∈ UniquePolytopes.AsPrinted.Section14.E m n K → ∃ (c : ℝ), 0 < c ∧ ε' ε = c • g ε
```

Uses: [`UniquePolytopes.AsPrinted.Section14.Admissible`](#def-uniquepolytopes-asprinted-section14-admissible), [`UniquePolytopes.AsPrinted.Section14.Signs`](#def-uniquepolytopes-asprinted-section14-signs), [`UniquePolytopes.AsPrinted.Section14.basic`](#def-uniquepolytopes-asprinted-section14-basic), [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.E`](#def-uniquepolytopes-asprinted-section14-e).

<a id="def-uniquepolytopes-asprinted-section14-siteform"></a>
**`UniquePolytopes.AsPrinted.Section14.siteForm`** (line 72). the evaluation at a site, as a linear form on `𝓕`

```lean
def UniquePolytopes.AsPrinted.Section14.siteForm : ℤ × ℤ → Module.Dual ℝ UniquePolytopes.AsPrinted.Section14.Fn :=
fun (s : ℤ × ℤ) ↦
  { toFun := fun (F : UniquePolytopes.AsPrinted.Section14.Fn) ↦ UniquePolytopes.AsPrinted.Section14.ev F ↑s.1 ↑s.2,
    map_add' := UniquePolytopes.AsPrinted.Section14.siteForm._proof_1 s,
    map_smul' := UniquePolytopes.AsPrinted.Section14.siteForm._proof_2 s }
```

Uses: [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.ev`](#def-uniquepolytopes-asprinted-section14-ev).

<a id="def-uniquepolytopes-asprinted-section14-rhomform"></a>
**`UniquePolytopes.AsPrinted.Section14.rhoMForm`** (line 77). the end forms as linear forms on `𝓕`

```lean
def UniquePolytopes.AsPrinted.Section14.rhoMForm : Module.Dual ℝ UniquePolytopes.AsPrinted.Section14.Fn :=
{ toFun := UniquePolytopes.AsPrinted.Section14.rhoM, map_add' := UniquePolytopes.AsPrinted.Section14.rhoMForm._proof_1,
  map_smul' := UniquePolytopes.AsPrinted.Section14.rhoMForm._proof_2 }
```

Uses: [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.rhoM`](#def-uniquepolytopes-asprinted-section14-rhom).

<a id="def-uniquepolytopes-asprinted-section14-rhopform"></a>
**`UniquePolytopes.AsPrinted.Section14.rhoPForm`** (line 82). 

```lean
def UniquePolytopes.AsPrinted.Section14.rhoPForm : ℤ → Module.Dual ℝ UniquePolytopes.AsPrinted.Section14.Fn :=
fun (m : ℤ) ↦
  { toFun := UniquePolytopes.AsPrinted.Section14.rhoP m,
    map_add' := UniquePolytopes.AsPrinted.Section14.rhoPForm._proof_1 m,
    map_smul' := UniquePolytopes.AsPrinted.Section14.rhoPForm._proof_2 m }
```

Uses: [`UniquePolytopes.AsPrinted.Section14.rhoP`](#def-uniquepolytopes-asprinted-section14-rhop), [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital).

<a id="def-uniquepolytopes-asprinted-section14-sigmform"></a>
**`UniquePolytopes.AsPrinted.Section14.sigMForm`** (line 86). 

```lean
def UniquePolytopes.AsPrinted.Section14.sigMForm : Module.Dual ℝ UniquePolytopes.AsPrinted.Section14.Fn :=
{ toFun := UniquePolytopes.AsPrinted.Section14.sigM, map_add' := UniquePolytopes.AsPrinted.Section14.sigMForm._proof_1,
  map_smul' := UniquePolytopes.AsPrinted.Section14.sigMForm._proof_2 }
```

Uses: [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.sigM`](#def-uniquepolytopes-asprinted-section14-sigm).

<a id="def-uniquepolytopes-asprinted-section14-sigpform"></a>
**`UniquePolytopes.AsPrinted.Section14.sigPForm`** (line 90). 

```lean
def UniquePolytopes.AsPrinted.Section14.sigPForm : ℤ → Module.Dual ℝ UniquePolytopes.AsPrinted.Section14.Fn :=
fun (n : ℤ) ↦
  { toFun := UniquePolytopes.AsPrinted.Section14.sigP n,
    map_add' := UniquePolytopes.AsPrinted.Section14.sigPForm._proof_1 n,
    map_smul' := UniquePolytopes.AsPrinted.Section14.sigPForm._proof_2 n }
```

Uses: [`UniquePolytopes.AsPrinted.Section14.sigP`](#def-uniquepolytopes-asprinted-section14-sigp), [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital).

<a id="def-uniquepolytopes-asprinted-section14-onefn"></a>
**`UniquePolytopes.AsPrinted.Section14.oneFn`** (line 94). the constant function `1`

```lean
def UniquePolytopes.AsPrinted.Section14.oneFn : UniquePolytopes.AsPrinted.Section14.Fn :=
![1, 0, 0, 0, 0]
```

Uses: [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital).

<a id="def-uniquepolytopes-asprinted-section14-normsite"></a>
**`UniquePolytopes.AsPrinted.Section14.normSite`** (line 97). `ε'_s`: the form of the site `s`, with the factor for which its value at the vector `1'` is `1`

```lean
def UniquePolytopes.AsPrinted.Section14.normSite : (UniquePolytopes.AsPrinted.Section14.Fn → Fin 5 → ℝ) →
  (Module.Dual ℝ UniquePolytopes.AsPrinted.Section14.Fn → Module.Dual ℝ (Fin 5 → ℝ)) →
    ℤ × ℤ → Module.Dual ℝ (Fin 5 → ℝ) :=
fun (F' : UniquePolytopes.AsPrinted.Section14.Fn → Fin 5 → ℝ)
    (ε' : Module.Dual ℝ UniquePolytopes.AsPrinted.Section14.Fn → Module.Dual ℝ (Fin 5 → ℝ)) (s : ℤ × ℤ) ↦
  ((ε' (UniquePolytopes.AsPrinted.Section14.siteForm s)) (F' UniquePolytopes.AsPrinted.Section14.oneFn))⁻¹ •
    ε' (UniquePolytopes.AsPrinted.Section14.siteForm s)
```

Uses: [`UniquePolytopes.AsPrinted.Section14.siteForm`](#def-uniquepolytopes-asprinted-section14-siteform), [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.oneFn`](#def-uniquepolytopes-asprinted-section14-onefn).

<a id="def-uniquepolytopes-asprinted-section14-split"></a>
**`UniquePolytopes.AsPrinted.Section14.Split`** (line 101). The vectors `p_x` and `q_z` of Step 3 of the proof of Theorem 14.3: `ω` is the form `ε'_{s₀}` of a fixed site, `p_x` is in `R = ⟨ρ₋', ρ₊'⟩`, `q_z` is in
`T = ⟨σ₋', σ₊'⟩`, and `ε'_s = ω + p_x + q_z` for each site `s = (x, z)` in `S(𝓚)`.

```lean
structure UniquePolytopes.AsPrinted.Section14.Split (m n : ℤ) (K : Finset (ℤ × ℤ))
  (F' : UniquePolytopes.AsPrinted.Section14.Fn → Fin 5 → ℝ)
  (ε' : Module.Dual ℝ UniquePolytopes.AsPrinted.Section14.Fn → Module.Dual ℝ (Fin 5 → ℝ)) (s₀ : ℤ × ℤ)
  (p q : ℤ → Module.Dual ℝ (Fin 5 → ℝ)) : Prop
number of parameters: 8
fields:
  UniquePolytopes.AsPrinted.Section14.Split.inR : ∀ (x : ℤ),
      0 ≤ x →
        x ≤ m →
          p x ∈
            Submodule.span ℝ
              {ε' UniquePolytopes.AsPrinted.Section14.rhoMForm, ε' (UniquePolytopes.AsPrinted.Section14.rhoPForm m)}
  UniquePolytopes.AsPrinted.Section14.Split.inT : ∀ (z : ℤ),
      0 ≤ z →
        z ≤ n →
          q z ∈
            Submodule.span ℝ
              {ε' UniquePolytopes.AsPrinted.Section14.sigMForm, ε' (UniquePolytopes.AsPrinted.Section14.sigPForm n)}
  UniquePolytopes.AsPrinted.Section14.Split.site : ∀ s ∈ UniquePolytopes.AsPrinted.Section14.S m n K,
      UniquePolytopes.AsPrinted.Section14.normSite F' ε' s =
        UniquePolytopes.AsPrinted.Section14.normSite F' ε' s₀ + p s.1 + q s.2
constructor:
  UniquePolytopes.AsPrinted.Section14.Split.mk {m n : ℤ} {K : Finset (ℤ × ℤ)}
    {F' : UniquePolytopes.AsPrinted.Section14.Fn → Fin 5 → ℝ}
    {ε' : Module.Dual ℝ UniquePolytopes.AsPrinted.Section14.Fn → Module.Dual ℝ (Fin 5 → ℝ)} {s₀ : ℤ × ℤ}
    {p q : ℤ → Module.Dual ℝ (Fin 5 → ℝ)}
    (inR :
      ∀ (x : ℤ),
        0 ≤ x →
          x ≤ m →
            p x ∈
              Submodule.span ℝ
                {ε' UniquePolytopes.AsPrinted.Section14.rhoMForm, ε' (UniquePolytopes.AsPrinted.Section14.rhoPForm m)})
    (inT :
      ∀ (z : ℤ),
        0 ≤ z →
          z ≤ n →
            q z ∈
              Submodule.span ℝ
                {ε' UniquePolytopes.AsPrinted.Section14.sigMForm, ε' (UniquePolytopes.AsPrinted.Section14.sigPForm n)})
    (site :
      ∀ s ∈ UniquePolytopes.AsPrinted.Section14.S m n K,
        UniquePolytopes.AsPrinted.Section14.normSite F' ε' s =
          UniquePolytopes.AsPrinted.Section14.normSite F' ε' s₀ + p s.1 + q s.2) :
    UniquePolytopes.AsPrinted.Section14.Split m n K F' ε' s₀ p q
```

Uses: [`UniquePolytopes.AsPrinted.Section14.rhoMForm`](#def-uniquepolytopes-asprinted-section14-rhomform), [`UniquePolytopes.AsPrinted.Section14.normSite`](#def-uniquepolytopes-asprinted-section14-normsite), [`UniquePolytopes.AsPrinted.Section14.sigMForm`](#def-uniquepolytopes-asprinted-section14-sigmform), [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.rhoPForm`](#def-uniquepolytopes-asprinted-section14-rhopform), [`UniquePolytopes.AsPrinted.Section14.S`](#def-uniquepolytopes-asprinted-section14-s), [`UniquePolytopes.AsPrinted.Section14.sigPForm`](#def-uniquepolytopes-asprinted-section14-sigpform).

<a id="def-uniquepolytopes-asprinted-section14-recurrence"></a>
**`UniquePolytopes.AsPrinted.Section14.Recurrence`** (line 109). (14.8) for vectors `p_0, …, p_m` with the number `κ`; here `e_i = p_{i+1} - p_i`

```lean
def UniquePolytopes.AsPrinted.Section14.Recurrence : ℤ → (ℤ → Module.Dual ℝ (Fin 5 → ℝ)) → ℝ → Prop :=
fun (m : ℤ) (p : ℤ → Module.Dual ℝ (Fin 5 → ℝ)) (κ : ℝ) ↦
  have e := fun (i : ℤ) ↦ p (i + 1) - p i;
  (∀ (i : ℤ), 1 ≤ i → i ≤ m - 2 → e (i - 1) + e (i + 1) = κ • e i) ∧
    ∀ (i : ℤ), 2 ≤ i → i ≤ m - 3 → e (i - 2) + e (i + 2) = (κ ^ 2 - 2) • e i
```

<a id="def-uniquepolytopes-asprinted-section14-eq-14-8"></a>
**`UniquePolytopes.AsPrinted.Section14.Eq_14_8`** (line 114). Formula (14.8) for the columns and for the rows, with the sentences `κ ≠ -1` and `κ' ≠ -1` after it. The vectors `p_x, q_z` of Step 3 exist, and
the formula holds for each choice of them.

```lean
def UniquePolytopes.AsPrinted.Section14.Eq_14_8 : Prop :=
∀ (m n : ℤ) (K : Finset (ℤ × ℤ)),
  UniquePolytopes.AsPrinted.Section14.Admissible m n K →
    ∀ (F' : UniquePolytopes.AsPrinted.Section14.Fn → Fin 5 → ℝ)
      (ε' : Module.Dual ℝ UniquePolytopes.AsPrinted.Section14.Fn → Module.Dual ℝ (Fin 5 → ℝ)),
      UniquePolytopes.AsPrinted.Section14.Signs m n K (UniquePolytopes.AsPrinted.Section14.basic m n K) F' ε' →
        ∀ s₀ ∈ UniquePolytopes.AsPrinted.Section14.S m n K,
          (∃ (p : ℤ → Module.Dual ℝ (Fin 5 → ℝ)) (q : ℤ → Module.Dual ℝ (Fin 5 → ℝ)),
              UniquePolytopes.AsPrinted.Section14.Split m n K F' ε' s₀ p q) ∧
            ∀ (p q : ℤ → Module.Dual ℝ (Fin 5 → ℝ)),
              UniquePolytopes.AsPrinted.Section14.Split m n K F' ε' s₀ p q →
                (∃ (κ : ℝ), κ ≠ -1 ∧ UniquePolytopes.AsPrinted.Section14.Recurrence m p κ) ∧
                  ∃ (κ' : ℝ), κ' ≠ -1 ∧ UniquePolytopes.AsPrinted.Section14.Recurrence n q κ'
```

Uses: [`UniquePolytopes.AsPrinted.Section14.Admissible`](#def-uniquepolytopes-asprinted-section14-admissible), [`UniquePolytopes.AsPrinted.Section14.Signs`](#def-uniquepolytopes-asprinted-section14-signs), [`UniquePolytopes.AsPrinted.Section14.basic`](#def-uniquepolytopes-asprinted-section14-basic), [`UniquePolytopes.AsPrinted.Section14.Recurrence`](#def-uniquepolytopes-asprinted-section14-recurrence), [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.S`](#def-uniquepolytopes-asprinted-section14-s), [`UniquePolytopes.AsPrinted.Section14.Split`](#def-uniquepolytopes-asprinted-section14-split).

<a id="def-uniquepolytopes-asprinted-section14-eq-14-3-real"></a>
**`UniquePolytopes.AsPrinted.Section14.Eq_14_3_real`** (line 424). Formula (14.3) with real numbers `a, b, A, B, L`. If `F` is the function `A(2x-a)² + B(2z-b)² - L`, then the values of `F` at the end forms `ρ₋, ρ₊, σ₋, σ₊` are
`4A(1+a)`, `4A(2m+1-a)`, `4B(1+b)`, `4B(2n+1-b)`.

```lean
def UniquePolytopes.AsPrinted.Section14.Eq_14_3_real : Prop :=
∀ (m n : ℤ) (a b A B L : ℝ) (F : UniquePolytopes.AsPrinted.Section14.Fn),
  (∀ (x z : ℝ), UniquePolytopes.AsPrinted.Section14.ev F x z = A * (2 * x - a) ^ 2 + B * (2 * z - b) ^ 2 - L) →
    UniquePolytopes.AsPrinted.Section14.rhoM F = 4 * A * (1 + a) ∧
      UniquePolytopes.AsPrinted.Section14.rhoP m F = 4 * A * (2 * ↑m + 1 - a) ∧
        UniquePolytopes.AsPrinted.Section14.sigM F = 4 * B * (1 + b) ∧
          UniquePolytopes.AsPrinted.Section14.sigP n F = 4 * B * (2 * ↑n + 1 - b)
```

Uses: [`UniquePolytopes.AsPrinted.Section14.sigP`](#def-uniquepolytopes-asprinted-section14-sigp), [`UniquePolytopes.AsPrinted.Section14.rhoP`](#def-uniquepolytopes-asprinted-section14-rhop), [`UniquePolytopes.AsPrinted.Section14.Fn`](#def-uniquepolytopes-asprinted-section14-fn-capital), [`UniquePolytopes.AsPrinted.Section14.ev`](#def-uniquepolytopes-asprinted-section14-ev), [`UniquePolytopes.AsPrinted.Section14.sigM`](#def-uniquepolytopes-asprinted-section14-sigm), [`UniquePolytopes.AsPrinted.Section14.rhoM`](#def-uniquepolytopes-asprinted-section14-rhom).

### File `UniquePolytopes/Challenge.lean`

<a id="def-uniquepolytopes-challenge-theorem-1-1"></a>
**`UniquePolytopes.Challenge.Theorem_1_1`** (line 188). **Theorem 1.1.** Let `d ≥ 4`. For each `N ≥ 105 + (d - 4)` there is a projectively unique `d`-polytope with exactly `N` vertices, and all its vertices have rational coordinates.
Hence there are infinitely many combinatorial types of projectively unique `d`-polytopes.

```lean
def UniquePolytopes.Challenge.Theorem_1_1 : Prop :=
∀ (d : ℕ),
  4 ≤ d →
    (∀ (N : ℕ),
        105 + (d - 4) ≤ N →
          ∃ (v : Fin N → Fin d → ℝ),
            UniquePolytopes.Challenge.IsPolytope v ∧
              UniquePolytopes.Challenge.ProjectivelyUnique v ∧ ∀ (i : Fin N) (k : Fin d), ∃ (q : ℚ), v i k = ↑q) ∧
      UniquePolytopes.Challenge.InfinitelyManyTypes fun {ι : Type} (v : ι → Fin d → ℝ) ↦
        UniquePolytopes.Challenge.ProjectivelyUnique v
```

Uses: [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.InfinitelyManyTypes`](VERIFY.md#def-uniquepolytopes-challenge-infinitelymanytypes), [`UniquePolytopes.Challenge.ProjectivelyUnique`](VERIFY.md#def-uniquepolytopes-challenge-projectivelyunique).

<a id="def-uniquepolytopes-challenge-theorem-1-1-version-1"></a>
**`UniquePolytopes.Challenge.Theorem_1_1_version_1`** (line 242). **Theorem 1.1 of version 1 of the paper.** Let `d ≥ 4`. For each `N ≥ 384 + (d - 4)` there is a projectively unique `d`-polytope with exactly `N` vertices.
Hence there are infinitely many combinatorial types of projectively unique `d`-polytopes. Theorem 1.1 of the present version implies it.

```lean
def UniquePolytopes.Challenge.Theorem_1_1_version_1 : Prop :=
∀ (d : ℕ),
  4 ≤ d →
    (∀ (N : ℕ),
        384 + (d - 4) ≤ N →
          ∃ (v : Fin N → Fin d → ℝ),
            UniquePolytopes.Challenge.IsPolytope v ∧ UniquePolytopes.Challenge.ProjectivelyUnique v) ∧
      UniquePolytopes.Challenge.InfinitelyManyTypes fun {ι : Type} (v : ι → Fin d → ℝ) ↦
        UniquePolytopes.Challenge.ProjectivelyUnique v
```

Uses: [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.InfinitelyManyTypes`](VERIFY.md#def-uniquepolytopes-challenge-infinitelymanytypes), [`UniquePolytopes.Challenge.ProjectivelyUnique`](VERIFY.md#def-uniquepolytopes-challenge-projectivelyunique).

### File `UniquePolytopes/Remarks/AcnodeArc.lean`

<a id="def-uniquepolytopes-text-cubic"></a>
**`UniquePolytopes.Text.cubic`** (line 31). The left side of (12.5).

```lean
def UniquePolytopes.Text.cubic : ℝ → ℝ → ℝ :=
fun (ξ ζ : ℝ) ↦ (28 - 20 * ζ) * ξ ^ 2 - 36 * ξ * ζ + (135 - 150 * ξ) * ζ ^ 2
```

<a id="def-uniquepolytopes-text-inframe"></a>
**`UniquePolytopes.Text.InFrame`** (line 34). The frame of Figure 12.3.

```lean
def UniquePolytopes.Text.InFrame : ℝ × ℝ → Prop :=
fun (p : ℝ × ℝ) ↦ -1 / 10 < p.1 ∧ p.1 < 9 / 10 ∧ -2 / 5 < p.2 ∧ p.2 < 3 / 5
```

<a id="def-uniquepolytopes-text-arc"></a>
**`UniquePolytopes.Text.arc`** (line 37). The point of the cubic on the line `ζ = mξ` through `0`.

```lean
def UniquePolytopes.Text.arc : ℝ → ℝ × ℝ :=
fun (m : ℝ) ↦ ((28 - 36 * m + 135 * m ^ 2) / (10 * m * (2 + 15 * m)), (28 - 36 * m + 135 * m ^ 2) / (10 * (2 + 15 * m)))
```

<a id="def-uniquepolytopes-text-mend"></a>
**`UniquePolytopes.Text.mEnd`** (line 40). The upper end of the parameter interval.

```lean
def UniquePolytopes.Text.mEnd : ℝ :=
(126 + √7236) / 270
```

### File `UniquePolytopes/Remarks/AllNodes.lean`

<a id="def-uniquepolytopes-germ-cubs"></a>
**`UniquePolytopes.Germ.cubs`** (line 910). The ab cubics in the 2ab unknowns (x_c, y_c).

```lean
def UniquePolytopes.Germ.cubs : (a b : ℕ) → Fin a × Fin b → MvPolynomial ((Fin a × Fin b) × Fin 2) ℝ :=
fun (a b : ℕ) (c : Fin a × Fin b) ↦
  (MvPolynomial.C 28 - MvPolynomial.C 20 * MvPolynomial.X (c, 1)) * MvPolynomial.X (c, 0) ^ 2 -
      MvPolynomial.C 36 * (MvPolynomial.X (c, 0) * MvPolynomial.X (c, 1)) +
    (MvPolynomial.C 135 - MvPolynomial.C 150 * MvPolynomial.X (c, 0)) * MvPolynomial.X (c, 1) ^ 2
```

<a id="def-uniquepolytopes-germ-dd"></a>
**`UniquePolytopes.Germ.dd`** (line 981). The derivative of f at the real point p in the direction ξ.

```lean
def UniquePolytopes.Germ.dd : {σ : Type} →
  [Fintype σ] → {K : Type} → [inst : Field K] → [Algebra ℝ K] → (σ → ℝ) → MvPolynomial σ ℝ → (σ → K) → K :=
fun {σ : Type} [Fintype σ] {K : Type} [Field K] [Algebra ℝ K] (p : σ → ℝ) (f : MvPolynomial σ ℝ) (ξ : σ → K) ↦
  ∑ s : σ, (algebraMap ℝ K) ((MvPolynomial.aeval p) ((MvPolynomial.pderiv s) f)) * ξ s
```

<a id="def-uniquepolytopes-germ-lin"></a>
**`UniquePolytopes.Germ.lin`** (line 984). The solutions over K of the linearized equations of G at p.

```lean
def UniquePolytopes.Germ.lin : {σ κ : Type} →
  [Fintype σ] →
    (K : Type) → [inst : Field K] → [Algebra ℝ K] → (κ → MvPolynomial σ ℝ) → (σ → ℝ) → Submodule K (σ → K) :=
fun {σ κ : Type} [inst : Fintype σ] (K : Type) [inst_1 : Field K] [inst_2 : Algebra ℝ K] (G : κ → MvPolynomial σ ℝ)
    (p : σ → ℝ) ↦
  { carrier := {ξ : σ → K | ∀ (k : κ), UniquePolytopes.Germ.dd p (G k) ξ = 0},
    add_mem' := @UniquePolytopes.Germ.lin._proof_1 σ κ inst K inst_1 inst_2 G p,
    zero_mem' := UniquePolytopes.Germ.lin._proof_2 K G p, smul_mem' := UniquePolytopes.Germ.lin._proof_3 K G p }
```

Uses: [`UniquePolytopes.Germ.dd`](#def-uniquepolytopes-germ-dd).

<a id="def-uniquepolytopes-germ-mp"></a>
**`UniquePolytopes.Germ.mp`** (line 1398). A real polynomial as a complex polynomial.

```lean
@[reducible] def UniquePolytopes.Germ.mp : {σ : Type} → MvPolynomial σ ℝ → MvPolynomial σ ℂ :=
fun {σ : Type} (f : MvPolynomial σ ℝ) ↦ (MvPolynomial.map (algebraMap ℝ ℂ)) f
```

### File `UniquePolytopes/Remarks/CapTables.lean`

<a id="def-uniquepolytopes-text-residue"></a>
**`UniquePolytopes.Text.residue`** (line 37). The residue of a cell.

```lean
def UniquePolytopes.Text.residue : {n : ℕ} → PT4.Cap.Cl n → ZMod n :=
fun {n : ℕ} (s : PT4.Cap.Cl n) ↦ s.1 - 5 * s.2
```

Uses: [`PT4.Cap.Cl`](#def-pt4-cap-cl).

<a id="def-uniquepolytopes-text-holeresidues"></a>
**`UniquePolytopes.Text.holeResidues`** (line 40). The residues of the cells in the hole of the cap `w`.

```lean
def UniquePolytopes.Text.holeResidues : {n : ℕ} → (Fin 4 → ℝ) → Set (ZMod n) :=
fun {n : ℕ} (w : Fin 4 → ℝ) ↦ UniquePolytopes.Text.residue '' {s : PT4.Cap.Cl n | PT4.PapForm.phi s w < 0}
```

Uses: [`PT4.PapForm.phi`](#def-pt4-papform-phi), [`UniquePolytopes.Text.residue`](#def-uniquepolytopes-text-residue), [`PT4.Cap.Cl`](#def-pt4-cap-cl).

### File `UniquePolytopes/Remarks/ConicRecurrence.lean`

<a id="def-uniquepolytopes-conics-isellipse"></a>
**`UniquePolytopes.Conics.IsEllipse`** (line 32). An ellipse: an affine image of the unit circle.

```lean
def UniquePolytopes.Conics.IsEllipse : Set (ℝ × ℝ) → Prop :=
fun (C : Set (ℝ × ℝ)) ↦ ∃ (γ : ℝ × ℝ ≃ᵃ[ℝ] ℝ × ℝ), C = ⇑γ '' {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 = 1}
```

<a id="def-uniquepolytopes-conics-isparabola"></a>
**`UniquePolytopes.Conics.IsParabola`** (line 35). A parabola: an affine image of `y = x ^ 2`.

```lean
def UniquePolytopes.Conics.IsParabola : Set (ℝ × ℝ) → Prop :=
fun (C : Set (ℝ × ℝ)) ↦ ∃ (γ : ℝ × ℝ ≃ᵃ[ℝ] ℝ × ℝ), C = ⇑γ '' {q : ℝ × ℝ | q.2 = q.1 ^ 2}
```

<a id="def-uniquepolytopes-conics-ishyperbola"></a>
**`UniquePolytopes.Conics.IsHyperbola`** (line 38). A hyperbola: an affine image of `x y = 1`.

```lean
def UniquePolytopes.Conics.IsHyperbola : Set (ℝ × ℝ) → Prop :=
fun (C : Set (ℝ × ℝ)) ↦ ∃ (γ : ℝ × ℝ ≃ᵃ[ℝ] ℝ × ℝ), C = ⇑γ '' {q : ℝ × ℝ | q.1 * q.2 = 1}
```

<a id="def-uniquepolytopes-conics-recurrence"></a>
**`UniquePolytopes.Conics.Recurrence`** (line 41). The recurrence `e_{i-1} + e_{i+1} = κ e_i` for the edges `e_i = α_{i+1} - α_i` of the chain `α_0, …, α_N`.

```lean
def UniquePolytopes.Conics.Recurrence : ℝ → ℕ → (ℕ → ℝ × ℝ) → Prop :=
fun (κ : ℝ) (N : ℕ) (α : ℕ → ℝ × ℝ) ↦
  ∀ (i : ℕ), i + 3 ≤ N → α (i + 1) - α i + (α (i + 3) - α (i + 2)) = κ • (α (i + 2) - α (i + 1))
```

### File `UniquePolytopes/Remarks/Constructions.lean`

<a id="def-uniquepolytopes-remarkforms-simplexvertex"></a>
**`UniquePolytopes.RemarkForms.simplexVertex`** (line 23). The vertices of the standard `d`-simplex: `0` and the unit vectors.

```lean
def UniquePolytopes.RemarkForms.simplexVertex : (d : ℕ) → Option (Fin d) → Fin d → ℝ :=
fun (d : ℕ) (o : Option (Fin d)) ↦ o.elim 0 fun (k : Fin d) ↦ Pi.single k 1
```

<a id="def-uniquepolytopes-remarkforms-simplexproduct"></a>
**`UniquePolytopes.RemarkForms.simplexProduct`** (line 26). The vertices of the Cartesian product of the standard `a`-simplex and the standard `b`-simplex in `ℝ^(a+b)`.

```lean
def UniquePolytopes.RemarkForms.simplexProduct : (a b : ℕ) → Option (Fin a) × Option (Fin b) → Fin (a + b) → ℝ :=
fun (a b : ℕ) (p : Option (Fin a) × Option (Fin b)) ↦
  Fin.append (UniquePolytopes.RemarkForms.simplexVertex a p.1) (UniquePolytopes.RemarkForms.simplexVertex b p.2)
```

Uses: [`UniquePolytopes.RemarkForms.simplexVertex`](#def-uniquepolytopes-remarkforms-simplexvertex).

### File `UniquePolytopes/Remarks/Definitions.lean`

<a id="def-uniquepolytopes-printeddefinitions-p"></a>
**`UniquePolytopes.PrintedDefinitions.P`** (line 51). **Definition 3.3.** `P_{n,T}` is the convex hull of the points `v_t`, `u_r` and the caps in `𝒞`.

```lean
def UniquePolytopes.PrintedDefinitions.P : (n : ℕ) → Finset (ZMod n × ZMod n) → Set (Fin 4 → ℝ) :=
fun (n : ℕ) (T : Finset (ZMod n × ZMod n)) ↦
  (convexHull ℝ)
    (((Set.range fun (t : ZMod n) ↦ UniquePolytopes.Challenge.pair (UniquePolytopes.Challenge.vertex t) 0) ∪
        Set.range fun (r : ZMod n) ↦ UniquePolytopes.Challenge.pair 0 (UniquePolytopes.Challenge.vertex r)) ∪
      UniquePolytopes.Challenge.caps T)
```

Uses: [`UniquePolytopes.Challenge.caps`](VERIFY.md#def-uniquepolytopes-challenge-caps), [`UniquePolytopes.Challenge.pair`](VERIFY.md#def-uniquepolytopes-challenge-pair), [`UniquePolytopes.Challenge.vertex`](VERIFY.md#def-uniquepolytopes-challenge-vertex).

<a id="def-uniquepolytopes-printeddefinitions-iscap"></a>
**`UniquePolytopes.PrintedDefinitions.IsCap`** (line 140). A cap is a function `λ (x - c)² + μ (z - c')² - ρ` with `λ, μ, ρ > 0`.

```lean
def UniquePolytopes.PrintedDefinitions.IsCap : (ℝ → ℝ → ℝ) → Prop :=
fun (w : ℝ → ℝ → ℝ) ↦
  ∃ (l : ℝ) (m : ℝ) (r : ℝ) (c : ℝ) (c' : ℝ),
    0 < l ∧ 0 < m ∧ 0 < r ∧ ∀ (x z : ℝ), w x z = l * (x - c) ^ 2 + m * (z - c') ^ 2 - r
```

<a id="def-uniquepolytopes-printeddefinitions-inf"></a>
**`UniquePolytopes.PrintedDefinitions.InF`** (line 144). The space `ℱ` of the functions `f(x) + g(z)`, where `f` and `g` are polynomials of degree at most `2`.

```lean
def UniquePolytopes.PrintedDefinitions.InF : (ℝ → ℝ → ℝ) → Prop :=
fun (F : ℝ → ℝ → ℝ) ↦
  ∃ (f : Polynomial ℝ) (g : Polynomial ℝ),
    f.natDegree ≤ 2 ∧ g.natDegree ≤ 2 ∧ ∀ (x z : ℝ), F x z = Polynomial.eval x f + Polynomial.eval z g
```

<a id="def-uniquepolytopes-printeddefinitions-columns"></a>
**`UniquePolytopes.PrintedDefinitions.columns`** (line 147). The columns: the numbers in `{0, 1, .., N₁ + 100} ∪ Y`.

```lean
def UniquePolytopes.PrintedDefinitions.columns : ℕ → Set ℝ → Set ℝ :=
fun (N₁ : ℕ) (Y : Set ℝ) ↦ {x : ℝ | ∃ k ≤ N₁ + 100, x = ↑k} ∪ Y
```

<a id="def-uniquepolytopes-printeddefinitions-rows"></a>
**`UniquePolytopes.PrintedDefinitions.rows`** (line 150). The rows: the numbers `0, 1, .., M₁ + 100`.

```lean
def UniquePolytopes.PrintedDefinitions.rows : ℕ → Set ℝ :=
fun (M₁ : ℕ) ↦ {z : ℝ | ∃ k ≤ M₁ + 100, z = ↑k}
```

<a id="def-uniquepolytopes-printeddefinitions-hole"></a>
**`UniquePolytopes.PrintedDefinitions.hole`** (line 153). The hole of `w`: the cells with `w < 0`.

```lean
def UniquePolytopes.PrintedDefinitions.hole : Set ℝ → Set ℝ → (ℝ → ℝ → ℝ) → Set (ℝ × ℝ) :=
fun (S R : Set ℝ) (w : ℝ → ℝ → ℝ) ↦ {p : ℝ × ℝ | p.1 ∈ S ∧ p.2 ∈ R ∧ w p.1 p.2 < 0}
```

<a id="def-uniquepolytopes-printeddefinitions-rim"></a>
**`UniquePolytopes.PrintedDefinitions.rim`** (line 156). The rim of `w`: the cells with `w = 0`.

```lean
def UniquePolytopes.PrintedDefinitions.rim : Set ℝ → Set ℝ → (ℝ → ℝ → ℝ) → Set (ℝ × ℝ) :=
fun (S R : Set ℝ) (w : ℝ → ℝ → ℝ) ↦ {p : ℝ × ℝ | p.1 ∈ S ∧ p.2 ∈ R ∧ w p.1 p.2 = 0}
```

<a id="def-uniquepolytopes-printeddefinitions-next"></a>
**`UniquePolytopes.PrintedDefinitions.Next`** (line 159). `x'` comes after `x` in the cyclic order of `S`: it is the next larger element, or `x` is the last element and `x'` is the first.

```lean
def UniquePolytopes.PrintedDefinitions.Next : (S : Set ℝ) → ↑S → ↑S → Prop :=
fun (S : Set ℝ) (x x' : ↑S) ↦ (x < x' ∧ ∀ (y : ↑S), ¬(x < y ∧ y < x')) ∨ (∀ (y : ↑S), y ≤ x) ∧ ∀ (y : ↑S), x' ≤ y
```

<a id="def-uniquepolytopes-printeddefinitions-ispolygon"></a>
**`UniquePolytopes.PrintedDefinitions.IsPolygon`** (line 162). The points `α_x` are the vertices of a convex polygon in the cyclic order of `S`: for neighbours `x, x'` some affine function is `≥ 0` at all points, and it is `0` exactly at `α_x` and `α_{x'}`.

```lean
def UniquePolytopes.PrintedDefinitions.IsPolygon : (S : Set ℝ) → (↑S → ℝ × ℝ) → Prop :=
fun (S : Set ℝ) (α : ↑S → ℝ × ℝ) ↦
  ∀ (x x' : ↑S),
    UniquePolytopes.PrintedDefinitions.Next S x x' →
      ∃ (f : ℝ × ℝ →ᵃ[ℝ] ℝ), ∀ (y : ↑S), 0 ≤ f (α y) ∧ (f (α y) = 0 ↔ y = x ∨ y = x')
```

Uses: [`UniquePolytopes.PrintedDefinitions.Next`](#def-uniquepolytopes-printeddefinitions-next).

<a id="def-uniquepolytopes-printeddefinitions-arithmeticsystem"></a>
**`UniquePolytopes.PrintedDefinitions.ArithmeticSystem`** (line 167). **Definition 10.1**, in the words of the paper: an arithmetic system.

```lean
structure UniquePolytopes.PrintedDefinitions.ArithmeticSystem (N₁ M₁ : ℕ) (Y : Set ℝ) (C₁ : Set (ℝ → ℝ → ℝ)) : Prop
number of parameters: 4
fields:
  UniquePolytopes.PrintedDefinitions.ArithmeticSystem.one_le : 1 ≤ N₁ ∧ 1 ≤ M₁
  UniquePolytopes.PrintedDefinitions.ArithmeticSystem.finite_Y : Y.Finite
  UniquePolytopes.PrintedDefinitions.ArithmeticSystem.mem_Y : ∀ y ∈ Y, 0 < y ∧ y < ↑N₁ ∧ ∀ (k : ℤ), y ≠ ↑k
  UniquePolytopes.PrintedDefinitions.ArithmeticSystem.finite_C : C₁.Finite
  UniquePolytopes.PrintedDefinitions.ArithmeticSystem.cap : ∀ w ∈ C₁, UniquePolytopes.PrintedDefinitions.IsCap w
  UniquePolytopes.PrintedDefinitions.ArithmeticSystem.A1 : ∀ w ∈ C₁, ∀ (x z : ℝ), ↑N₁ ≤ x ∨ ↑M₁ ≤ z → 0 < w x z
  UniquePolytopes.PrintedDefinitions.ArithmeticSystem.A2 : (∀ w ∈ C₁,
        (UniquePolytopes.PrintedDefinitions.hole (UniquePolytopes.PrintedDefinitions.columns N₁ Y)
            (UniquePolytopes.PrintedDefinitions.rows M₁) w).Nonempty) ∧
      (∀ w ∈ C₁,
          ∀ w' ∈ C₁,
            w ≠ w' →
              Disjoint
                (UniquePolytopes.PrintedDefinitions.hole (UniquePolytopes.PrintedDefinitions.columns N₁ Y)
                  (UniquePolytopes.PrintedDefinitions.rows M₁) w)
                (UniquePolytopes.PrintedDefinitions.hole (UniquePolytopes.PrintedDefinitions.columns N₁ Y)
                  (UniquePolytopes.PrintedDefinitions.rows M₁) w')) ∧
        ∀ w ∈ C₁,
          ∀ w' ∈ C₁,
            Disjoint
              (UniquePolytopes.PrintedDefinitions.rim (UniquePolytopes.PrintedDefinitions.columns N₁ Y)
                (UniquePolytopes.PrintedDefinitions.rows M₁) w)
              (UniquePolytopes.PrintedDefinitions.hole (UniquePolytopes.PrintedDefinitions.columns N₁ Y)
                (UniquePolytopes.PrintedDefinitions.rows M₁) w')
  UniquePolytopes.PrintedDefinitions.ArithmeticSystem.A3 : ∀ w ∈ C₁,
      ∀ (F : ℝ → ℝ → ℝ),
        UniquePolytopes.PrintedDefinitions.InF F →
          (∀
              p ∈
                UniquePolytopes.PrintedDefinitions.rim (UniquePolytopes.PrintedDefinitions.columns N₁ Y)
                  (UniquePolytopes.PrintedDefinitions.rows M₁) w,
              F p.1 p.2 = 0) →
            ∃ (k : ℝ), ∀ (x z : ℝ), F x z = k * w x z
  UniquePolytopes.PrintedDefinitions.ArithmeticSystem.A4 : ∀
      (α : ↑(UniquePolytopes.PrintedDefinitions.columns N₁ Y) → ℝ × ℝ),
      UniquePolytopes.PrintedDefinitions.IsPolygon (UniquePolytopes.PrintedDefinitions.columns N₁ Y) α →
        (∀ (x : ↑(UniquePolytopes.PrintedDefinitions.columns N₁ Y)) (k : ℕ), ↑x = ↑k → α x = (↑k, ↑k ^ 2)) →
          (∀ w ∈ C₁,
              ∃ (f : ℝ × ℝ →ᵃ[ℝ] ℝ) (g : Polynomial ℝ),
                g.natDegree ≤ 2 ∧
                  (∀ (x : ↑(UniquePolytopes.PrintedDefinitions.columns N₁ Y)),
                      ∀ z ∈ UniquePolytopes.PrintedDefinitions.rows M₁,
                        w (↑x) z = 0 → f (α x) + Polynomial.eval z g = 0) ∧
                    ∃ (x : ↑(UniquePolytopes.PrintedDefinitions.columns N₁ Y)),
                      ∃ z ∈ UniquePolytopes.PrintedDefinitions.rows M₁, f (α x) + Polynomial.eval z g ≠ 0) →
            ∀ (x : ↑(UniquePolytopes.PrintedDefinitions.columns N₁ Y)), ↑x ∈ Y → α x = (↑x, ↑x ^ 2)
constructor:
  UniquePolytopes.PrintedDefinitions.ArithmeticSystem.mk {N₁ M₁ : ℕ} {Y : Set ℝ} {C₁ : Set (ℝ → ℝ → ℝ)}
    (one_le : 1 ≤ N₁ ∧ 1 ≤ M₁) (finite_Y : Y.Finite) (mem_Y : ∀ y ∈ Y, 0 < y ∧ y < ↑N₁ ∧ ∀ (k : ℤ), y ≠ ↑k)
    (finite_C : C₁.Finite) (cap : ∀ w ∈ C₁, UniquePolytopes.PrintedDefinitions.IsCap w)
    (A1 : ∀ w ∈ C₁, ∀ (x z : ℝ), ↑N₁ ≤ x ∨ ↑M₁ ≤ z → 0 < w x z)
    (A2 :
      (∀ w ∈ C₁,
          (UniquePolytopes.PrintedDefinitions.hole (UniquePolytopes.PrintedDefinitions.columns N₁ Y)
              (UniquePolytopes.PrintedDefinitions.rows M₁) w).Nonempty) ∧
        (∀ w ∈ C₁,
            ∀ w' ∈ C₁,
              w ≠ w' →
                Disjoint
                  (UniquePolytopes.PrintedDefinitions.hole (UniquePolytopes.PrintedDefinitions.columns N₁ Y)
                    (UniquePolytopes.PrintedDefinitions.rows M₁) w)
                  (UniquePolytopes.PrintedDefinitions.hole (UniquePolytopes.PrintedDefinitions.columns N₁ Y)
                    (UniquePolytopes.PrintedDefinitions.rows M₁) w')) ∧
          ∀ w ∈ C₁,
            ∀ w' ∈ C₁,
              Disjoint
                (UniquePolytopes.PrintedDefinitions.rim (UniquePolytopes.PrintedDefinitions.columns N₁ Y)
                  (UniquePolytopes.PrintedDefinitions.rows M₁) w)
                (UniquePolytopes.PrintedDefinitions.hole (UniquePolytopes.PrintedDefinitions.columns N₁ Y)
                  (UniquePolytopes.PrintedDefinitions.rows M₁) w'))
    (A3 :
      ∀ w ∈ C₁,
        ∀ (F : ℝ → ℝ → ℝ),
          UniquePolytopes.PrintedDefinitions.InF F →
            (∀
                p ∈
                  UniquePolytopes.PrintedDefinitions.rim (UniquePolytopes.PrintedDefinitions.columns N₁ Y)
                    (UniquePolytopes.PrintedDefinitions.rows M₁) w,
                F p.1 p.2 = 0) →
              ∃ (k : ℝ), ∀ (x z : ℝ), F x z = k * w x z)
    (A4 :
      ∀ (α : ↑(UniquePolytopes.PrintedDefinitions.columns N₁ Y) → ℝ × ℝ),
        UniquePolytopes.PrintedDefinitions.IsPolygon (UniquePolytopes.PrintedDefinitions.columns N₁ Y) α →
          (∀ (x : ↑(UniquePolytopes.PrintedDefinitions.columns N₁ Y)) (k : ℕ), ↑x = ↑k → α x = (↑k, ↑k ^ 2)) →
            (∀ w ∈ C₁,
                ∃ (f : ℝ × ℝ →ᵃ[ℝ] ℝ) (g : Polynomial ℝ),
                  g.natDegree ≤ 2 ∧
                    (∀ (x : ↑(UniquePolytopes.PrintedDefinitions.columns N₁ Y)),
                        ∀ z ∈ UniquePolytopes.PrintedDefinitions.rows M₁,
                          w (↑x) z = 0 → f (α x) + Polynomial.eval z g = 0) ∧
                      ∃ (x : ↑(UniquePolytopes.PrintedDefinitions.columns N₁ Y)),
                        ∃ z ∈ UniquePolytopes.PrintedDefinitions.rows M₁, f (α x) + Polynomial.eval z g ≠ 0) →
              ∀ (x : ↑(UniquePolytopes.PrintedDefinitions.columns N₁ Y)), ↑x ∈ Y → α x = (↑x, ↑x ^ 2)) :
    UniquePolytopes.PrintedDefinitions.ArithmeticSystem N₁ M₁ Y C₁
```

Uses: [`UniquePolytopes.PrintedDefinitions.IsCap`](#def-uniquepolytopes-printeddefinitions-iscap), [`UniquePolytopes.PrintedDefinitions.rim`](#def-uniquepolytopes-printeddefinitions-rim), [`UniquePolytopes.PrintedDefinitions.hole`](#def-uniquepolytopes-printeddefinitions-hole), [`UniquePolytopes.PrintedDefinitions.rows`](#def-uniquepolytopes-printeddefinitions-rows), [`UniquePolytopes.PrintedDefinitions.columns`](#def-uniquepolytopes-printeddefinitions-columns), [`UniquePolytopes.PrintedDefinitions.IsPolygon`](#def-uniquepolytopes-printeddefinitions-ispolygon), [`UniquePolytopes.PrintedDefinitions.InF`](#def-uniquepolytopes-printeddefinitions-inf).

<a id="def-uniquepolytopes-printeddefinitions-isolatedwith"></a>
**`UniquePolytopes.PrintedDefinitions.IsolatedWith`** (line 417). Isolated over `ℂ`, for given facet forms: the condition that Definition 12.1 prints.

```lean
def UniquePolytopes.PrintedDefinitions.IsolatedWith : {ι : Type} →
  {d : ℕ} →
    (v : ι → Fin d → ℝ) →
      (UniquePolytopes.Challenge.Facet v → ℝ) → (UniquePolytopes.Challenge.Facet v → Fin d → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (b : UniquePolytopes.Challenge.Facet v → ℝ)
    (a : UniquePolytopes.Challenge.Facet v → Fin d → ℝ) ↦
  ∃ (h : MvPolynomial ((ι ⊕ UniquePolytopes.Challenge.Facet v) × Fin (d + 1)) ℂ),
    (MvPolynomial.eval
            (UniquePolytopes.Challenge.coordinates (UniquePolytopes.Challenge.vertexVector v)
              fun (F : UniquePolytopes.Challenge.Facet v) ↦ UniquePolytopes.Challenge.formVector (b F) (a F)))
          h ≠
        0 ∧
      ∀ (x' : ι → Fin (d + 1) → ℂ) (a' : UniquePolytopes.Challenge.Facet v → Fin (d + 1) → ℂ),
        (∀ (F : UniquePolytopes.Challenge.Facet v), ∀ i ∈ ↑F, a' F ⬝ᵥ x' i = 0) →
          (MvPolynomial.eval (UniquePolytopes.Challenge.coordinates x' a')) h ≠ 0 →
            UniquePolytopes.Challenge.SystemEquiv (UniquePolytopes.Challenge.vertexVector v)
              (fun (F : UniquePolytopes.Challenge.Facet v) ↦ UniquePolytopes.Challenge.formVector (b F) (a F)) x' a'
```

Uses: [`UniquePolytopes.Challenge.vertexVector`](VERIFY.md#def-uniquepolytopes-challenge-vertexvector), [`UniquePolytopes.Challenge.coordinates`](VERIFY.md#def-uniquepolytopes-challenge-coordinates), [`UniquePolytopes.Challenge.Facet`](VERIFY.md#def-uniquepolytopes-challenge-facet), [`UniquePolytopes.Challenge.SystemEquiv`](VERIFY.md#def-uniquepolytopes-challenge-systemequiv), [`UniquePolytopes.Challenge.IsFace`](VERIFY.md#def-uniquepolytopes-challenge-isface), [`UniquePolytopes.Challenge.formVector`](VERIFY.md#def-uniquepolytopes-challenge-formvector).

### File `UniquePolytopes/Remarks/DegreeCountFloor.lean`

<a id="def-uniquepolytopes-printedforms-rootfield"></a>
**`UniquePolytopes.PrintedForms.rootField`** (line 33). The real field `ℚ(2^(1/2^k))`.

```lean
def UniquePolytopes.PrintedForms.rootField : ℕ → Subfield ℝ :=
fun (k : ℕ) ↦ ℚ⟮2 ^ (1 / 2 ^ k)⟯.toSubfield
```

<a id="def-uniquepolytopes-printedforms-manytypes"></a>
**`UniquePolytopes.PrintedForms.ManyTypes`** (line 36). There are at least `N^((4-ε)N)` combinatorial types of projectively unique `4`-polytopes with exactly `N` vertices and with the least field of realization `K`.

```lean
def UniquePolytopes.PrintedForms.ManyTypes : ℝ → ℕ → Subfield ℝ → Prop :=
fun (ε : ℝ) (N : ℕ) (K : Subfield ℝ) ↦
  ∃ (n : ℕ) (V : Fin n → Type) (x : (t : Fin n) → Fintype (V t)) (v : (t : Fin n) → V t → Fin 4 → ℝ),
    ↑N ^ ((4 - ε) * ↑N) ≤ ↑n ∧
      (∀ (t : Fin n),
          UniquePolytopes.Challenge.IsPolytope (v t) ∧
            UniquePolytopes.Challenge.ProjectivelyUnique (v t) ∧
              Fintype.card (V t) = N ∧
                ∀ (L : Subfield ℝ), UniquePolytopes.Challenge.HasRealizationOver (v t) L ↔ K ≤ L) ∧
        ∀ (t t' : Fin n), t ≠ t' → ¬UniquePolytopes.Challenge.CombEquiv (v t) (v t')
```

Uses: [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`UniquePolytopes.Challenge.CombEquiv`](VERIFY.md#def-uniquepolytopes-challenge-combequiv), [`UniquePolytopes.Challenge.HasRealizationOver`](VERIFY.md#def-uniquepolytopes-challenge-hasrealizationover), [`UniquePolytopes.Challenge.ProjectivelyUnique`](VERIFY.md#def-uniquepolytopes-challenge-projectivelyunique).

### File `UniquePolytopes/Remarks/DisjointHoles.lean`

<a id="def-uniquepolytopes-text-holeof"></a>
**`UniquePolytopes.Text.holeOf`** (line 23). The hole of a cap: the cells with a negative value.

```lean
def UniquePolytopes.Text.holeOf : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → PT4.Arith.Ell → Set (ℕ × ℕ) :=
fun (n m : ℕ) (x z : ℕ → ℝ) (w : PT4.Arith.Ell) ↦ {c : ℕ × ℕ | c.1 < n ∧ c.2 < m ∧ w.F (x c.1) (z c.2) < 0}
```

Uses: [`PT4.Arith.Ell.F`](#def-pt4-arith-ell-f), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

### File `UniquePolytopes/Remarks/FacetPoints.lean`

<a id="def-uniquepolytopes-text-isvert"></a>
**`UniquePolytopes.Text.IsVert`** (line 31). The vertices `(k,k²)` of the polygon `𝒜`.

```lean
def UniquePolytopes.Text.IsVert : ℕ → ℝ × ℝ → Prop :=
fun (N : ℕ) (y : ℝ × ℝ) ↦ ∃ k ≤ N, y = (↑k, ↑k ^ 2)
```

<a id="def-uniquepolytopes-text-insideside"></a>
**`UniquePolytopes.Text.InsideSide`** (line 34). `y` is inside the side of `𝒜` between two consecutive vertices.

```lean
def UniquePolytopes.Text.InsideSide : ℕ → ℝ × ℝ → Prop :=
fun (N : ℕ) (y : ℝ × ℝ) ↦
  (∃ k < N, y ∈ openSegment ℝ (↑k, ↑k ^ 2) (↑(k + 1), ↑(k + 1) ^ 2)) ∨ y ∈ openSegment ℝ (0, 0) (↑N, ↑N ^ 2)
```

<a id="def-uniquepolytopes-text-vvec"></a>
**`UniquePolytopes.Text.vVec`** (line 171). The function `v_t` as the vector of its coefficients of `1, x, x², z, z²`.

```lean
def UniquePolytopes.Text.vVec : ℕ → ℕ → Fin 5 → ℝ :=
fun (N t : ℕ) ↦ if t < N then ![↑t * (↑t + 1), -(2 * ↑t + 1), 1, 0, 0] else ![0, ↑N, -1, 0, 0]
```

<a id="def-uniquepolytopes-text-uvec"></a>
**`UniquePolytopes.Text.uVec`** (line 173). The function `u_r` as the vector of its coefficients of `1, x, x², z, z²`.

```lean
def UniquePolytopes.Text.uVec : ℕ → ℕ → Fin 5 → ℝ :=
fun (M r : ℕ) ↦ if r < M then ![↑r * (↑r + 1), 0, 0, -(2 * ↑r + 1), 1] else ![0, 0, 0, ↑M, -1]
```

<a id="def-uniquepolytopes-text-tilde"></a>
**`UniquePolytopes.Text.tilde`** (line 175). The affine function of the two points `(y, y')` that has the five coefficients `e`.

```lean
def UniquePolytopes.Text.tilde : (Fin 5 → ℝ) → (ℝ × ℝ) × ℝ × ℝ → ℝ :=
fun (e : Fin 5 → ℝ) (q : (ℝ × ℝ) × ℝ × ℝ) ↦ e 0 + e 1 * q.1.1 + e 2 * q.1.2 + e 3 * q.2.1 + e 4 * q.2.2
```

### File `UniquePolytopes/Remarks/FacetVertices.lean`

<a id="def-uniquepolytopes-text-fnp"></a>
**`UniquePolytopes.Text.fnP`** (line 29). The function of the vertex `y` of `P(a,b)`, as the vector of its coefficients of `1, x, x², z, z²`.

```lean
@[reducible] def UniquePolytopes.Text.fnP : (a b : ℕ) → PL.U3.NmP a b → Fin 5 → ℝ :=
fun (a b : ℕ) (y : PL.U3.NmP a b) ↦
  PT4.PapForm.vec8 (PT4.Arith.nn (17 * a + 1) ∅) (PT4.Arith.mm (14 * b + 1)) (PT4.Arith.col (17 * a + 1) ∅)
    PT4.PapForm.row (PT4.PapForm.CCab a b) y
```

Uses: [`PT4.Arith.mm`](#def-pt4-arith-mm), [`PT4.PapForm.row`](#def-pt4-papform-row), [`PT4.PapForm.vec8`](#def-pt4-papform-vec8), [`PL.U3.NmP`](#def-pl-u3-nmp), [`PT4.Arith.col`](#def-pt4-arith-col), [`PT4.PapForm.CCab`](#def-pt4-papform-ccab), [`PT4.Arith.nn`](#def-pt4-arith-nn).

<a id="def-uniquepolytopes-text-belongsto"></a>
**`UniquePolytopes.Text.BelongsTo`** (line 32). The set `Z` of vertices of `P(a,b)` belongs to the point `q = (y,y')`: `F̃(q) ≥ 0` for the function `F` of each vertex, and `F̃(q) = 0` exactly for the vertices in `Z`.

```lean
def UniquePolytopes.Text.BelongsTo : (a b : ℕ) → Set (PL.U3.NmP a b) → (ℝ × ℝ) × ℝ × ℝ → Prop :=
fun (a b : ℕ) (Z : Set (PL.U3.NmP a b)) (q : (ℝ × ℝ) × ℝ × ℝ) ↦
  ∀ (y : PL.U3.NmP a b),
    0 ≤ UniquePolytopes.Text.tilde (UniquePolytopes.Text.fnP a b y) q ∧
      (UniquePolytopes.Text.tilde (UniquePolytopes.Text.fnP a b y) q = 0 ↔ y ∈ Z)
```

Uses: [`UniquePolytopes.Text.fnP`](#def-uniquepolytopes-text-fnp), [`PL.U3.NmP`](#def-pl-u3-nmp), [`UniquePolytopes.Text.tilde`](#def-uniquepolytopes-text-tilde).

### File `UniquePolytopes/Remarks/FirstOrderFlexes.lean`

<a id="def-uniquepolytopes-strength-xv"></a>
**`UniquePolytopes.Strength.xv`** (line 38). The vector `x_i = (1, p_i)` in `ℝ^5`.

```lean
def UniquePolytopes.Strength.xv : {ι : Type} → (ι → Fin 4 → ℝ) → ι → Fin 5 → ℝ :=
fun {ι : Type} (v : ι → Fin 4 → ℝ) (i : ι) ↦ Fin.cons 1 (v i)
```

<a id="def-uniquepolytopes-strength-av"></a>
**`UniquePolytopes.Strength.av`** (line 41). The coefficients of the form of the facet `F`.

```lean
def UniquePolytopes.Strength.av : {ι : Type} →
  (v : ι → Fin 4 → ℝ) →
    (UniquePolytopes.Challenge.Facet v → ℝ) →
      (UniquePolytopes.Challenge.Facet v → Fin 4 → ℝ) → UniquePolytopes.Challenge.Facet v → Fin 5 → ℝ :=
fun {ι : Type} (v : ι → Fin 4 → ℝ) (b : UniquePolytopes.Challenge.Facet v → ℝ)
    (a : UniquePolytopes.Challenge.Facet v → Fin 4 → ℝ) (F : UniquePolytopes.Challenge.Facet v) ↦
  Fin.cons (b F) (a F)
```

Uses: [`UniquePolytopes.Challenge.Facet`](VERIFY.md#def-uniquepolytopes-challenge-facet).

<a id="def-uniquepolytopes-strength-flexes"></a>
**`UniquePolytopes.Strength.flexes`** (line 44). The first-order flexes: families of vectors `X_i` and forms `A_F` with `A_F(x_i) + a_F(X_i) = 0` if `p_i` is on `F`.

```lean
def UniquePolytopes.Strength.flexes : {ι : Type} →
  (v : ι → Fin 4 → ℝ) →
    (UniquePolytopes.Challenge.Facet v → ℝ) →
      (UniquePolytopes.Challenge.Facet v → Fin 4 → ℝ) →
        Submodule ℝ ((ι → Fin 5 → ℝ) × (UniquePolytopes.Challenge.Facet v → Fin 5 → ℝ)) :=
fun {ι : Type} (v : ι → Fin 4 → ℝ) (b : UniquePolytopes.Challenge.Facet v → ℝ)
    (a : UniquePolytopes.Challenge.Facet v → Fin 4 → ℝ) ↦
  {
    carrier :=
      {p : (ι → Fin 5 → ℝ) × (UniquePolytopes.Challenge.Facet v → Fin 5 → ℝ) |
        ∀ (F : UniquePolytopes.Challenge.Facet v),
          ∀ i ∈ ↑F, p.2 F ⬝ᵥ UniquePolytopes.Strength.xv v i + UniquePolytopes.Strength.av v b a F ⬝ᵥ p.1 i = 0},
    add_mem' := @UniquePolytopes.Strength.flexes._proof_1 ι v b a,
    zero_mem' := UniquePolytopes.Strength.flexes._proof_2 v b a,
    smul_mem' := UniquePolytopes.Strength.flexes._proof_3 v b a }
```

Uses: [`UniquePolytopes.Strength.xv`](#def-uniquepolytopes-strength-xv), [`UniquePolytopes.Strength.av`](#def-uniquepolytopes-strength-av), [`UniquePolytopes.Challenge.Facet`](VERIFY.md#def-uniquepolytopes-challenge-facet), [`UniquePolytopes.Challenge.IsFace`](VERIFY.md#def-uniquepolytopes-challenge-isface).

<a id="def-uniquepolytopes-strength-trivialmap"></a>
**`UniquePolytopes.Strength.trivialMap`** (line 57). The first-order change of all `x_i, a_F` under a linear map `1 + g` and factors `1 + c_i`, `1 + d_F`.

```lean
def UniquePolytopes.Strength.trivialMap : {ι : Type} →
  (v : ι → Fin 4 → ℝ) →
    (UniquePolytopes.Challenge.Facet v → ℝ) →
      (UniquePolytopes.Challenge.Facet v → Fin 4 → ℝ) →
        Matrix (Fin 5) (Fin 5) ℝ × (ι → ℝ) × (UniquePolytopes.Challenge.Facet v → ℝ) →ₗ[ℝ]
          (ι → Fin 5 → ℝ) × (UniquePolytopes.Challenge.Facet v → Fin 5 → ℝ) :=
fun {ι : Type} (v : ι → Fin 4 → ℝ) (b : UniquePolytopes.Challenge.Facet v → ℝ)
    (a : UniquePolytopes.Challenge.Facet v → Fin 4 → ℝ) ↦
  {
    toFun := fun (q : Matrix (Fin 5) (Fin 5) ℝ × (ι → ℝ) × (UniquePolytopes.Challenge.Facet v → ℝ)) ↦
      (fun (i : ι) ↦ q.1.mulVec (UniquePolytopes.Strength.xv v i) + q.2.1 i • UniquePolytopes.Strength.xv v i,
        fun (F : UniquePolytopes.Challenge.Facet v) ↦
        q.2.2 F • UniquePolytopes.Strength.av v b a F - Matrix.vecMul (UniquePolytopes.Strength.av v b a F) q.1),
    map_add' := UniquePolytopes.Strength.trivialMap._proof_1 v b a,
    map_smul' := UniquePolytopes.Strength.trivialMap._proof_2 v b a }
```

Uses: [`UniquePolytopes.Strength.xv`](#def-uniquepolytopes-strength-xv), [`UniquePolytopes.Strength.av`](#def-uniquepolytopes-strength-av), [`UniquePolytopes.Challenge.Facet`](VERIFY.md#def-uniquepolytopes-challenge-facet).

<a id="def-uniquepolytopes-strength-trivialflexes"></a>
**`UniquePolytopes.Strength.trivialFlexes`** (line 73). The trivial first-order flexes.

```lean
def UniquePolytopes.Strength.trivialFlexes : {ι : Type} →
  (v : ι → Fin 4 → ℝ) →
    (UniquePolytopes.Challenge.Facet v → ℝ) →
      (UniquePolytopes.Challenge.Facet v → Fin 4 → ℝ) →
        Submodule ℝ ((ι → Fin 5 → ℝ) × (UniquePolytopes.Challenge.Facet v → Fin 5 → ℝ)) :=
fun {ι : Type} (v : ι → Fin 4 → ℝ) (b : UniquePolytopes.Challenge.Facet v → ℝ)
    (a : UniquePolytopes.Challenge.Facet v → Fin 4 → ℝ) ↦
  (UniquePolytopes.Strength.trivialMap v b a).range
```

Uses: [`UniquePolytopes.Challenge.Facet`](VERIFY.md#def-uniquepolytopes-challenge-facet), [`UniquePolytopes.Strength.trivialMap`](#def-uniquepolytopes-strength-trivialmap).

### File `UniquePolytopes/Remarks/FlexOrder.lean`

<a id="def-pt4-ger-fam"></a>
**`PT4.Ger.Fam`** (line 38). The families of vectors x_i(t) and forms a_Z(t) through the realization that solve the incidence equations up to order k (modulo t^(k+1)).

```lean
structure PT4.Ger.Fam {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (a : PT4.GConv.Fac v → Fin (d + 1) → ℝ) (k : ℕ)
  (x : V → Fin (d + 1) → Polynomial ℝ) (α : PT4.GConv.Fac v → Fin (d + 1) → Polynomial ℝ) : Prop
number of parameters: 7
fields:
  PT4.Ger.Fam.x0 : ∀ (i : V) (j : Fin (d + 1)), (x i j).coeff 0 = PT4.LocSch.hz (v i) j
  PT4.Ger.Fam.a0 : ∀ (Z : PT4.GConv.Fac v) (j : Fin (d + 1)), (α Z j).coeff 0 = a Z j
  PT4.Ger.Fam.inc : ∀ (Z : PT4.GConv.Fac v), ∀ i ∈ ↑Z, Polynomial.X ^ (k + 1) ∣ ∑ j : Fin (d + 1), α Z j * x i j
constructor:
  PT4.Ger.Fam.mk {V : Type} {d : ℕ} {v : V → Fin d → ℝ} {a : PT4.GConv.Fac v → Fin (d + 1) → ℝ} {k : ℕ}
    {x : V → Fin (d + 1) → Polynomial ℝ} {α : PT4.GConv.Fac v → Fin (d + 1) → Polynomial ℝ}
    (x0 : ∀ (i : V) (j : Fin (d + 1)), (x i j).coeff 0 = PT4.LocSch.hz (v i) j)
    (a0 : ∀ (Z : PT4.GConv.Fac v) (j : Fin (d + 1)), (α Z j).coeff 0 = a Z j)
    (inc : ∀ (Z : PT4.GConv.Fac v), ∀ i ∈ ↑Z, Polynomial.X ^ (k + 1) ∣ ∑ j : Fin (d + 1), α Z j * x i j) :
    PT4.Ger.Fam v a k x α
```

Uses: [`PT4Fin.IsFacet`](#def-pt4fin-isfacet), [`PT4.GConv.Fac`](#def-pt4-gconv-fac), [`PT4.LocSch.hz`](#def-pt4-locsch-hz).

<a id="def-pt4-ger-triv"></a>
**`PT4.Ger.Triv`** (line 44). The trivial first-order flexes: ξ_i = A x_i + s_i x_i and η_Z = - a_Z ∘ A + t_Z a_Z.

```lean
def PT4.Ger.Triv : {V : Type} →
  {d : ℕ} →
    (v : V → Fin d → ℝ) →
      (PT4.GConv.Fac v → Fin (d + 1) → ℝ) → (V → Fin (d + 1) → ℝ) → (PT4.GConv.Fac v → Fin (d + 1) → ℝ) → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (a : PT4.GConv.Fac v → Fin (d + 1) → ℝ) (ξ : V → Fin (d + 1) → ℝ)
    (η : PT4.GConv.Fac v → Fin (d + 1) → ℝ) ↦
  ∃ (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (s : V → ℝ) (t : PT4.GConv.Fac v → ℝ),
    (∀ (i : V), ξ i = A.mulVec (PT4.LocSch.hz (v i)) + s i • PT4.LocSch.hz (v i)) ∧
      ∀ (Z : PT4.GConv.Fac v), η Z = -Matrix.vecMul (a Z) A + t Z • a Z
```

Uses: [`PT4.GConv.Fac`](#def-pt4-gconv-fac), [`PT4.LocSch.hz`](#def-pt4-locsch-hz).

<a id="def-pt4-ger-powrep"></a>
**`PT4.Ger.PowRep`** (line 177). The classes of realizations of v over all test rings are the solutions of y^m = 0, naturally.

```lean
def PT4.Ger.PowRep : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → ℕ → Prop :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (m : ℕ) ↦
  ∃ (f :
    (A : Type) →
      [inst : CommRing A] →
        [inst_1 : Algebra ℝ A] → (L : PT4.LocSch.Loc A) → { y : A // y ^ m = 0 } → PT4.LocSch.Def L v),
    (∀ (A : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] (L : PT4.LocSch.Loc A), Function.Bijective (f A L)) ∧
      ∀ (A B : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] [inst_2 : CommRing B] [inst_3 : Algebra ℝ B]
        (LA : PT4.LocSch.Loc A) (LB : PT4.LocSch.Loc B) (φ : A →ₐ[ℝ] B) (hφ : ∀ (a : A), LB.π (φ a) = LA.π a)
        (y : { y : A // y ^ m = 0 }), PT4.LocSch.dmap φ hφ v (f A LA y) = f B LB (PT4.LocSb.powMap m φ y)
```

Uses: [`PT4.LocSch.Loc`](#def-pt4-locsch-loc), [`PT4.LocSch.Def`](#def-pt4-locsch-def), [`PT4.LocSb.powMap`](#def-pt4-locsb-powmap), [`PT4.LocSch.dmap`](#def-pt4-locsch-dmap).

### File `UniquePolytopes/Remarks/FreeSum.lean`

<a id="def-uniquepolytopes-text-isgon"></a>
**`UniquePolytopes.Text.IsGon`** (line 34). The points `A_t`, in cyclic order, are the vertices of a convex `n`-gon in a plane of `ℝ^d`; its sides are the segments `[A_{t-1}, A_t]`.

```lean
structure UniquePolytopes.Text.IsGon {d n : ℕ} (A : ZMod n → Fin d → ℝ) : Prop
number of parameters: 3
fields:
  UniquePolytopes.Text.IsGon.three : 3 ≤ n
  UniquePolytopes.Text.IsGon.plane : Module.finrank ℝ ↥(vectorSpan ℝ (Set.range A)) = 2
  UniquePolytopes.Text.IsGon.side : ∀ (t : ZMod n),
      ∃ (f : (Fin d → ℝ) →ᵃ[ℝ] ℝ), ∀ (i : ZMod n), 0 ≤ f (A i) ∧ (f (A i) = 0 ↔ i = t - 1 ∨ i = t)
constructor:
  UniquePolytopes.Text.IsGon.mk {d n : ℕ} {A : ZMod n → Fin d → ℝ} (three : 3 ≤ n)
    (plane : Module.finrank ℝ ↥(vectorSpan ℝ (Set.range A)) = 2)
    (side :
      ∀ (t : ZMod n), ∃ (f : (Fin d → ℝ) →ᵃ[ℝ] ℝ), ∀ (i : ZMod n), 0 ≤ f (A i) ∧ (f (A i) = 0 ↔ i = t - 1 ∨ i = t)) :
    UniquePolytopes.Text.IsGon A
```

<a id="def-uniquepolytopes-text-cellof"></a>
**`UniquePolytopes.Text.cellOf`** (line 40). The vertices of the tetrahedron `conv(e ∪ f)` for the side `e = [A_{t-1}, A_t]` and the side `f = [B_{r-1}, B_r]`.

```lean
def UniquePolytopes.Text.cellOf : {n m : ℕ} → ZMod n → ZMod m → Set (ZMod n ⊕ ZMod m) :=
fun {n m : ℕ} (t : ZMod n) (r : ZMod m) ↦ {Sum.inl (t - 1), Sum.inl t, Sum.inr (r - 1), Sum.inr r}
```

### File `UniquePolytopes/Remarks/GadgetNumbers.lean`

<a id="def-uniquepolytopes-text-capcentre"></a>
**`UniquePolytopes.Text.capCentre`** (line 58). The centres of the six caps.

```lean
def UniquePolytopes.Text.capCentre : Fin 6 → ℝ × ℝ :=
![(-201 / 34, 51 / 13), (-39 / 38, 349 / 54), (41 / 14, -15 / 8), (-7 / 3, -19 / 10), (1, 1141 / 578), (0, 5 / 2)]
```

<a id="def-uniquepolytopes-text-ten"></a>
**`UniquePolytopes.Text.ten`** (line 80). The ten functions of Lemma 12.2 (e).

```lean
def UniquePolytopes.Text.ten : ℝ → ℝ → Fin 10 → ℝ :=
fun (x z : ℝ) ↦
  ![PL.U3.Cap 0 x z + PL.U3.Cap 2 x z, PL.U3.Cap 0 x z + 3 * PL.U3.Cap 3 x z, 4 * PL.U3.Cap 0 x z + PL.U3.Cap 4 x z,
    PL.U3.Cap 1 x z + PL.U3.Cap 2 x z, PL.U3.Cap 1 x z + PL.U3.Cap 3 x z, 2 * PL.U3.Cap 1 x z + PL.U3.Cap 4 x z,
    PL.U3.Cap 2 x z + PL.U3.Cap 3 x z, 2 * PL.U3.Cap 2 x z + PL.U3.Cap 5 x z, 3 * PL.U3.Cap 3 x z + PL.U3.Cap 5 x z,
    PL.U3.Cap 0 x z + PL.U3.Cap 1 x z + PL.U3.Cap 5 x z]
```

Uses: [`PL.U3.Cap`](#def-pl-u3-cap).

<a id="def-uniquepolytopes-text-tencentre"></a>
**`UniquePolytopes.Text.tenCentre`** (line 85). The points at which the ten functions have their least values.

```lean
def UniquePolytopes.Text.tenCentre : Fin 10 → ℝ × ℝ :=
![(-10 / 3, 291 / 86), (-453 / 142, 185 / 62), (-3 / 2, 3589 / 1202), (1 / 26, 1017 / 178), (-123 / 74, 257 / 43),
  (81 / 158, 3235 / 902), (-43 / 50, -49 / 26), (41 / 54, 45 / 74), (-63 / 47, 2 / 3), (-30 / 19, 49 / 10)]
```

<a id="def-uniquepolytopes-text-boxcells"></a>
**`UniquePolytopes.Text.boxCells`** (line 101). The integer cells in the open box.

```lean
def UniquePolytopes.Text.boxCells : Finset (ℤ × ℤ) :=
Finset.Icc (-10) 5 ×ˢ Finset.Icc (-5) 8
```

<a id="def-uniquepolytopes-text-hedges"></a>
**`UniquePolytopes.Text.hEdges`** (line 104). The horizontal grid edges (k,l),(k+1,l) with an end in the box, given by (k,l).

```lean
def UniquePolytopes.Text.hEdges : Finset (ℤ × ℤ) :=
Finset.Icc (-11) 5 ×ˢ Finset.Icc (-5) 8
```

<a id="def-uniquepolytopes-text-vedges"></a>
**`UniquePolytopes.Text.vEdges`** (line 107). The vertical grid edges (k,l),(k,l+1) with an end in the box, given by (k,l).

```lean
def UniquePolytopes.Text.vEdges : Finset (ℤ × ℤ) :=
Finset.Icc (-10) 5 ×ˢ Finset.Icc (-6) 8
```

<a id="def-uniquepolytopes-text-rimcells"></a>
**`UniquePolytopes.Text.rimCells`** (line 133). The union of the six rims and the two cells (-3,1), (4,1).

```lean
def UniquePolytopes.Text.rimCells : Finset (ℤ × ℤ) :=
(Finset.univ.biUnion fun (i : Fin 6) ↦ (PL.U3.Rim i).toFinset) ∪ {(-3, 1), (4, 1)}
```

Uses: [`PL.U3.Rim`](#def-pl-u3-rim).

<a id="def-uniquepolytopes-text-fourfunctions"></a>
**`UniquePolytopes.Text.fourFunctions`** (line 149). The four functions 1, x, z, z².

```lean
def UniquePolytopes.Text.fourFunctions : Fin 4 → ℝ → ℝ → ℝ :=
![fun (x x_1 : ℝ) ↦ 1, fun (x x_1 : ℝ) ↦ x, fun (x z : ℝ) ↦ z, fun (x z : ℝ) ↦ z ^ 2]
```

<a id="def-uniquepolytopes-text-firstrim"></a>
**`UniquePolytopes.Text.firstRim`** (line 152). The first four listed rim cells of R_1, …, R_4.

```lean
def UniquePolytopes.Text.firstRim : Fin 4 → Fin 4 → ℤ × ℤ :=
fun (i k : Fin 4) ↦ (PL.U3.Rim (Fin.castLE UniquePolytopes.Text.firstRim._proof_1 i)).getD ↑k (0, 0)
```

Uses: [`PL.U3.Rim`](#def-pl-u3-rim).

<a id="def-uniquepolytopes-text-firstpoint"></a>
**`UniquePolytopes.Text.firstPoint`** (line 155). The first four listed zeros of W_1 are s_1, s_2, s_3, s_4 and those of W_2 are s_1, s_2, s_3, s_6.

```lean
def UniquePolytopes.Text.firstPoint : Fin 2 → Fin 4 → Fin 7 :=
![![0, 1, 2, 3], ![0, 1, 2, 5]]
```

<a id="def-uniquepolytopes-text-pairs"></a>
**`UniquePolytopes.Text.pairs`** (line 170). The six pairs R_1R_2, R_1W_2, R_2W_2, R_3W_1, R_4W_1, W_1W_2.

```lean
def UniquePolytopes.Text.pairs : Fin 6 → Fin 6 × Fin 6 :=
![(0, 1), (0, 5), (1, 5), (2, 4), (3, 4), (4, 5)]
```

<a id="def-uniquepolytopes-text-coincide"></a>
**`UniquePolytopes.Text.coincide`** (line 180). The coincidences: none, s_6, s_7, s_4, s_5, and s_1, s_2, s_3.

```lean
def UniquePolytopes.Text.coincide : Fin 6 → Finset (Fin 7) :=
![∅, {5}, {6}, {3}, {4}, {0, 1, 2}]
```

### File `UniquePolytopes/Remarks/GridPolytope.lean`

<a id="def-uniquepolytopes-text-valueat"></a>
**`UniquePolytopes.Text.valueAt`** (line 32). The value at the point `(a,b)`, as a linear form on the functions `f(x) + g(z)`.

```lean
def UniquePolytopes.Text.valueAt : ℝ → ℝ → Module.Dual ℝ (Fin 5 → ℝ) :=
fun (a b : ℝ) ↦
  { toFun := fun (e : Fin 5 → ℝ) ↦ PT4.PapForm.fn e a b, map_add' := UniquePolytopes.Text.valueAt._proof_1 a b,
    map_smul' := UniquePolytopes.Text.valueAt._proof_2 a b }
```

Uses: [`PT4.PapForm.fn`](#def-pt4-papform-fn).

### File `UniquePolytopes/Remarks/HostTable.lean`

<a id="def-uniquepolytopes-text-rowservice"></a>
**`UniquePolytopes.Text.rowService`** (line 32). The caps of the row service of the row `j`.

```lean
def UniquePolytopes.Text.rowService : ℕ → ℕ → ℕ → Set PT4.Arith.Ell :=
fun (N1 M1 j : ℕ) ↦
  {w : PT4.Arith.Ell |
    (∃ s < 3, w = PT4.Arith.eD ↑(PT4.PapForm.pj N1 M1 j + (1 + 4 * s + 2 * (j % 2))) ↑j) ∨
      j ≤ M1 + 100 - 2 ∧ w = PT4.Arith.eD' ↑(PT4.PapForm.pj N1 M1 j + 15 + 3 * (j % 3)) ↑j ∨
        2 ≤ j ∧ j ≤ M1 + 100 - 2 ∧ w = PT4.Arith.eX' ↑(PT4.PapForm.pj N1 M1 j + 24 + 3 * (j % 4)) ↑j}
```

Uses: [`PT4.Arith.eD`](#def-pt4-arith-ed), [`PT4.PapForm.pj`](#def-pt4-papform-pj), [`PT4.Arith.eX'`](#def-pt4-arith-ex-prime), [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.Arith.eD'`](#def-pt4-arith-ed-prime).

<a id="def-uniquepolytopes-text-columnservice"></a>
**`UniquePolytopes.Text.columnService`** (line 38). The caps of the column service of the column with the number `t`.

```lean
def UniquePolytopes.Text.columnService : ℕ → ℕ → Finset ℝ → ℕ → Set PT4.Arith.Ell :=
fun (N1 M1 : ℕ) (Y : Finset ℝ) (t : ℕ) ↦
  {w : PT4.Arith.Ell |
    (∃ s < 3, w = PT4.PapForm.Dcol N1 Y t (PT4.PapForm.qx N1 M1 (PT4.Arith.col N1 Y t) + (1 + 4 * s + 2 * (t % 2)))) ∨
      ∃ (i : ℕ),
        PT4.Arith.col N1 Y t = ↑i ∧
          (i ≤ N1 + 100 - 2 ∧ w = PT4.Arith.eD ↑i ↑(PT4.PapForm.qx N1 M1 ↑i + 15 + 3 * (i % 3)) ∨
            2 ≤ i ∧ i ≤ N1 + 100 - 2 ∧ w = PT4.Arith.eX ↑i ↑(PT4.PapForm.qx N1 M1 ↑i + 24 + 3 * (i % 4)))}
```

Uses: [`PT4.PapForm.qx`](#def-pt4-papform-qx), [`PT4.Arith.eD`](#def-pt4-arith-ed), [`PT4.Arith.col`](#def-pt4-arith-col), [`PT4.Arith.eX`](#def-pt4-arith-ex), [`PT4.Arith.Ell`](#def-pt4-arith-ell), [`PT4.PapForm.Dcol`](#def-pt4-papform-dcol).

### File `UniquePolytopes/Remarks/KappaForced.lean`

<a id="def-uniquepolytopes-kappaforced-crs"></a>
**`UniquePolytopes.KappaForced.crs`** (line 35). The determinant of `u, v`.

```lean
def UniquePolytopes.KappaForced.crs : ℝ × ℝ → ℝ × ℝ → ℝ :=
fun (u v : ℝ × ℝ) ↦ u.1 * v.2 - u.2 * v.1
```

<a id="def-uniquepolytopes-kappaforced-side"></a>
**`UniquePolytopes.KappaForced.side`** (line 38). The side of the point `r` of the line through `p` and `q`: positive on the left, negative on the right, 0 on the line.

```lean
def UniquePolytopes.KappaForced.side : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ :=
fun (p q r : ℝ × ℝ) ↦ UniquePolytopes.KappaForced.crs (q - p) (r - p)
```

Uses: [`UniquePolytopes.KappaForced.crs`](#def-uniquepolytopes-kappaforced-crs).

### File `UniquePolytopes/Remarks/LargeDimension.lean`

<a id="def-uniquepolytopes-text-adiprasitoziegler-theorem-ii"></a>
**`UniquePolytopes.Text.AdiprasitoZiegler_Theorem_II`** (line 76). Adiprasito and Ziegler, Invent.

```lean
def UniquePolytopes.Text.AdiprasitoZiegler_Theorem_II : Prop :=
∀ (d : ℕ),
  69 ≤ d →
    ∀ (n : ℕ), 1 ≤ n → ∃ (v : Fin (12 * (n + 1) + 60 + d) → Fin d → ℝ), PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v
```

Uses: [`PU6.ProjectivelyUnique`](#def-pu6-projectivelyunique), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-uniquepolytopes-text-isvertexsum"></a>
**`UniquePolytopes.Text.IsVertexSum`** (line 80). `u` is a vertex sum of `v` at the vertex `a` and `w` at the vertex `b`: `u` lists the vertices of copies of `v` and `w` whose affine spans meet exactly in the point that is the vertex `a` of the first copy and the vertex `b` of the second copy.

```lean
def UniquePolytopes.Text.IsVertexSum : {ι κ : Type} →
  {d e : ℕ} → (ι → Fin d → ℝ) → ι → (κ → Fin e → ℝ) → (b : κ) → (ι ⊕ { j : κ // j ≠ b } → Fin (d + e) → ℝ) → Prop :=
fun {ι κ : Type} {d e : ℕ} (v : ι → Fin d → ℝ) (a : ι) (w : κ → Fin e → ℝ) (b : κ)
    (u : ι ⊕ { j : κ // j ≠ b } → Fin (d + e) → ℝ) ↦
  ∃ (A : (Fin d → ℝ) →ᵃ[ℝ] Fin (d + e) → ℝ) (B : (Fin e → ℝ) →ᵃ[ℝ] Fin (d + e) → ℝ),
    Function.Injective ⇑A ∧
      Function.Injective ⇑B ∧
        A (v a) = B (w b) ∧
          Set.range ⇑A ∩ Set.range ⇑B = {A (v a)} ∧
            (∀ (i : ι), u (Sum.inl i) = A (v i)) ∧ ∀ (j : { j : κ // j ≠ b }), u (Sum.inr j) = B (w ↑j)
```

<a id="def-uniquepolytopes-text-mcmullen-theorem-5-2"></a>
**`UniquePolytopes.Text.McMullen_Theorem_5_2`** (line 85). McMullen, Discrete Math. 14 (1976), Theorem 5.2: a vertex sum of projectively unique polytopes is a projectively unique polytope, and its dimension is the sum of the two dimensions.

```lean
def UniquePolytopes.Text.McMullen_Theorem_5_2 : Prop :=
∀ (ι κ : Type) [Fintype ι] [Fintype κ] (d e : ℕ),
  1 ≤ d →
    1 ≤ e →
      ∀ (v : ι → Fin d → ℝ) (w : κ → Fin e → ℝ),
        PU6.IsPolytope v →
          PU6.ProjectivelyUnique v →
            PU6.IsPolytope w →
              PU6.ProjectivelyUnique w →
                ∀ (a : ι) (b : κ) (u : ι ⊕ { j : κ // j ≠ b } → Fin (d + e) → ℝ),
                  UniquePolytopes.Text.IsVertexSum v a w b u → PU6.IsPolytope u ∧ PU6.ProjectivelyUnique u
```

Uses: [`UniquePolytopes.Text.IsVertexSum`](#def-uniquepolytopes-text-isvertexsum), [`PU6.ProjectivelyUnique`](#def-pu6-projectivelyunique), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-uniquepolytopes-text-mcmullen-section-6"></a>
**`UniquePolytopes.Text.McMullen_Section_6`** (line 91). McMullen, Discrete Math. 14 (1976), Section 6: for `a, b ≥ 2` a projectively unique polytope of dimension `a + b` with `a + b + a b` vertices.

```lean
def UniquePolytopes.Text.McMullen_Section_6 : Prop :=
∀ (a b : ℕ), 2 ≤ a → 2 ≤ b → ∃ (v : Fin (a + b + a * b) → Fin (a + b) → ℝ), PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v
```

Uses: [`PU6.ProjectivelyUnique`](#def-pu6-projectivelyunique), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-uniquepolytopes-text-occurs"></a>
**`UniquePolytopes.Text.Occurs`** (line 97). There is a projectively unique `d`-polytope with `d + 1 + e` vertices.

```lean
def UniquePolytopes.Text.Occurs : ℕ → ℕ → Prop :=
fun (d e : ℕ) ↦ ∃ (v : Fin (d + 1 + e) → Fin d → ℝ), PU6.IsPolytope v ∧ PU6.ProjectivelyUnique v
```

Uses: [`PU6.ProjectivelyUnique`](#def-pu6-projectivelyunique), [`PU6.IsPolytope`](#def-pu6-ispolytope).

### File `UniquePolytopes/Remarks/NonPyramidCount.lean`

<a id="def-uniquepolytopes-strength-split-hface"></a>
**`UniquePolytopes.Strength.Split.HFace`** (line 42). The faces, by linear forms.

```lean
def UniquePolytopes.Strength.Split.HFace : {ι E : Type} →
  [inst : AddCommGroup E] → [_root_.Module ℝ E] → (ι → E) → Set ι → Prop :=
fun {ι E : Type} [AddCommGroup E] [_root_.Module ℝ E] (x : ι → E) (Z : Set ι) ↦
  ∃ (H : Module.Dual ℝ E), (∀ (i : ι), 0 ≤ H (x i)) ∧ Z = {i : ι | H (x i) = 0}
```

<a id="def-uniquepolytopes-strength-split-nm"></a>
**`UniquePolytopes.Strength.Split.nm`** (line 81). The names after the splitting, without `some v`.

```lean
def UniquePolytopes.Strength.Split.nm : {ι : Type} → [DecidableEq ι] → ι → ι → Option ι :=
fun {ι : Type} [DecidableEq ι] (v u : ι) ↦ if u = v then none else some u
```

### File `UniquePolytopes/Remarks/NonPyramids.lean`

<a id="def-uniquepolytopes-strength-split-spl"></a>
**`UniquePolytopes.Strength.Split.spl`** (line 58). The vertex `v` is replaced by two vertices `(x v, 1)` and `(x v, -1)`; all other vertices stay in the hyperplane `t = 0`.

```lean
def UniquePolytopes.Strength.Split.spl : {ι E : Type} → [DecidableEq ι] → (ι → E) → ι → Option ι → E × ℝ :=
fun {ι E : Type} [DecidableEq ι] (x : ι → E) (v : ι) (x_1 : Option ι) ↦
  match x_1 with
  | none => (x v, -1)
  | some i => (x i, if i = v then 1 else 0)
```

<a id="def-uniquepolytopes-strength-split-rig"></a>
**`UniquePolytopes.Strength.Split.Rig`** (line 63). `v` is rigid in `x`: a linear map that is, modulo `x v`, a multiplication on each of the other vectors, is one multiplication.

```lean
def UniquePolytopes.Strength.Split.Rig : {ι E : Type} →
  [inst : AddCommGroup E] → [_root_.Module ℝ E] → (ι → E) → ι → Prop :=
fun {ι E : Type} [AddCommGroup E] [_root_.Module ℝ E] (x : ι → E) (v : ι) ↦
  ∀ (φ : E →ₗ[ℝ] E) (r : ι → ℝ),
    (∃ (c : ℝ), φ (x v) = c • x v) →
      (∀ (u : ι), u ≠ v → ∃ (c : ℝ), φ (x u) = r u • x u + c • x v) → ∀ (u u' : ι), u ≠ v → u' ≠ v → r u = r u'
```

<a id="def-uniquepolytopes-strength-split-np"></a>
**`UniquePolytopes.Strength.Split.Np`** (line 68). `x` is not a pyramid: the vectors without any one of them span.

```lean
def UniquePolytopes.Strength.Split.Np : {ι E : Type} → [inst : AddCommGroup E] → [_root_.Module ℝ E] → (ι → E) → Prop :=
fun {ι E : Type} [AddCommGroup E] [_root_.Module ℝ E] (x : ι → E) ↦
  ∀ (i : ι), Submodule.span ℝ (x '' {j : ι | j ≠ i}) = ⊤
```

### File `UniquePolytopes/Remarks/PentagonSpace.lean`

<a id="def-uniquepolytopes-pentagon-proj"></a>
**`UniquePolytopes.Pentagon.proj`** (line 38). The projection that deletes the last `d` coordinates.

```lean
def UniquePolytopes.Pentagon.proj : {n d : ℕ} → (Fin (n + d) → ℝ) → Fin n → ℝ :=
fun {n d : ℕ} (z : Fin (n + d) → ℝ) (i : Fin n) ↦ z (Fin.castAdd d i)
```

<a id="def-uniquepolytopes-pentagon-isstableprojection"></a>
**`UniquePolytopes.Pentagon.IsStableProjection`** (line 41). `V` is a stable projection of `W`: the fibres of `W` over `V` are given by finitely many strict inequalities and equations that are linear in the last `d` coordinates and have coefficients that are integer polynomials on `V`.

```lean
def UniquePolytopes.Pentagon.IsStableProjection : {n d : ℕ} → Set (Fin n → ℝ) → Set (Fin (n + d) → ℝ) → Prop :=
fun {n d : ℕ} (V : Set (Fin n → ℝ)) (W : Set (Fin (n + d) → ℝ)) ↦
  UniquePolytopes.Pentagon.proj '' W = V ∧
    ∃ (a : ℕ) (b : ℕ) (φ : Fin a → Fin d → MvPolynomial (Fin n) ℤ) (ψ : Fin b → Fin d → MvPolynomial (Fin n) ℤ),
      W =
        {z : Fin (n + d) → ℝ |
          UniquePolytopes.Pentagon.proj z ∈ V ∧
            (∀ (i : Fin a),
                0 < ∑ k : Fin d, (MvPolynomial.aeval (UniquePolytopes.Pentagon.proj z)) (φ i k) * z (Fin.natAdd n k)) ∧
              ∀ (j : Fin b),
                ∑ k : Fin d, (MvPolynomial.aeval (UniquePolytopes.Pentagon.proj z)) (ψ j k) * z (Fin.natAdd n k) = 0}
```

Uses: [`UniquePolytopes.Pentagon.proj`](#def-uniquepolytopes-pentagon-proj).

<a id="def-uniquepolytopes-pentagon-isrational"></a>
**`UniquePolytopes.Pentagon.IsRational`** (line 47). The map is given by rational functions without poles on `V`.

```lean
def UniquePolytopes.Pentagon.IsRational : {n m : ℕ} →
  {V : Set (Fin n → ℝ)} → {W : Set (Fin m → ℝ)} → (↑V → ↑W) → Prop :=
fun {n m : ℕ} {V : Set (Fin n → ℝ)} {W : Set (Fin m → ℝ)} (f : ↑V → ↑W) ↦
  ∃ (num : Fin m → MvPolynomial (Fin n) ℤ) (den : Fin m → MvPolynomial (Fin n) ℤ),
    ∀ (v : ↑V) (i : Fin m),
      (MvPolynomial.aeval ↑v) (den i) ≠ 0 ∧ ↑(f v) i = (MvPolynomial.aeval ↑v) (num i) / (MvPolynomial.aeval ↑v) (den i)
```

<a id="def-uniquepolytopes-pentagon-rationallyequivalent"></a>
**`UniquePolytopes.Pentagon.RationallyEquivalent`** (line 51). Rational equivalence: a homeomorphism that is rational in both directions.

```lean
def UniquePolytopes.Pentagon.RationallyEquivalent : {n m : ℕ} → Set (Fin n → ℝ) → Set (Fin m → ℝ) → Prop :=
fun {n m : ℕ} (V : Set (Fin n → ℝ)) (W : Set (Fin m → ℝ)) ↦
  ∃ (f : ↑V ≃ₜ ↑W), UniquePolytopes.Pentagon.IsRational ⇑f ∧ UniquePolytopes.Pentagon.IsRational ⇑f.symm
```

Uses: [`UniquePolytopes.Pentagon.IsRational`](#def-uniquepolytopes-pentagon-isrational).

<a id="def-uniquepolytopes-pentagon-step"></a>
**`UniquePolytopes.Pentagon.Step`** (line 54). One step between two sets, each with the dimension of its space.

```lean
inductive UniquePolytopes.Pentagon.Step : (n : ℕ) × Set (Fin n → ℝ) → (n : ℕ) × Set (Fin n → ℝ) → Prop
number of parameters: 0
constructors:
UniquePolytopes.Pentagon.Step.projection : ∀ {n d : ℕ} {V : Set (Fin n → ℝ)} {W : Set (Fin (n + d) → ℝ)},
  UniquePolytopes.Pentagon.IsStableProjection V W → UniquePolytopes.Pentagon.Step ⟨n, V⟩ ⟨n + d, W⟩
UniquePolytopes.Pentagon.Step.rational : ∀ {n m : ℕ} {V : Set (Fin n → ℝ)} {W : Set (Fin m → ℝ)},
  UniquePolytopes.Pentagon.RationallyEquivalent V W → UniquePolytopes.Pentagon.Step ⟨n, V⟩ ⟨m, W⟩
```

Uses: [`UniquePolytopes.Pentagon.RationallyEquivalent`](#def-uniquepolytopes-pentagon-rationallyequivalent), [`UniquePolytopes.Pentagon.IsStableProjection`](#def-uniquepolytopes-pentagon-isstableprojection).

<a id="def-uniquepolytopes-pentagon-stablyequivalent"></a>
**`UniquePolytopes.Pentagon.StablyEquivalent`** (line 59). Stable equivalence: the equivalence relation that the steps generate.

```lean
def UniquePolytopes.Pentagon.StablyEquivalent : {n m : ℕ} → Set (Fin n → ℝ) → Set (Fin m → ℝ) → Prop :=
fun {n m : ℕ} (V : Set (Fin n → ℝ)) (W : Set (Fin m → ℝ)) ↦ Relation.EqvGen UniquePolytopes.Pentagon.Step ⟨n, V⟩ ⟨m, W⟩
```

Uses: [`UniquePolytopes.Pentagon.Step`](#def-uniquepolytopes-pentagon-step).

<a id="def-uniquepolytopes-pentagon-params"></a>
**`UniquePolytopes.Pentagon.params`** (line 64). The parameters.

```lean
def UniquePolytopes.Pentagon.params : Set (Fin 2 → ℝ) :=
{s : Fin 2 → ℝ | s 0 < 0 ∧ 0 < s 1 ∧ s 1 < 1}
```

<a id="def-uniquepolytopes-pentagon-penta"></a>
**`UniquePolytopes.Pentagon.penta`** (line 67). The pentagon with the vertices (0,0), (1,0), (1,1), (0,1), s.

```lean
def UniquePolytopes.Pentagon.penta : (Fin 2 → ℝ) → Fin 5 → Fin 2 → ℝ :=
fun (s : Fin 2 → ℝ) ↦ ![![0, 0], ![1, 0], ![1, 1], ![0, 1], s]
```

### File `UniquePolytopes/Remarks/PrintedLocalStructure.lean`

<a id="def-uniquepolytopes-printedforms-ng"></a>
**`UniquePolytopes.PrintedForms.NG`** (line 31). The natural guess NG(P) = 4 (f0 + f3) - f03, an integer.

```lean
def UniquePolytopes.PrintedForms.NG : {ι : Type} → (ι → Fin 4 → ℝ) → ℤ :=
fun {ι : Type} (v : ι → Fin 4 → ℝ) ↦
  4 * (↑(UniquePolytopes.Challenge.f0 v) + ↑(UniquePolytopes.Challenge.f3 v)) - ↑(UniquePolytopes.Challenge.f03 v)
```

Uses: [`UniquePolytopes.Challenge.f03`](VERIFY.md#def-uniquepolytopes-challenge-f03), [`UniquePolytopes.Challenge.f3`](VERIFY.md#def-uniquepolytopes-challenge-f3), [`UniquePolytopes.Challenge.f0`](VERIFY.md#def-uniquepolytopes-challenge-f0).

### File `UniquePolytopes/Remarks/ProductOfNodes.lean`

<a id="def-uniquepolytopes-strength-cubic"></a>
**`UniquePolytopes.Strength.cubic`** (line 146). The plane curve with a node at 0.

```lean
def UniquePolytopes.Strength.cubic : ℂ → ℂ → ℂ :=
fun (x y : ℂ) ↦ (28 - 20 * y) * x ^ 2 - 36 * x * y + (135 - 150 * x) * y ^ 2
```

### File `UniquePolytopes/Remarks/PsdRank.lean`

<a id="def-uniquepolytopes-psdrank-slack"></a>
**`UniquePolytopes.PsdRank.slack`** (line 35). The slack matrix: the value of the form of the facet `F` at the vertex `i`.

```lean
def UniquePolytopes.PsdRank.slack : {ι : Type} →
  {d : ℕ} → (v : ι → Fin d → ℝ) → (PT4Fin.Fct v → ℝ) → (PT4Fin.Fct v → Fin d → ℝ) → PT4Fin.Fct v → ι → ℝ :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (b : PT4Fin.Fct v → ℝ) (a : PT4Fin.Fct v → Fin d → ℝ) (F : PT4Fin.Fct v)
    (i : ι) ↦
  b F + ∑ k : Fin d, a F k * v i k
```

Uses: [`PT4Fin.Fct`](#def-pt4fin-fct).

<a id="def-uniquepolytopes-psdrank-psdfactorization"></a>
**`UniquePolytopes.PsdRank.PsdFactorization`** (line 38). A factorization of a matrix through the cone of the positive semidefinite `k × k` matrices.

```lean
def UniquePolytopes.PsdRank.PsdFactorization : {ι Φ : Type} → (Φ → ι → ℝ) → ℕ → Prop :=
fun {ι Φ : Type} (S : Φ → ι → ℝ) (k : ℕ) ↦
  ∃ (W : Φ → Matrix (Fin k) (Fin k) ℝ) (U : ι → Matrix (Fin k) (Fin k) ℝ),
    (∀ (F : Φ), (W F).PosSemidef) ∧ (∀ (i : ι), (U i).PosSemidef) ∧ ∀ (F : Φ) (i : ι), S F i = (W F * U i).trace
```

<a id="def-uniquepolytopes-psdrank-psdrank"></a>
**`UniquePolytopes.PsdRank.psdRank`** (line 42). The positive semidefinite rank of a polytope.

```lean
def UniquePolytopes.PsdRank.psdRank : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → ℕ :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  sInf
    {k : ℕ |
      ∃ (b : PT4Fin.Fct v → ℝ) (a : PT4Fin.Fct v → Fin d → ℝ),
        PT4FlagP.FacetForms v b a ∧ UniquePolytopes.PsdRank.PsdFactorization (UniquePolytopes.PsdRank.slack v b a) k}
```

Uses: [`UniquePolytopes.PsdRank.PsdFactorization`](#def-uniquepolytopes-psdrank-psdfactorization), [`PT4FlagP.FacetForms`](#def-pt4flagp-facetforms), [`PT4Fin.Fct`](#def-pt4fin-fct), [`UniquePolytopes.PsdRank.slack`](#def-uniquepolytopes-psdrank-slack).

<a id="def-uniquepolytopes-psdrank-gprt"></a>
**`UniquePolytopes.PsdRank.GPRT`** (line 61). The published theorem: the rank of a 4-polytope is at least 5, and there are exactly 31 combinatorial types of 4-polytopes for which it can be equal to 5.

```lean
structure UniquePolytopes.PsdRank.GPRT : Prop
number of parameters: 0
fields:
  UniquePolytopes.PsdRank.GPRT.lower : ∀ (ι : Type) [Fintype ι] (v : ι → Fin 4 → ℝ),
      PU6.IsPolytope v → 5 ≤ UniquePolytopes.PsdRank.psdRank v
  UniquePolytopes.PsdRank.GPRT.classes : ∃ (V : Fin 31 → Type) (x : (t : Fin 31) → Fintype (V t)) (v :
      (t : Fin 31) → V t → Fin 4 → ℝ),
      (∀ (t : Fin 31), PU6.IsPolytope (v t) ∧ UniquePolytopes.PsdRank.psdRank (v t) = 5) ∧
        (∀ (s t : Fin 31), s ≠ t → ¬PU6.CombEquiv (v s) (v t)) ∧
          ∀ (κ : Type) [Fintype κ] (w : κ → Fin 4 → ℝ),
            PU6.IsPolytope w → UniquePolytopes.PsdRank.psdRank w = 5 → ∃ (t : Fin 31), PU6.CombEquiv (v t) w
constructor:
  UniquePolytopes.PsdRank.GPRT.mk
    (lower : ∀ (ι : Type) [Fintype ι] (v : ι → Fin 4 → ℝ), PU6.IsPolytope v → 5 ≤ UniquePolytopes.PsdRank.psdRank v)
    (classes :
      ∃ (V : Fin 31 → Type) (x : (t : Fin 31) → Fintype (V t)) (v : (t : Fin 31) → V t → Fin 4 → ℝ),
        (∀ (t : Fin 31), PU6.IsPolytope (v t) ∧ UniquePolytopes.PsdRank.psdRank (v t) = 5) ∧
          (∀ (s t : Fin 31), s ≠ t → ¬PU6.CombEquiv (v s) (v t)) ∧
            ∀ (κ : Type) [Fintype κ] (w : κ → Fin 4 → ℝ),
              PU6.IsPolytope w → UniquePolytopes.PsdRank.psdRank w = 5 → ∃ (t : Fin 31), PU6.CombEquiv (v t) w) :
    UniquePolytopes.PsdRank.GPRT
```

Uses: [`PU6.CombEquiv`](#def-pu6-combequiv), [`UniquePolytopes.PsdRank.psdRank`](#def-uniquepolytopes-psdrank-psdrank), [`PU6.IsPolytope`](#def-pu6-ispolytope).

### File `UniquePolytopes/Remarks/RealizationDimension.lean`

<a id="def-uniquepolytopes-text-e5"></a>
**`UniquePolytopes.Text.E5`** (line 48). The space `ℝ⁵ = ℝ × ℝ⁴`, in which the point `y` has the vector `(1, y)`.

```lean
@[reducible] def UniquePolytopes.Text.E5 : Type :=
PT4Fin.Eh 4
```

Uses: [`PT4Fin.Eh`](#def-pt4fin-eh).

<a id="def-uniquepolytopes-text-h5"></a>
**`UniquePolytopes.Text.H5`** (line 50). The linear maps of `ℝ⁵`.

```lean
@[reducible] def UniquePolytopes.Text.H5 : Type :=
UniquePolytopes.Text.E5 →L[ℝ] UniquePolytopes.Text.E5
```

Uses: [`UniquePolytopes.Text.E5`](#def-uniquepolytopes-text-e5).

<a id="def-uniquepolytopes-text-instfintypefct-uniquepolytopes"></a>
**`UniquePolytopes.Text.instFintypeFct_uniquePolytopes`** (line 55). The set of the facets of a polytope with finitely many vertices is finite (a technical instance; it chooses a listing, and the statements do not depend on it).

```lean
@[instance_reducible] def UniquePolytopes.Text.instFintypeFct_uniquePolytopes : {ι : Type} →
  [Fintype ι] → (p : ι → Fin 4 → ℝ) → Fintype (PT4Fin.Fct p) :=
fun {ι : Type} [Fintype ι] (p : ι → Fin 4 → ℝ) ↦ Fintype.ofFinite (PT4Fin.Fct p)
```

Uses: [`PT4Fin.Fct`](#def-pt4fin-fct).

<a id="def-uniquepolytopes-text-realizationspace"></a>
**`UniquePolytopes.Text.realizationSpace`** (line 57). The realization space of the polytope with the vertices `p_i`: four variables for each vertex and four for each facet, `a_F · q_i = 1` if the vertex `i` is on the facet `F`, and `a_F · q_i < 1` if not, where the points `q_i` are the vertices of a polytope with the same face lattice.

```lean
def UniquePolytopes.Text.realizationSpace : {ι : Type} →
  (p : ι → Fin 4 → ℝ) → Set ((ι → Fin 4 → ℝ) × (PT4Fin.Fct p → Fin 4 → ℝ)) :=
fun {ι : Type} (p : ι → Fin 4 → ℝ) ↦
  {s : (ι → Fin 4 → ℝ) × (PT4Fin.Fct p → Fin 4 → ℝ) |
    PU6.IsPolytope s.1 ∧
      PU6.IsCombIso p s.1 (Equiv.refl ι) ∧
        ∀ (F : PT4Fin.Fct p) (i : ι),
          ∑ k : Fin 4, s.2 F k * s.1 i k ≤ 1 ∧ (∑ k : Fin 4, s.2 F k * s.1 i k = 1 ↔ i ∈ ↑F)}
```

Uses: [`PU6.IsCombIso`](#def-pu6-iscombiso), [`PT4Fin.hom`](#def-pt4fin-hom), [`PU6.IsFace`](#def-pu6-isface), [`PT4Fin.Fct`](#def-pt4fin-fct), [`PT4Fin.Eh`](#def-pt4fin-eh), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-uniquepolytopes-text-imageby"></a>
**`UniquePolytopes.Text.imageBy`** (line 62). The images of the points `p_i` under the projective map of the linear map `M`.

```lean
def UniquePolytopes.Text.imageBy : {ι : Type} → (ι → Fin 4 → ℝ) → UniquePolytopes.Text.H5 → ι → Fin 4 → ℝ :=
fun {ι : Type} (p : ι → Fin 4 → ℝ) (M : UniquePolytopes.Text.H5) (i : ι) ↦ (M (1, p i)).1⁻¹ • (M (1, p i)).2
```

Uses: [`UniquePolytopes.Text.H5`](#def-uniquepolytopes-text-h5), [`UniquePolytopes.Text.E5`](#def-uniquepolytopes-text-e5).

### File `UniquePolytopes/Remarks/RegularPolygon.lean`

<a id="def-uniquepolytopes-text-polygon"></a>
**`UniquePolytopes.Text.polygon`** (line 40). The polygon `{y : a_t · y ≤ 1 for all t}`.

```lean
def UniquePolytopes.Text.polygon : ℕ → Set (Fin 2 → ℝ) :=
fun (n : ℕ) ↦ {y : Fin 2 → ℝ | ∀ (t : ZMod n), PT4.Lnk.a t ⬝ᵥ y ≤ 1}
```

Uses: [`PT4.Lnk.a`](#def-pt4-lnk-a).

<a id="def-uniquepolytopes-text-freesum"></a>
**`UniquePolytopes.Text.freeSum`** (line 242). The vertices of the free sum of two regular `n`-gons in complementary planes of `ℝ⁴`.

```lean
def UniquePolytopes.Text.freeSum : (n : ℕ) → ZMod n ⊕ ZMod n → Fin 4 → ℝ :=
fun (n : ℕ) (x : ZMod n ⊕ ZMod n) ↦
  match (motive := ZMod n ⊕ ZMod n → Fin 4 → ℝ) x with
  | Sum.inl i => PT4.Lnk.pr (PT4.Lnk.v i) 0
  | Sum.inr j => PT4.Lnk.pr 0 (PT4.Lnk.v j)
```

Uses: [`PT4.Lnk.pr`](#def-pt4-lnk-pr), [`PT4.Lnk.v`](#def-pt4-lnk-v).

<a id="def-uniquepolytopes-text-tet"></a>
**`UniquePolytopes.Text.tet`** (line 247). The vertices of the tetrahedron `conv(e ∪ f)` for the side `e = [v_{t-1}, v_t]` and the side `f` with the number `r`.

```lean
def UniquePolytopes.Text.tet : {n : ℕ} → ZMod n → ZMod n → Set (ZMod n ⊕ ZMod n) :=
fun {n : ℕ} (t r : ZMod n) ↦ {Sum.inl (t - 1), Sum.inl t, Sum.inr (r - 1), Sum.inr r}
```

### File `UniquePolytopes/Remarks/S12_4.lean`

<a id="def-uniquepolytopes-remark124-cubic"></a>
**`UniquePolytopes.Remark124.cubic`** (line 38). The left side of equation (12.5): `(28 - 20 ζ) ξ² - 36 ξ ζ + (135 - 150 ξ) ζ²`.

```lean
def UniquePolytopes.Remark124.cubic.{u_1} : {K : Type u_1} → [Field K] → K → K → K :=
fun {K : Type u_1} [Field K] (ξ ζ : K) ↦ (28 - 20 * ζ) * ξ ^ 2 - 36 * ξ * ζ + (135 - 150 * ξ) * ζ ^ 2
```

<a id="def-uniquepolytopes-remark124-first"></a>
**`UniquePolytopes.Remark124.First`** (line 41). Equation (12.3): `3 (ξ + 30 η + 3 ζ) = 10 ξ (4 η + ζ)`.

```lean
def UniquePolytopes.Remark124.First.{u_1} : {K : Type u_1} → [Field K] → K → K → K → Prop :=
fun {K : Type u_1} [Field K] (ξ η ζ : K) ↦ 3 * (ξ + 30 * η + 3 * ζ) = 10 * ξ * (4 * η + ζ)
```

<a id="def-uniquepolytopes-remark124-second"></a>
**`UniquePolytopes.Remark124.Second`** (line 44). Equation (12.4): `7 (ξ + 30 η + 3 ζ) = 5 ζ (ξ - 30 η)`.

```lean
def UniquePolytopes.Remark124.Second.{u_1} : {K : Type u_1} → [Field K] → K → K → K → Prop :=
fun {K : Type u_1} [Field K] (ξ η ζ : K) ↦ 7 * (ξ + 30 * η + 3 * ζ) = 5 * ζ * (ξ - 30 * η)
```

<a id="def-uniquepolytopes-remark124-cubicpoly"></a>
**`UniquePolytopes.Remark124.cubicPoly`** (line 47). The polynomial of (12.5) in the two variables `X 0 = ξ` and `X 1 = ζ`.

```lean
def UniquePolytopes.Remark124.cubicPoly : MvPolynomial (Fin 2) ℂ :=
(28 - 20 * MvPolynomial.X 1) * MvPolynomial.X 0 ^ 2 - 36 * MvPolynomial.X 0 * MvPolynomial.X 1 +
  (135 - 150 * MvPolynomial.X 0) * MvPolynomial.X 1 ^ 2
```

### File `UniquePolytopes/Remarks/S1_3.lean`

<a id="def-uniquepolytopes-remark13-pol"></a>
**`UniquePolytopes.Remark13.Pol`** (line 46). The labelled `d`-polytopes with `N` vertices: the vertices are named by `0, .., N - 1`.

```lean
@[reducible] def UniquePolytopes.Remark13.Pol : ℕ → ℕ → Type :=
fun (N d : ℕ) ↦ { p : Fin N → Fin d → ℝ // PU6.IsPolytope p }
```

Uses: [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-uniquepolytopes-remark13-labelled"></a>
**`UniquePolytopes.Remark13.Labelled`** (line 49). The labelled types: a labelled type is the family of the vertex sets of the faces.

```lean
def UniquePolytopes.Remark13.Labelled : (N : ℕ) → ℕ → Set (Set (Set (Fin N))) :=
fun (N d : ℕ) ↦
  {T : Set (Set (Fin N)) | ∃ (p : UniquePolytopes.Remark13.Pol N d), T = {Z : Set (Fin N) | PU6.IsFace (↑p) Z}}
```

Uses: [`PU6.IsFace`](#def-pu6-isface), [`UniquePolytopes.Remark13.Pol`](#def-uniquepolytopes-remark13-pol), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-uniquepolytopes-remark13-typesetoid"></a>
**`UniquePolytopes.Remark13.typeSetoid`** (line 62). Two polytopes have the same type if their face lattices are isomorphic.

```lean
@[instance_reducible] def UniquePolytopes.Remark13.typeSetoid : (N d : ℕ) → Setoid (UniquePolytopes.Remark13.Pol N d) :=
fun (N d : ℕ) ↦
  { r := fun (p q : UniquePolytopes.Remark13.Pol N d) ↦ PU6.CombEquiv ↑p ↑q,
    iseqv := UniquePolytopes.Remark13.typeSetoid._proof_1 N d }
```

Uses: [`PU6.CombEquiv`](#def-pu6-combequiv), [`UniquePolytopes.Remark13.Pol`](#def-uniquepolytopes-remark13-pol), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-uniquepolytopes-remark13-types"></a>
**`UniquePolytopes.Remark13.Types`** (line 65). The types without labels of the `d`-polytopes with `N` vertices.

```lean
@[reducible] def UniquePolytopes.Remark13.Types : ℕ → ℕ → Type :=
fun (N d : ℕ) ↦ Quotient (UniquePolytopes.Remark13.typeSetoid N d)
```

Uses: [`UniquePolytopes.Remark13.Pol`](#def-uniquepolytopes-remark13-pol), [`UniquePolytopes.Remark13.typeSetoid`](#def-uniquepolytopes-remark13-typesetoid).

<a id="def-uniquepolytopes-remark13-labellednumber"></a>
**`UniquePolytopes.Remark13.labelledNumber`** (line 68). The number of the labelled types.

```lean
def UniquePolytopes.Remark13.labelledNumber : ℕ → ℕ → ℕ :=
fun (N d : ℕ) ↦ (UniquePolytopes.Remark13.Labelled N d).ncard
```

Uses: [`UniquePolytopes.Remark13.Labelled`](#def-uniquepolytopes-remark13-labelled).

<a id="def-uniquepolytopes-remark13-typenumber"></a>
**`UniquePolytopes.Remark13.typeNumber`** (line 70). The number of the types without labels.

```lean
def UniquePolytopes.Remark13.typeNumber : ℕ → ℕ → ℕ :=
fun (N d : ℕ) ↦ Nat.card (UniquePolytopes.Remark13.Types N d)
```

Uses: [`UniquePolytopes.Remark13.Types`](#def-uniquepolytopes-remark13-types).

<a id="def-uniquepolytopes-remark13-uniquenumber"></a>
**`UniquePolytopes.Remark13.uniqueNumber`** (line 72). The number of the types without labels of the projectively unique polytopes.

```lean
def UniquePolytopes.Remark13.uniqueNumber : ℕ → ℕ → ℕ :=
fun (N d : ℕ) ↦
  {t : UniquePolytopes.Remark13.Types N d |
      ∃ (p : UniquePolytopes.Remark13.Pol N d), PU6.ProjectivelyUnique ↑p ∧ t = ⟦p⟧}.ncard
```

Uses: [`UniquePolytopes.Remark13.Types`](#def-uniquepolytopes-remark13-types), [`PU6.ProjectivelyUnique`](#def-pu6-projectivelyunique), [`UniquePolytopes.Remark13.Pol`](#def-uniquepolytopes-remark13-pol), [`UniquePolytopes.Remark13.typeSetoid`](#def-uniquepolytopes-remark13-typesetoid), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-uniquepolytopes-remark13-padrolphilippesantos-theorem-1-1"></a>
**`UniquePolytopes.Remark13.PadrolPhilippeSantos_Theorem_1_1`** (line 125). The statement of a published theorem, Padrol, Philippe and Santos 2024, Theorem 1.1: a lower bound for the number of the labelled types. It is assumed where it is used, and it is not proved here.

```lean
def UniquePolytopes.Remark13.PadrolPhilippeSantos_Theorem_1_1 : Prop :=
∀ (d : ℕ),
  3 < d →
    ∀ (δ : ℝ),
      0 < δ →
        ∃ (N0 : ℕ), ∀ (N : ℕ), N0 ≤ N → ↑N.factorial ^ (↑d - 2 - δ) ≤ ↑(UniquePolytopes.Remark13.labelledNumber N d)
```

Uses: [`UniquePolytopes.Remark13.labelledNumber`](#def-uniquepolytopes-remark13-labellednumber).

<a id="def-uniquepolytopes-remark13-alon-theorem-5-1"></a>
**`UniquePolytopes.Remark13.Alon_Theorem_5_1`** (line 130). The statement of a published theorem, Alon 1986, Theorem 5.1: an upper bound for the number of the labelled types. It is assumed where it is used, and it is not proved here.

```lean
def UniquePolytopes.Remark13.Alon_Theorem_5_1 : Prop :=
∀ (d : ℕ),
  4 ≤ d →
    ∀ (ε : ℝ),
      0 < ε → ∃ (N0 : ℕ), ∀ (N : ℕ), N0 ≤ N → ↑(UniquePolytopes.Remark13.labelledNumber N d) ≤ ↑N ^ ((↑d ^ 2 + ε) * ↑N)
```

Uses: [`UniquePolytopes.Remark13.labelledNumber`](#def-uniquepolytopes-remark13-labellednumber).

### File `UniquePolytopes/Remarks/S1_3b.lean`

<a id="def-uniquepolytopes-remark13-labellings"></a>
**`UniquePolytopes.Remark13.labellings`** (line 60). The labellings of the type `t`: the labelled types of the polytopes of the type `t`.

```lean
def UniquePolytopes.Remark13.labellings : {N d : ℕ} → UniquePolytopes.Remark13.Types N d → Set (Set (Set (Fin N))) :=
fun {N d : ℕ} (t : UniquePolytopes.Remark13.Types N d) ↦
  {L : Set (Set (Fin N)) |
    ∃ (p : UniquePolytopes.Remark13.Pol N d), ⟦p⟧ = t ∧ L = {Z : Set (Fin N) | PU6.IsFace (↑p) Z}}
```

Uses: [`UniquePolytopes.Remark13.Types`](#def-uniquepolytopes-remark13-types), [`PU6.IsFace`](#def-pu6-isface), [`UniquePolytopes.Remark13.Pol`](#def-uniquepolytopes-remark13-pol), [`UniquePolytopes.Remark13.typeSetoid`](#def-uniquepolytopes-remark13-typesetoid), [`PU6.IsPolytope`](#def-pu6-ispolytope).

### File `UniquePolytopes/Remarks/SixVertices.lean`

<a id="def-uniquepolytopes-remarks-simplicial"></a>
**`UniquePolytopes.Remarks.Simplicial`** (line 53). simplicial: each facet (a maximal proper face) has exactly four vertices.

```lean
def UniquePolytopes.Remarks.Simplicial : {ι : Type} → (ι → Fin 4 → ℝ) → Prop :=
fun {ι : Type} (v : ι → Fin 4 → ℝ) ↦ ∀ (Z : Set ι), PT4Fin.IsFacet v Z → Z.ncard = 4
```

Uses: [`PT4Fin.IsFacet`](#def-pt4fin-isfacet).

<a id="def-uniquepolytopes-remarks-sumtetrahedronsegment"></a>
**`UniquePolytopes.Remarks.sumTetrahedronSegment`** (line 181). The free sum of a tetrahedron and a segment.

```lean
def UniquePolytopes.Remarks.sumTetrahedronSegment : Fin 6 → Fin 4 → ℝ :=
![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, -1, -1, 0], ![0, 0, 0, 1], ![0, 0, 0, -1]]
```

<a id="def-uniquepolytopes-remarks-sumtriangles"></a>
**`UniquePolytopes.Remarks.sumTriangles`** (line 184). The free sum of two triangles.

```lean
def UniquePolytopes.Remarks.sumTriangles : Fin 6 → Fin 4 → ℝ :=
![![1, 0, 0, 0], ![0, 1, 0, 0], ![-1, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![0, 0, -1, -1]]
```

### File `UniquePolytopes/Remarks/SlackNotRadical.lean`

<a id="def-pt4-slk-fct"></a>
**`PT4.Slk.Fct`** (line 50). The facets of the polytope with the vertex list `v`, as sets of vertices.

```lean
@[reducible] def PT4.Slk.Fct : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦ { Z : Set V // PT4Fin.IsFacet v Z }
```

Uses: [`PT4Fin.IsFacet`](#def-pt4fin-isfacet).

<a id="def-pt4-slk-pr"></a>
**`PT4.Slk.Pr`** (line 53). The pairs of a facet and a vertex that is not on it.

```lean
@[reducible] def PT4.Slk.Pr : {V : Type} → {d : ℕ} → (V → Fin d → ℝ) → Type :=
fun {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦ { p : PT4.Slk.Fct v × V // p.2 ∉ ↑p.1 }
```

Uses: [`PT4Fin.IsFacet`](#def-pt4fin-isfacet), [`PT4.Slk.Fct`](#def-pt4-slk-fct).

<a id="def-pt4-slk-slackmatrix"></a>
**`PT4.Slk.slackMatrix`** (line 58). The symbolic slack matrix: an unknown for each facet and each vertex not on it, and 0 at the incidences.

```lean
def PT4.Slk.slackMatrix.{u_1} : (K : Type u_1) →
  [inst : CommRing K] →
    {V : Type} → {d : ℕ} → (v : V → Fin d → ℝ) → Matrix (PT4.Slk.Fct v) V (MvPolynomial (PT4.Slk.Pr v) K) :=
fun (K : Type u_1) [CommRing K] {V : Type} {d : ℕ} (v : V → Fin d → ℝ) (F : PT4.Slk.Fct v) (i : V) ↦
  if h : i ∈ ↑F then 0 else MvPolynomial.X ⟨(F, i), h⟩
```

Uses: [`PT4.Slk.Pr`](#def-pt4-slk-pr), [`PT4Fin.IsFacet`](#def-pt4fin-isfacet), [`PT4.Slk.Fct`](#def-pt4-slk-fct).

<a id="def-pt4-slk-minorideal"></a>
**`PT4.Slk.minorIdeal`** (line 62). The ideal of the (d+2)-minors of the symbolic slack matrix.

```lean
def PT4.Slk.minorIdeal.{u_1} : (K : Type u_1) →
  [inst : CommRing K] → {V : Type} → {d : ℕ} → (v : V → Fin d → ℝ) → Ideal (MvPolynomial (PT4.Slk.Pr v) K) :=
fun (K : Type u_1) [CommRing K] {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  Ideal.span
    {g : MvPolynomial (PT4.Slk.Pr v) K |
      ∃ (r : Fin (d + 2) → PT4.Slk.Fct v) (c : Fin (d + 2) → V), g = ((PT4.Slk.slackMatrix K v).submatrix r c).det}
```

Uses: [`PT4.Slk.Pr`](#def-pt4-slk-pr), [`PT4.Slk.slackMatrix`](#def-pt4-slk-slackmatrix), [`PT4.Slk.Fct`](#def-pt4-slk-fct).

<a id="def-pt4-slk-slackideal"></a>
**`PT4.Slk.slackIdeal`** (line 66). THE SLACK IDEAL: the polynomials h for which the product of h and some monomial is in the ideal of the (d+2)-minors.

```lean
def PT4.Slk.slackIdeal.{u_1} : (K : Type u_1) →
  [inst : CommRing K] → {V : Type} → {d : ℕ} → (v : V → Fin d → ℝ) → Ideal (MvPolynomial (PT4.Slk.Pr v) K) :=
fun (K : Type u_1) [inst : CommRing K] {V : Type} {d : ℕ} (v : V → Fin d → ℝ) ↦
  {
    carrier :=
      {h : MvPolynomial (PT4.Slk.Pr v) K |
        ∃ (s : PT4.Slk.Pr v →₀ ℕ), (MvPolynomial.monomial s) 1 * h ∈ PT4.Slk.minorIdeal K v},
    add_mem' := @PT4.Slk.slackIdeal._proof_1 K inst V d v, zero_mem' := PT4.Slk.slackIdeal._proof_2 K v,
    smul_mem' := PT4.Slk.slackIdeal._proof_3 K v }
```

Uses: [`PT4.Slk.Pr`](#def-pt4-slk-pr), [`PT4.Slk.minorIdeal`](#def-pt4-slk-minorideal).

<a id="def-pt4-slk-param"></a>
**`PT4.Slk.Param`** (line 663). The functor property: F_A(y), y in A with y^m = 0, are A-realizations of v, one in each class, for each test ring A, compatible with homomorphisms.

```lean
def PT4.Slk.Param : (m : ℕ) →
  {V : Type} →
    {d : ℕ} →
      (V → Fin d → ℝ) →
        ((A : Type) →
            [inst : CommRing A] →
              [inst_1 : Algebra ℝ A] → PT4.LocSch.Loc A → { y : A // y ^ m = 0 } → V → Fin (d + 1) → A) →
          Prop :=
fun (m : ℕ) {V : Type} {d : ℕ} (v : V → Fin d → ℝ)
    (F :
      (A : Type) →
        [inst : CommRing A] →
          [inst_1 : Algebra ℝ A] → PT4.LocSch.Loc A → { y : A // y ^ m = 0 } → V → Fin (d + 1) → A) ↦
  (∀ (A : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] (L : PT4.LocSch.Loc A),
      (∀ (y : { y : A // y ^ m = 0 }), PT4.LocSch.AReal L v (F A L y)) ∧
        (∀ (y y' : { y : A // y ^ m = 0 }), PT4.LocSch.Eqv L (F A L y) (F A L y') → y = y') ∧
          ∀ (X : V → Fin (d + 1) → A),
            PT4.LocSch.AReal L v X → ∃ (y : { y : A // y ^ m = 0 }), PT4.LocSch.Eqv L (F A L y) X) ∧
    ∀ (A B : Type) [inst : CommRing A] [inst_1 : Algebra ℝ A] [inst_2 : CommRing B] [inst_3 : Algebra ℝ B]
      (LA : PT4.LocSch.Loc A) (LB : PT4.LocSch.Loc B) (φ : A →ₐ[ℝ] B),
      (∀ (a : A), LB.π (φ a) = LA.π a) →
        ∀ (y : { y : A // y ^ m = 0 }) (z : { z : B // z ^ m = 0 }),
          ↑z = φ ↑y → PT4.LocSch.Eqv LB (fun (i : V) (k : Fin (d + 1)) ↦ φ (F A LA y i k)) (F B LB z)
```

Uses: [`PT4.LocSch.AReal`](#def-pt4-locsch-areal), [`PT4.LocSch.Loc`](#def-pt4-locsch-loc), [`PT4.LocSch.Eqv`](#def-pt4-locsch-eqv).

### File `UniquePolytopes/Remarks/SlackRank.lean`

<a id="def-uniquepolytopes-text-matrix01"></a>
**`UniquePolytopes.Text.matrix01`** (line 42). The matrix with the entry 0 for each incidence of a facet and a vertex and the entry 1 for all other pairs.

```lean
def UniquePolytopes.Text.matrix01 : {ι : Type} → {d : ℕ} → (v : ι → Fin d → ℝ) → Matrix (PT4Fin.Fct v) ι ℝ :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (F : PT4Fin.Fct v) (i : ι) ↦ if i ∈ ↑F then 0 else 1
```

Uses: [`PT4Fin.hom`](#def-pt4fin-hom), [`PU6.IsFace`](#def-pu6-isface), [`PT4Fin.Fct`](#def-pt4fin-fct), [`PT4Fin.Eh`](#def-pt4fin-eh).

### File `UniquePolytopes/Remarks/SmallestDimension.lean`

<a id="def-uniquepolytopes-text-edgenumber"></a>
**`UniquePolytopes.Text.edgeNumber`** (line 50). The number of the edges: the faces of dimension 1.

```lean
def UniquePolytopes.Text.edgeNumber : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → ℕ :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) ↦
  Nat.card { Z : Set ι // PU6.IsFace v Z ∧ Module.finrank ℝ ↥(Submodule.span ℝ ((fun (i : ι) ↦ (1, v i)) '' Z)) = 2 }
```

Uses: [`PU6.IsFace`](#def-pu6-isface).

<a id="def-uniquepolytopes-text-adiprasitoziegler-section-1"></a>
**`UniquePolytopes.Text.AdiprasitoZiegler_Section_1`** (line 54). Adiprasito and Ziegler, Invent.

```lean
def UniquePolytopes.Text.AdiprasitoZiegler_Section_1 : Prop :=
(∀ (N : ℕ) (v : Fin N → Fin 2 → ℝ), PU6.IsPolytope v → (PU6.ProjectivelyUnique v ↔ N = 3 ∨ N = 4)) ∧
  ∀ (N : ℕ) (v : Fin N → Fin 3 → ℝ),
    PU6.IsPolytope v → (PU6.ProjectivelyUnique v ↔ UniquePolytopes.Text.edgeNumber v ≤ 9)
```

Uses: [`UniquePolytopes.Text.edgeNumber`](#def-uniquepolytopes-text-edgenumber), [`PU6.ProjectivelyUnique`](#def-pu6-projectivelyunique), [`PU6.IsPolytope`](#def-pu6-ispolytope).

<a id="def-uniquepolytopes-text-infinitelymanyunique"></a>
**`UniquePolytopes.Text.InfinitelyManyUnique`** (line 59). There are infinitely many types of projectively unique `d`-polytopes, as in Theorem 1.1.

```lean
def UniquePolytopes.Text.InfinitelyManyUnique : ℕ → Prop :=
fun (d : ℕ) ↦
  ∃ (V : ℕ → Type) (x : (t : ℕ) → Fintype (V t)) (v : (t : ℕ) → V t → Fin d → ℝ),
    (∀ (t : ℕ), PU6.IsPolytope (v t) ∧ PU6.ProjectivelyUnique (v t)) ∧ ∀ (s t : ℕ), s ≠ t → ¬PU6.CombEquiv (v s) (v t)
```

Uses: [`PU6.CombEquiv`](#def-pu6-combequiv), [`PU6.ProjectivelyUnique`](#def-pu6-projectivelyunique), [`PU6.IsPolytope`](#def-pu6-ispolytope).

### File `UniquePolytopes/Remarks/StarPolygon.lean`

<a id="def-uniquepolytopes-star-p"></a>
**`UniquePolytopes.Star.P`** (line 32). The point `a_{ht} = (cos (2π h t / n), sin (2π h t / n))`.

```lean
def UniquePolytopes.Star.P : ℕ → ℤ → ℤ → ℝ × ℝ :=
fun (n : ℕ) (h t : ℤ) ↦ (Real.cos (2 * Real.pi * (↑h * ↑t) / ↑n), Real.sin (2 * Real.pi * (↑h * ↑t) / ↑n))
```

<a id="def-uniquepolytopes-star-side"></a>
**`UniquePolytopes.Star.side`** (line 86). The side of the point `r` of the line through `p` and `q`.

```lean
def UniquePolytopes.Star.side : ℝ × ℝ → ℝ × ℝ → ℝ × ℝ → ℝ :=
fun (p q r : ℝ × ℝ) ↦ (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)
```

### File `UniquePolytopes/Remarks/TangentFlex.lean`

<a id="def-uniquepolytopes-tangent-xv"></a>
**`UniquePolytopes.Tangent.xv`** (line 185). The vector `x_i = (1, p_i)`.

```lean
def UniquePolytopes.Tangent.xv : {ι : Type} → {d : ℕ} → (ι → Fin d → ℝ) → ι → Fin (d + 1) → ℝ :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (i : ι) ↦ Fin.cons 1 (v i)
```

<a id="def-uniquepolytopes-tangent-av"></a>
**`UniquePolytopes.Tangent.av`** (line 188). The coefficients of the form `a_F`.

```lean
def UniquePolytopes.Tangent.av : {ι : Type} →
  {d : ℕ} → {v : ι → Fin d → ℝ} → (PT4Fin.Fct v → ℝ) → (PT4Fin.Fct v → Fin d → ℝ) → PT4Fin.Fct v → Fin (d + 1) → ℝ :=
fun {ι : Type} {d : ℕ} {v : ι → Fin d → ℝ} (b : PT4Fin.Fct v → ℝ) (a : PT4Fin.Fct v → Fin d → ℝ) (F : PT4Fin.Fct v) ↦
  Fin.cons (b F) (a F)
```

Uses: [`PT4Fin.Fct`](#def-pt4fin-fct).

<a id="def-uniquepolytopes-tangent-isflex"></a>
**`UniquePolytopes.Tangent.IsFlex`** (line 191). A first-order flex: `η_F(x_i) + a_F(ξ_i) = 0` if the vertex `i` is on the facet `F`.

```lean
def UniquePolytopes.Tangent.IsFlex : {ι : Type} →
  {d : ℕ} →
    (v : ι → Fin d → ℝ) →
      (PT4Fin.Fct v → ℝ) →
        (PT4Fin.Fct v → Fin d → ℝ) → (ι → Fin (d + 1) → ℝ) → (PT4Fin.Fct v → Fin (d + 1) → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (b : PT4Fin.Fct v → ℝ) (a : PT4Fin.Fct v → Fin d → ℝ)
    (ξ : ι → Fin (d + 1) → ℝ) (η : PT4Fin.Fct v → Fin (d + 1) → ℝ) ↦
  ∀ (F : PT4Fin.Fct v), ∀ i ∈ ↑F, η F ⬝ᵥ UniquePolytopes.Tangent.xv v i + UniquePolytopes.Tangent.av b a F ⬝ᵥ ξ i = 0
```

Uses: [`PT4Fin.hom`](#def-pt4fin-hom), [`PU6.IsFace`](#def-pu6-isface), [`PT4Fin.Fct`](#def-pt4fin-fct), [`PT4Fin.Eh`](#def-pt4fin-eh), [`UniquePolytopes.Tangent.xv`](#def-uniquepolytopes-tangent-xv), [`UniquePolytopes.Tangent.av`](#def-uniquepolytopes-tangent-av).

<a id="def-uniquepolytopes-tangent-istrivialflex"></a>
**`UniquePolytopes.Tangent.IsTrivialFlex`** (line 195). A trivial flex: `ξ_i = A x_i + s_i x_i` and `η_F = - a_F ∘ A + t_F a_F` for a linear map `A` and factors `s_i`, `t_F`.

```lean
def UniquePolytopes.Tangent.IsTrivialFlex : {ι : Type} →
  {d : ℕ} →
    (v : ι → Fin d → ℝ) →
      (PT4Fin.Fct v → ℝ) →
        (PT4Fin.Fct v → Fin d → ℝ) → (ι → Fin (d + 1) → ℝ) → (PT4Fin.Fct v → Fin (d + 1) → ℝ) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (b : PT4Fin.Fct v → ℝ) (a : PT4Fin.Fct v → Fin d → ℝ)
    (ξ : ι → Fin (d + 1) → ℝ) (η : PT4Fin.Fct v → Fin (d + 1) → ℝ) ↦
  ∃ (A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) (s : ι → ℝ) (t : PT4Fin.Fct v → ℝ),
    (∀ (i : ι), ξ i = A.mulVec (UniquePolytopes.Tangent.xv v i) + s i • UniquePolytopes.Tangent.xv v i) ∧
      ∀ (F : PT4Fin.Fct v),
        η F = -Matrix.vecMul (UniquePolytopes.Tangent.av b a F) A + t F • UniquePolytopes.Tangent.av b a F
```

Uses: [`PT4Fin.Fct`](#def-pt4fin-fct), [`UniquePolytopes.Tangent.xv`](#def-uniquepolytopes-tangent-xv), [`UniquePolytopes.Tangent.av`](#def-uniquepolytopes-tangent-av).

### File `UniquePolytopes/Remarks/ThreeFacts.lean`

<a id="def-uniquepolytopes-text-isformof"></a>
**`UniquePolytopes.Text.IsFormOf`** (line 30). `ψ` is the form of the facet `F`: it is `0` on the facet and positive at all other vertices.

```lean
def UniquePolytopes.Text.IsFormOf : {ι : Type} →
  {d : ℕ} → (v : ι → Fin d → ℝ) → PT4Fin.Fct v → Module.Dual ℝ (PT4Fin.Eh d) → Prop :=
fun {ι : Type} {d : ℕ} (v : ι → Fin d → ℝ) (F : PT4Fin.Fct v) (ψ : Module.Dual ℝ (PT4Fin.Eh d)) ↦
  ∀ (i : ι), (i ∈ ↑F → ψ (1, v i) = 0) ∧ (i ∉ ↑F → 0 < ψ (1, v i))
```

Uses: [`PT4Fin.hom`](#def-pt4fin-hom), [`PU6.IsFace`](#def-pu6-isface), [`PT4Fin.Fct`](#def-pt4fin-fct), [`PT4Fin.Eh`](#def-pt4fin-eh).

### File `UniquePolytopes/Remarks/Translation.lean`

<a id="def-uniquepolytopes-text-shiftcap"></a>
**`UniquePolytopes.Text.shiftCap`** (line 28). The cap `w` translated by `a` in the direction of the columns.

```lean
def UniquePolytopes.Text.shiftCap : ℝ → PT4.Arith.Ell → PT4.Arith.Ell :=
fun (a : ℝ) (w : PT4.Arith.Ell) ↦ { la := w.la, mu := w.mu, rho := w.rho, c := w.c + a, d := w.d }
```

Uses: [`PT4.Arith.Ell`](#def-pt4-arith-ell).

<a id="def-uniquepolytopes-text-tau"></a>
**`UniquePolytopes.Text.tau`** (line 34). The affine map `(x,y) ↦ (x + a, y + 2ax + a²)`.

```lean
def UniquePolytopes.Text.tau : ℝ → ℝ × ℝ → ℝ × ℝ :=
fun (a : ℝ) (p : ℝ × ℝ) ↦ (p.1 + a, p.2 + 2 * a * p.1 + a ^ 2)
```

<a id="def-uniquepolytopes-text-fixescolumns"></a>
**`UniquePolytopes.Text.FixesColumns`** (line 37). Condition (A4) for columns `x 0 < … < x (n-1)` of which the integers can start anywhere: the integer columns fix the other columns.

```lean
def UniquePolytopes.Text.FixesColumns : ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℝ) → Set PT4.Arith.Ell → Prop :=
fun (n m : ℕ) (x z : ℕ → ℝ) (C : Set PT4.Arith.Ell) ↦
  ∀ (α : ℝ → ℝ × ℝ),
    (PT4.PapLay.ConvexPolygon n fun (t : ℕ) ↦ α (x t)) →
      (∀ t < n, ∀ (k : ℤ), x t = ↑k → α (x t) = (x t, x t ^ 2)) →
        (∀ w ∈ C, PT4.PapLay.Fits n m x z α w) → ∀ t < n, α (x t) = (x t, x t ^ 2)
```

Uses: [`PT4.PapLay.ConvexPolygon`](#def-pt4-paplay-convexpolygon), [`PT4.PapLay.Fits`](#def-pt4-paplay-fits), [`PT4.Arith.Ell`](#def-pt4-arith-ell).

### File `UniquePolytopes/UsualForms.lean`

<a id="def-uniquepolytopes-usualforms-pm"></a>
**`UniquePolytopes.UsualForms.pm`** (line 34). The projective map of a linear bijection `g` of `ℝ × ℝ^d`: the point `x` goes to the second part of `g (1, x)`, divided by the first part.

```lean
def UniquePolytopes.UsualForms.pm : {d : ℕ} → ((ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)) → (Fin d → ℝ) → Fin d → ℝ :=
fun {d : ℕ} (g : (ℝ × (Fin d → ℝ)) ≃ₗ[ℝ] ℝ × (Fin d → ℝ)) (x : Fin d → ℝ) ↦ (g (1, x)).1⁻¹ • (g (1, x)).2
```

<a id="def-uniquepolytopes-usualforms-pairs"></a>
**`UniquePolytopes.UsualForms.pairs`** (line 172). The two lists of unknowns, one with the facets as faces of dimension d - 1 and one with the facets as maximal proper faces, correspond to each other: the pair of a facet and a vertex stays the same.

```lean
def UniquePolytopes.UsualForms.pairs : {V : Type} →
  [Fintype V] → {d : ℕ} → {v : V → Fin d → ℝ} → UniquePolytopes.Challenge.IsPolytope v → PL.F2.NI v ≃ PT4.Slk.Pr v :=
fun {V : Type} [Fintype V] {d : ℕ} {v : V → Fin d → ℝ} (hv : UniquePolytopes.Challenge.IsPolytope v) ↦
  {
    toFun := fun (p : PL.F2.NI v) ↦
      ⟨(⟨↑(↑p).1, UniquePolytopes.UsualForms.pairs._proof_1 hv p⟩, (↑p).2),
        UniquePolytopes.UsualForms.pairs._proof_2 p⟩,
    invFun := fun (p : PT4.Slk.Pr v) ↦
      ⟨(⟨↑(↑p).1, UniquePolytopes.UsualForms.pairs._proof_3 hv p⟩, (↑p).2),
        UniquePolytopes.UsualForms.pairs._proof_4 p⟩,
    left_inv := UniquePolytopes.UsualForms.pairs._proof_7 hv,
    right_inv := UniquePolytopes.UsualForms.pairs._proof_10 hv }
```

Uses: [`PT4.Slk.Pr`](#def-pt4-slk-pr), [`PT4Fin.IsFacet`](#def-pt4fin-isfacet), [`UniquePolytopes.Challenge.IsPolytope`](VERIFY.md#def-uniquepolytopes-challenge-ispolytope), [`PL.F2.NI`](#def-pl-f2-ni), [`PT4.Slk.Fct`](#def-pt4-slk-fct), [`PT4Fin.hom`](#def-pt4fin-hom), [`PU6.IsFace`](#def-pu6-isface), [`PT4Fin.Fct`](#def-pt4fin-fct), [`PT4Fin.Eh`](#def-pt4fin-eh).
