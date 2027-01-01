/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Rational.Tables

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Rational.SmallNumbers

The two tables pass the check, and the finite range follows.

CREDIT. The integer grid, the quadratic functions with a centre, the five special functions and the main steps of the reconstruction are due to A. S. Ziegler,
*Infinitely many projectively unique polytopes in every dimension at least four*, preprint, version 1, 27 December 2026, doi:10.5281/zenodo.25697872, Sections 2 and 3.
There the points of the grid are the vertices. Here, as in Section 14 of the paper, the functions are the vertices and the points of the grid are linear forms.
-/

namespace RatPU

theorem a25 : admB 25 25 O25 R25 = true := by decide +kernel
theorem f25 : L25.all (okF 25 25 R25) = true := by decide +kernel
theorem p25 : npB 25 25 O25 L25 = true := by decide +kernel
theorem a32 : admB 32 32 O32 R32 = true := by decide +kernel
theorem f32 : L32.all (okF 32 32 R32) = true := by decide +kernel
theorem p32 : npB 32 32 O32 L32 = true := by decide +kernel

/-- Every vertex number from 105 to 275 has its data.

Source: Proposition 14.5 (a) and (b), and the first two cases in the proof of Theorem 1.1.

Hand proof. The table with 25 columns and rows has 45 centres, so 25 + 25 + 10 + 45 = 105 selected forms, and 119 further forms: 105 to 224.
The table with 32 columns and rows has 59 centres, so 133 selected forms, and 142 listed further forms: 133 to 275. Theorem `has_of` gives each
number between, by taking the first `j` further forms. The six Boolean checks are finite integer computations done by the kernel.

Fidelity. `Has v` is the definition in `Library.Rational.Defs`. The proof uses computation in the kernel
(`decide +kernel`) and no compiled code. -/
theorem partB_finite_proved (v : ℕ) (h1 : 105 ≤ v) (h2 : v ≤ 275) : Has v := by
  have o25 : O25.length = 45 := by decide +kernel
  have l25 : L25.length = 119 := by decide +kernel
  have o32 : O32.length = 59 := by decide +kernel
  have l32 : L32.length = 142 := by decide +kernel
  rcases Nat.lt_or_ge v 225 with h | h
  · have := has_of 25 25 O25 R25 L25 a25 f25 p25 (v - 105) (by omega)
    rwa [o25, show 25 + 25 + 10 + 45 + (v - 105) = v by omega] at this
  · have := has_of 32 32 O32 R32 L32 a32 f32 p32 (v - 133) (by omega)
    rwa [o32, show 32 + 32 + 10 + 59 + (v - 133) = v by omega] at this

end RatPU
