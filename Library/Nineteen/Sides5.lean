/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Nineteen.SideTable

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Nineteen.Sides5: a part of the side test of Library.Nineteen.SideTable (source, hand proof and fidelity: see there); one theorem for each pair a < b. Written by a script.
SOURCE: the longer proof in words, the finite determinant check. HAND PROOF. As in Library.Nineteen.SideTable: signs of 5 x 5 determinants in interval arithmetic.
FIDELITY. Each c_a_b runs over all c, d with b < c < d < 19.
-/

namespace PT4
namespace R19
set_option maxRecDepth 100000
theorem c_1_5 : ch2 1 5 = true := by decide +kernel
theorem c_1_8 : ch2 1 8 = true := by decide +kernel
theorem c_1_17 : ch2 1 17 = true := by decide +kernel
theorem c_2_3 : ch2 2 3 = true := by decide +kernel
theorem c_2_6 : ch2 2 6 = true := by decide +kernel
theorem c_2_7 : ch2 2 7 = true := by decide +kernel
theorem c_2_10 : ch2 2 10 = true := by decide +kernel
theorem c_2_15 : ch2 2 15 = true := by decide +kernel
theorem c_2_18 : ch2 2 18 = true := by decide +kernel
theorem c_4_11 : ch2 4 11 = true := by decide +kernel
theorem c_4_14 : ch2 4 14 = true := by decide +kernel
theorem c_5_9 : ch2 5 9 = true := by decide +kernel
theorem c_5_12 : ch2 5 12 = true := by decide +kernel
theorem c_5_13 : ch2 5 13 = true := by decide +kernel
theorem c_5_16 : ch2 5 16 = true := by decide +kernel
theorem c_7_8 : ch2 7 8 = true := by decide +kernel
theorem c_7_17 : ch2 7 17 = true := by decide +kernel
theorem c_8_10 : ch2 8 10 = true := by decide +kernel
theorem c_8_15 : ch2 8 15 = true := by decide +kernel
theorem c_8_18 : ch2 8 18 = true := by decide +kernel
theorem c_10_11 : ch2 10 11 = true := by decide +kernel
theorem c_10_14 : ch2 10 14 = true := by decide +kernel
theorem c_11_12 : ch2 11 12 = true := by decide +kernel
theorem c_11_13 : ch2 11 13 = true := by decide +kernel
theorem c_11_16 : ch2 11 16 = true := by decide +kernel
theorem c_13_17 : ch2 13 17 = true := by decide +kernel
theorem c_14_15 : ch2 14 15 = true := by decide +kernel
theorem c_14_18 : ch2 14 18 = true := by decide +kernel
end R19
end PT4
