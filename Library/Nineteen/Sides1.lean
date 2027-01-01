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
Library.Nineteen.Sides1: a part of the side test of Library.Nineteen.SideTable (source, hand proof and fidelity: see there); one theorem for each pair a < b. Written by a script.
SOURCE: the longer proof in words, the finite determinant check. HAND PROOF. As in Library.Nineteen.SideTable: signs of 5 x 5 determinants in interval arithmetic.
FIDELITY. Each c_a_b runs over all c, d with b < c < d < 19.
-/

namespace PT4
namespace R19
set_option maxRecDepth 100000
theorem c_0_2 : ch2 0 2 = true := by decide +kernel
theorem c_0_11 : ch2 0 11 = true := by decide +kernel
theorem c_0_14 : ch2 0 14 = true := by decide +kernel
theorem c_1_4 : ch2 1 4 = true := by decide +kernel
theorem c_1_9 : ch2 1 9 = true := by decide +kernel
theorem c_1_12 : ch2 1 12 = true := by decide +kernel
theorem c_1_13 : ch2 1 13 = true := by decide +kernel
theorem c_1_16 : ch2 1 16 = true := by decide +kernel
theorem c_3_5 : ch2 3 5 = true := by decide +kernel
theorem c_3_8 : ch2 3 8 = true := by decide +kernel
theorem c_3_17 : ch2 3 17 = true := by decide +kernel
theorem c_4_6 : ch2 4 6 = true := by decide +kernel
theorem c_4_7 : ch2 4 7 = true := by decide +kernel
theorem c_4_10 : ch2 4 10 = true := by decide +kernel
theorem c_4_15 : ch2 4 15 = true := by decide +kernel
theorem c_4_18 : ch2 4 18 = true := by decide +kernel
theorem c_6_11 : ch2 6 11 = true := by decide +kernel
theorem c_6_14 : ch2 6 14 = true := by decide +kernel
theorem c_7_9 : ch2 7 9 = true := by decide +kernel
theorem c_7_12 : ch2 7 12 = true := by decide +kernel
theorem c_7_13 : ch2 7 13 = true := by decide +kernel
theorem c_7_16 : ch2 7 16 = true := by decide +kernel
theorem c_9_17 : ch2 9 17 = true := by decide +kernel
theorem c_10_15 : ch2 10 15 = true := by decide +kernel
theorem c_10_18 : ch2 10 18 = true := by decide +kernel
theorem c_12_14 : ch2 12 14 = true := by decide +kernel
theorem c_13_16 : ch2 13 16 = true := by decide +kernel
theorem c_15_17 : ch2 15 17 = true := by decide +kernel
theorem c_16_18 : ch2 16 18 = true := by decide +kernel
end R19
end PT4
