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
Library.Nineteen.Sides0: a part of the side test of Library.Nineteen.SideTable (source, hand proof and fidelity: see there); one theorem for each pair a < b. Written by a script.
SOURCE: the longer proof in words, the finite determinant check. HAND PROOF. As in Library.Nineteen.SideTable: signs of 5 x 5 determinants in interval arithmetic.
FIDELITY. Each c_a_b runs over all c, d with b < c < d < 19.
-/

namespace PT4
namespace R19
set_option maxRecDepth 100000
theorem c_0_1 : ch2 0 1 = true := by decide +kernel
theorem c_0_4 : ch2 0 4 = true := by decide +kernel
theorem c_0_9 : ch2 0 9 = true := by decide +kernel
theorem c_0_12 : ch2 0 12 = true := by decide +kernel
theorem c_0_13 : ch2 0 13 = true := by decide +kernel
theorem c_0_16 : ch2 0 16 = true := by decide +kernel
theorem c_2_5 : ch2 2 5 = true := by decide +kernel
theorem c_2_8 : ch2 2 8 = true := by decide +kernel
theorem c_2_17 : ch2 2 17 = true := by decide +kernel
theorem c_3_6 : ch2 3 6 = true := by decide +kernel
theorem c_3_7 : ch2 3 7 = true := by decide +kernel
theorem c_3_10 : ch2 3 10 = true := by decide +kernel
theorem c_3_15 : ch2 3 15 = true := by decide +kernel
theorem c_3_18 : ch2 3 18 = true := by decide +kernel
theorem c_5_11 : ch2 5 11 = true := by decide +kernel
theorem c_5_14 : ch2 5 14 = true := by decide +kernel
theorem c_6_9 : ch2 6 9 = true := by decide +kernel
theorem c_6_12 : ch2 6 12 = true := by decide +kernel
theorem c_6_13 : ch2 6 13 = true := by decide +kernel
theorem c_6_16 : ch2 6 16 = true := by decide +kernel
theorem c_8_17 : ch2 8 17 = true := by decide +kernel
theorem c_9_10 : ch2 9 10 = true := by decide +kernel
theorem c_9_15 : ch2 9 15 = true := by decide +kernel
theorem c_9_18 : ch2 9 18 = true := by decide +kernel
theorem c_11_14 : ch2 11 14 = true := by decide +kernel
theorem c_12_13 : ch2 12 13 = true := by decide +kernel
theorem c_12_16 : ch2 12 16 = true := by decide +kernel
theorem c_14_17 : ch2 14 17 = true := by decide +kernel
theorem c_15_18 : ch2 15 18 = true := by decide +kernel
end R19
end PT4
