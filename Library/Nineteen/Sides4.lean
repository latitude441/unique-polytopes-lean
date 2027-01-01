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
Library.Nineteen.Sides4: a part of the side test of Library.Nineteen.SideTable (source, hand proof and fidelity: see there); one theorem for each pair a < b. Written by a script.
SOURCE: the longer proof in words, the finite determinant check. HAND PROOF. As in Library.Nineteen.SideTable: signs of 5 x 5 determinants in interval arithmetic.
FIDELITY. Each c_a_b runs over all c, d with b < c < d < 19.
-/

namespace PT4
namespace R19
set_option maxRecDepth 100000
theorem c_0_5 : ch2 0 5 = true := by decide +kernel
theorem c_0_8 : ch2 0 8 = true := by decide +kernel
theorem c_0_17 : ch2 0 17 = true := by decide +kernel
theorem c_1_3 : ch2 1 3 = true := by decide +kernel
theorem c_1_6 : ch2 1 6 = true := by decide +kernel
theorem c_1_7 : ch2 1 7 = true := by decide +kernel
theorem c_1_10 : ch2 1 10 = true := by decide +kernel
theorem c_1_15 : ch2 1 15 = true := by decide +kernel
theorem c_1_18 : ch2 1 18 = true := by decide +kernel
theorem c_3_11 : ch2 3 11 = true := by decide +kernel
theorem c_3_14 : ch2 3 14 = true := by decide +kernel
theorem c_4_9 : ch2 4 9 = true := by decide +kernel
theorem c_4_12 : ch2 4 12 = true := by decide +kernel
theorem c_4_13 : ch2 4 13 = true := by decide +kernel
theorem c_4_16 : ch2 4 16 = true := by decide +kernel
theorem c_6_8 : ch2 6 8 = true := by decide +kernel
theorem c_6_17 : ch2 6 17 = true := by decide +kernel
theorem c_7_10 : ch2 7 10 = true := by decide +kernel
theorem c_7_15 : ch2 7 15 = true := by decide +kernel
theorem c_7_18 : ch2 7 18 = true := by decide +kernel
theorem c_9_11 : ch2 9 11 = true := by decide +kernel
theorem c_9_14 : ch2 9 14 = true := by decide +kernel
theorem c_10_12 : ch2 10 12 = true := by decide +kernel
theorem c_10_13 : ch2 10 13 = true := by decide +kernel
theorem c_10_16 : ch2 10 16 = true := by decide +kernel
theorem c_12_17 : ch2 12 17 = true := by decide +kernel
theorem c_13_15 : ch2 13 15 = true := by decide +kernel
theorem c_13_18 : ch2 13 18 = true := by decide +kernel
end R19
end PT4
