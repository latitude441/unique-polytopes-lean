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
Library.Nineteen.Sides2: a part of the side test of Library.Nineteen.SideTable (source, hand proof and fidelity: see there); one theorem for each pair a < b. Written by a script.
SOURCE: the longer proof in words, the finite determinant check. HAND PROOF. As in Library.Nineteen.SideTable: signs of 5 x 5 determinants in interval arithmetic.
FIDELITY. Each c_a_b runs over all c, d with b < c < d < 19.
-/

namespace PT4
namespace R19
set_option maxRecDepth 100000
theorem c_1_2 : ch2 1 2 = true := by decide +kernel
theorem c_1_11 : ch2 1 11 = true := by decide +kernel
theorem c_1_14 : ch2 1 14 = true := by decide +kernel
theorem c_2_4 : ch2 2 4 = true := by decide +kernel
theorem c_2_9 : ch2 2 9 = true := by decide +kernel
theorem c_2_12 : ch2 2 12 = true := by decide +kernel
theorem c_2_13 : ch2 2 13 = true := by decide +kernel
theorem c_2_16 : ch2 2 16 = true := by decide +kernel
theorem c_4_5 : ch2 4 5 = true := by decide +kernel
theorem c_4_8 : ch2 4 8 = true := by decide +kernel
theorem c_4_17 : ch2 4 17 = true := by decide +kernel
theorem c_5_6 : ch2 5 6 = true := by decide +kernel
theorem c_5_7 : ch2 5 7 = true := by decide +kernel
theorem c_5_10 : ch2 5 10 = true := by decide +kernel
theorem c_5_15 : ch2 5 15 = true := by decide +kernel
theorem c_5_18 : ch2 5 18 = true := by decide +kernel
theorem c_7_11 : ch2 7 11 = true := by decide +kernel
theorem c_7_14 : ch2 7 14 = true := by decide +kernel
theorem c_8_9 : ch2 8 9 = true := by decide +kernel
theorem c_8_12 : ch2 8 12 = true := by decide +kernel
theorem c_8_13 : ch2 8 13 = true := by decide +kernel
theorem c_8_16 : ch2 8 16 = true := by decide +kernel
theorem c_10_17 : ch2 10 17 = true := by decide +kernel
theorem c_11_15 : ch2 11 15 = true := by decide +kernel
theorem c_11_18 : ch2 11 18 = true := by decide +kernel
theorem c_13_14 : ch2 13 14 = true := by decide +kernel
theorem c_14_16 : ch2 14 16 = true := by decide +kernel
theorem c_16_17 : ch2 16 17 = true := by decide +kernel
theorem c_17_18 : ch2 17 18 = true := by decide +kernel
end R19
end PT4
