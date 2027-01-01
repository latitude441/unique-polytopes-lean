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
Library.Nineteen.Sides3: a part of the side test of Library.Nineteen.SideTable (source, hand proof and fidelity: see there); one theorem for each pair a < b. Written by a script.
SOURCE: the longer proof in words, the finite determinant check. HAND PROOF. As in Library.Nineteen.SideTable: signs of 5 x 5 determinants in interval arithmetic.
FIDELITY. Each c_a_b runs over all c, d with b < c < d < 19.
-/

namespace PT4
namespace R19
set_option maxRecDepth 100000
theorem c_0_3 : ch2 0 3 = true := by decide +kernel
theorem c_0_6 : ch2 0 6 = true := by decide +kernel
theorem c_0_7 : ch2 0 7 = true := by decide +kernel
theorem c_0_10 : ch2 0 10 = true := by decide +kernel
theorem c_0_15 : ch2 0 15 = true := by decide +kernel
theorem c_0_18 : ch2 0 18 = true := by decide +kernel
theorem c_2_11 : ch2 2 11 = true := by decide +kernel
theorem c_2_14 : ch2 2 14 = true := by decide +kernel
theorem c_3_4 : ch2 3 4 = true := by decide +kernel
theorem c_3_9 : ch2 3 9 = true := by decide +kernel
theorem c_3_12 : ch2 3 12 = true := by decide +kernel
theorem c_3_13 : ch2 3 13 = true := by decide +kernel
theorem c_3_16 : ch2 3 16 = true := by decide +kernel
theorem c_5_8 : ch2 5 8 = true := by decide +kernel
theorem c_5_17 : ch2 5 17 = true := by decide +kernel
theorem c_6_7 : ch2 6 7 = true := by decide +kernel
theorem c_6_10 : ch2 6 10 = true := by decide +kernel
theorem c_6_15 : ch2 6 15 = true := by decide +kernel
theorem c_6_18 : ch2 6 18 = true := by decide +kernel
theorem c_8_11 : ch2 8 11 = true := by decide +kernel
theorem c_8_14 : ch2 8 14 = true := by decide +kernel
theorem c_9_12 : ch2 9 12 = true := by decide +kernel
theorem c_9_13 : ch2 9 13 = true := by decide +kernel
theorem c_9_16 : ch2 9 16 = true := by decide +kernel
theorem c_11_17 : ch2 11 17 = true := by decide +kernel
theorem c_12_15 : ch2 12 15 = true := by decide +kernel
theorem c_12_18 : ch2 12 18 = true := by decide +kernel
theorem c_15_16 : ch2 15 16 = true := by decide +kernel
end R19
end PT4
