/-
Copyright (c) 2026 W. J. Cahill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Library.Nineteen.Sides0
public import Library.Nineteen.Sides1
public import Library.Nineteen.Sides2
public import Library.Nineteen.Sides3
public import Library.Nineteen.Sides4
public import Library.Nineteen.Sides5

@[expose] public section
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

/-!
Library.Nineteen.Sides: the side test for all pairs a < b (source, hand proof and fidelity: see Library.Nineteen.SideTable). Written by a script.
SOURCE: the longer proof in words, the finite determinant check. HAND PROOF. As in Library.Nineteen.SideTable: signs of 5 x 5 determinants in interval arithmetic.
FIDELITY. Each c_a_b runs over all c, d with b < c < d < 19.
-/

namespace PT4
namespace R19
theorem ch_all {a b : ℕ} (h : a < b) (hb : b < 19) : ch2 a b = true := by
  interval_cases b <;> interval_cases a
  exacts [c_0_1, c_0_2, c_1_2, c_0_3, c_1_3, c_2_3, c_0_4, c_1_4, c_2_4, c_3_4, c_0_5, c_1_5, c_2_5, c_3_5, c_4_5, c_0_6, c_1_6, c_2_6, c_3_6, c_4_6, c_5_6, c_0_7, c_1_7, c_2_7, c_3_7, c_4_7, c_5_7, c_6_7, c_0_8, c_1_8, c_2_8, c_3_8, c_4_8, c_5_8, c_6_8, c_7_8, c_0_9, c_1_9, c_2_9, c_3_9, c_4_9, c_5_9, c_6_9, c_7_9, c_8_9, c_0_10, c_1_10, c_2_10, c_3_10, c_4_10, c_5_10, c_6_10, c_7_10, c_8_10, c_9_10, c_0_11, c_1_11, c_2_11, c_3_11, c_4_11, c_5_11, c_6_11, c_7_11, c_8_11, c_9_11, c_10_11, c_0_12, c_1_12, c_2_12, c_3_12, c_4_12, c_5_12, c_6_12, c_7_12, c_8_12, c_9_12, c_10_12, c_11_12, c_0_13, c_1_13, c_2_13, c_3_13, c_4_13, c_5_13, c_6_13, c_7_13, c_8_13, c_9_13, c_10_13, c_11_13, c_12_13, c_0_14, c_1_14, c_2_14, c_3_14, c_4_14, c_5_14, c_6_14, c_7_14, c_8_14, c_9_14, c_10_14, c_11_14, c_12_14, c_13_14, c_0_15, c_1_15, c_2_15, c_3_15, c_4_15, c_5_15, c_6_15, c_7_15, c_8_15, c_9_15, c_10_15, c_11_15, c_12_15, c_13_15, c_14_15, c_0_16, c_1_16, c_2_16, c_3_16, c_4_16, c_5_16, c_6_16, c_7_16, c_8_16, c_9_16, c_10_16, c_11_16, c_12_16, c_13_16, c_14_16, c_15_16, c_0_17, c_1_17, c_2_17, c_3_17, c_4_17, c_5_17, c_6_17, c_7_17, c_8_17, c_9_17, c_10_17, c_11_17, c_12_17, c_13_17, c_14_17, c_15_17, c_16_17, c_0_18, c_1_18, c_2_18, c_3_18, c_4_18, c_5_18, c_6_18, c_7_18, c_8_18, c_9_18, c_10_18, c_11_18, c_12_18, c_13_18, c_14_18, c_15_18, c_16_18, c_17_18]
end R19
end PT4
