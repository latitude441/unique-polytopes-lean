# Which formal proofs follow the printed proof

Paper: *Projectively unique polytopes in every dimension at least four: their number and their fields of realization*. The numbers are the printed ones. The list was made from the files of the release `unique-polytopes-v2.3`.

Each formal proof was read beside the printed proof of the same result. The list says whether the formal proof is the printed one, and if not, where it differs. A difference is not a gap: Lean checks each formal proof, and the formal statements are those that `CORRESPONDENCE.md` compares with the print.

## The words

- **follows**: the formal proof has the steps of the printed proof in the same order. Routine details can differ.
- **partly**: the plan is the printed one, but at least one step is proved in another way. The last column names the step. "Small" means that the change is one short argument.
- **other route**: the argument is another one.

If a result has two formal proofs, the verdict is for the one that is nearer to the print, and the last column says what the other one does. If the parts of a result have different verdicts, each part has its own row, and the result counts as "partly".

## How the list was made

An AI system read the printed proofs and compared them with the hand proofs in the comments of the Lean files, and at single places with the Lean code. A second AI reader then judged the rows again, and five of them were corrected with the Lean code. The rows of 11.9, 12.13 (a), 12.14 (a), 12.23 and 12.25 were judged again by an AI system, after these results got the formal proofs that this release has. No person has checked the list. The list is about the route of a proof only. It says nothing about the statements.

## Counts

| | Results | follows | partly | other route | no printed proof |
|---|---|---|---|---|---|
| Numbered statements with a proof | 60 | 40 | 18 | 1 | 1 |

The 4 definitions (3.3, 10.1, 12.1, 14.1) have no proof and no row.

Results that do not follow the print in all parts: 1.4, 2.1, 3.4, 4.1, 4.2, 5.1, 5.2, 10.2, 11.6, 11.8, 12.4, 12.8, 12.12, 12.17, 12.19, 12.20, 12.21, 12.25, 12.27.

## The list

### Section 1

| Result | Verdict | Lean proof | Second proof | Where the proofs differ |
|---|---|---|---|---|
| Theorem 1.1 | follows | `UniquePolytopes.RationalVertexNumbers.theorem_1_1`, `UniquePolytopes.RationalVertexNumbers.rational_every_number` and 3 more | - | - |
| Theorem 1.2 | follows | `UniquePolytopes.count_four` | - | `count_four` is the printed proof. `UniquePolytopes.Solution.theorem_1_2` is a second one by another route, through Remark 1.3 (b). |
| Remark 1.3 | no printed proof | `UniquePolytopes.thm_strong_hub`, `UniquePolytopes.thm_strong_dim` and 5 more | - | The paper takes parts (a) and (b) from its reference for them and prints no proof, except (b) for `d = 4`, which is a case of Theorem 1.2. `thm_strong_hub` has the bound `N ≥ d + 17` of an earlier text; part (a) with the printed bound `N ≥ d + 15` is `UniquePolytopes.VertexNumbers.every_number`, and `UniquePolytopes.Solution.remark_1_3_a` is this theorem. For the comparisons see "Statements that rest on cited theorems". |
| Theorem 1.4 | partly | `UniquePolytopes.thm_field` | - | The construction is the printed one. The arithmetic systems, the caps that exclude the other roots and the proof of completion are its own and do not go through Proposition 11.2 and Theorem 10.2. That a realization over `L` puts the generators in `L` is read from a cross-ratio. (`Library/NumberFields/Main.lean`) |
| Theorem 1.5 | follows | `UniquePolytopes.thm_flag_false`, `UniquePolytopes.thm_flag_iso` | - | - |

### Sections 2 to 5

| Result | Verdict | Lean proof | Second proof | Where the proofs differ |
|---|---|---|---|---|
| Lemma 2.1 (a) | follows | `UniquePolytopes.lem_pyramid_pu`, `UniquePolytopes.lem_pyramid_type` and 1 more | - | - |
| Lemma 2.1 (b) | partly | see above | see above | Both proofs use that each of the two points is an apex. The formal one then exchanges the two points; the print separates cases and uses the common face of two pyramids. (`Library/PaperForms/Pyramids.lean`) |
| Lemma 2.1 (c) | follows | see above | see above | - |
| Lemma 3.1 | follows | `UniquePolytopes.lem_holes` | - | - |
| Lemma 3.2 | follows | `UniquePolytopes.lem_samecap` | `ShortProofs.SameCap.lem_samecap_short` | The second proof is the printed one. |
| Theorem 3.4 | partly | `UniquePolytopes.thm_PnT` | - | The plan is the printed one, but it uses the formal proofs of Lemmas 4.1 and 5.2, which differ from the print (below), and it builds the last projective map from vectors and not from dual maps. (`Library/LinkedCaps/Main.lean`) |
| Lemma 3.5 | follows | `UniquePolytopes.lem_kernel` | `ShortProofs.Kernel.lem_kernel_short` | The second proof is the printed one. The main proof solves trigonometric equations case by case. |
| Lemma 3.6 | follows | `UniquePolytopes.lem_facets` | - | - |
| Lemma 4.1 | partly | `UniquePolytopes.lem_planes` | - | Last step. Print: a vertex would lie on the facet of a cell and not in its rim. Lean: the forms of three cells are linearly dependent, against their independence. (`Library/LinkedCaps/Planes.lean`) |
| Lemma 4.2 | partly (small) | `UniquePolytopes.lem_centre` | - | The common vector that is not zero comes from the relation of one cap; the print counts dimensions. (`Library/LinkedCaps/Centre.lean`) |
| Lemma 5.1 | partly | `UniquePolytopes.lem_parallel` | - | That the two vectors are independent is shown by a cell outside the rim and a space of forms of dimension 1; the print uses the level lines of the function on the grid. (`Library/GridForms/Parallel.lean`) |
| Lemma 5.2 | other route | `UniquePolytopes.lem_regular` | - | Print: an affine map that rotates the polygon. Lean: level functions and a theorem on regular polygons, with no such map. (`Library/LinkedCaps/Levels.lean`) |

### Sections 7 to 10

| Result | Verdict | Lean proof | Second proof | Where the proofs differ |
|---|---|---|---|---|
| Proposition 7.1 | follows | `UniquePolytopes.Strength.non_pyramids`, `UniquePolytopes.Strength.non_pyramids_infinite` and 1 more | - | - |
| Lemma 8.1 | follows | `UniquePolytopes.lem_model` | `ShortProofs.Model.lem_model_short` | The second proof is the printed one. The main proof differs in places. |
| Proposition 8.2 | follows | `UniquePolytopes.prop_reduction` | `ShortProofs.Reduction.prop_reduction_short` | The second proof is the printed one. The main proof differs in places. |
| Proposition 9.1 | follows | `UniquePolytopes.prop_integer` | `ShortProofs.IntegerPoints.prop_integer_short` | The second proof is the printed one. The main proof differs in places. |
| Theorem 10.2 | partly | `UniquePolytopes.thm_completion_printed`, `UniquePolytopes.printed_caps` and 2 more | - | `thm_completion_printed` has the printed set of caps and the printed steps, except the last part: that a realization over `L` puts all numbers of the system in `L` is read from linear relations between vertex functions, and the print uses affine coordinates. `thm_completion` is a proof with another set of caps. (`Library/LocalSystems/PrintedCompletion.lean`) |
| Lemma 10.3 | follows | `UniquePolytopes.lem_host` | - | - |

### Section 11

| Result | Verdict | Lean proof | Second proof | Where the proofs differ |
|---|---|---|---|---|
| Lemma 11.1 | follows | `UniquePolytopes.lem_arith_par`, `UniquePolytopes.lem_arith_new` and 2 more | - | - |
| Proposition 11.2 | follows | `UniquePolytopes.prop_system` | `ShortProofs.FieldSystem.prop_system_short` | The second proof is the printed one. The main proof differs in places. |
| Proposition 11.3 | follows | `UniquePolytopes.Strength.least_field`, `UniquePolytopes.Strength.least_fields_of_dim_four` | - | - |
| Proposition 11.4 | follows | `UniquePolytopes.Strength.least_field_PnT` | - | - |
| Proposition 11.5 | follows | `UniquePolytopes.Strength.degree_growth` | - | - |
| Proposition 11.6 | partly | `UniquePolytopes.field_count_four` | - | The count of divisors is another argument (`DivisorBound.lean`), the parameters are other ones, and the size of the host is fixed first. (`UniquePolytopes/Remarks/FieldCountFour.lean`) |
| Proposition 11.7 | follows | `UniquePolytopes.Strength.degree_count`, `UniquePolytopes.Strength.finrank_two` | - | The constants are other ones, because it uses the formal proof of Proposition 11.6. |
| Proposition 11.8 | partly | `UniquePolytopes.Degree.least_field_degree_printed`, `UniquePolytopes.Degree.least_field_degree` and 1 more | - | The bound for the degree of an isolated zero is proved in Lean; the print cites it. (`UniquePolytopes/Remarks/LeastFieldDegree.lean`) |
| Proposition 11.9 | follows | `PT4.Ger.one_solution_printed`, `PT4.OneSol.printed_length` and 1 more | - | The names, the caps, the bounds for the rows and the polytope are the printed ones. A name that is used several times is formed again each time, so the constant is larger. `PT4.Ger.one_solution` is a second proof by another route, with another polytope and a smaller constant. (`Library/LinearSize/PrintedNames.lean`, `Library/LinearSize/PrintedLength.lean`) |

### Section 12

| Result | Verdict | Lean proof | Second proof | Where the proofs differ |
|---|---|---|---|---|
| Lemma 12.2 | follows | `UniquePolytopes.lem_gadget` | `ShortProofs.Gadget.lem_gadget_short` | The second proof is the printed one. The main proof differs in places. |
| Lemma 12.3 | follows | `UniquePolytopes.lem_acnode` | - | - |
| Remark 12.4 | partly (small) | `UniquePolytopes.Remark124.remark_12_4`, `UniquePolytopes.Remark124.elimination` and 1 more | - | That the point is isolated comes from bounds for the two coordinates. The positive definite form of the print is proved too, but this step does not use it. (`UniquePolytopes/Remarks/S12_4.lean`) |
| Lemma 12.5 | follows | `UniquePolytopes.lem_five` | - | - |
| Proposition 12.6 | follows | `UniquePolytopes.prop_acnunique` | - | - |
| Proposition 12.7 | follows | `UniquePolytopes.prop_acncount`, `UniquePolytopes.Strength.flag_exact` and 2 more | `ShortProofs.FlagCount.prop_acncount_short` | The second proof of (a) is the printed one, with small changes in its form. |
| Proposition 12.8 (a) | partly | `UniquePolytopes.prop_cxdim_choice`, `UniquePolytopes.prop_cxdim_real` and 7 more | - | The plan is the printed one. One step, that a solution near the given one gives a polytope with the same faces, uses compactness and extreme points; the print uses complete flags. (`Library/ComplexSolutions/NormalizedSystem.lean`) |
| Proposition 12.8 (b)-(e) | follows | see above | see above | - |
| Proposition 12.9 (a) | follows | `UniquePolytopes.prop_slack_toric`, `ShortProofs.Slack.prop_slack_not_printed` and 1 more | `ShortProofs.Slack.prop_slack_toric_short`, `ShortProofs.Slack.prop_slack_not_short` and 1 more | The second proof is the printed one. The main proof works with exponentials. |
| Proposition 12.9 (b) | follows | see above | see above | `ShortProofs.Slack.prop_slack_not_printed` is the printed proof. The main proof uses part (a) and Proposition 12.7. |
| Proposition 12.10 | follows | `UniquePolytopes.Strength.first_order`, `UniquePolytopes.Strength.unique_with_flexes` and 1 more | - | - |
| Corollary 12.11 | follows | `UniquePolytopes.Strength.small_example` | - | - |
| Corollary 12.12 | partly | `UniquePolytopes.Strength.least_example`, `UniquePolytopes.Remarks.least_count` and 2 more | - | The finite check is over a larger range of one number (1 to 179; the print needs 87 to 93). (`UniquePolytopes/Remarks/SmallestExample.lean`) |
| Theorem 12.13 (a) | follows | `PT4.Ger.germ_zero`, `PT4.Ger.germ_conv` | - | The steps 12.17 to 12.23 are joined as in the print, with the printed polytope. Lemmas 12.17, 12.20 and 12.21 (a) and Proposition 12.19 have rows of their own; their proofs differ in part. (`Library/LocalSystems/PolytopeOfZero.lean`, `UniquePolytopes/Remarks/LocalStructure.lean`) |
| Theorem 12.13 (b) | follows | see above | see above | - |
| Corollary 12.14 (a) | follows | `PT4.Ger.germ_pow`, `PT4.Ger.flex_order_locIso` and 1 more | - | The realization over the rational numbers and the projective map are those of the print. (`Library/LocalSystems/PolytopeOfZero.lean`) |
| Corollary 12.14 (b) | follows | see above | see above | - |
| Lemma 12.15 | follows | `PT4.Ger.norm_iso`, `PT4.LocSys.class_of_vectors` | - | - |
| Lemma 12.16 | follows | `PT4.Ger.locIso_of` | - | - |
| Lemma 12.17 | partly | `PT4.LocSys.four_vertices` | - | Step 2 is argued with a rectangle and a square, Step 3 with the rank of the vertices. (`Library/LocalSystems/FourVertices.lean`) |
| Lemma 12.18 | follows | `PT4.LocSys.four_vertices_system`, `PT4.LocSys.exists_union` | - | - |
| Proposition 12.19 | partly | `PT4.LocSys.local_correspondence`, `PT4.LocSys.exists_polytope` | - | That the points depend only on the class is shown by an eigenvector argument with four rows and four pairs of adjacent columns. (`Library/LocalSystems/LocalCorrespondence.lean`) |
| Lemma 12.20 | partly | `PT4.LocSys.square_form` | - | The unknowns of the new system are all monomials up to a degree. (`Library/LocalSystems/SquareForm.lean`) |
| Lemma 12.21 (a) | partly | `PT4.LocSys.chordB_rim`, `PT4.LocSys.squareB_rim` | - | The construction uses sums of squares modulo a prime; the print uses the points of a conic. (`Library/LocalSystems/FewRimCells.lean`) |
| Lemma 12.21 (b) | follows | see above | see above | - |
| Lemma 12.22 | follows | `PT4.LocSys.chord_lift`, `PT4.LocSys.good_mult` and 5 more | - | - |
| Proposition 12.23 | follows | `PT4.LocSys.arithmetic_system`, `PT4.LocSys.arithmetic_system_counted` | - | The names, the columns and the list of caps are the printed ones, and `PT4.LocSys.arithmetic_system_counted` has the number of the caps. The arguments of Lemma 12.22 (b) and (c) are proved again for the names. (`Library/LocalSystems/Names.lean`, `Library/LocalSystems/ArithmeticSystem.lean`) |
| Lemma 12.24 | follows | `PT4.Slk.real_of_slack`, `PT4.Slk.scale_of_eqv` | - | - |
| Proposition 12.25 | partly | `PT4.Slk.slack_nilpotent`, `PT4.Slk.slack_not_radical` and 2 more | - | It starts from the polytope of Corollary 12.14 (a), as in the print. In place of a localization it uses the quotients by all powers of an ideal and Krull's intersection theorem, and it finds the exponents by linear algebra and not by a closed walk. (`UniquePolytopes/Remarks/SlackNotRadical.lean`) |
| Proposition 12.26 | follows | `UniquePolytopes.Germ.locIso_cubs`, `UniquePolytopes.Germ.germ_nodes` and 3 more | - | - |
| Proposition 12.27 (a) | partly | `PT4.LinB.T1`, `PT4.LinB.T2` and 3 more | - | Step 1 uses the stability by compactness of 12.8 (a). (`UniquePolytopes/Remarks/LinearFlagBound.lean`) |
| Proposition 12.27 (b) | partly | see above | see above | The two lemmas of part (a) are applied to the forms of the facets; the print applies part (a) to the polar polytope. (`UniquePolytopes/Remarks/LinearFlagBound.lean`) |
| Proposition 12.27 (c) | follows | see above | see above | - |

### Section 14

| Result | Verdict | Lean proof | Second proof | Where the proofs differ |
|---|---|---|---|---|
| Lemma 14.2 | follows | `UniquePolytopes.AsPrinted.Section14.count`, `UniquePolytopes.AsPrinted.Section14.lemma_14_2` and 1 more | - | - |
| Theorem 14.3 | follows | `UniquePolytopes.AsPrinted.Section14.theorem_14_3`, `RatPU.partA_proved` and 1 more | - | One inequality in step 5 comes from the signs; the print shows that the number is not -1. |
| Lemma 14.4 | follows | `UniquePolytopes.AsPrinted.Section14.lemma_14_4` | - | - |
| Proposition 14.5 | follows | `UniquePolytopes.AsPrinted.Section14.prop_14_5_a`, `UniquePolytopes.AsPrinted.Section14.prop_14_5_b` and 15 more | - | - |

`CLAIMS.tsv` has all Lean names of a row that ends with "more".

## Statements that rest on cited theorems

10 rows of `CLAIMS.tsv` have a published theorem as a named hypothesis. Lean does not prove these theorems. 2 of the rows are the comparisons in Remark 1.3, and 8 are sentences without a number. No theorem, proposition, corollary or lemma of the paper uses them.

| Place | Lean | Cited theorem |
|---|---|---|
| 1.3, remark, comparison with the published lower bound | `UniquePolytopes.Remark13.lower_bound_all_types` and 1 more | Padrol, Philippe and Santos, Math. Ann. 389 (2024), Theorem 1.1, is the named hypothesis PadrolPhilippeSantos_Theorem_1_1. |
| 1.3, remark, comparison with published bounds, with an upper bound | `UniquePolytopes.Remark13.remark_1_3_comparison` and 1 more | Padrol, Philippe and Santos, Math. Ann. 389 (2024), Theorem 1.1, is the named hypothesis PadrolPhilippeSantos_Theorem_1_1. Alon, Mathematika 33 (1986), Theorem 5.1, is the named hypothesis Alon_Theorem_5_1; it gives an upper bound that the printed remark does not have. |
| text of Section 1: dimension at most three, and four is the smallest dimension with infinitely many types | `UniquePolytopes.Text.low_dimension` and 1 more | Adiprasito and Ziegler, Invent. Math. 199 (2015), Section 1, is the named hypothesis AdiprasitoZiegler_Section_1. |
| text of Sections 1 and 7: large d from published results | `UniquePolytopes.Text.large_dimension` and 1 more | Three published theorems are named hypotheses: AdiprasitoZiegler_Theorem_II (Invent. Math. 199 (2015), Theorem II); McMullen_Theorem_5_2 and McMullen_Section_6 (Discrete Math. 14 (1976), Theorem 5.2 and Section 6). |
| text of Sections 1 and 7: large d, the step on the small excesses | `UniquePolytopes.Text.small` | McMullen_Section_6 (Discrete Math. 14 (1976), Section 6) is a named hypothesis. |
| text of Sections 1 and 7: large d, the steps on products of two simplices, pyramids and vertex sums | `UniquePolytopes.Text.Occurs.pyramid` and 5 more | McMullen_Theorem_5_2 (Discrete Math. 14 (1976), Theorem 5.2) is a named hypothesis. |
| text of Sections 1 and 7: large d, the excesses 83, 95, 107, ... of the 69-dimensional polytopes | `UniquePolytopes.RemarkForms.excess_69` | AdiprasitoZiegler_Theorem_II (Invent. Math. 199 (2015), Theorem II) is a named hypothesis. |
| text of Sections 1 and 7: large d, the gaps in the progression are filled by vertex sums with small polytopes | `UniquePolytopes.RemarkForms.gaps_filled_unique` | Three published theorems are named hypotheses: AdiprasitoZiegler_Theorem_II (Invent. Math. 199 (2015), Theorem II); McMullen_Theorem_5_2 and McMullen_Section_6 (Discrete Math. 14 (1976), Theorem 5.2 and Section 6). |
| text of Sections 1 and 7: large d, each excess from 83 on in each dimension from 76 on | `UniquePolytopes.RemarkForms.every_excess` | Three published theorems are named hypotheses: AdiprasitoZiegler_Theorem_II (Invent. Math. 199 (2015), Theorem II); McMullen_Theorem_5_2 and McMullen_Section_6 (Discrete Math. 14 (1976), Theorem 5.2 and Section 6). |
| text of Section 12, after Proposition 12.9: the positive semidefinite rank | `UniquePolytopes.PsdRank.rank_of_unique` and 1 more | Gouveia, Pashkovich, Robinson and Thomas 2017 (J. Combin. Theory Ser. A 145), Theorem 4.1 and Section 1, is the named hypothesis GPRT. |
