# Manuscript guide

The table covers all 37 numbered statements in the submitted TeX manuscript. Each entry points to checked declarations. Follow a declaration to read its exact quantifiers and hypotheses. The numbers in parentheses give source lines in the supplied TeX file. Links use Lean source line numbers from this build.

The **application** supplies the final proofs of the results in Section 1 and both assertions of Lemma 3.1. **Base** declarations establish the intermediate results. Some arguments are split across several declarations or specialized to the finite laws and constructions needed here. A row in the table identifies the corresponding mathematics, including any such specialization. The correspondence to the text is a human-readable guide.

| Paper | Formal result or proof components | Scope |
| --- | --- | --- |
| Theorem 1.1 (96) | [`main_theorem`](Erdos82PFR.lean#L126) [`sharp_explicit`](Erdos82PFR.lean#L152) | Asymptotic upper bound and the more precise eventual bound. |
| Theorem 1.2 (116) | [`ramsey_lists`](Erdos82PFR.lean#L131) | Simultaneous lists, deletions, and separation. |
| Corollary 1.3 (130) | [`corollary_sizes`](Erdos82PFR.lean#L134) | Sizes obtained by transfer. |
| Theorem 1.4 (146) | [`full_uniform`](Erdos82PFR.lean#L137) | Both alternatives and the fixed Ramsey assertion. |
| Lemma 2.1 (271) | [`Exposure.host_lemma`](Erdos82.lean#L16086) | Mixed host with simultaneous neighbourhood control. |
| Theorem 2.2 (301) | [`Degrees.erdos_gallai_sorted`](Erdos82.lean#L82332) | Both directions of the sorted degree-sequence criterion. |
| Lemma 2.3 (310) | [`middle_lemma`](Erdos82.lean#L26837) | Graphicality near the midpoint. |
| Theorem 2.4 (326) | [`Rows.bounded_torsion_cover`](Erdos82PFR.lean#L81) | Finite subset in an arbitrary ambient abelian group. Uses the bundled PFR proof. |
| Lemma 2.5 (332) | [`Rows.energy_lemma`](Erdos82PFR.lean#L91) | Both densities in one coset, with an explicit exponent. |
| Lemma 3.1 (362) | [`construction`](Erdos82PFR.lean#L110) [`lemma31`](Erdos82PFR.lean#L114) [`fixed_avoidance`](Erdos82PFR.lean#L117) [`quantitative_avoidance`](Erdos82PFR.lean#L119) | No remaining construction or covering hypotheses. |
| Lemma 3.2 (373) | [`sampling_proved`](Erdos82.lean#L3584) | Uniform subset sampling with exponential failure bound. |
| Lemma 3.3 (403) | [`transfer_count`](Erdos82.lean#L2761) [`transfer_lists`](Erdos82.lean#L2796) | Counting and simultaneous transfer. |
| Lemma 4.1 (473) | [`Parity.length_lemma`](Erdos82.lean#L4720) | Shift, extension and logarithmic comparisons. |
| Lemma 4.2 (524) | [`Parity.tested_core`](Erdos82.lean#L7401) [`Slots.Primary.TestedCore.success`](Erdos82.lean#L58107) | Enlarged core sample and tests in finite probability spaces. |
| Theorem 4.3 (630) | [`Relations.integral_switches`](Erdos82.lean#L90654) [`Condition.Model.conditional_dom`](Erdos82.lean#L17341) [`Relations.graph_switches`](Erdos82.lean#L87209) | Finite marked sample, simultaneous integer corrections and conditional domination. |
| Lemma 4.4 (701) | [`Flow.flow_lemma`](Erdos82.lean#L7931) | Bounded integral flows after partitioning. |
| Lemma 4.5 (725) | [`Energy.four`](Erdos82.lean#L70099) | Fourfold convolution estimate with explicit thresholds. |
| Lemma 4.6 (854) | [`Control.control_lemma`](Erdos82.lean#L25438) [`Control.control_sizes`](Erdos82.lean#L25410) | Six states, with a construction for even block sizes. |
| Lemma 5.1 (899) | [`Bias.Block.embedding`](Erdos82.lean#L54203) [`Exposure.mixed_library`](Erdos82.lean#L22104) | Embedded adjacency patterns and mixture bounds for the host. |
| Proposition 5.2 (947) | [`Bias.Experiment.change_of_measure`](Erdos82.lean#L50479) [`Bias.Experiment.graph_sizes`](Erdos82.lean#L50408) | Finite adaptive experiment on graph tests, including parameter bounds. |
| Lemma 5.3 (1015) | [`Tensor.Law.tensor`](Erdos82.lean#L30237) | Finite product channels. |
| Lemma 5.4 (1051) | [`Bias.list_lemma`](Erdos82.lean#L36525) | Representative lists at a history of the finite experiment. |
| Lemma 5.5 (1289) | [`Bias.Edge.sampling_op`](Erdos82.lean#L20328) | Operator sampling on finite spaces. |
| Lemma 5.6 (1312) | [`Bias.Edge.edge_approximation`](Erdos82.lean#L48997) | Finite kernel expansion with a uniform error bound. |
| Lemma 5.7 (1356) | [`Cut.selectq`](Erdos82.lean#L11440) | Simultaneous restrictions for the finite kernels. |
| Lemma 6.1 (1488) | [`Reserve.Plan.list_release`](Erdos82.lean#L67166) [`Reserve.Cells.grid_assembly`](Erdos82.lean#L76008) [`Slots.anchor_library`](Erdos82.lean#L62213) [`Slots.host_selection`](Erdos82.lean#L61983) | Split into reservation, assignment and assembly, with parameter choices in the grid construction. |
| Lemma 6.2 (1739) | [`Bias.Block.prescribed_packets`](Erdos82.lean#L54576) [`Bias.Frequency.packet_family`](Erdos82.lean#L44408) | Simultaneous packet choices used for the cells. |
| Lemma 7.1 (2101) | [`Rows.row_lemma`](Erdos82PFR.lean#L26) | The two extremes and modular variation. |
| Lemma 7.2 (2113) | [`Rows.Dual.duality_lemma`](Erdos82PFR.lean#L698) | Arbitrary laws on the group and its complex character group. Both masses have an explicit lower bound of the form exp(−K d/log d) for large d. |
| Lemma 7.3 (2139) | [`Rows.predict_lemma`](Erdos82PFR.lean#L1114) | Mispredicted fraction at least l/8 for rectangles of exponent 1 − δ/8. |
| Lemma 7.4 (2153) | [`Rows.projection_lemma`](Erdos82PFR.lean#L1125) | Uniform sampling with replacement and the generated subgroup bound with σ = δ/128. |
| Lemma 7.5 (2168) | [`Rows.quotient_lemma`](Erdos82PFR.lean#L711) | Dyadic Fourier moment, subgroup size and coset mass for k at least eight. |
| Lemma 7.6 (2243) | [`Rows.row_sum`](Erdos82.lean#L13986) | Integral summation with the required parity. |
| Proposition 7.7 (2342) | [`Rows.Groups.core_lemma`](Erdos82PFR.lean#L52) [`Rows.Groups.prescribed_probability`](Erdos82.lean#L89055) [`Slots.Primary.Retained.prescribed_pair`](Erdos82.lean#L90418) | Explicit event estimates for the group laws and matched samples in the construction. |
| Theorem 7.8 (2418) | [`Rows.Hulls.Menus.feedback_explicit`](Erdos82PFR.lean#L2310) [`Rows.Hulls.Menus.feedback_theorem`](Erdos82PFR.lean#L2179) [`Feedback.feedback_avoiding`](Erdos82PFR.lean#L1908) [`Slots.Primary.Retained.feedback_probability`](Erdos82.lean#L94558) | Arbitrary fixed maps from each initial group to a bounded list of laws. One event works for every admissible choice of frozen vertices, laws, forbidden set and target degrees. The failure probability is at most exp(−(δ/8) log N) under the displayed scale conditions. |
| Lemma 7.9 (2432) | [`Rows.Hulls.row_cube_bound`](Erdos82PFR.lean#L1551) [`Rows.Hulls.matrix_cube_bound`](Erdos82PFR.lean#L1571) | Literal real convex hulls with the non-strict probability thresholds. |
| Lemma 7.10 (2472) | [`Batch.Ready.insert`](Erdos82.lean#L72406) [`Batch.Ready.error`](Erdos82.lean#L72066) | The invariant at each insertion gives the bound for every prefix. |
| Section 8 (2627) | [`Slots.Primary.combine_tests`](Erdos82.lean#L90581) [`Slots.Primary.Retained.assemble`](Erdos82.lean#L73550) [`Exposure.construction_of_rows`](Erdos82.lean#L91747) | Combining the simultaneous tests and the assembly argument. |
| Section 9 (2725) | [`Reserve.RowInput.rowChoice_bounded`](Erdos82.lean#L96648) [`Reserve.RowInput.rowChoice_complete`](Erdos82.lean#L96577) [`Exposure.uniform_from_cover`](Erdos82.lean#L96669) [`uniform_rows`](Erdos82PFR.lean#L107) | Elementary bounds and eventual feasibility with the required order of parameter choices. |

The combined result is [`paper`](Erdos82PFR.lean#L121). The explicit formulation of Erdős problem 82 appears in [`regular_induced_subgraph`](Erdos82PFR.lean#L158). See [the README](README.md) for proof details, differences and reproduction instructions.

