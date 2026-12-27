# Manuscript guide

This table connects the 37 numbered statements in [the paper](../Regular%20induced%20subgraphs%20of%20prescribed%20order.pdf) to their Lean proofs or proof components. The page numbers refer to the PDF. Each line range opens the statement in the [TeX source](../regular-induced.tex). The last two rows locate the assembly of the construction and the quantitative estimates.

[The application file](Erdos82PFR.lean#L107-L137) proves both parts of Lemma 3.1 and the main results. Some intermediate arguments use several declarations or specialize to the finite probability spaces in the construction. Follow the links to see their precise hypotheses. For references in the Lean comments, see the [earlier numbering](#earlier-numbering).

| Paper | TeX lines | Lean declarations | Scope |
| --- | --- | --- | --- |
| Theorem 1.1 (p. 2) | [90–96](../regular-induced.tex#L90-L96) | [`main_theorem`](Erdos82PFR.lean#L126)<br>[`all_prescribed`](Erdos82PFR.lean#L128)<br>[`sharp_explicit`](Erdos82PFR.lean#L152) | The bound on $\log N_t$, its equivalent formulation for all prescribed orders and an explicit upper bound. |
| Theorem 1.2 (p. 3) | [135–143](../regular-induced.tex#L135-L143) | [`ramsey_lists`](Erdos82PFR.lean#L131) | A common degree interval, counting after vertex deletions and separation in edit distance. |
| Corollary 1.3 (p. 3) | [151–157](../regular-induced.tex#L151-L157) | [`corollary_sizes`](Erdos82PFR.lean#L134) | Common degrees of regular induced subgraphs and edge counts of almost regular induced subgraphs. |
| Theorem 1.4 (p. 4) | [195–206](../regular-induced.tex#L195-L206) | [`full_uniform`](Erdos82PFR.lean#L137) | Both alternatives and the fixed Ramsey assertion. |
| Lemma 2.1 (p. 6) | [324–331](../regular-induced.tex#L324-L331) | [`Exposure.host_lemma`](Erdos82.lean#L16086) | Mixed host with simultaneous neighbourhood control. |
| Theorem 2.2 (p. 7) | [345–350](../regular-induced.tex#L345-L350) | [`Degrees.erdos_gallai_sorted`](Erdos82.lean#L82332) | Both directions of the sorted degree-sequence criterion. |
| Lemma 2.3 (p. 7) | [354–356](../regular-induced.tex#L354-L356) | [`middle_lemma`](Erdos82.lean#L26837) | Graphicality near the midpoint by the Erdős–Gallai criterion. |
| Theorem 2.4 (p. 7) | [370–372](../regular-induced.tex#L370-L372) | [`Rows.bounded_torsion_cover`](Erdos82PFR.lean#L81) | Finite subset in an arbitrary ambient abelian group. Uses the bundled PFR proof. |
| Lemma 2.5 (p. 7) | [381–383](../regular-induced.tex#L381-L383) | [`Rows.energy_lemma`](Erdos82PFR.lean#L91) | Both densities in one coset, with an explicit exponent. |
| Lemma 3.1 (p. 8) | [393–400](../regular-induced.tex#L393-L400) | [`construction`](Erdos82PFR.lean#L110)<br>[`lemma31`](Erdos82PFR.lean#L114)<br>[`fixed_avoidance`](Erdos82PFR.lean#L117)<br>[`quantitative_avoidance`](Erdos82PFR.lean#L119) | No remaining construction or covering hypotheses. |
| Lemma 3.2 (p. 8) | [404–406](../regular-induced.tex#L404-L406) | [`sampling_proved`](Erdos82.lean#L3584) | Uniform subset sampling with exponential failure bound. |
| Lemma 3.3 (p. 8) | [427–438](../regular-induced.tex#L427-L438) | [`transfer_count`](Erdos82.lean#L2761)<br>[`transfer_lists`](Erdos82.lean#L2796) | Counting and simultaneous transfer. |
| Lemma 4.1 (p. 10) | [495–509](../regular-induced.tex#L495-L509) | [`Parity.length_lemma`](Erdos82.lean#L4720) | Shift, extension and logarithmic comparisons. |
| Lemma 4.2 (p. 11) | [546–575](../regular-induced.tex#L546-L575) | [`Parity.tested_core`](Erdos82.lean#L7401)<br>[`Slots.Primary.TestedCore.success`](Erdos82.lean#L58107) | Enlarged core sample and tests in finite probability spaces. |
| Theorem 5.1 (p. 14) | [654–676](../regular-induced.tex#L654-L676) | [`Relations.integral_switches`](Erdos82.lean#L90654)<br>[`Condition.Model.conditional_dom`](Erdos82.lean#L17341)<br>[`Relations.graph_switches`](Erdos82.lean#L87209) | Simultaneous integer corrections and conditional domination. For a real error bound, take its ceiling as the natural-number bound in Lean. |
| Lemma 5.2 (p. 15) | [725–731](../regular-induced.tex#L725-L731) | [`Flow.flow_lemma`](Erdos82.lean#L7931) | Bounded integral flows after partitioning. |
| Lemma 5.3 (p. 16) | [747–754](../regular-induced.tex#L747-L754) | [`Energy.four`](Erdos82.lean#L70099) | Fourfold convolution estimate with explicit thresholds. |
| Lemma 5.4 (p. 19) | [866–870](../regular-induced.tex#L866-L870) | [`Control.control_lemma`](Erdos82.lean#L25438)<br>[`Control.control_sizes`](Erdos82.lean#L25410) | Six states, with a construction for even block sizes. |
| Lemma 6.1 (p. 20) | [911–929](../regular-induced.tex#L911-L929) | [`Bias.Block.embedding`](Erdos82.lean#L54203)<br>[`Exposure.mixed_library`](Erdos82.lean#L22104) | Embedded adjacency patterns and mixture bounds for the host. |
| Proposition 6.2 (p. 21) | [959–975](../regular-induced.tex#L959-L975) | [`Bias.Experiment.change_of_measure`](Erdos82.lean#L50479)<br>[`Bias.Experiment.graph_sizes`](Erdos82.lean#L50408) | Finite adaptive experiment on graph tests, including parameter bounds. |
| Lemma 6.3 (p. 23) | [1027–1029](../regular-induced.tex#L1027-L1029) | [`Tensor.Law.tensor`](Erdos82.lean#L30237) | Both contraction estimates for products of finite channels. |
| Lemma 6.4 (p. 23) | [1050–1057](../regular-induced.tex#L1050-L1057) | [`Bias.list_lemma`](Erdos82.lean#L36525) | Representative lists at a history of the finite experiment. |
| Lemma 6.5 (p. 29) | [1286–1291](../regular-induced.tex#L1286-L1291) | [`Bias.Edge.sampling_op`](Erdos82.lean#L20328) | Operator sampling on finite spaces. |
| Lemma 6.6 (p. 30) | [1309–1315](../regular-induced.tex#L1309-L1315) | [`Bias.Edge.edge_approximation`](Erdos82.lean#L48997) | Finite kernel expansion with a uniform error bound. |
| Lemma 6.7 (p. 31) | [1353–1359](../regular-induced.tex#L1353-L1359) | [`Cut.selectq`](Erdos82.lean#L11440) | Simultaneous restrictions for the finite kernels. |
| Lemma 7.1 (p. 35) | [1483–1499](../regular-induced.tex#L1483-L1499) | [`Reserve.Plan.list_release`](Erdos82.lean#L67166)<br>[`Reserve.Cells.grid_assembly`](Erdos82.lean#L76008)<br>[`Slots.anchor_library`](Erdos82.lean#L62213)<br>[`Slots.host_selection`](Erdos82.lean#L61983) | Split into reservation, assignment and assembly, with parameter choices in the grid construction. |
| Lemma 7.2 (p. 41) | [1734–1736](../regular-induced.tex#L1734-L1736) | [`Bias.Block.prescribed_packets`](Erdos82.lean#L54576)<br>[`Bias.Frequency.packet_family`](Erdos82.lean#L44408) | Simultaneous packet choices used for the cells. |
| Lemma 8.1 (p. 50) | [2094–2100](../regular-induced.tex#L2094-L2100) | [`Rows.row_lemma`](Erdos82PFR.lean#L26) | The two extremes and modular variation. |
| Lemma 8.2 (p. 50) | [2106–2112](../regular-induced.tex#L2106-L2112) | [`Rows.Dual.duality_lemma`](Erdos82PFR.lean#L698) | Arbitrary laws on the group and its complex character group. Both masses have an explicit lower bound of the form exp(−K d/log d) for large d. |
| Lemma 8.3 (p. 51) | [2132–2134](../regular-induced.tex#L2132-L2134) | [`Rows.predict_lemma`](Erdos82PFR.lean#L1114) | Mispredicted fraction at least l/8 for rectangles of exponent 1 − δ/8. |
| Lemma 8.4 (p. 51) | [2146–2151](../regular-induced.tex#L2146-L2151) | [`Rows.projection_lemma`](Erdos82PFR.lean#L1125) | Uniform sampling with replacement and the generated subgroup bound with σ = δ/128. |
| Lemma 8.5 (p. 52) | [2161–2167](../regular-induced.tex#L2161-L2167) | [`Rows.quotient_lemma`](Erdos82PFR.lean#L711) | Dyadic Fourier moment, subgroup size and coset mass for k at least eight. |
| Lemma 8.6 (p. 54) | [2236–2238](../regular-induced.tex#L2236-L2238) | [`Rows.row_sum`](Erdos82.lean#L13986) | Integral summation with the required parity. |
| Proposition 8.7 (p. 57) | [2335–2344](../regular-induced.tex#L2335-L2344) | [`Rows.Groups.core_lemma`](Erdos82PFR.lean#L52)<br>[`Rows.Groups.prescribed_probability`](Erdos82.lean#L89055)<br>[`Slots.Primary.Retained.prescribed_pair`](Erdos82.lean#L90418) | Explicit event estimates for the group laws and matched samples in the construction. |
| Theorem 9.1 (p. 59) | [2411–2417](../regular-induced.tex#L2411-L2417) | [`Rows.Hulls.Menus.feedback_explicit`](Erdos82PFR.lean#L2310)<br>[`Rows.Hulls.Menus.feedback_theorem`](Erdos82PFR.lean#L2179)<br>[`Feedback.feedback_avoiding`](Erdos82PFR.lean#L1908)<br>[`Slots.Primary.Retained.feedback_probability`](Erdos82.lean#L94558) | Arbitrary fixed maps from each initial group to a bounded list of laws. One event works for every admissible choice of frozen vertices, laws, forbidden set and target degrees. The failure probability is at most exp(−(δ/8) log N) under the displayed scale conditions. |
| Lemma 9.2 (p. 59) | [2425–2438](../regular-induced.tex#L2425-L2438) | [`Rows.Hulls.row_cube_bound`](Erdos82PFR.lean#L1551)<br>[`Rows.Hulls.matrix_cube_bound`](Erdos82PFR.lean#L1571) | Literal real convex hulls with the non-strict probability thresholds. |
| Lemma 9.3 (p. 60) | [2463–2465](../regular-induced.tex#L2463-L2465) | [`Batch.Ready.insert`](Erdos82.lean#L72406)<br>[`Batch.Ready.error`](Erdos82.lean#L72066) | The invariant at each insertion gives the bound for every prefix. |
| Section 10 (p. 64) | [2616–2618](../regular-induced.tex#L2616-L2618) | [`Slots.Primary.combine_tests`](Erdos82.lean#L90581)<br>[`Slots.Primary.Retained.assemble`](Erdos82.lean#L73550)<br>[`Exposure.construction_of_rows`](Erdos82.lean#L91747) | Combining the simultaneous tests and the assembly argument. |
| Section 11 (p. 66) | [2716–2718](../regular-induced.tex#L2716-L2718) | [`Reserve.RowInput.rowChoice_bounded`](Erdos82.lean#L96648)<br>[`Reserve.RowInput.rowChoice_complete`](Erdos82.lean#L96577)<br>[`Exposure.uniform_from_cover`](Erdos82.lean#L96669)<br>[`uniform_rows`](Erdos82PFR.lean#L107) | Elementary bounds and eventual feasibility with the required order of parameter choices. |

The combined result is [`paper`](Erdos82PFR.lean#L121). The explicit formulation of Erdős problem 82 appears in [`regular_induced_subgraph`](Erdos82PFR.lean#L158). See [the README](README.md) for proof details, differences and reproduction instructions.

## Earlier numbering

The comments in the Lean files use the numbering of an earlier draft. Sections 1–3 and Lemmas 4.1 and 4.2 retain their numbers. The following table translates the remaining references.

| Earlier draft | Current paper | Topic |
| --- | --- | --- |
| 4.3–4.6 | [5.1–5.4](../regular-induced.tex#L646) | Correcting bounded integer errors |
| 5.1–5.7 | [6.1–6.7](../regular-induced.tex#L903) | Embedding prescribed adjacency patterns |
| 6.1–6.2 | [7.1–7.2](../regular-induced.tex#L1477) | The anchors and their degrees |
| 7.1–7.7 | [8.1–8.7](../regular-induced.tex#L2086) | Degrees between the core and the auxiliary set |
| 7.8–7.10 | [9.1–9.3](../regular-induced.tex#L2374) | Degrees within the auxiliary set |
| Section 8 | [Section 10](../regular-induced.tex#L2616) | Proof of Lemma 3.1 |
| Section 9 | [Section 11](../regular-induced.tex#L2716) | Tower-type bounds for the thresholds |
