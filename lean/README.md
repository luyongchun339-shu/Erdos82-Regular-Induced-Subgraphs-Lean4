# Erdős problem 82 in Lean 4

This project formalizes the principal results of [*Regular induced subgraphs of prescribed order*](../Regular%20induced%20subgraphs%20of%20prescribed%20order.pdf) by Lu and Kang. **Start with [Erdos82PFR.lean](Erdos82PFR.lean).** It applies the bounded-torsion theorem from the PFR project to [Erdos82.lean](Erdos82.lean). The resulting theorems have no outstanding construction, sampling or covering hypotheses.

The [manuscript guide](MANUSCRIPT.md) links all 37 numbered statements to the [TeX source](../regular-induced.tex) and the corresponding Lean declarations. It gives the PDF page of each statement and locates the assembly and threshold arguments in Sections 10 and 11. The [numbering table](MANUSCRIPT.md#earlier-numbering) translates references in the Lean comments to the current paper.

## Results

All entries in this table are in the namespace `Erdos82`. The last column gives the declaration in the application file. The verification log prints both its type and its axiom dependencies.

| Manuscript | Verified statement | Declaration |
| --- | --- | --- |
| Sections 4–11 | A sequence of row parameters with uniform bounds and eventual feasibility | [`uniform_rows`](Erdos82PFR.lean#L107) |
| Sections 4–10 | The construction used in the proof of Lemma 3.1 | [`construction`](Erdos82PFR.lean#L110) |
| Lemma 3.1 | Both the fixed and uniform quantitative assertions | [`lemma31`](Erdos82PFR.lean#L114) |
| Theorem 1.1 | The logarithm of the least forcing order has the stated asymptotic upper bound | [`main_theorem`](Erdos82PFR.lean#L126) |
| Theorem 1.2 | Degree lists, deletion of vertices and edit separation in Ramsey graphs | [`ramsey_lists`](Erdos82PFR.lean#L131) |
| Corollary 1.3 | Common degrees of regular induced subgraphs and edge counts of almost regular induced subgraphs | [`corollary_sizes`](Erdos82PFR.lean#L134) |
| Theorem 1.4 | Both alternatives with a common height, including the fixed Ramsey case | [`full_uniform`](Erdos82PFR.lean#L137) |
| Theorem 1.1 and its consequences | All prescribed orders and an explicit upper bound | [`all_prescribed`](Erdos82PFR.lean#L128), [`sharp_explicit`](Erdos82PFR.lean#L152) |
| Erdős problem 82 | A regular induced subgraph of order at least any fixed positive multiple of the logarithm | [`erdos82`](Erdos82PFR.lean#L146), [`regular_induced_subgraph`](Erdos82PFR.lean#L158) |

For the central proof, follow `Rows.torsion_cover` to `Exposure.uniform_from_cover`, then `uniform_rows`, `construction`, `lemma31` and `paper`. The proofs of the last three conclusions use the same uniform row theorem. The fixed form of Lemma 3.1 ranges over every real C and A at least one. Its quantitative form takes C = A = 2a and fixes the tower height before quantifying over the sufficiently large integers a.

The base source has 101,449 lines and 4,545 named theorems and lemmas. The application adds **110** more for **4,655** project theorems and lemmas. The upstream PFR declarations are excluded. [The base log](verification.txt) and [the final log](verification-PFR.txt) record Lean 4.34.0, source hashes and successful exits. All checked project declarations use only subsets of `propext`, `Classical.choice` and `Quot.sound`. In the base, 5 have no axiom dependencies. The source checks exclude proof placeholders, new axioms and native decision shortcuts.

## Scope of verification

Lean checks the mathematical statements in the source files. The manuscript is used as a specification. The proofs use finite probability laws, explicit thresholds and some different auxiliary arguments. The main statements and Lemma 3.1 can be read directly in the final log, which prints their underlying definitions. In particular, degree lists are realized up to permutation, edit distance ranges over all vertex bijections, and the interval in Theorem 1.2 is chosen before the deletion set, list and forbidden family. The final theorem `regular_induced_subgraph` spells out the degree condition on the induced graph.

The base file follows the order of the development. Early references to a remaining construction describe the obligations at that point. The application file closes them with `Erdos82.construction`, `Erdos82.lemma31` and `Erdos82.paper`.

The project covers the proof of the principal conclusions. Some intermediate estimates are specialized to the finite spaces used here. Informal remarks and possible generalizations in the text have no blanket claim of verification. The sections below document the proof route and differences.

## Reproducing the checks

Run the commands below from the `lean/` directory of this repository. Use Lean 4.34.0 and the mathlib revision in [`lakefile.toml`](lakefile.toml). On Windows with a compiled mathlib checkout, run the following command in PowerShell.

```powershell
.\verify-PFR.ps1 -Mathlib 'D:\Lean\cjt4-mathlib'
```

The script compiles the base from source with warnings treated as errors, checks the hashes of all upstream modules, compiles them in dependency order and then checks the final application. It accepts a `-Lean` parameter for an alternative path to the executable. Running `verify.ps1` alone checks only the base.

For a new Lake checkout with network access, the corresponding build is

```text
lake update
lake exe cache get
lake build Erdos82PFR
```

The supplied logs were produced by direct Lean invocations using the pinned local toolchain. The PFR modules were built in dependency order with two workers. No project binaries are distributed.

## Bounded torsion

The directory `PFR/` contains the 53 upstream modules needed for [torsion_PFR](https://github.com/teorth/pfr/blob/1ac3910baea44632b786077c3928238079fe95b2/PFR/TorsionEndgame.lean) from the [PFR project](https://github.com/teorth/pfr/tree/1ac3910baea44632b786077c3928238079fe95b2), revision `1ac3910baea44632b786077c3928238079fe95b2`. These files are unmodified. Copyright notices are retained in the source files. See [PFR-LICENSE.txt](PFR-LICENSE.txt) for the Apache 2.0 license. [PFR-hashes.txt](PFR-hashes.txt) contains the SHA256 digest of each module.

The application proves `Rows.bounded_torsion_cover` for an arbitrary ambient abelian group and `Rows.energy_lemma` with both density bounds. It also exposes `Rows.row_lemma` and `Rows.Groups.core_lemma` without a covering hypothesis. The explicit covering cost used by the row theorem is Q + 256 Q³ + 1.

The application also proves the character rectangle, matrix prediction, projection and dyadic quotient estimates. The two convex hull results include the original non-strict probability thresholds. The feedback supplement handles an additional forbidden set of at most K log N vertices, disjoint from the frozen vertices. It states the size conditions explicitly. The theorem `Rows.Hulls.Menus.feedback_explicit` applies to arbitrary fixed local maps to bounded lists of candidate laws. The event is simultaneous over all admissible subsequent choices. The probability of failure is bounded by exp(−(δ/8) log N) under the explicit numerical conditions. The definition `Rows.Hulls.Menus.Success` and the size and margin hypotheses `Feedback.Room` are printed in the application log.

## Base file declaration index

All names below live under `Erdos82`. Line numbers refer to `Erdos82.lean`.

| Line | Declaration | Result |
| ---: | --- | --- |
| 96648 | `Reserve.RowInput.rowChoice_bounded` | Elementary growth of the complete sequence of trial choices. |
| 96577 | `Reserve.RowInput.rowChoice_complete` | Eventual feasibility, including the survey and feedback floors. |
| 96606 | `Reserve.RowInput.Complete.required` | Derivation of the required row sample from a complete choice and the cover. |
| 95639 | `Reserve.RowInput.SurveyPlan.survey_claim` | The survey and feedback conclusion with all numerical profile conditions discharged. |
| 95599 | `Rows.Hulls.profile_exists` | Common constants for all widths of row and matrix restrictions. |
| 96669 | `Exposure.uniform_from_cover` | The uniform row sampling assertion from bounded torsion. |
| 96673 | `Exposure.lemma31_from_cover` | Lemma 3.1 before applying the bundled PFR dependency. |
| 96676 | `Exposure.paper_from_cover` | All six conclusions before the final application. |
| 82332 | `Degrees.erdos_gallai_sorted` | Both directions of the classical sorted initial segment test. |
| 95967 | `Rows.ambient_cover` | Extension from finite ambient groups to general abelian groups of bounded exponent. |
| 85330 | `Rows.coset_energy` | The two density conclusions from the additive energy bound. |
| 533 | `AvoidAt` | Degree-list realization with edit separation from a prescribed family. |
| 16086 | `Exposure.host_lemma` | Lemma 2.1, including the simultaneous neighbourhood estimate. |
| 16151 | `Exposure.ramsey_core` | A prescribed anchor graph, a family of distinct binary patterns and a core with controlled degree errors and partwise parity. |
| 16250 | `Exposure.near_regular` | An induced set of exactly the requested order with all degrees within a prescribed linear error of one real number. |
| 17778 | `Condition.Marked.choose_length` | A length in the required interval with positive collision mass and controlled ratios. |
| 17341 | `Condition.Model.conditional_dom` | Conditional domination for events on arbitrary prescribed positions of the two halves. |
| 18888 | `Condition.Marked.expansion_sample` | A positive-weight sample with tag cancellation, even loads, load bounds and simultaneous U-column corrections. |
| 70099 | `Energy.four` | Fourfold convolution estimate with the explicit threshold `ceil(100 / ε)`. |
| 59916 | `Anti.anti` | Anti-concentration of weighted sums for the actual marked row law, after column deletions. |
| 70998 | `Relations.relation_bound` | Conditional bound on a modular relation for a fixed class assignment and surviving columns. |
| 77619 | `Relations.sample_no_relations` | One pair of samples simultaneously satisfies expansion and all modular tests. |
| 77301 | `Integral.generate_even` | Integral generation of the even-sum lattice from the three modular tests. |
| 77355 | `Relations.robust_generation` | Every allowed deletion leaves enough columns to generate every even-sum class demand. |
| 76940 | `Condition.Model.Corrects` | Simultaneous integer corrections, including zero coefficients on empty columns and the weighted cost on V. |
| 77709 | `Relations.switch_sizes` | Elementary bounds on the selected parameters and thresholds. |
| 90654 | `Relations.integral_switches` | The finite marked-law version of the conditional sampling and integral flows theorem. |
| 77840 | `Relations.sample_certificate` | One selected sample has all corrections and the switch data required by the assembly interface. |
| 57412 | `Condition.kept_rows` | A uniformly selected retained row, followed by its conditional vertex law, satisfies both one-row estimates. |
| 87209 | `Relations.graph_switches` | Adjacency tags give even auxiliary counts on the initial vertices, together with a switch certificate. |
| 25438 | `Control.control_lemma` | One six-state control rule for every retained block set and every bounded demand with sufficiently small support. |
| 25410 | `Control.control_sizes` | Elementary bounds on the block threshold and the inverse of the usable support fraction. |
| 20511 | `Prior.prior_moments` | Exact matching of moments of orders zero through eight for the marked bias distribution. |
| 30237 | `Tensor.Law.tensor` | Both norm bounds and both orientations for products of finite channels. |
| 22240 | Bias.mixed_score | Exact mixed derivative identity for the weighted product word law. |
| 30867 | Bias.prior_estimates | Second-moment potential and exceptional probability bounds. |
| 33877 | Bias.score_regular_bessel | Regular-case Bessel bound independent of the weight cap. |
| 34583 | Bias.joint_representatives | Mass product bound for correlated fair bit columns and independent representative kernels. |
| 33472 | Bias.tuple_error | Quantitative bound for the cubic mass missed by the bounded tuple list. |
| 34293 | Bias.integrated_irregular | Integrated bounds for failure of regularity on either grid. |
| 34419 | Bias.averaged_tuple | Complete tuple lists with averaged cubic error bounds under mass and domination estimates. |
| 31880 | Resample.grid_mass_estimate | The auxiliary two-batch experiment satisfies the required second moment estimate. |
| 74554 | Bias.bounded_tuple_lists | Uniform tuple list length chosen before the weight cap, for all tuple sizes up to a fixed bound. |
| 35058 | Bias.point_prediction | Lists for individual representatives, reducing their missed mass to disjoint events with low conditional probability. |
| 23332 | Bias.Projection.unassigned_bound | The weighted product-space projection bound and its application to unassigned outcomes. |
| 23267 | Bias.Projection.assigned_box | Fourth moment estimate for the assigned outcomes, including the three possible matching corners. |
| 32782 | Resample.projected_prediction | Prediction estimate under the projected measure, including normalization on regular bias vectors. |
| 35744 | Bias.Projection.point_box_average | Both fourth moment estimates and the remaining high-probability intersection, averaged over the regular bias vectors. |
| 36463 | Bias.residual_parameters | A common choice of thresholds before the cap is fixed, for every tuple size in range. |
| 36525 | Bias.list_lemma | The finite representative list lemma (Lemma 6.4) with the original joint measure and the order of quantifiers from the manuscript. |
| 36817 | Bias.Update.unnormalized_update | The exact integrated multiplier for a single proposed update. |
| 36733 | Bias.History.before_draw | One collection of lists for a finite family of tests with possibly different arities, before the next coordinate draw. |
| 37499 | Bias.double_protection | A strict power gain in the second moment for protection under independent random biases. |
| 38114 | Bias.History.advance_drift | The single-step potential estimate summed over all remaining indices, including skipped updates. |
| 41513 | Bias.Update.Counter.tail_bound | Optimized exponential tail bound under a change of measure for the counter process. |
| 39313 | Bias.Update.caps_small | Thresholds making both counter terms small, including the exponential dependence of the weight cap. |
| 38654 | Bias.Update.Process.reliable_output | Stopping and skip exceptions and domination of the terminal output by the reference experiment given the process hypotheses. |
| 38897 | Bias.Experiment.process_drift | Drift over finite paths of the actual adaptive experiment with its stopping rule. |
| 38908 | Bias.Experiment.stopping_bound | Probability that the potential has crossed its threshold by a specified step. |
| 38959 | Bias.Experiment.success_prob | Probability of avoiding both stopping and too many skipped draws. |
| 38969 | Bias.Experiment.output_domination | Domination of the completed bias vector on successful paths by the reference experiment. |
| 41969 | Bias.Experiment.experiment_caps | Expected weighted mass at a counter limit in the actual experiment. |
| 40592 | Bias.Transfer.integrated_change | Integrated test change for the unprotected terms under the triple factorization hypotheses. |
| 40283 | Bias.Experiment.global_parameters | Uniform choices for the stated scalar error budgets and the policy for a family of tests. |
| 39184 | `Bias.Experiment.State.output_weight` | Factorized density, pointwise bounds and normalizing mass at least one half. |
| 42666 | `Bias.Experiment.joint_domination` | A single high-probability event with reference domination for all sets of bias labels. |
| 42808 | `Bias.Experiment.integrated_transfer` | Global test comparison with normalization, conditional on the single-step test estimate. |
| 20328 | `Bias.Edge.sampling_op` | Sampling bound for the fourth power of the residual operator norm. |
| 39225 | `Bias.Experiment.FactorWeight.conditional` | Conditional independence and the word marginal after reweighting, including words with zero weight. |
| 49965 | `Bias.Experiment.restricted_change` | All three change-of-measure properties for any finite family of tests with the independent triple property. |
| 50261 | `Bias.Experiment.domination_size` | Elementary bounds on the restricted comparison constants. |
| 48997 | `Bias.Edge.edge_approximation` | A law-independent finite expansion of an edge kernel with uniform bilinear error. |
| 48273 | `Bias.Edge.replace_all` | The cumulative comparison error before expanding the edges. |
| 49118 | `Bias.Edge.expand_graph` | Exact linear combination of restricted tests after replacing the edges. |
| 50479 | `Bias.Experiment.change_of_measure` | Proposition 6.2 for arbitrary finite families of graph tests with the stated product form. |
| 50408 | `Bias.Experiment.graph_sizes` | Elementary control of the two uniform domination factors for arbitrary graph tests. |
| 50973 | `Bias.Edge.reference_positive` | Positive probability of simultaneously selectable words with common density in the reference experiment. |
| 43945 | `Bias.Frequency.all_cells_small` | Quantitative bound on pattern failures over all prescribed cells. |
| 22104 | `Exposure.mixed_library` | An embedded graph with pattern kernels, disjoint supports, atom bounds and the density condition for mixtures. |
| 53930 | `Bias.Block.stable_restriction` | Quantitative normalized test stability outside the bad tuple set. |
| 51127 | `Bias.Edge.fresh_packets` | A joint event for selecting packets for the possible densities. |
| 44408 | `Bias.Frequency.packet_family` | Exponential failure estimate for a finite collection of pattern requirements. |
| 54203 | `Bias.Block.embedding` | The embedding lemma (Lemma 6.1) with cell frequencies, separate supports, atom bounds, pair estimates and robustness to overwrites. |
| 54315 | `Bias.Block.embedding_sizes` | Elementary bounds on both size thresholds for that embedding. |
| 56947 | `Slots.Primary.list_bound_local` | A bound on the average probability of failure for two disjoint ordered lists of primary positions. |
| 28157 | `Reserve.mesh_select` | A valid mesh point close enough to the prescribed center. |
| 44631 | `Packets.binom` | Explicit binomial mass for the required odd number of ones. |
| 54525 | `Packets.packet_cost_small` | A packet size threshold making the total error smaller than any prescribed tolerance. |
| 54576 | `Bias.Block.prescribed_packets` | One embedding with the required pattern frequencies, overwrite laws and simultaneous packet allocations. |
| 51520 | `Reserve.Cells.block_upper` | Physical cost of the cell reserve, including the extra class cells, all triples and fine cells. |
| 75105 | `Reserve.Cells.cell_catalogue` | One embedding for the actual disjoint block regions, with all packet allocations available. |
| 54721 | `Reserve.Cells.ordinary_selection` | Distinct ordinary blocks with exact core incidence, auxiliary bits and packet capacities. |
| 55172 | `Reserve.Cells.make_listing` | An almost regular list of subsets with a bound on repetitions in every contiguous interval. |
| 55209 | `Reserve.Cells.Listing.error` | Each incidence count differs from the mean by strictly less than one. |
| 55320 | `Reserve.Cells.class_selection` | Select the actual four-class blocks in the common catalogue, respecting both packet constraints and auxiliary bits. |
| 56320 | `Reserve.Cells.ClassBlocks.error` | The contribution of the four shortened classes at each retained index is within `5*k` of the desired value. |
| 56410 | `Reserve.Cells.single_selection` | Simultaneously realize all requested individual patterns and the common pattern on all possible extra and fine cells. |
| 56554 | `Reserve.Cells.external_kind` | The actual location of every external vertex, with injectivity on block and within-block index. |
| 74183 | `Reserve.Cells.core_loads` | Select individual patterns that make the core demands even and keep them within the required error. |
| 63774 | `Reserve.Cells.cross_read` | Read the edge between an ordinary copy and an outside address from their fixed labels. |
| 67675 | `Reserve.Cells.Special.allocate_types` | Allocate the required slot types with the active family in the specified class. |
| 68600 | `Reserve.Cells.class_verified` | Exact prescribed degree of each member of each of the four special classes. |
| 68299 | `Reserve.Cells.Book.shifts_exist` | Simultaneous correction matrices for all booked cases. |
| 68221 | `Reserve.Cells.shift_effect` | Exact change contributed by a lifted segment correction, including the diagonal term. |
| 68375 | `Reserve.Cells.book_anchors` | Select the external directions and marks from the booked list and degree range. |
| 68685 | `Reserve.Cells.anchor_verified` | The actual degree contributions sum to the requested label at every nonordinary anchor. |
| 72664 | `Reserve.Cells.ledger_positions` | The four outside contributions at each physical ordinary position equal the count in the embedded graph. |
| 74630 | `Reserve.Cells.GridBook.select` | Choose one grid case, its four class counts and the slot types with their numerical bounds. |
| 74683 | `Reserve.Cells.GridChoice.release` | Apply that choice to the actual ordinary and class packets. |
| 69050 | `Reserve.Cells.book_verified` | One pair of index bijections gives the anchor degrees and the ordinary labels for a selected case. |
| 73894 | `Reserve.Cells.ticket_account` | Transport external degree identities to the account used by the assembly theorem. |
| 74017 | `Reserve.Cells.planned_book` | The computed ledger, labels and marked samples yield an assembly plan under the row and feedback conditions. |
| 74266 | `Reserve.Cells.book_plan` | Derive the plan from one list booking and numerical checks. |
| 74494 | `Reserve.Cells.book_from_supply` | The same request works for every choice of directions. The row supply statement gives the marked samples. |
| 76008 | `Reserve.Cells.grid_assembly` | Select the actual grid list and construct its anchors given the sample supply and numerical bounds. |
| 75286 | `Reserve.Plan.catalogue` | Embed the prescribed address graph and find the required packet allocations. |
| 75420 | `Reserve.grid_constants` | Choose grid, batch and packet parameters for the candidate lists. |
| 76083 | `Reserve.Cells.grid_from_supply` | All permitted lengths lead to a plan for a candidate list under the row supply hypothesis. |
| 76264 | `Reserve.Cells.supplied_trials` | A retained row family with the blind tests and the supply guarantee gives trials. |
| 76352 | `Reserve.Cells.grid_rows` | Obtain both primary pools and the retained rows from the physical blocks and control rule. |
| 76445 | `Reserve.Cells.control_trials` | The row sampling statement for the catalogue and core gives trials. |
| 76501 | `Reserve.GridPlan.trials` | Derive the entire grid of trials under explicit inequalities, mixing and a row sampling hypothesis. |
| 86770 | `Rows.Groups.select` | Select entries from the candidate lists for all targets in the specified adjustment range. |
| 45841 | `Reserve.Cells.prepare_case` | Reservations of genuine list indices for both parities, including all possible class-cell requests. |
| 46397 | `Reserve.Plan.prepare_list` | Convert width, scale and reservation bounds to list bookings. |
| 55493 | `Reserve.Cells.Prepared.assign_order` | Apply the bookings to actual packet selections after the auxiliary count is fixed. |
| 67166 | `Reserve.Plan.list_release` | Release the reserved list indices for the selected packet labels and actual core and auxiliary sizes. |
| 63956 | `Reserve.Cells.prescribed_even` | The assigned auxiliary targets have even sum after reindexing. |
| 45104 | `Reserve.Reservations.finish` | A bijection of list indices with the final positions under the stated counts and parity hypotheses. |
| 28761 | `Reserve.make_plan` | Slot and switch counts, rounding of the core order and a common reservation for the possible auxiliary counts. |
| 57293 | `Slots.Primary.control_rows` | Two distinct lists of available primaries and a large set of surviving rows, with all overwrite laws. |
| 57592 | `Slots.Primary.Retained.vertex_pair` | The paired test bound for the vertex law obtained by first sampling the retained row. |
| 60621 | `Control.controlled_rows` | Every permitted compressed switch choice is implemented by bits and states with the required errors at both ends. |
| 57753 | `Slots.Primary.Retained.marked_bounds` | Both one-row hypotheses from the surviving rows and their conditional vertex laws. |
| 57687 | `Slots.Primary.Retained.realized_switch` | The overwritten string on actual embedded vertices reads the switch bit at a primary. |
| 64205 | `Reserve.type_assignment` | All 33 types occur sufficiently often with prescribed integer margins and the designated partial groups. |
| 56168 | `Reserve.correct_core` | Individual patterns with the required weights give even residual demands throughout the core. |
| 64305 | `Reserve.allocation` | Joint choice of four classes and the prescribed numbers of ordinary slot types. |
| 64483 | `Reserve.assigned_core` | The parity construction and the real error estimate on core positions. |
| 58302 | `Slots.Primary.core_for_rows` | Selection of the core parts and their laws with explicit bounds for the family of row tests. |
| 58322 | `Slots.Primary.switch_success` | Probability of the enlarged core sample meeting its degree, parity and test requirements. |
| 61625 | `Slots.Primary.Retained.copy_incident` | Adjacency from an actual auxiliary vertex to a selected ordinary copy. |
| 26829 | `erdos_gallai` | The full sufficient direction of the subset degree inequalities for simple labelled graphs. |
| 26837 | `middle_lemma` | The near-midpoint degree sequence lemma, with no external graphicality hypothesis. |
| 26848 | `Slots.internal_graphs` | Labelled graphs in all ordinary slots after parity adjustments. |
| 67216 | `Slots.ordinary_segments` | Symmetric signed changes for every ordinary segment, with error at most one on the active segments. |
| 64793 | `Slots.fine_error` | The net degree error after fine correction is at most seven. |
| 65325 | `Slots.realize_fine` | Actual binary matrices realizing the residual demands at all positions of the fine sets. |
| 27751 | `Slots.marks_count` | Exact copy count including bit, switch state, digits and internal graph. |
| 27674 | `Slots.finish_slots` | Realization of all target degrees in the slot graph by central adjustments and internal edges. |
| 58942 | `Slots.flexible_selection` | Selection in a fixed graph defined by the labels at the two endpoints, under the residual estimates, parity and spare column conditions. |
| 60924 | `Slots.read_between` | The degree of each ordinary slot pair can be read from its two endpoint labels and fixed group information. |
| 59030 | `Slots.paired_row` | The degree change from each controlled corner in the symmetric pair rule. |
| 27426 | Slots.slot_matrices | Symmetric binary matrices with specified row and column sums and first entry. |
| 61132 | `Slots.baseline_construction` | Integer quotient, two remainders and quantitative baseline degree estimates. |
| 27192 | `Slots.digitArray_sum` | The symmetric base-four array has exactly the required sum across a group. |
| 8650 | `Flow.SwitchData.correct` | Deterministic correction from the full switch hypotheses. |
| 61275 | `Slots.switch_implementation` | Exact row sums and the residual bound on the full array of ordinary positions. |
| 61201 | `Slots.ordinary_completion` | Realization of ordinary degrees in one labelled graph, from explicit margins, budgets and parity. |
| 61832 | `Assembly.anchor_parity` | Even residual demand on the anchors using column parity. |
| 61851 | `Assembly.ordinary_parity` | Even residual sum on the ordinary positions once the other anchors have reached their targets. |
| 83422 | `Rows.row_of_cover` | The row lemma for every modulus at least three, assuming the bounded-torsion covering theorem. The prediction bound is proved. |
| 83871 | `Rows.Groups.transfer` | Transfer the group estimates under the specified domination bounds. |
| 84079 | `Rows.Groups.solve` | Simultaneous changes of row sums under the group adjustment hypotheses. |
| 89629 | `Slots.Primary.PairData.resample` | Preserve the correction data under supported replacements with the required parity. |
| 74358 | `Slots.Primary.retagged_trials` | Tag only the final selected core when applying the assembly theorem after replacement. |
| 79320 | `Rows.extremes_explicit` | The low and high attainable row values in Lemma 8.1, with the size bound for the exceptional set. |
| 61983 | `Slots.host_selection` | Select the final copies in the host, using invariance of their exterior contributions and the parity of the residual demand. |
| 62213 | `Slots.anchor_library` | The prepared copies, initial budgets and permitted control sites give the full library for all compressed corrections. |
| 73283 | `Slots.Primary.Positions.reserve` | A reserve of copies from the block placement, row assignments and outside counts. |
| 73550 | `Slots.Primary.Retained.assemble` | Assembly from a selected pair of marked samples, conditional on placement, outside totals, row sums, feedback and numerical bounds. |
| 62439 | `Slots.assemble_slots` | An assembly plan for the original list under the explicit copy, row, feedback and numerical hypotheses. |
| 58558 | `Slots.Primary.TestedCore.trials` | Transfer of the sample to the trial framework, given a blind-test family and an assembly rule on success. |
| 73820 | `Slots.Primary.planned_trials` | Sufficient conditions for trials in terms of the selected core, test laws and a plan for each eligible list. |
| 13432 | `AssemblyPlan` | The data needed to realize a prescribed list after the auxiliary sample is known. |
| 15097 | `Exposure.Construction` | Original quantitative sampling and assembly hypothesis. |
| 85235 | `Rows.cover_of_translates` | Conversion of a bounded-torsion translate cover into the quotient cover with explicit cost. |
| 87719 | `Rows.Groups.core_probability` | Probability of an excessive number of exceptional rows for any of the prescribed group sizes, given the covering estimate. |
| 89055 | `Rows.Groups.prescribed_probability` | Probability estimate for the assignment of prescribed rows. |
| 93163 | `Rows.Hulls.bad_prefix` | Probability that adaptively forbidden values occur too frequently in some initial segment. |
| 93501 | `Rows.Hulls.row_exceptions` | Simultaneous bound for missed target words over all orders. |
| 93923 | `Rows.Hulls.matrix_failure` | Failure probability for a linear response in an arbitrary matrix direction. |
| 94062 | `Rows.Hulls.selection` | Choose a tuple avoiding earlier vertices and preserving all future tests. |
| 94382 | `Rows.Hulls.clean_probability` | Simultaneous tests for all admissible frozen sets, before learning which positions are frozen. |
| 94630 | `Rows.Hulls.frozen_cost_small` | The explicit probability budget of one tenth. |
| 86659 | `Feedback.tracks` | The bounded discrepancy conclusion from the matrix responses and selection. |
| 87107 | `Feedback.available_injective` | The feedback protocol applied to every eligible candidate law. |
| 94558 | `Slots.Primary.Retained.feedback_probability` | The conditional marked-pair feedback guarantee under the explicit scalar and row conditions. |
| 90418 | `Slots.Primary.Retained.prescribed_pair` | The other matched-pair event, prescribing all required core row sums. |
| 90581 | `Slots.Primary.combine_tests` | Simultaneously realize the two events with the switch certificate on the same pair. |
| 92223 | `Reserve.RowInput.arrangement_of_schedule` | Construct the data needed by the grid from a schedule and a feedback bound. |
| 95181 | `Reserve.RowInput.SurveyPlan.fails_bound` | One exceptional event for all group types and permitted lengths. |
| 90347 | `Slots.Primary.supplies_active` | Transfer of the supplies certificate to active slots. |
| 76583 | `Reserve.GridConstants.trials` | Grid trials from numerical conditions and row sampling. |
| 91727 | `Exposure.UniformRows` | A sufficient uniform row sampling condition with controlled parameter growth. |
| 91747 | `Exposure.construction_of_rows` | Derives the original construction from the uniform row condition. |
| 91750 | `Exposure.lemma31_of_rows` | Both forms of Lemma 3.1 given the uniform row condition. |
| 91753 | `Exposure.paper_of_rows` | All six conclusions as a consequence of the uniform row statement. |
| 16305 | `Exposure.LocalTrials` | Intermediate local statement with the mixed host supplied. |
| 16354 | `Exposure.construction_of_local` | Derives the original construction from the local statement. |
| 16377 | `Exposure.lemma31_of_local` | Both fixed and quantitative forms of Lemma 3.1 assuming the local statement. |
| 16380 | `Exposure.paper_of_local` | Six principal conclusions assuming that same statement. |

## Scope of the proofs

* **Section 2.** Dependent random choice and a descent of the clique and independence product give the host. The iteration count and lower threshold are explicit. The simultaneous neighbourhood argument removes diagonal pairs.
* **Section 3.** Lemmas 3.2 and 3.3 and the transfer from Lemma 3.1 are proved. The final chain yields `MainTheorem`, `AllPrescribed`, `RamseyLists`, `CorollarySizes`, `FullUniform` and `ErdosQuestion` given `UniformRows`, via `LocalTrials`.
* **Sampling the core and embedding patterns (Sections 4–7).** The formalization proves the parity length estimates, tested sampling lemmas, mixed-host embedding and near-regular core results. The graph-label application starts with a set of retained rows and a vertex law for each such row. The theorem supplies parity and corrections for a sequence, which may contain repeated vertices. It also constructs the compressed certificate, proves that omitted columns vanish and allows reindexing along any equivalence. The exact-order corollary requests three extra positions, uses two parts and trims at most three vertices. It permits a degree error of `γ*t`. It does not prescribe the list.
* **Section 5 (Theorem 5.1).** The one-row hypotheses include a comparison with uniform block choices, a density upper bound and a bound on the number of binary labels. Labels can depend on the sampled row and additional marks. The two halves are conditioned on matching augmented sums and capped loads. At the selected length the conditional probability of U-routing failure is at most `1 / (2*s)`. A single partition works simultaneously for every small integer demand with zero signed sum in each class. The correction uses the original U columns and gives unused columns coefficient zero. For V columns the proof bounds a single relation by `exp(-ε*N)`, then sums over class assignments, admissible deletion sets and directions up to the determinant threshold. The proof uses the same sample for expansion and modular exclusion. The combined result `integral_switches` fixes the load cap before the error bound. Given any positive failure tolerance, it proves that the conditional probability of failing to correct all bounded, even-sum integral demands is below that tolerance past an explicit threshold. The V-column load cost is at most `ω*N`. The finite outcome space can carry arbitrary further marks. The error bound is a natural number, which can be taken to be the ceiling of a real bound. Only the occupied block ranges are indexed. Any unused padding columns can be assigned zero coefficients.
* **The list argument in Section 6.** The proof constructs the marked grid prior, transfers estimates between the posterior of a tuple and its lift, and bounds the cubic error of a list computed from the tuple. The intermediate formulas account for tuples of zero mass. A separate construction turns tuple lists into bounded lists at each representative with a prediction threshold. The proof of list_lemma combines the conditional prediction argument, the weighted product-space projection inequality, two applications of the fourth moment estimate, and a conditional intersection estimate. It proves that the integral of the missed cubic mass is at most any given positive tolerance. Its list bound is uniform in the number of unexposed coordinates and in the weight cap. A representative is recorded together with its word, as required by the hypothesis that it determines the word. The law at a fixed word has independent and identically distributed representatives. The projected word mass is assumed bounded with small potential, exactly the hypotheses needed at one history. The adaptive policy invokes this bound at each live history.
* **The update argument in Section 6.** The current averaged density on words is identified with a polynomial in the residual biases. The proof covers the exact affine update, its proxy error, and the bound on the number of skipped coordinates. The one-coordinate estimate compares the marked, original and two-point laws, then removes the exposed coordinate. The proof uses a common lower bound on both bit probabilities for the double-protection estimate. It also checks the moment and counter arguments for a finite transition process under their stated hypotheses. The multi-step construction records a finite sequence of draws, replaying its prefixes to reconstruct the real weights. The drift, stopping, skip, counter and reference estimates apply to that construction. The transfer proof for the unprotected terms uses a triple decomposition of each large support. The completed experiment has a factorized density and satisfies the reference bound. The proof of restricted_change gives simultaneous comparison for every graph test in a finite family if every set of nine vertices contains three independent vertices. The bound is uniform in the number of bits, the bias and the kernel. The approximation proof uses the weighted operator norm, first by sampling probes and then by averaging the matches in each cell. The three-color expansion, its independent triple property and the error before expansion are proved. The proof of change_of_measure combines these comparisons for arbitrary simple test graphs and any finite family. The outcome records a finite path and the full vector of labelled biases. Valid provides the weight and reference guarantees. Compared supplies the expectation comparison for each test in the same experiment. The constants graphCap and graphLimit depend only on the margin, tolerance, maximum graph order, number of representatives and family size bound. The proof also bounds the effect of replacing a tuple of coordinates on the normalized tests.
* **Degree realization (Sections 2, 7 and 10).** The proof of erdos_gallai derives every directed cut inequality from the subset tests and constructs a binary matrix with the same row and column margins and a zero diagonal. Adding its transpose gives a symmetric matrix with entries zero, one and two. Among such matrices with the required doubled row sums, a minimizer of the number of ones has no path of three unit entries on four distinct vertices. Each remaining unit entry therefore belongs to an isolated triangle. Changing the first triangle shows by the handshaking lemma that there must be a second one. A joint adjustment of the two triangles and the connecting pair contradicts minimality. The resulting integral graph supplies the sufficient direction previously left as an input to complete_slots. The coarse and fine degree formulas and the construction of the fine binary matrices use explicit bounds on the residual targets. After the central change, the remaining internal graphs realize the desired row sums. The last labels record the one chosen position per active slot and the internal edges. The ordinary pair reader uses the three digits, the group of an active endpoint and the control states. The external degree calculation now includes the four special classes, the individual parity anchors, the extra vertices and the fine sets. The budget at a single slot is transported to its physical position using the inverse of the ticket bijection. The selected case now has an explicit assembly plan under row and feedback conditions. The theorem GridPlan.trials now carries out this assembly for the embedded graph with the tested core. The sampling arguments in Sections 8 and 9 supply its last input.
* **The feedback argument in Section 9.** The proof counts adaptively forbidden letters in every prefix. It averages over surviving vertices and sums over permutations and target words. A summation by parts argument gives a response to each real direction. The matrix proof tests every prefix restriction of sufficient mass before revealing the next letter. The available choices avoid used vertices and are valid for every future law at that history. Frozen positions are handled by a separate simultaneous test. Its proof exposes only a group, an external set and the tested position. The probability bound is transferred using the matched law on that restriction. The bound is uniform over the ultimate choice of the frozen set.
* **Sections 8–10.** Row arithmetic, deterministic assembly, and the blind-test and separation bounds have been proved under their stated hypotheses. The grid reduction rounds to integer endpoints. The switch word-length argument uses a shortest bounded representation where applicable.
* **Section 11.** Elementary growth rules and thresholds are proved for the constructions covered here. The sequence `rowChoice` is constructed before the ambient order is chosen. Its elementary growth and eventual feasibility are proved separately. The resulting quantitative avoidance bound uses one absolute tower height for both the order threshold and the reciprocal interval width.

## Differences from the manuscript

The paper uses results from the literature in the proofs of [Lemma 2.1](../regular-induced.tex#L324-L339), [Lemma 2.5](../regular-induced.tex#L374-L387), [Lemma 3.2](../regular-induced.tex#L404-L423), [Lemma 5.3](../regular-induced.tex#L747-L771) and [Lemma 6.3](../regular-induced.tex#L1027-L1040). The dependence of the estimates in Lemmas 2.1 and 2.5 on the parameters is tracked in [Section 11.3](../regular-induced.tex#L2799-L2805).

The Lean development retains its own arguments for these estimates. For example, the paper deduces Lemma 6.3 from hypercontractivity, while [the Lean proof](Erdos82.lean#L30237) uses conditional variance and weighted arithmetic–geometric mean inequalities to obtain the same exponent. For [Lemma 2.3](../regular-induced.tex#L354-L366), both the paper and [the Lean proof](Erdos82.lean#L26837-L26842) use the Erdős–Gallai criterion.

The collision count uses the first `floor(n/10)` positions for a V block of size `n ≥ 110`. A collision allows at most that many occupied surviving columns across two copies. Counting the covering sets replaces the bounded-differences argument and yields the required exponential estimate. The fourfold convolution lemma uses a heavy-atom bound with `P ≥ 100`. The deletion count uses the weighted binomial sum with `ρ = (ε/100)^2`.

For the lattice calculation a change of coordinates replaces one coordinate by half the coordinate sum. A nonzero minor supplies a common integer multiplier. Reduction modulo each prime divisor removes that multiplier, with the original tests modulo two and four handling the transformed binary case. This gives a direct proof without invoking Smith normal form.

For the control lemma, each primary position chooses bins independently with replacement. A union bound over rectangles shows that every small set of primary positions reaches sufficiently many distinct bins. This also bounds the loss due to repeated choices at an individual primary position. The exponential moment estimate controls the number of unavailable positions simultaneously for every retained family. The six-state coloring argument then applies. This proof works for every positive even block size.

The ordinary cells use equal quotas within each segment. At a fixed seat, a cyclic rotation across batches gives each layer element exactly the same number of occurrences. The divisibility of the batch count follows from the factorial condition. For partial rounds, the proof minimizes the sum of squared degrees and extends the resulting prefix to a permutation of the whole layer. This gives the interval bounds for the same ordering. The physical block count includes a spare class cell and all triples to avoid edge cases at exact multiples and zero remainders.

The binary mixture is constructed by inverting the two-point channel. For the 33 types, a reserved number of copies of each pattern gives the lower bound. Four independent column assignments on the remaining groups give the exact margins. The slot matrices use the matchings x + y = t, which give the cyclic form after reversing one coordinate.
