# Research log · 27 December 2026 · UTC+8

- 05:27. Read the downloaded official task and tests README at physics-commons-tasks revision 58f3f01a62c5abefba22238e72298ce5eda28832, tasks/PC-004688. No package checker. Checked contributions and GitHub issues for this number. Read the sources linked in the proof.
- 05:28–05:32. Direct integral reflection experiments (python3 orbit.py, share.py, span.py and ht.py in a scratch directory). Shared arcs and nonfundamental components made direct noncrossing arguments difficult. Compared vertical sums of oriented currents.
- 05:33–05:36. Derived the first-in-block rule from the partition. Early scripts mixed the two return sections, omitted a region restriction and rounded the inverse index incorrectly. Compared against physical reflections and corrected these errors. The signed contributions telescope to the four prefix terms in Section 2.
- 05:37–05:40. Worked out the four triangle values, including squares where one diagonal separates the two sides. A symmetric box with both endpoints included failed at its upper edge. Used a half-open interval for the sum of the two outer indices. Derived local residue encoding.
- 05:41–05:43. Fixed the parity normalization and the reflected index offset in the first solver prototype. Widened bounds for the shifted fourth index. Comparison required enforcing valid increments for the perturbed floor word. Removed unused constraints and debug prints.
- 05:43–05:45. Derived strictness at the central door. Checked the actual direction of W from equation (3.2) after an initial slope error. Used a single triangle immediately to the right of the door.
- 05:45–05:50. Compiled the two Lean files and wrote out the reduction, including baseline and tail cases. Ran python3 submission/small.py (78 parents, 546 representatives, 103096 squares). Ran python3 submission/reflections.py as a separate test (51 orbits, 41531 squares, 166124 sectors).
- 05:50–05:52. Ran the commands in the README and direct Lean compilation in a fresh directory. Both wall and comparison scripts reported unsatisfiable in every branch. See local_checks.txt for hashes and axiom reports. The independent reflection checks matched. The official issue search again returned no matching issue. This does not rule out simultaneous or unindexed work.

The transcript excerpts preserve technical experiments, failed attempts, corrections and checks. Development filenames and superseded code may differ from the final sources. Source documents, user messages, machine-specific details and unrelated work are excluded. The repository is self-contained apart from published references, the toolchain and Z3.

## 27 December 2026, 16:54–17:01 UTC

- Rechecked both copies of the problem and the expert-review instructions in the pinned package 9109ff33bb. The official dashboard still listed PC-4688 as free. The search for both problem numbers returned no matching issue. No public post was made.
- Constructed the integer floor word and right adjoint, then the prefix on all integers. Corrected a reserved identifier and changed the negative-index recurrence proof. Derived complement, period and reflection identities. The latter explicitly uses a witness for the modular inverse relation.
- Proved the residue and quotient inequalities for the initial integer of each block. Summed the actual integer tests up to the first excluded block of the left sector. This is a result about the integer model in Sections 2 and 3. Linking the model to physical trajectories, the other three sectors, all comparison checks and planar inclusion is still outstanding.
- Recompiled seven Lean modules with Lean 4.35.0 in a fresh directory, audited 48 declarations, and ran python3 verify.py --direct. Reran 42 Z3 queries, 103096 small-case squares and the independent 166124-sector reflection regression. All checks passed.

After normalizing final newlines the full seven-module replay and both audits passed again at 17:02:42 UTC.

## 27 December 2026, 17:06–17:38 UTC

- Rechecked the scope in the pinned V6 package. The 17:28:40 UTC status snapshot listed PC-4688 as free. Neither official contribution metadata nor the all-state GitHub issue search for the two identifiers showed an existing solution. No public submission.
- Regrouped every integer test by its block, including omitted negative tests. Established the four doubled sector expressions. Derived the mirror witness and all four cases in the Farey change table from the determinant. A signed local prefix correction removes the common integration constant.
- While proving the endpoint cases, the first proof attempt with only a weak lower bound failed to isolate the correct last index. For positive determinant the exact value at -b+1 is -(a+b)+1. Corrected this and the reversed endpoint signs of V at ±sb in Section 6. Verified the two distinct left ray values for all input pairs.
- Inspected sample tangency words for 4/9, decomposed the orbits into pairs SN and SW and tested the odd-return strip formula on several slopes. The first and reversed ascents sometimes overlap by one edge. Treated that case separately, then proved the complete section-return rule in Lean. The new appendix gives this derivation. It removes dependence on the Master Picture theorem for the computation of the arrows. Proved uniqueness of the nearest integer lift, identified incident arrows using reversibility and computed the four signed vertical rays.
- Proved bounds for actual neighboring and perturbed event offsets, wall symmetries and independence of the large-denominator tail. Compiled all 46 modules from source in two new directories, first using lean -j4 and independently using lake build. Ran verify.py with and without --direct. The 225 axiom reports use only the standard allowed set. All 42 integer queries returned unsat. The finite branch checked 103096 squares. The independent test covered 166124 sectors.
- Remaining open formal tasks include the finite certificates and the geometry of the origin component. This run does not claim a Lean proof of the full problem. The trajectory contains selected development calls and outputs with file modification times and clean replay records. No account details or machine paths were added.

## 27 December 2026, from 17:38 UTC

- Connected the four normalized anchor functions to the relative test formula, proving exact equivalence of the two integer inverse tests and their sector corrections. Proved the local six-step window suffices when passing from the actual child word to the four-index change table. Derived the exit case disjunction and the exact input values for comparison.
- Computed both arrows at the origin and its initial left ray count. In an intermediate calculation the second physical return from the upper line had the wrong vertical sign. Decoding the second strip and applying the final reflection gives height index 0, in agreement with the reversed incoming arrow. Proved that every eligible vertex has exactly one predecessor and one successor and that vertices below the baseline carry no incident edges.
- Repeated both clean builds with 54 modules and audited 256 theorems. The two independent verifier executions also passed all integer queries and both finite regressions. The new formulas supply inputs to the comparisons. The unsatisfiability certificates, small cases and remaining geometry are still open formal tasks. All work remains private.

## 27 December 2026, from 17:46 UTC

- Probed solver proof-object sizes separately from the unbounded checks. One horizontal upper-mirror instance had 6769 proof nodes. The positive comparison diagnostic with proof objects enabled exceeded an 85-second probe limit. This limit applied only to proof instrumentation.
- Tested kernel evaluation on two input pairs. Added the general arithmetic reduction to a representative below 8b with unchanged mirror index, and the proof that the finite square checker covers each admissible cell. The finite verification for all eligible parent and child representatives is still pending in Lean.
- Both fresh builds and the audits of 260 statements across 56 modules passed. Both verifier runs reproduced the external computational evidence. No public release.

## 27 December 2026, from 17:50 UTC

- Rechecked the pinned problem and its expert-review instructions. The original question asks for containment of closed planar regions. The arithmetic graph is only an intermediate object.
- Added the bounded-parent certificates. A deterministic generator enumerates proposed children. Lean verifies coverage from the determinant and parity tests as well as each grid comparison by kernel reduction. The files are linked in three chains to bound concurrent build load.
- Tested relaxed step words and one-sided positivity conditions to isolate the wall inequalities. Proved confinement directly using two inverse motions, mirror symmetry and translation. Exploratory Python and Z3 outputs only guided the case splits.
- Tested bounds on the signed step function at the four changed indices. A tentative estimate charging independent inverse movements failed at contact. Proved the joint correction there, and controlled the remaining L and T motions. Reduced the two rising contributions to a single test. Proved that any increase in the rising contribution is by one, costs at least two in doubled L height in the favorable direction and cannot coincide with a drop in the down-diagonal. This proves B and R.
- Combined the four inequalities with the wall lemma. The resulting positive_path_inclusion theorem takes the two original rational parameters with their arithmetic hypotheses. It concludes inclusion for the positive triangle components. The geometric identification of the polygon, the door argument and proper closed-region inclusion remain open in Lean.
- Built the 112 modules in two independent clean work directories, first the common prefix and certificate chains, then their new dependents. Direct compilation and Lake both succeeded without warnings. Both verifier runs audited 561 theorem dependencies and reproduced all 42 external queries, 103096 small-square comparisons and 166124 reflection-sector checks. The formal proof uses none of these external checks as a hypothesis.
- The official status snapshot dated 18:19:29 UTC lists PC-4688 as free. Checked all issue states and the contributions index by problem number. No matching submission located. No public release.

## 27 December 2026, orbit construction

- Constructed a forward orbit for the physical arrows and proved it never holds still or immediately reverses. The proof cancels a hypothetical repetition back to the explicit origin arrows.
- Built a finite list containing every corner of every positively reachable triangle. If each orbit vertex is one such corner, then an earliest return exists, has period at least three and visits distinct vertices until that return. The corner hypothesis still needs proof.
- Extended both independent builds with OrbitClosure and rechecked the entire 568-statement audit, source hashes, generated certificates and independent regressions. No publication.
