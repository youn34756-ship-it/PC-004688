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
