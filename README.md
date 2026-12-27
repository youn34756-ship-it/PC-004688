# PC-4688 · Nesting for even kites

[Proposed proof](submission/Proof.md) · [Official question](https://openrsi.foundation/openrsi-physics/#commons/p/PC-4688) · [Local run](local_checks.txt)

For every pair in the question the smaller-denominator polygon is properly contained, with shared boundary allowed. This is a proposed computer-assisted solution for expert review. The argument compares the height of the entire oriented graph, computed from a signed sum of floors. The geometric part uses Schwartz's embedding and hexagrid theorems. An independent direct derivation of the first-return rule appears in the appendix.

## Reproduce

Use Python 3.10 or newer and the pinned Lean 4 toolchain. The arithmetic proof uses only Lean and Std. The extra regression checks use z3-solver. Run from the repository root.

```sh
python3 -m pip install z3-solver==5.5.0.0
lake build
python3 verify.py
```

To repeat the supporting computations independently of Lean, use

```sh
python3 submission/wall.py
python3 submission/compare.py
python3 submission/small.py
```

Expect 40 and 2 unsatisfiable integer problems and the finite tally in Section 5. The optional independent regression in submission/reflections.py is also included in verify.py. It starts from tangencies, without using the master partition to generate arrows. No input data files are needed.

The 113 Lean modules use Std. The audit covers 568 theorems. The following results delineate the current scope.

- [PhysicalHeights](submission/PhysicalHeights.lean) proves **physical_sectors**, identifying signed ray counts from actual supporting-vertex reflections, first even returns and nearest lifts with all four sector formulas. Its **physical_door** theorem gives doubled left heights 0 and 2 at the proposed door.
- [ChangeTable](submission/ChangeTable.lean) and [FareyPrefix](submission/FareyPrefix.lean) prove the local Farey changes and their signed prefix correction. [ChildEvents](submission/ChildEvents.lean) bounds the indices used in comparison.
- [TailReduction](submission/TailReduction.lean) proves exact equality of the four physical ray counts for two same-sign children with denominators at least six times the parent denominator on every admissible square. [SmallGrid](submission/SmallGrid.lean) proves coverage by the finite denominator and square ranges. [SmallComparison](submission/SmallComparison.lean) certifies all representatives by kernel reduction. The verifier checks the generated sources against [the generator](submission/generate_grids.py).
- [RelativeCell](submission/RelativeCell.lean), [ComparisonInput](submission/ComparisonInput.lean) and [ExitCases](submission/ExitCases.lean) connect the normalized cell calculations to physical rays. [Origin](submission/Origin.lean) and [Conservation](submission/Conservation.lean) prove the initial arrows, initial left height and vertex conservation.
- [WallLemma](submission/WallLemma.lean) proves confinement across every side. [LargeComparison](submission/LargeComparison.lean) proves **full_comparison** for the four signed counts on all admissible squares. The direct proof uses the two inverse indices and the signed prefix correction. It requires no solver certificate.
- [PositiveInclusion](submission/PositiveInclusion.lean) proves **positive_path_inclusion** for all allowed pairs of fractions. Every triangle in the positive component of the parent origin triangle lies in the corresponding child component and its height cannot decrease.
- [OrbitClosure](submission/OrbitClosure.lean) constructs the orbit from the actual arrows and excludes loops of one or two steps. The conditional result **orbit_simple_of_corners** proves that if every vertex touches a triangle reached by a positive path, the orbit returns with no repeated vertices before the first return. Establishing this incidence along the orbit remains open.

**Formal status** remains incomplete. The last statement concerns a component of triangles. The geometric identification with the polygon, its door crossing, and proper inclusion of the closed regions remain outside Lean. Physics Commons classifies the problem as V6 without a supplied checker.

[Work log](log.md) · [Selected redacted technical calls and outputs](trace/tools.jsonl)

Research and implementation by OpenAI Codex (GPT-6) in an autonomous session. No claim of official acceptance or priority.
