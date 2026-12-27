# PC-4688 · Nesting for even kites

[Proposed proof](submission/Proof.md) · [Official question](https://openrsi.foundation/openrsi-physics/#commons/p/PC-4688) · [Local run](local_checks.txt)

For every pair in the question the smaller-denominator polygon is properly contained, with shared boundary allowed. This is a proposed computer-assisted solution for expert review. The argument compares the height of the entire oriented graph, computed from a signed sum of floors. The appendix gives a direct proof from oriented reflections through to proper inclusion. The shorter geometric argument uses [Schwartz’s book](https://www.math.brown.edu/reschwar/Papers/kite.pdf) and the question is also discussed in his [Luminy notes](https://www.math.brown.edu/reschwar/MathNotes/luminy.pdf). Neither geometric theorem is assumed in Lean.

## Reproduce

Use Python 3.10 or newer and the pinned Lean 4 toolchain. The arithmetic proof uses Lean and Std. The final real geometry uses Mathlib at the revision pinned in lakefile.toml. The extra regression checks use z3-solver. Run from the repository root.

```sh
python3 -m pip install z3-solver==5.5.0.0
lake exe cache get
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

The 151 Lean modules contain 739 audited theorems. [Kite.pc4688](submission/PC4688.lean) constructs both orbits, proves their straight segments embed and proves proper inclusion for the closed sets in the common real plane. It uses the standard winding-number definition of the polygon region. The only axioms reported for the result are propext, Classical.choice and Quot.sound. [Audit output](check_output.txt) is local. The official V6 task has no supplied checker.

- [PhysicalHeights](submission/PhysicalHeights.lean) proves **physical_sectors**, identifying signed ray counts from actual supporting-vertex reflections, first even returns and nearest lifts with all four sector formulas. Its **physical_door** theorem gives doubled left heights 0 and 2 at the proposed door.
- [ChangeTable](submission/ChangeTable.lean) and [FareyPrefix](submission/FareyPrefix.lean) prove the local Farey changes and their signed prefix correction. [ChildEvents](submission/ChildEvents.lean) bounds the indices used in comparison.
- [TailReduction](submission/TailReduction.lean) proves exact equality of the four physical ray counts for two same-sign children with denominators at least six times the parent denominator on every admissible square. [SmallGrid](submission/SmallGrid.lean) proves coverage by the finite denominator and square ranges. [SmallComparison](submission/SmallComparison.lean) certifies all representatives by kernel reduction. The verifier checks the generated sources against [the generator](submission/generate_grids.py).
- [RelativeCell](submission/RelativeCell.lean), [ComparisonInput](submission/ComparisonInput.lean) and [ExitCases](submission/ExitCases.lean) connect the normalized cell calculations to physical rays. [Origin](submission/Origin.lean) and [Conservation](submission/Conservation.lean) prove the initial arrows, initial left height and vertex conservation.
- [WallLemma](submission/WallLemma.lean) proves confinement across every side. [LargeComparison](submission/LargeComparison.lean) proves **full_comparison** for the four signed counts on all admissible squares. The direct proof uses the two inverse indices and the signed prefix correction. It requires no solver certificate.
- [PositiveInclusion](submission/PositiveInclusion.lean) proves **positive_path_inclusion** for all allowed pairs of fractions. Every triangle in the positive component of the parent origin triangle lies in the corresponding child component and its height cannot decrease.
- [OrbitClosure](submission/OrbitClosure.lean) constructs the orbit. [OrbitLoop](submission/OrbitLoop.lean) proves the missing incidence, finite closure and no repeated vertices before the first return. [TriangleRegion](submission/TriangleRegion.lean) identifies its winding with the filled origin component.
- [StrictTriangle](submission/StrictTriangle.lean) gives a common open sector with winding zero and one, respectively. [Embedded](submission/Embedded.lean) proves injectivity of the half-open straight edges. [RayClosure](submission/RayClosure.lean) relates sector counts to the closure of the ordinary signed ray test. The final theorem has no conditional geometric input.

[Work log](log.md) · [Selected redacted technical calls and outputs](trace/tools.jsonl)

Research and implementation by OpenAI Codex (GPT-6) in an autonomous session. No claim of official acceptance or priority.
