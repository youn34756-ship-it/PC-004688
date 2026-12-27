import LocalWords

namespace Kite

def adjusted (A : Frame) (a b q s : Int) :=
  normal A (fun i => floorWord a b i+floorDelta b q (s*i))

theorem adjusted_window {a b p q s : Int} (adj : Adjacent a b p q s) (m n : Int)
    (hb : 20 ≤ b) (box : Admissible a b (mirrorIndex b q s) m n) :
    let A := frameAt a b m n
    SameWords (normal A (floorWord p q)) (adjusted A a b q s) := by
  let A := frameAt a b m n
  have h : 0 ≤ A.h ∧ A.h < 2*b := box.height
  have k : 0 ≤ A.z-A.m ∧ A.z-A.m < b := box.width
  have l : mirrorIndex b q s-2*b ≤ A.r+A.z+1 := box.low
  have u : A.r+A.z+1 < mirrorIndex b q s := box.high
  have t : A.m-A.h=A.r := by unfold Frame.h; omega
  have g (i d j : Int) (il : A.r ≤ i) (iu : i ≤ A.z) (jl : -6 ≤ j) (ju : j ≤ 6) :
      floorWord p q (i+j)-d=floorWord a b (i+j)+floorDelta b q (s*(i+j))-d := by
    have f := box_table adj A.m A.h (A.z-A.m) hb h k (by omega) (by omega)
      (i+j) (by omega) (by omega)
    have := f.1
    omega
  have w : A.w=A.z-A.h := rfl
  change SameWords (normal A _) (adjusted A _ _ _ _)
  constructor <;> intro j jl ju
  · exact g A.m A.offM j (by omega) (by omega) jl ju
  · exact g A.r A.offR j (by omega) (by omega) jl ju
  · exact g A.z A.offZ j (by omega) (by omega) jl ju
  · exact g A.w A.offW j (by omega) (by omega) jl ju

theorem corrected_base {a b p q s : Int} (adj : Adjacent a b p q s) (m n : Int)
    (hb : 20 ≤ b) (box : Admissible a b (mirrorIndex b q s) m n) :
    let A := frameAt a b m n
    potential (S p q) A.m A.h A.z=
      sectorPhi a b m n+2*potential (correction b q s) A.m A.h A.z := by
  let A := frameAt a b m n
  have h : 0 ≤ A.h ∧ A.h < 2*b := box.height
  have k : 0 ≤ A.z-A.m ∧ A.z-A.m < b := box.width
  have l : mirrorIndex b q s-2*b ≤ A.r+A.z+1 := box.low
  have u : A.r+A.z+1 < mirrorIndex b q s := box.high
  have t : A.m-A.h=A.r := by unfold Frame.h; omega
  have g := fixed_anchors adj A.m _ _ hb h k (by omega) (by omega)
  rw [show A.m+(A.z-A.m)=A.z by omega] at g
  change potential (S p q) A.m A.h A.z = potential (S a b) A.m A.h A.z+
    2*potential (correction b q s) A.m A.h A.z
  omega

theorem comparison_input {a b p q s : Int} (adj : Adjacent a b p q s) (m n : Int)
    (hb : 20 ≤ b) (box : Admissible a b (mirrorIndex b q s) m n)
    (pos : lit (physicalHeights a b m n)) :
    let A := frameAt a b m n
    let B := normal A (floorWord a b)
    let C := adjusted A a b q s
    let base := sectorPhi a b m n
    let delta := 2*potential (correction b q s) A.m A.h A.z
    ∃ old new : Offsets, InWindow old ∧ InWindow new ∧
      Certified B A.P A.F 0 0 old ∧ Certified C A.P A.F 0 0 new ∧
      physicalHeights a b m n=addBase base (relativeValues B A.P A.F 0 0 old) ∧
      physicalHeights p q m n=addBase (base+delta) (relativeValues C A.P A.F 0 0 new) := by
  let A := frameAt a b m n
  have e : Coherent A := frame_coherent _ _ _ _
  let old := offsetsAt A a b 0 0
  let new := offsetsAt A p q 0 0
  have h := slopes adj
  rw [physical_sectors _ _ h.1] at pos
  have z := (box_base adj m n box pos).1
  have io : InWindow old := child_inside a b a b m n adj.ha adj.hab adj.ha adj.hab
    box.above (by intro i _ _; omega)
  have inew : InWindow new := child_inside a b p q m n adj.ha adj.hab adj.hp adj.hpq
    box.above (box_words adj m n hb box)
  have co := offsets_correct A e a b 0 0 adj.ha adj.hab
  have cn := offsets_correct A e p q 0 0 adj.hp adj.hpq
  have eq := adjusted_window adj m n hb box
  refine ⟨old,new,io,inew,co,(certificate_window _ _ eq new inew _ _).mp cn,?_,?_⟩
  · have y := cell_formula A e a b 0 0 h.1 old co
      (by rw [Int.add_zero,Int.add_zero]; exact box.above)
    rw [Int.add_zero,Int.add_zero] at y
    exact y
  · have y := cell_formula A e p q 0 0 h.2 new cn
      (by rw [Int.add_zero,Int.add_zero]; exact z)
    have g : potential (S p q) A.m A.h A.z=sectorPhi a b m n+
        2*potential (correction b q s) A.m A.h A.z := corrected_base adj m n hb box
    rw [Int.add_zero,Int.add_zero,g,cell_window _ _ eq new inew] at y
    exact y

end Kite
