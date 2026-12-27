import ComparisonInput

namespace Kite

def Neighbor (dx dy : Int) :=
  (dx=1 ∧ dy=0) ∨ (dx= -1 ∧ dy=0) ∨ (dx=0 ∧ dy=1) ∨ (dx=0 ∧ dy= -1)

def ExitCase (a b D m n dx dy : Int) :=
  let t := squareT a b m n
  let z := eventZ a b m n 2
  let r := squareR a b m n
  let w := z-squareH a b m n
  let H := sectorPhi a b m n
  let T := squareT a b (m+dx) (n+dy)
  let K := squareK a b (m+dx) (n+dy)
  let h := squareH a b (m+dx) (n+dy)
  (∃ d : Int, ((T ≥ D ∧ t=D+d ∧ -3 ≤ d ∧ d ≤ -1) ∨
               (T < D-2*b ∧ t=D-2*b+d ∧ 0 ≤ d ∧ d ≤ 2)) ∧
      H= -shiftS a b z (-d)-shiftS a b m (-d)) ∨
  (∃ d : Int, K ≥ b ∧ squareK a b m n=b-d ∧ 1 ≤ d ∧ d ≤ 2 ∧
      H= -shiftS a b m (-d)+shiftS a b r (-d)) ∨
  (∃ d : Int, h ≥ 2*b ∧ squareH a b m n=2*b-d ∧ 1 ≤ d ∧ d ≤ 2 ∧
      H=shiftS a b r (-d)+shiftS a b w (-d))

theorem exit_cases {a b p q s : Int} (adj : Adjacent a b p q s) (m n dx dy : Int)
    (dir : Neighbor dx dy) (box : Admissible a b (mirrorIndex b q s) m n)
    (pos : lit (physicalHeights a b (m+dx) (n+dy)))
    (out : ¬ Admissible a b (mirrorIndex b q s) (m+dx) (n+dy)) :
    ExitCase a b (mirrorIndex b q s) m n dx dy := by
  let D := mirrorIndex b q s
  have ha := adj.ha
  have hb := adj.hab
  have bp : 0 < b := by omega
  rw [physical_sectors _ _ (slopes adj).1] at pos
  have hz := above_of_lit _ _ _ _ pos
  have nn := square_nonneg _ _ _ _ ha hb hz
  have kw : 0 ≤ squareK a b (m+dx) (n+dy) := (anchor_width _ _ _ _ ha hb nn).1
  have g := exit_bounds a b m n dx dy ha hb dir
  dsimp only at g
  obtain ⟨_,u,v,l,h⟩ := box
  by_cases high : D ≤ squareT a b (m+dx) (n+dy)
  · let d := squareT a b m n-D
    refine .inl ⟨d,.inl ⟨high,?_⟩,(wall_mirror adj m n D d (.inl rfl) (by unfold d; omega)).1⟩
    unfold d D at *
    omega
  by_cases low : squareT a b (m+dx) (n+dy)<D-2*b
  · let d := squareT a b m n-(D-2*b)
    refine .inl ⟨d,.inr ⟨low,?_⟩,(wall_mirror adj m n (D-2*b) d (.inr rfl) (by unfold d; omega)).1⟩
    unfold d D at *
    omega
  by_cases wide : b ≤ squareK a b (m+dx) (n+dy)
  · let d := b-squareK a b m n
    have e : squareK a b m n=b-d := by unfold d; omega
    exact .inr (.inl ⟨d,wide,e,by omega,by omega,(wall_translate a b m n d bp adj.oddU).1 e⟩)
  have tall : 2*b ≤ squareH a b (m+dx) (n+dy) := by
    by_cases t : squareH a b (m+dx) (n+dy)<2*b
    · unfold D at *
      exact (out ⟨hz,⟨nn,t⟩,⟨kw,by omega⟩,by omega,by omega⟩).elim
    omega
  let d := 2*b-squareH a b m n
  have e : squareH a b m n=2*b-d := by unfold d; omega
  exact .inr (.inr ⟨d,tall,e,by omega,by omega,(wall_translate a b m n d bp adj.oddU).2 e⟩)

theorem wall_input (a b : Int) (slope : EvenSlope a b) (m n dx dy : Int)
    (hz : -1 ≤ baseline a b (m+dx) (n+dy)) :
    let A := frameAt a b m n
    let B := normal A (floorWord a b)
    let o := offsetsAt A a b dx dy
    Certified B A.P A.F dx dy o ∧
    physicalHeights a b (m+dx) (n+dy) =
      addBase (sectorPhi a b m n) (relativeValues B A.P A.F dx dy o) ∧
    squareH a b (m+dx) (n+dy)=squareH a b m n+dx-o.U 2 ∧
    squareK a b (m+dx) (n+dy)=squareK a b m n+o.V 2-dx ∧
    squareT a b (m+dx) (n+dy)=squareT a b m n+o.U 2+o.V 2 := by
  let A := frameAt a b m n
  have e : Coherent A := frame_coherent _ _ _ _
  have cert := offsets_correct A e a b dx dy slope.ha slope.hab
  exact ⟨cert,cell_formula A e a b dx dy slope _ cert hz,
    coordinates_formula A e a b dx dy slope.ha slope.hab _ cert⟩

end Kite
