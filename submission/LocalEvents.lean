import PositiveBox

namespace Kite

def secondLevel (a b m n k : Int) :=
  let r := eventR a b m n k
  floorWord a b r+2*(m-r)

theorem event_back (a b m n k : Int) :
    eventZ a b m n k=backIndex a b (secondLevel a b m n k) := by
  unfold eventZ endIndex secondLevel
  rw [Int.sub_sub_self]

theorem neighbor_offsets (a b m n dx dy k : Int) (ha : 0<a) (hb : a<b) :
    let r := squareR a b m n
    let u := eventR a b (m+dx) (n+dy) k-r
    let v := eventZ a b (m+dx) (n+dy) k-eventZ a b m n 2
    let c := 2*dx-2*dy+2-k
    let L := min 0 (min (c-dx) (c-2*dx))
    let H := max 0 (max (c-dx) (c-2*dx))
    let t := 2*u-(floorWord a b (r+u)-floorWord a b r)
    (L ≤ u ∧ u ≤ H) ∧ (min 0 u ≤ t ∧ t ≤ max 0 u) ∧
    (min 0 (2*dx-t) ≤ v ∧ v ≤ max 0 (2*dx-t)) ∧
    (min 0 (2*dx-H) ≤ v ∧ v ≤ max 0 (2*dx-L)) ∧
    (L+min 0 (2*dx)-dx ≤ v+u-dx ∧ v+u-dx ≤ H+max 0 (2*dx)-dx) := by
  let r := squareR a b m n
  let u := eventR a b (m+dx) (n+dy) k-r
  let t := 2*u-(floorWord a b (r+u)-floorWord a b r)
  let v := eventZ a b (m+dx) (n+dy) k-eventZ a b m n 2
  let c := 2*dx-2*dy+2-k
  have gu : min 0 (min (c-dx) (c-2*dx)) ≤ u ∧ u ≤ max 0 (max (c-dx) (c-2*dx)) := by
    have e := local_rise _ (floor_rise a b ha hb) m dx
    have h := back_motion a b (threshold a b m n 2)
      (threshold a b (m+dx) (n+dy) k-threshold a b m n 2) ha hb
    rw [show threshold a b m n 2+(threshold a b (m+dx) (n+dy) k-threshold a b m n 2)
      = threshold a b (m+dx) (n+dy) k by omega] at h
    unfold u r c squareR eventR threshold at *
    omega
  have gt : min 0 u ≤ t ∧ t ≤ max 0 u := by
    have := local_rise _ (floor_rise a b ha hb) r u
    unfold t; omega
  have gv : min 0 (2*dx-t) ≤ v ∧ v ≤ max 0 (2*dx-t) := by
    have eq : secondLevel a b m n 2+(2*dx-t) = secondLevel a b (m+dx) (n+dy) k := by
      unfold t
      rw [show r+u=eventR a b (m+dx) (n+dy) k by unfold u; omega]
      unfold secondLevel u
      dsimp only
      rw [show eventR a b m n 2=r by rfl]
      omega
    have g := back_motion a b (secondLevel a b m n 2) (2*dx-t) ha hb
    rw [eq] at g
    unfold v
    rw [event_back,event_back]
    exact g
  have h := localStep u v dx t gt.1 gt.2 gv.1 gv.2
  refine ⟨gu,gt,gv,?_⟩
  change (min 0 (2*dx-max 0 (max (c-dx) (c-2*dx))) ≤ v ∧
    v ≤ max 0 (2*dx-min 0 (min (c-dx) (c-2*dx)))) ∧
    (min 0 (min (c-dx) (c-2*dx))+min 0 (2*dx)-dx ≤ v+u-dx ∧
    v+u-dx ≤ max 0 (max (c-dx) (c-2*dx))+max 0 (2*dx)-dx)
  omega

theorem exit_bounds (a b m n dx dy : Int) (ha : 0<a) (hb : a<b)
    (dir : (dx=1 ∧ dy=0) ∨ (dx= -1 ∧ dy=0) ∨ (dx=0 ∧ dy=1) ∨ (dx=0 ∧ dy= -1)) :
    let dt := squareT a b (m+dx) (n+dy)-squareT a b m n
    (-3 ≤ dt) ∧ dt ≤ 3 ∧ squareK a b (m+dx) (n+dy)-squareK a b m n ≤ 2 ∧
    squareH a b (m+dx) (n+dy)-squareH a b m n ≤ 2 := by
  obtain ⟨gu,gt,gv,_⟩ := neighbor_offsets a b m n dx dy 2 ha hb
  let u := eventR a b (m+dx) (n+dy) 2-squareR a b m n
  let v := eventZ a b (m+dx) (n+dy) 2-eventZ a b m n 2
  have h := exitRanges dx dy u v _ dir (by unfold u; omega) (by unfold u; omega)
    gt.1 gt.2 gv.1 gv.2
  rw [show u=squareR a b (m+dx) (n+dy)-squareR a b m n by rfl] at h
  unfold v at h
  dsimp only [squareT,squareK,squareH]
  omega

end Kite
