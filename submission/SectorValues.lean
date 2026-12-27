import DiagonalTests

namespace Kite

theorem absent (a b m j k : Int) (ha : 0 < a) (hab : a < b)
    (hk : 0 ≤ k) (hj : j=k-2) (neg : j < 0) : diag a b m j k = 0 := by
  unfold diag
  dsimp only
  split
  · next e =>
      unfold firstTest at e
      unfold diagTest
      dsimp only
      split
      · next ht =>
          let r := m - cut a b m j
          have hA : floorWord a b r - floorWord a b (r-1) = 2 := by
            unfold r
            rcases ht with h | h | h
            · exact h.2.2.1
            · exact h.2.2.1
            · omega
          have n : floorWord a b r = floorWord a b m-j := by unfold r; omega
          have rise' := floor_rise a b ha hab
          have g := rise' m
          have L : Last (floorWord a b) (floorWord a b m) (r-1) := by
            unfold Last
            rw [show r-1+1=r by omega]
            omega
          have ge : r-1=m := last_unique _ rise' L ⟨Int.le_refl _, by omega⟩
          rw [ge,show r=m+1 by omega] at hA
          rw [show r=m+1 by omega] at n
          rcases ht with h | h | h
          · exact (h.2.2.2.2 hA).elim
          · omega
          · omega
      · rfl
  · rfl

def diagonal (a b m n k : Int) := diag a b m (2*baseline a b m n+k) k

def ungrouped (a b m n k : Int) : Int :=
  let j := 2*baseline a b m n+k
  if j < 0 then 0 else rawTest a b m (slot a b m j) j k

theorem diagonal_eq (a b m n k : Int) (ha : 0 < a) (hab : a < b)
    (hz : -1 ≤ baseline a b m n) (hk : 0 ≤ k) :
    ungrouped a b m n k = diagonal a b m n k := by
  unfold ungrouped diagonal
  dsimp only
  split
  · exact (absent _ _ _ _ _ ha hab hk (by omega) (by omega)).symm
  · exact exact_test _ _ _ _ _ ha hab

abbrev Heights := Int × Int × Int × Int

def testHeights (a b m n : Int) : Heights :=
  if baseline a b m n < -1 then (0,0,0,0) else
    let left := rawSum a b m (2*baseline a b m n+2).toNat
    let up := ungrouped a b m n 0 + ungrouped a b m n 1
    let down := ungrouped a b m n 2
    (2*left,2*(left-up),2*(left+down),2*(left-up+down))

def sectorPhi (a b m n : Int) : Int :=
  let h := squareH a b m n
  potential (S a b) m h (endIndex a b m h)

def sectors (a b m n : Int) : Heights :=
  if baseline a b m n < -1 then (0,0,0,0) else
    let L := sectorPhi a b m n
    let d := diagonal a b m n
    (L,L-2*(d 0+d 1),L+2*d 2,L-2*(d 0+d 1)+2*d 2)

theorem all_sectors (a b m n : Int) (ha : 0 < a) (hab : a < b) :
    testHeights a b m n = sectors a b m n := by
  unfold testHeights sectors
  split
  · rfl
  · have hz : -1 ≤ baseline a b m n := by omega
    have eq := diagonal_eq a b m n
    dsimp only [sectorPhi]
    rw [eq 0 ha hab hz (by omega),eq 1 ha hab hz (by omega),eq 2 ha hab hz (by omega)]
    have e := raw_left a b m n ha hab hz
    dsimp only at e
    simp only [Prod.mk.injEq]
    omega

theorem cutoff_event (a b m n k : Int) (hb : 0 < b) :
    let t := 2*m-2*n-floorWord a b m-k
    let h := cut a b m (2*baseline a b m n+k)
    h = m-backIndex a b t ∧
      (2*baseline a b m n+k = firstTest a b m h ↔ floorWord a b (m-h) = t) := by
  have := split_floor a b m hb
  dsimp only
  constructor
  · unfold cut baseline
    rw [show floorWord a b m-(2*(m*a/b+n)+k)=2*m-2*n-floorWord a b m-k by omega]
  · unfold firstTest baseline
    omega

end Kite
