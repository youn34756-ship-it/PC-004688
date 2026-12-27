import Prefixes

namespace Kite

def endIndex (a b m h : Int) := backIndex a b (floorWord a b (m-h)+2*h)

def firstTest (a b m h : Int) := floorWord a b m - floorWord a b (m-h)

def changeAt (N : Int → Int) (m h z : Int) : Int :=
  if N (m-h)-N (m-h-1) = 2 ∨ N (z+1)-(N (m-h)+2*h) = 2 then
    if N (m-h)%2 = N (z-h)%2 then eps (N (m-h)) else 0
  else 0

def accumulated (a b m : Int) : Nat → Int
  | 0 => 0
  | k+1 => accumulated a b m k +
    changeAt (floorWord a b) m k (endIndex a b m k)

theorem block_change (a b m h : Int) (ha : 0 < a) (hab : a < b) :
    2*changeAt (floorWord a b) m h (endIndex a b m h) =
      potential (S a b) m (h+1) (endIndex a b m (h+1)) -
      potential (S a b) m h (endIndex a b m h) := by
  have step := floor_rise a b ha hab
  have l (i) : Last (floorWord a b) (floorWord a b (m-i)+2*i) (endIndex a b m i) :=
    back_last _ _ _ ha hab
  have e := nextBlock _ step (m-h) h _ (l h)
  have p := l (h+1)
  rw [show m-(h+1)=m-h-1 by omega] at p
  have law : prefixLaw (S a b) (floorWord a b) := prefix_law _
  unfold changeAt
  split
  · next hh =>
      rw [ite_eq_left hh] at e
      rw [last_unique _ step p e,advance _ _ law]
      split <;> omega
  · next hh =>
      rw [ite_eq_right hh] at e
      rw [last_unique _ step p e.1,skipped _ _ law _ _ _ e.2]
      omega

theorem total_change (a b m : Int) (ha : 0 < a) (hab : a < b) (k : Nat) :
    2*accumulated a b m k = potential (S a b) m k (endIndex a b m k) := by
  apply telescope (S a b) m (fun n => endIndex a b m n) (accumulated a b m) _ rfl _ k
  · have l := back_last a b (floorWord a b m) ha hab
    have e := floor_rise a b ha hab
    have hm := e m
    simp only [endIndex,Int.natCast_zero,Int.sub_zero,Int.mul_zero,Int.add_zero]
    exact last_unique _ e l ⟨Int.le_refl _,by omega⟩
  · intro h
    rw [accumulated,Int.natCast_succ]
    have := block_change a b m h ha hab
    omega

def baseline (a b m n : Int) := m*a/b+n
def squareR (a b m n : Int) := backIndex a b (2*m-2*n-floorWord a b m-2)
def squareH (a b m n : Int) := m - squareR a b m n

theorem split_floor (a b m : Int) (hb : 0 < b) : floorWord a b m = m*a/b+m := by
  unfold floorWord
  rw [Int.mul_add,Int.add_mul_ediv_right _ _ (by omega)]

theorem square_cut (a b m n i : Int) (ha : 0 < a) (hab : a < b) :
    firstTest a b m i ≥ 2*baseline a b m n+2 ↔ squareH a b m n ≤ i := by
  have eq := adjoint a b (m-i) (2*m-2*n-floorWord a b m-2) ha hab
  have em := split_floor a b m (by omega)
  unfold firstTest baseline squareH squareR
  omega

theorem square_nonneg (a b m n : Int) (ha : 0 < a) (hab : a < b)
    (hz : -1 ≤ baseline a b m n) : 0 ≤ squareH a b m n := by
  apply Classical.byContradiction
  intro h
  have r := (square_cut a b m n (-1) ha hab).mpr (by omega)
  unfold firstTest at r
  rw [show m- -1=m+1 by omega] at r
  have := floor_rise a b ha hab m
  omega

theorem square_total (a b m n : Int) (ha : 0 < a) (hab : a < b)
    (hz : -1 ≤ baseline a b m n) :
    let h := squareH a b m n
    2 * accumulated a b m h.toNat = potential (S a b) m h (endIndex a b m h) := by
  have e := total_change a b m ha hab (squareH a b m n).toNat
  rw [Int.toNat_of_nonneg (square_nonneg a b m n ha hab hz)] at e
  exact e

end Kite
