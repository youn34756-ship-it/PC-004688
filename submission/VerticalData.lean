import HorizontalWall

namespace Kite

def upU (a b m n : Int) := squareR a b m n-squareR a b m (n+1)
def upV (a b m n : Int) := Zidx a b m (n+1)-Zidx a b m n
def gapZ (a b m n : Int) :=
  floorWord a b (Zidx a b m n+1)-(floorWord a b (squareR a b m n)+2*squareH a b m n)

theorem up_ranges (a b m n : Int) (ha : 0<a) (hb : a<b) :
    (1 ≤ upU a b m n ∧ upU a b m n ≤ 2) ∧
    (0 ≤ upV a b m n ∧ upV a b m n ≤ upU a b m n) := by
  obtain ⟨g,_,v,_,k⟩ := neighbor_offsets a b m n 0 1 2 ha hb
  have f := r_test a b m (n+1) (squareR a b m n) ha hb
  have l := (wall_bits a b m n ha hb).1
  unfold Fbit threshold at l
  simp only [Int.add_zero,Int.mul_zero,Int.sub_zero,
    show eventR a b m (n+1) 2=squareR a b m (n+1) by rfl] at g k
  unfold upU upV Zidx
  have h := (neighbor_offsets a b m n 0 1 2 ha hb).2.2.2.1
  simp only [Int.add_zero,Int.mul_zero] at h
  omega

theorem up_delta (a b m n : Int) :
    let u := upU a b m n
    let v := upV a b m n
    squareT a b m (n+1)=squareT a b m n-u+v ∧
    squareK a b m (n+1)=squareK a b m n+v ∧
    squareH a b m (n+1)=squareH a b m n+u := by
  dsimp only [upU,upV,squareT,squareK,squareH,Zidx]
  omega

theorem up_two (a b m n : Int) (ha : 0<a) (hb : a<b)
    (hu : upU a b m n=2) :
    Fbit a b m n=0 ∧
    floorWord a b (squareR a b m n)-floorWord a b (squareR a b m n-1)=1 := by
  let r := squareR a b m n
  have g := r_test a b m (n+1) (r-1) ha hb
  have h := backward_rise a b r ha hb
  have f := (wall_bits a b m n ha hb).1
  unfold Fbit threshold at *
  unfold upU at hu
  unfold r at *
  omega

theorem up_bound (a b m n : Int) (ha : 0<a) (hb : a<b) (i : Int)
    (le : i ≤ upV a b m n) :
    floorWord a b (Zidx a b m n+i) -
      (floorWord a b (squareR a b m n)+2*squareH a b m n) ≤ upU a b m n := by
  have u := (up_ranges a b m n ha hb).1
  unfold upU at *
  unfold upV at le
  have g := (z_test a b m (n+1) (Zidx a b m n+i) ha hb).mp (by omega)
  have d := rise_distance _ (floor_rise a b ha hb) (squareR a b m (n+1))
    (squareR a b m n) (by omega)
  unfold squareH
  omega

theorem gap_bounds (a b m n : Int) (ha : 0<a) (hb : a<b) :
    1 ≤ gapZ a b m n ∧ gapZ a b m n+Ebit a b m n ≤ 2 := by
  have h := z_test a b m n (Zidx a b m n+1) ha hb
  have d := floor_rise a b ha hb (Zidx a b m n)
  have e := (wall_bits a b m n ha hb).2.2.2.2.1
  unfold gapZ squareH
  omega

end Kite
