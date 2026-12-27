import VerticalMirror

namespace Kite

theorem double_shift (a b m : Int) (hb : 0<b) :
    floorWord a b (m-2*b)=floorWord a b m-2*(a+b) := by
  have h := floor_shift a b (m-2*b+b) hb
  rw [floor_shift a b (m-2*b) hb,show m-2*b+b+b=m by omega] at h
  omega

theorem above_height (a b m n : Int) (ha : 0<a) (hb : a<b)
    (l : squareH a b m n < 2*b) (g : 2*b ≤ squareH a b m (n+1)) :
    squareH a b m (n+1)=2*b := by
  have bounds := up_ranges a b m n ha hb
  have e := (up_delta a b m n).2.2
  by_cases h : squareH a b m (n+1)=2*b
  · exact h
  have ⟨f,r⟩ := up_two a b m n ha hb (by omega)
  have p := (wall_bits a b m n ha hb).2.2.1
  have q : squareR a b m n-1=m-2*b := by unfold squareH at *; omega
  rw [q,double_shift a b m (by omega)] at r
  omega

theorem after_even (a b m n k : Int) (ha : 0<a) (hb : a<b)
    (height : squareH a b m n=2*b) (hk : k=0 ∨ k=1) :
    diagonal a b m n k=0 := by
  have bp : 0<b := by omega
  let r := squareR a b m n
  let i := eventR a b m n k
  let N := floorWord a b
  have g : r=m-2*b := by unfold r; unfold squareH at height; omega
  have rn : N r=N m-2*(a+b) := by rw [g]; exact double_shift a b m bp
  have rp : N (r+1)=N (m+1)-2*(a+b) := by
    rw [g,show m-2*b+1=m+1-2*b by omega]; exact double_shift a b (m+1) bp
  have f : threshold a b m n k=N r+2-k := by
    have b0 := (wall_bits a b m n ha hb).1
    unfold Fbit threshold at b0
    change 0 ≤ 2*m-2*n-N m-2-N r ∧ 2*m-2*n-N m-2-N r ≤ 1 at b0
    change 2*m-2*n-N m-k=_
    omega
  rw [event_diag a b m n k bp]
  split
  · next hit =>
      have eq : N i=N r+2-k := hit.trans f
      dsimp only [diagTest]
      rw [Int.sub_sub_self]
      split
      · next u =>
          have step : N i-N (i-1)=2 := by
            rcases u with w|w|w
            · exact w.2.2.1
            · exact w.2.2.1
            · omega
          have last : Last N (N r) (i-1) := by
            unfold Last
            rw [Int.sub_add_cancel]; omega
          have riseN : rise N := floor_rise a b ha hb
          have := riseN r
          have y : i-1=r := last_unique _ riseN last ⟨by omega,by omega⟩
          rw [y,show i=r+1 by omega] at step
          rw [show i=r+1 by omega] at eq
          rcases u with w|w|w
          · have neg : N (m+1)-N m ≠ 2 := w.2.2.2.2
            omega
          · omega
          · omega
      · rfl
  · rfl

theorem vertical_height (a b m n : Int) (ha : 0<a) (hb : a<b) (ho : (a+b)%2=1)
    (l : squareH a b m n < 2*b) (g : 2*b ≤ squareH a b m (n+1)) :
    sectorPhi a b m (n+1) -
      2*(diagonal a b m (n+1) 0+diagonal a b m (n+1) 1)=0 := by
  have h := above_height a b m n ha hb l g
  rw [full_height _ _ _ _ (by omega) ho h,after_even _ _ _ _ 0 ha hb h (by omega),
      after_even _ _ _ _ 1 ha hb h (by omega)]
  omega

end Kite
