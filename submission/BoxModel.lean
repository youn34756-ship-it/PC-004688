import InverseBounds

namespace Kite

def threshold (a b m n k : Int) := 2*m-2*n-floorWord a b m-k
def eventR (a b m n k : Int) := backIndex a b (threshold a b m n k)
def eventZ (a b m n k : Int) := endIndex a b m (m-eventR a b m n k)
def squareK (a b m n : Int) := eventZ a b m n 2 - m
def squareT (a b m n : Int) := squareR a b m n + eventZ a b m n 2 + 1

structure Admissible (a b D m n : Int) : Prop where
  above : -1 ≤ baseline a b m n
  height : 0 ≤ squareH a b m n ∧ squareH a b m n < 2*b
  width : 0 ≤ squareK a b m n ∧ squareK a b m n < b
  low : D-2*b ≤ squareT a b m n
  high : squareT a b m n < D

theorem origin_cell (a b D : Int) (ha : 0<a) (hb : a<b) (lo : 0<D) (hi : D<2*b) :
    Admissible a b D 0 0 ∧ squareH a b 0 0=1 ∧ squareK a b 0 0=0 ∧ squareT a b 0 0=0 := by
  have g := floor_rise a b ha hb
  have z : floorWord a b 0=0 := by simp [floorWord]
  have f : floorWord a b (-1)= -2 :=
    (residue_certificate a b (-1) (-2) (b-a) (by omega) (by omega) (by grind)).1
  have r : squareR a b 0 0= -1 := by
    apply last_unique _ g (back_last _ _ _ ha hb)
    unfold Last
    rw [show (-1:Int)+1=0 by omega]; omega
  have h : squareH a b 0 0=1 := by unfold squareH; omega
  have e : eventZ a b 0 0 2=0 := by
    change endIndex a b 0 (squareH a b 0 0)=0
    rw [h]
    apply last_unique _ g (back_last _ _ _ ha hb)
    have := g 0
    unfold Last
    rw [show (0:Int)-1= -1 by omega]; omega
  have u : squareK a b 0 0=0 := by unfold squareK; omega
  have t : squareT a b 0 0=0 := by unfold squareT; omega
  have y : baseline a b 0 0=0 := by simp [baseline]
  exact ⟨⟨by omega,by omega,by omega,by omega,by omega⟩,h,u,t⟩

theorem box_limits (a b D m n : Int) (ha : 0<a) (hb : a<b) (lo : 0<D) (hi : D<2*b)
    (h : Admissible a b D m n) :
    -2*b < m ∧ m < 2*b ∧ baseline a b m n < 2*b ∧ squareK a b m n ≤ squareH a b m n ∧
    (squareH a b m n=0 ↔ baseline a b m n= -1) ∧
    (squareH a b m n=0 → -b ≤ m ∧ m < b ∧ squareK a b m n=0) := by
  have g := h.height
  have u := h.width
  have v := h.above
  have l := h.low
  have r := h.high
  have w : squareK a b m n ≤ squareH a b m n :=
    (anchor_width a b m _ ha hb g.1).2
  have e := (square_cut a b m n (squareH a b m n) ha hb).mpr (Int.le_refl _)
  have d := square_cut a b m n 0 ha hb
  rw [firstTest,Int.sub_zero] at d
  unfold firstTest at e
  have dist := rise_distance _ (floor_rise a b ha hb) (m-squareH a b m n) m (by omega)
  have eq : squareT a b m n = 2*m-squareH a b m n+squareK a b m n+1 := by
    unfold squareH squareK squareT
    omega
  omega

theorem residue_balance (a b m h K : Int) (hb : 0<b) :
    let N := floorWord a b
    let x := remWord a b
    let G := N m+N (m-h+K)-N (m-h)-N (m+K)
    x (m-h)+x (m+K)-x m-x (m-h+K)=G*b ∧ -1 ≤ G ∧ G ≤ 1 := by
  let G := floorWord a b m+floorWord a b (m-h+K)-floorWord a b (m-h)-floorWord a b (m+K)
  have e : remWord a b (m-h)+remWord a b (m+K)-remWord a b m-remWord a b (m-h+K)=G*b := by
    unfold remWord G
    grind
  have := rem_range a b (m-h) hb
  have := rem_range a b (m+K) hb
  have := rem_range a b m hb
  have := rem_range a b (m-h+K) hb
  refine ⟨e,?_⟩
  change -1 ≤ G ∧ G ≤ 1
  by_cases v : G ≤ -2
  · have := Int.mul_le_mul_of_nonneg_right v (Int.le_of_lt hb)
    omega
  by_cases v : 2 ≤ G
  · have := Int.mul_le_mul_of_nonneg_right v (Int.le_of_lt hb)
    omega
  omega

theorem anchor_bits (a b m n : Int) (ha : 0<a) (hb : a<b) :
    let N := floorWord a b
    let r := squareR a b m n
    let z := eventZ a b m n 2
    let h := m-r
    let w := z-h
    let P := N r%2
    let F := threshold a b m n 2-N r
    let E := N r+2*h-N z
    let G := N m+N w-N r-N z
    (0 ≤ F ∧ F ≤ 1) ∧ (0 ≤ E ∧ E ≤ 1) ∧
    N m%2=(P+F)%2 ∧ N z%2=(P-E)%2 ∧ N w%2=(P-E-F+G)%2 ∧
    N (r+1)-N r > F ∧ N (z+1)-N z > E := by
  let N := floorWord a b
  let r := squareR a b m n
  let z := eventZ a b m n 2
  have step := floor_rise a b ha hb
  have u : Last N (threshold a b m n 2) r := back_last _ _ _ ha hb
  have v : Last N (N r+2*(m-r)) z := by
    unfold z eventZ endIndex
    rw [show m-(m-eventR a b m n 2)=eventR a b m n 2 by omega]
    exact back_last _ _ _ ha hb
  refine ⟨last_bit _ step _ _ u,last_bit _ step _ _ v,?_⟩
  unfold Last N threshold r z at *
  omega

end Kite
