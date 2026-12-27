import Axis

namespace Kite

def AxisCell (a b m n : Int) :=
  offset a b m n=0 ∨ (offset a b m n=1 ∧ Fbit a b m n=0 ∧
    floorWord a b (squareR a b m n)-floorWord a b (squareR a b m n-1)=2)

theorem axis_cell (a b m n : Int) (h : EvenSlope a b) (e : OnAxis a b m n) :
    AxisCell a b m n := by
  have := offset_east a b m n h
  unfold AxisCell OnAxis at * <;> omega

theorem on_zero (a b m n : Int) (h : EvenSlope a b) (e : offset a b m n=0) :
    OnAxis a b m n := by
  have := offset_east a b m n h
  unfold OnAxis;omega

theorem axis_origin (a b : Int) (h : EvenSlope a b) : OnAxis a b 0 0 := by
  have ha := h.ha
  have hb := h.hab
  have r := (origin_cell a b 1 ha hb (by omega) (by omega)).2.1
  unfold squareH at r
  have w : floorWord a b (-1)= -2 := (residue_certificate _ _ _ _ (b-a)
    (by omega) (by omega) (by grind)).1
  apply on_zero _ _ _ _ h
  unfold offset extent
  rw [show squareR a b 0 0= -1 by omega,w];rfl

theorem axis_next (a b m n : Int) (h : EvenSlope a b) (x : AxisCell a b m n) :
    (OnAxis a b m (n+1) ∧ offset a b m (n+1)=0 ∧ Fbit a b m (n+1)=0 ∧
      (m=0 → floorWord a b (squareR a b m (n+1)+1)=floorWord a b (squareR a b m (n+1))+1
        ∨ offset a b m n=1)) ∨
    (OnAxis a b (m+1) (n+1) ∧ offset a b m (n+1)= -1 ∧
      floorWord a b (squareR a b m (n+1)+1)=floorWord a b (squareR a b m (n+1))+2) := by
  let r := squareR a b m n
  let t := squareR a b m (n+1)
  let N := floorWord a b
  have d : 1≤r-t ∧ r-t≤2 := (up_ranges _ _ _ _ h.ha h.hab).1
  have old : 0≤Fbit a b m n ∧ Fbit a b m n≤1 := (wall_bits _ _ _ _ h.ha h.hab).1
  have new : 0≤Fbit a b m (n+1) ∧ Fbit a b m (n+1)≤1 :=
    (wall_bits _ _ _ _ h.ha h.hab).1
  have eq : Fbit a b m (n+1)=Fbit a b m n-2+N r-N t := by
    unfold Fbit threshold N r t;omega
  have eq2 : offset a b m (n+1)=offset a b m n+r-t-(N r-N t) := by
    unfold offset extent N r t;omega
  have xx : offset a b m n=0 ∨ (offset a b m n=1 ∧ Fbit a b m n=0 ∧ N r-N (r-1)=2) := x
  have riseT : 1≤N (t+1)-N t ∧ N (t+1)-N t≤2 := floor_rise a b h.ha h.hab t
  have info : (offset a b m (n+1)=0 ∧ Fbit a b m (n+1)=0 ∧
      (N (t+1)=N t+1 ∨ offset a b m n=1)) ∨
      (offset a b m (n+1)= -1 ∧ N (t+1)=N t+2) := by
    rcases show r=t+1 ∨ r=t+2 by omega with e|e
    · rw [show r-1=t by omega] at xx
      rw [←e] at riseT ⊢
      omega
    · have g : Fbit a b m n=0 ∧ N r-N (r-1)=1 := up_two _ _ _ _ h.ha h.hab (by
        change r-t=2;omega)
      rw [show r-1=t+1 by omega] at g xx
      omega
  rcases info with ⟨u,v,k⟩|⟨u,v⟩
  · exact .inl ⟨on_zero _ _ _ _ h u,u,v,fun _ => k⟩
  · have e := (offset_east a b (m+1) (n+1) h).1
    rw [Int.add_sub_cancel] at e
    exact .inr ⟨⟨by omega,by rw [Int.add_sub_cancel,u];omega⟩,u,v⟩

end Kite
