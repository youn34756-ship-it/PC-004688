import AxisLeft

namespace Kite

theorem axis_top (a b m n : Int) (h : EvenSlope a b) (lo : 0≤m) (hn : 0≤n)
    (high : squareH a b m n<2*b) (cell : AxisCell a b m n) :
    sectorPhi a b m n=tone a m ∧ diagonal a b m n 2=0 := by
  have hh := h.ha
  have hb := h.hab
  have g : (Zidx a b m n= -squareR a b m n-1 ∧ squareR a b m n= -b ∧ m=a-1 ∧
      offset a b m n=0 ∨ gapZ a b m n=1) ∧ sectorPhi a b m n=tone a m := by
    rcases cell with u|⟨u,e,f⟩
    · obtain ⟨z,k,l⟩ := axis_z0 _ _ _ _ h lo hn high u
      exact ⟨by grind only,l⟩
    · have := axis_z1 _ _ _ _ h lo hn high u e f;grind only
  refine ⟨g.2,?_⟩
  by_cases k : diagonal a b m n 2=0
  · exact k
  obtain ⟨_,j,c,w⟩ := (diag_hit a b m n (by omega)).2.mp k
  rcases g.1 with ⟨z,r,u,d⟩|e
  · rw [z,show -squareR a b m n-1-(m-squareR a b m n)= -(m+1) by omega,
      anti_floor _ _ _ h (by omega) (by omega)] at w
    unfold offset extent at d
    omega
  · unfold levelAt at j
    unfold gapZ squareH at e;omega

theorem axis_flat (a b m n : Int) (h : EvenSlope a b) (lo : 0≤m) (hn : 0<n)
    (high : squareH a b m n<2*b) (d : offset a b m n=0) (f : Fbit a b m n=0) :
    upDiag a b m n=0 := by
  by_cases k : upDiag a b m n=0
  · exact k
  have g := (up_value _ _ m n h.ha h.hab).2.mp k
  have z := (axis_z0 a b m n h lo (by omega) high d).1
  obtain ⟨_,u,v,_⟩ := axis_limits a b m n h lo (by omega) high (by omega)
  have w := g.option.1
  rw [z,show -squareR a b m n-1-(m-squareR a b m n)+1= -m by omega] at w
  unfold Fbit at f
  unfold offset extent at d
  by_cases pos : 0<m
  · rw [anti_floor _ _ _ h pos v] at w;omega
  have j := g.step
  have := (extent_band a b (squareR a b m n+1) h).1
  unfold extent at this
  have l : squareR a b m n= -1 := by omega
  unfold threshold at f
  rw [show floorWord a b m=0 by rw [show m=0 by omega];simp [floorWord]] at f
  omega

theorem axis_read (a b m n : Int) (h : EvenSlope a b) (lo : 0≤m) (hn : 0≤n)
    (high : squareH a b m n<2*b) (cell : AxisCell a b m n) :
    rayHeight a b ⟨m,n,.left⟩=tone a m ∧ rayHeight a b ⟨m,n,.top⟩=tone a m ∧
      (0<n → offset a b m n=0 → Fbit a b m n=0 →
        rayHeight a b ⟨m,n,.bottom⟩=tone a m ∧ rayHeight a b ⟨m,n,.right⟩=tone a m) := by
  have z := axis_base _ _ _ _ h lo hn
  have k := axis_top a b m n h lo hn high cell
  simp only [rayHeight,physical_sectors a b h,sectors,ite_eq_right (show ¬baseline a b m n< -1 by omega),
    Side.value]
  refine ⟨k.1,by omega,?_⟩
  intro p d f
  have := axis_flat _ _ _ _ h lo p high d f
  unfold upDiag at this;omega

end Kite
