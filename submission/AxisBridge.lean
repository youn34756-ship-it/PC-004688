import AxisView

namespace Kite

theorem bridge_z (a b m n : Int) (h : EvenSlope a b) (lo : 0≤m) (hn : 0≤n)
    (high : squareH a b m n<2*b) (d : offset a b m n= -1)
    (step : floorWord a b (squareR a b m n+1)=floorWord a b (squareR a b m n)+2)
    (skip : m+1≠a) :
    let r := squareR a b m n
    Zidx a b m n= -r-2 ∧ gapZ a b m n=1 ∧
      sectorPhi a b m n=tone a (m+1)+eps (floorWord a b r)-eps (floorWord a b (m+1)) := by
  let r := squareR a b m n
  have c : m+1=extent a b r := by unfold offset at d;unfold r;omega
  obtain ⟨l,u,v,w⟩ := axis_limits _ _ _ _ h lo hn high (by omega)
  change -2*b<r at l
  change r<0 at u
  change floorWord a b (r+1)=floorWord a b r+2 at step
  have e := (extent_band a b r h).2.2 (by omega)
  have f : r+1≠ -b := by
    intro k
    have eq : r= -b-1 := by omega
    unfold extent at c
    rw [eq,(parent_end a b h.ha h.hab).1.prev] at c
    omega
  have ref := axis_reflect a b (r+1) h (by omega) (by omega)
  rw [ite_eq_right f,show -(r+1)= -r-1 by omega] at ref
  have t : levelAt a b m r= -floorWord a b r-4 := by unfold levelAt;unfold extent at c;omega
  have z : Zidx a b m n= -r-2 := by
    apply last_unique _ (floor_rise _ _ h.ha h.hab) (second_last a b m n h.ha h.hab)
    change Last (floorWord a b) (levelAt a b m r) (-r-2)
    have := backward_rise a b (-r-1) h.ha h.hab
    rw [show -r-1-1= -r-2 by omega] at this
    unfold Last;rw [show -r-2+1= -r-1 by omega];omega
  refine ⟨z,?_,?_⟩
  · change floorWord a b (Zidx a b m n+1)-levelAt a b m r=1
    rw [z,show -r-2+1= -r-1 by omega];omega
  · change potential (S a b) m (m-r) (Zidx a b m n)=tone a (m+1)+eps (floorWord a b r)-_
    have q := axis_total a b m r h lo v (by omega) u
    rw [←c] at q
    have l1 : S a b (-r-1)-S a b (-r-1-1)=eps (floorWord a b (-r-1)) := prefix_law _ _
    have l2 : S a b (-(m+1))-S a b (-(m+1)-1)=eps (floorWord a b (-(m+1))) := prefix_law _ _
    have x := anti_floor a b (m+1) h (by omega) (by omega)
    have u1 := eps_opposite (floorWord a b (-r-1)) (floorWord a b r) (by omega)
    have u2 := eps_opposite (floorWord a b (-(m+1))) (floorWord a b (m+1)) (by omega)
    rw [z]
    unfold potential at q ⊢
    rw [show -r-1-(m-r)= -(m+1) by omega] at q
    rw [show -r-2-(m-r)= -(m+1)-1 by omega,show -r-2= -r-1-1 by omega]
    omega

theorem bridge_up (a b m n : Int) (h : EvenSlope a b) (lo : 0≤m) (hn : 0≤n)
    (high : squareH a b m n<2*b) (d : offset a b m n= -1)
    (step : floorWord a b (squareR a b m n+1)=floorWord a b (squareR a b m n)+2)
    (skip : m+1≠a) :
    2*upDiag a b m n=eps (floorWord a b (squareR a b m n))-eps (floorWord a b (m+1)) := by
  obtain ⟨z,j,_⟩ := bridge_z _ _ _ _ h lo hn high d step skip
  obtain ⟨u,v⟩ := up_value _ _ m n h.ha h.hab
  have l := (axis_limits a b m n h lo hn high (by omega)).2.2.2 (by omega)
  have w := anti_floor a b (m+1) h (by omega) l
  have c := floor_rise a b h.ha h.hab m
  obtain ⟨f,_,par,_⟩ := wall_bits a b m n h.ha h.hab
  have eq : upDiag a b m n≠0 ↔ floorWord a b (m+1)-floorWord a b m=1+Fbit a b m n := by
    rw [v]
    unfold offset extent at d
    unfold gapZ squareH at j
    unfold Fbit at *
    constructor
    · intro hit
      have := hit.option.1
      rw [z,show -squareR a b m n-2-(m-squareR a b m n)+1= -(m+1) by omega] at this
      omega
    · intro k
      refine ⟨step,by unfold levelAt;omega,?_⟩
      dsimp only
      rw [z,show -squareR a b m n-2-(m-squareR a b m n)+1= -(m+1) by omega]
      omega
  by_cases g : upDiag a b m n≠0
  · have := eq.mp g
    have := eps_opposite (floorWord a b (squareR a b m n)) (floorWord a b (m+1)) (by omega)
    omega
  · have := mt eq.mpr g
    rw [eps_equal (floorWord a b (squareR a b m n)) (floorWord a b (m+1)) (by omega)]
    omega

theorem bridge_read (a b m n : Int) (h : EvenSlope a b) (lo : 0≤m) (hn : 0≤n)
    (high : squareH a b m n<2*b) (d : offset a b m n= -1)
    (step : floorWord a b (squareR a b m n+1)=floorWord a b (squareR a b m n)+2)
    (skip : m+1≠a) :
    rayHeight a b ⟨m,n,.bottom⟩=tone a (m+1) ∧ rayHeight a b ⟨m,n,.right⟩=tone a (m+1) := by
  have z := axis_base _ _ _ _ h lo hn
  have ⟨_,j,k⟩ := bridge_z _ _ _ _ h lo hn high d step skip
  have e := bridge_up _ _ _ _ h lo hn high d step skip
  have g : diagonal a b m n 2=0 := by
    have hr := h.ha
    have hb := h.hab
    by_cases y : diagonal a b m n 2=0
    · exact y
    have := ((diag_hit a b m n (by omega)).2.mp y).gap
    unfold levelAt at this;unfold gapZ squareH at j;omega
  simp only [rayHeight,physical_sectors a b h,sectors,ite_eq_right (show ¬baseline a b m n< -1 by omega),
    Side.value]
  unfold upDiag at e;omega

end Kite
