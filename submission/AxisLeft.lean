import AxisSigns

namespace Kite

theorem axis_z0 (a b m n : Int) (h : EvenSlope a b) (lo : 0≤m) (hn : 0≤n)
    (high : squareH a b m n<2*b) (d : offset a b m n=0) :
    let r := squareR a b m n
    Zidx a b m n= -r-1 ∧ (gapZ a b m n=1 ∨ (r= -b ∧ m=a-1)) ∧
    sectorPhi a b m n=tone a m := by
  let r := squareR a b m n
  have c : m=extent a b r := by unfold offset at d;unfold r;omega
  obtain ⟨l,u,v,_⟩ := axis_limits _ _ _ _ h lo hn high (by omega)
  have ref := axis_reflect a b r h l u
  have t : levelAt a b m r= -floorWord a b r-2 := by unfold levelAt;unfold extent at c;omega
  have j : floorWord a b (-r-1)≤levelAt a b m r ∧ levelAt a b m r<floorWord a b (-r) := by
    have := backward_rise a b (-r) h.ha h.hab
    split at ref
    · next e =>
        rw [e,Int.neg_neg] at ref ⊢
        rw [e] at t
        have ha := h.ha
        have hb := h.hab
        have g : floorWord a b (b-1)=a+b-2 :=
          (residue_certificate _ _ _ _ (b-a) (by omega) (by omega) (by grind)).1
        have := (parent_end a b ha hb).2
        omega
    · omega
  have z : Zidx a b m n= -r-1 := by
    apply last_unique _ (floor_rise _ _ h.ha h.hab) (second_last a b m n h.ha h.hab)
    unfold Last
    rw [Int.sub_add_cancel];exact j
  refine ⟨z,?_,?_⟩
  · change floorWord a b (Zidx a b m n+1)-levelAt a b m r=1 ∨ (r= -b ∧ m=a-1)
    rw [z,Int.sub_add_cancel]
    split at ref
    · next e =>
        have w := (parent_end a b h.ha h.hab).1.neg
        unfold extent at c;rw [e] at c;omega
    · omega
  · change potential (S a b) m (m-r) (Zidx a b m n)=_
    rw [z,axis_total _ _ _ _ h lo v (by change -2*b<r at l;omega) u,←c]

theorem axis_z1 (a b m n : Int) (h : EvenSlope a b) (lo : 0≤m) (hn : 0≤n)
    (high : squareH a b m n<2*b) (d : offset a b m n=1)
    (f : Fbit a b m n=0)
    (step : floorWord a b (squareR a b m n)-floorWord a b (squareR a b m n-1)=2) :
    gapZ a b m n=1 ∧ sectorPhi a b m n=tone a m ∧ 0<m := by
  let r := squareR a b m n
  have c : m=extent a b r+1 := by unfold offset at d;unfold r;omega
  obtain ⟨l,u,v,_⟩ := axis_limits _ _ _ _ h lo hn high (by omega)
  change -2*b<r at l
  change r<0 at u
  have pos : 0<m := by have := extent_band a b r h;omega
  have ref := axis_reflect a b r h l u
  have j : -2*b<r-1 := by change m-r<2*b at high;omega
  have pre := axis_reflect a b (r-1) h j (by omega)
  rw [show -(r-1)= -r+1 by omega] at pre
  change floorWord a b r-floorWord a b (r-1)=2 at step
  have prev : r-1≠ -b := by
    intro e
    have ha := h.ha
    have hb := h.hab
    have w := (parent_end a b ha hb).1.neg
    have k : floorWord a b (-b+1)= -(a+b)+1 :=
      (residue_certificate _ _ _ _ a (by omega) (by omega) (by grind)).1
    rw [e,show r= -b+1 by omega] at step
    omega
  rw [ite_eq_right prev] at pre
  have t : levelAt a b m r= -floorWord a b r := by unfold levelAt;unfold extent at c;omega
  have z : Zidx a b m n= -r := by
    apply last_unique _ (floor_rise _ _ h.ha h.hab) (second_last a b m n h.ha h.hab)
    change Last (floorWord a b) (levelAt a b m r) (-r)
    unfold Last;split at ref <;> omega
  refine ⟨?_,?_,pos⟩
  · change floorWord a b (Zidx a b m n+1)-levelAt a b m r=1
    rw [z];omega
  · change potential (S a b) m (m-r) (Zidx a b m n)=_
    have q := axis_total a b m r h lo v (by omega) u
    have l1 : S a b (-r)-S a b (-r-1)=eps (floorWord a b (-r)) := prefix_law _ _
    have l2 : S a b (-m)-S a b (-m-1)=eps (floorWord a b (-m)) := prefix_law _ _
    have x := anti_floor a b m h pos v
    have e : (floorWord a b m-floorWord a b r)%2=0 := by
      have k := (wall_bits a b m n h.ha h.hab).2.2.1
      rw [f] at k;exact k
    have b0 := (extent_band a b r h).2.1
    have b1 := (extent_band a b (r-1) h).2.1
    have ce : extent a b (r-1)=m := by unfold extent at c ⊢;omega
    rw [z]
    unfold potential tone at q ⊢
    rw [show -r-1-(m-r)= -m-1 by omega] at q
    rw [show -r-(m-r)= -m by omega]
    have br := (parent_end a b h.ha h.hab).1.neg
    have ho := h.odd
    unfold eps at l1 l2
    grind

end Kite
