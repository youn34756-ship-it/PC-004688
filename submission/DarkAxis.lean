import HighExterior

namespace Kite

theorem dark_axis (a b : Int) (h : EvenSlope a b) (m n : Int) (hm : a≤m)
    (hn : 0≤n) (cell : AxisCell a b m n) : outside a b ⟨m,n,.left⟩ := by
  have ha := h.ha
  obtain ⟨k,le⟩ : ∃ k : Nat, 2*b≤squareH a b m n+k := ⟨(2*b-squareH a b m n).toNat,by omega⟩
  induction k generalizing m n with
  | zero => exact high_exterior _ _ h m n (by omega) hn (by omega) _
  | succ k ih =>
    by_cases l : 2*b≤squareH a b m n
    · exact high_exterior _ _ h m n (by omega) hn l _
    have ⟨p,t,_⟩ := axis_read _ _ _ _ h (by omega) hn (by omega) cell
    have tone0 : tone a m=0 := by unfold tone;split <;> omega
    have res : outside a b ⟨m,n+1,.bottom⟩ := by
      by_cases u : 2*b≤squareH a b m (n+1)
      · exact high_exterior _ _ h m _ (by omega) (by omega) u _
      have g := (up_ranges a b m n h.ha h.hab).1
      have v := (up_delta a b m n).2.2
      rcases axis_next a b m n h cell with ⟨next,d,f,_⟩|⟨next,d,f⟩
      · have o := ih m (n+1) hm (by omega) (.inl d) (by omega)
        have x := (axis_read a b m (n+1) h (by omega) (by omega) (by omega)
          (.inl d)).2.2 (by omega) d f
        exact outside_step o (.inner _ _ _ _ (by decide) (by decide)) (x.1.trans tone0)
      · have lr := (left_ranges a b (m+1) (n+1) h.ha h.hab).1
        have lh := (left_delta a b (m+1) (n+1)).2.2
        rw [Int.add_sub_cancel] at lh
        have o := ih (m+1) (n+1) (by omega) (by omega) (axis_cell _ _ _ _ h next) (by omega)
        have x := bridge_read _ _ _ _ h (by omega) (by omega) (by omega) d f (by omega)
        have q : tone a (m+1)=0 := by unfold tone;split <;> omega
        have z : outside a b ⟨m,n+1,.right⟩ :=
          outside_step o (by simpa using Touch.west (m+1) (n+1)) (x.2.trans q)
        exact outside_step z (.inner _ _ _ _ (by decide) (by decide)) (x.1.trans q)
    have top := outside_step res (Touch.south m n) (t.trans tone0)
    exact outside_step top (.inner _ _ _ _ (by decide) (by decide)) (p.trans tone0)

theorem bright_height (a b m n : Int) (h : EvenSlope a b) (e : m<a) (d : 0≤offset a b m n) :
    squareH a b m n<2*b := by
  have g := (extent_band a b (squareR a b m n) h).2.1
  have := h.hab
  unfold offset at d;unfold squareH;omega

theorem axis_reached (a b : Int) (h : EvenSlope a b) (n : Nat) :
    ∃ m, 0≤m ∧ OnAxis a b m n ∧ (m<a → positivePath a b ⟨m,n,.left⟩) := by
  induction n with
  | zero => exact ⟨0,by omega,axis_origin a b h,fun _ => root_lit _ _ h⟩
  | succ n ih =>
    obtain ⟨m,hm,u,lit⟩ := ih
    have cell := axis_cell _ _ _ _ h u
    have top (l : m<a) : positivePath a b ⟨m,n,.top⟩ := by
      have k := bright_height a b m n h l u.1
      have e := (axis_read _ _ _ _ h hm (by omega) k cell).2.1
      apply Path.step (lit l) (.inner _ _ _ _ (by decide) (by decide))
      rw [e,tone,ite_eq_left l];omega
    rw [Int.natCast_succ]
    rcases axis_next _ _ _ _ h cell with ⟨v,d,f,_⟩|⟨v,d,f⟩
    · refine ⟨m,hm,v,?_⟩
      intro l
      have k := bright_height a b m (n+1) h l v.1
      have e := axis_read _ _ _ _ h hm (by omega) k (.inl d)
      have w := (e.2.2 (by omega) d f).1
      have t : tone a m=2 := by rw [tone,ite_eq_left l]
      have y : positivePath a b ⟨m,n+1,.bottom⟩ := .step (top l) (Touch.north m n) (by omega)
      exact .step y (.inner _ _ _ _ (by decide) (by decide)) (by omega)
    · refine ⟨m+1,by omega,v,?_⟩
      intro l
      have k := bright_height a b (m+1) (n+1) h l v.1
      have lr := (left_ranges a b (m+1) (n+1) h.ha h.hab).1
      have lh := (left_delta a b (m+1) (n+1)).2.2
      rw [Int.add_sub_cancel] at lh
      have t : tone a (m+1)=2 := by rw [tone,ite_eq_left l]
      obtain ⟨j,w⟩ := bridge_read a b m (n+1) h hm (by omega) (by omega) d f (by omega)
      have y : positivePath a b ⟨m,n+1,.bottom⟩ :=
        .step (top (by omega)) (Touch.north m n) (by omega)
      have z : positivePath a b ⟨m,n+1,.right⟩ :=
        .step y (.inner _ _ _ _ (by decide) (by decide)) (by omega)
      have e := (axis_read _ _ _ _ h (by omega) (by omega) k (axis_cell _ _ _ _ h v)).1
      exact .step z (by simpa using Touch.east (m+1) (n+1)) (by omega)

end Kite
