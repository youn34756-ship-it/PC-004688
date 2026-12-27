import LowerY

namespace Kite

variable {a b p q s m r z t x y u : Int}


theorem Pair.changed (f : Pair a b p q s m r z t x y u)
    (ym : m≤y) (bad : Trouble a b p q m r z t x y u)
    (h : floorWord p q x≠floorWord a b r) :
    eps (floorWord a b r)= -1 ∧ eps (floorWord p q x)=1 ∧
    Gain a b p q m r z x y ∧ ¬(Rising a b m r z t ∧ Rising p q m x y u) := by
  have := f.le
  have alt : ((x=r ∧ s*r= -b ∧ floorWord p q x=floorWord a b r-1) ∨
      (x=r+1 ∧ s*(r+1)= -b ∧ floorWord p q x=floorWord a b r+1)) ∧
      eps (floorWord a b r)= -1 ∧ eps (floorWord p q x)=1 := by
    rcases f.x_range bad with ⟨_,l⟩|⟨e,k,l,d⟩|⟨e,k,l,d⟩
    · contradiction
    · exact ⟨.inl ⟨e,k,l⟩,d⟩
    · exact ⟨.inr ⟨e,k,l⟩,d⟩
  obtain ⟨cases,neg,pos⟩ := alt
  refine ⟨neg,pos,?_⟩
  have sep := f.budget.sep (by omega)
  have level : levelAt p q m x=levelAt a b m r-1 := by unfold levelAt;omega
  have g := f.fz
  have k := f.fy
  unfold Last at g k
  have ez := edit_sign _ _ _ _ _ _ (f.rows (z+1) (by omega) (by omega))
  have ec := edit_sign _ _ _ _ _ _ (f.rows z (by omega) (by omega))
  have high : levelAt a b m r<floorWord p q (z+1) := by omega
  have low : floorWord p q z≤levelAt a b m r := by omega
  clear ez ec
  have bound : y=z ∨ (y=z-1 ∧ floorWord p q z=levelAt a b m r) := by
    have i := (adjoint p q (z+1) (levelAt p q m x) f.adj.hp f.adj.hpq)
    have j := (adjoint p q (z-1) (levelAt p q m x) f.adj.hp f.adj.hpq)
    have := backward_rise p q z f.adj.hp f.adj.hpq
    have e := last_unique _ (floor_rise p q f.adj.hp f.adj.hpq)
      (back_last _ _ _ f.adj.hp f.adj.hpq) f.fy
    by_cases u1 : y=z-1
    · rw [u1,Int.sub_add_cancel] at k;omega
    omega
  have move : Rising p q m x y u → y=z-1 := by
    intro hv
    have l := hv.gap
    rcases bound with e|e
    · rw [e] at l;omega
    exact e.1
  have base := f.base
  have su := f.sum
  have pa := f.par
  have both : ¬(Rising a b m r z t ∧ Rising p q m x y u) := by
    rintro ⟨o,n⟩
    have ey := move n
    have w := n.mid_sign (by omega)
    have v := o.mid_sign pa
    rcases cases with ⟨e,l,c⟩|⟨e,l,c⟩
    · rw [e] at c
      have d := (f.restrict r (by omega) (by omega)).2.2.1 c
      have j := o.step
      have t1 := edit_sign _ _ _ _ _ _ (f.rows (r+1) (by omega) (by omega))
      rw [Int.mul_add,Int.mul_one] at t1
      have := f.adj.sign
      have := f.adj.hq
      have := f.hb
      omega
    · rw [ey,e,show z-1-(m-(r+1))+1=z-(m-r)+1 by omega] at w
      have l1 : s*(z-(m-r)+1)= -b := by
        rcases f.mid with eq|⟨u1,_⟩
        · rw [eq] at w;rw [e] at pos;omega
        exact u1
      have j : z=m := by rcases f.adj.sign with hs|hs <;> rw [hs] at l l1 <;> omega
      omega
  refine ⟨?_,both⟩
  unfold Gain
  rcases bound with ey|⟨ey,ez⟩
  · have o : Rising a b m r z t := bad.elim And.left (fun hh => by have := move hh.1;omega)
    have ex : x=r+1 := by
      rcases cases with ⟨e,l,c⟩|⟨e,_,_⟩
      · rw [e] at c
        have d := (f.restrict r (by omega) (by omega)).2.2.1 c
        have j := o.step
        have t1 := edit_sign _ _ _ _ _ _ (f.rows (r+1) (by omega) (by omega))
        rw [Int.mul_add,Int.mul_one] at t1
        have := f.adj.sign
        have := f.adj.hq
        have := f.hb
        omega
      exact e
    have paid := f.mid_cost ((o.mid_sign pa).trans neg) (.inl (by omega))
    have v := dec_at p q m (r+1) z
    rw [Int.add_sub_cancel,show z-(m-(r+1))=z-(m-r)+1 by omega] at v
    rw [ex] at pos
    rw [ex,ey];omega
  · have l : eps (floorWord p q z)= -1 := by
      rw [eps_equal _ (floorWord a b r) (by unfold levelAt at ez;omega),neg]
    rcases cases with ⟨e,_,c⟩|⟨e,sl,_⟩
    · have n : Rising p q m x y u := by
        rcases bad with ⟨o,_⟩|⟨o,_⟩
        · rw [e] at c
          have d := (f.restrict r (by omega) (by omega)).2.2.1 c
          have j := o.step
          have t1 := edit_sign _ _ _ _ _ _ (f.rows (r+1) (by omega) (by omega))
          have := f.adj.sign
          have := f.adj.hq
          have := f.hb
          have rr := (f.x_range (.inl ⟨o,neg⟩))
          rw [Int.mul_add,Int.mul_one] at t1
          omega
        exact o
      have w := n.mid_sign (by omega)
      rw [ey,e,show z-1-(m-r)+1=z-(m-r) by omega] at w
      rw [e] at pos
      have := f.allow.base
      have p1 := step_z p q m r (z-1)
      rw [Int.sub_add_cancel] at p1
      rw [e,ey];omega
    · have := f.budget.paid sl
      have p1 := dec_both p q m (r+1) (z-1)
      rw [Int.add_sub_cancel,Int.sub_add_cancel] at p1
      rw [e] at pos
      rw [e,ey];omega

end Kite
