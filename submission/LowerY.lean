import LowerSame

namespace Kite

variable {a b p q s m r z t x y u : Int}


theorem Pair.mid_cost (f : Pair a b p q s m r z t x y u)
    (w : eps (floorWord a b (z-(m-r)+1))= -1)
    (l : s*(r+1)= -b ∨ s*(z+1)= -2*b ∨ s*(z+1)= -(b+q)) :
    eps (floorWord p q (z-(m-r)+1))+3≤2*slack b q s m r z := by
  have g : 1≤slack b q s m r z := by
    rcases l with l|l
    · exact f.budget.paid l
    · exact f.allow.right (by omega)
  rcases f.mid with e|⟨e,_⟩
  · rw [e,w];omega
  · have := f.budget.both e l
    have := eps_range (floorWord p q (z-(m-r)+1));omega

theorem Pair.same_r (f : Pair a b p q s m r z t x y u)
    (ex : x=r) (e : floorWord p q x=floorWord a b r) :
    (Rising a b m r z t → eps (floorWord a b r)= -1 →
      Rising p q m x y u ∨ Gain a b p q m r z x y) ∧
    (Rising p q m x y u → eps (floorWord p q x)=1 →
      Rising a b m r z t ∨ Gain a b p q m r z x y) := by
  subst x
  have := f.le
  have ez := edited_index f.adj _ z f.fz (f.rows z (by omega) (by omega))
    (f.rows (z+1) (by omega) (by omega))
  have eq : levelAt p q m r=levelAt a b m r := by unfold levelAt;omega
  have fy := f.fy
  rw [eq] at fy
  dsimp only at ez
  rw [last_unique _ (floor_rise p q f.adj.hp f.adj.hpq)
    (back_last _ _ _ f.adj.hp f.adj.hpq) fy] at ez
  have base := f.base
  have jj := f.sum
  have pp := f.par
  rcases ez with ey|⟨ey,k,l⟩|⟨ey,k,l⟩
  · exact f.same_gain rfl ey e
  · have g := edit_sign _ _ _ _ _ _ (f.rows z (by omega) (by omega))
    have v : eps (floorWord a b z)=1 := by omega
    have sign : eps (floorWord a b r)=1 := by
      rw [eps_equal _ (floorWord a b z) (by unfold levelAt at l;omega),v]
    refine ⟨by intro _ n;omega,?_⟩
    intro hit pos
    have w := hit.mid_sign (by omega)
    rw [ey,show z-1-(m-r)+1=z-(m-r) by omega,pos] at w
    have h := step_z p q m r (z-1)
    rw [Int.sub_add_cancel] at h
    have neg : eps (floorWord p q z)= -1 := by unfold eps at v ⊢;grind
    have := f.allow.base
    right;rw [ey];unfold Gain;omega
  · have g := edit_sign _ _ _ _ _ _ (f.rows (z+1) (by omega) (by omega))
    have h := (f.restrict (z+1) (by omega) (by omega)).2.2.1 (by omega)
    constructor
    · intro hit neg
      have v : eps (floorWord p q (z+1))= -1 := by
        rw [eps_equal _ (floorWord a b r) (by unfold levelAt at k;omega),neg]
      have l1 : eps (floorWord a b (z+1))=1 := by unfold eps at v ⊢;grind
      have w := f.mid_cost ((hit.mid_sign pp).trans neg) (by omega)
      have b1 := step_z p q m r z
      rw [show z+1-(m-r)=z-(m-r)+1 by omega] at b1
      right;rw [ey];unfold Gain;omega
    · intro hit _
      have := hit.gap
      rw [ey] at this;omega

end Kite
