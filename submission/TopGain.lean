import TopOld

namespace Kite

variable {a b p q s m r z t x y : Int}


def Gain (a b p q m r z x y : Int) :=
  potential (S a b) m (m-r) z+2 ≤ potential (S p q) m (m-x) y

theorem Face.old_gain (f : Face a b p q s m r z t x y)
    (hit : Hit a b m r z t) (pos : eps (floorWord a b m)=1) :
    Hit p q m x y t ∨ Gain a b p q m r z x y := by
  have := f.le
  have step := floor_rise p q f.adj.hp f.adj.hpq
  have hz := f.fy
  have iz (i : Int) : i≤y ↔ floorWord p q i ≤ levelAt p q m x := by
    have e := (adjoint p q i (levelAt p q m x) f.adj.hp f.adj.hpq).symm
    rw [last_unique _ step (back_last _ _ _ f.adj.hp f.adj.hpq) f.fy] at e
    exact e
  have lo := iz (z-1)
  have mid := iz z
  have hi := iz (z+1)
  have base := f.base
  have h := f.allow.base
  have g := hit.gap
  have e := edit_sign _ _ _ _ _ _ (f.rows (z+1) (by omega) (by omega))
  have v := edit_sign _ _ _ _ _ _ (f.rows z (by omega) (by omega))
  have nz := f.fz.1
  have u := floor_rise a b f.adj.ha f.adj.hab z
  have zz : floorWord a b z=levelAt a b m r := by omega
  have l : floorWord p q (z-1)<levelAt a b m r := by
    have e1 := backward_rise p q z f.adj.hp f.adj.hpq
    have e2 := backward_rise a b z f.adj.ha f.adj.hab
    have e3 := edit_sign _ _ _ _ _ _ (f.rows (z-1) (by omega) (by omega))
    have := f.adj.sign
    rw [Int.mul_sub,Int.mul_one] at e3
    omega
  obtain ⟨c,k,w⟩ := f.old_mid hit pos
  have same : eps (floorWord a b (z+1))=1 := by
    have y1 := hit.exactT
    have := f.par
    rw [eps_equal _ (floorWord a b m) (by unfold levelAt at g;omega),pos]
  have d := step_z p q m r (z-1)
  rw [show z-1+1=z by omega] at d
  have := eps_range (floorWord p q z)
  unfold Gain
  rcases f.old_range hit pos with ⟨ex,lx,et⟩|⟨ex,lx,bg⟩|⟨ex,lx,bg,neg,inc⟩
  · by_cases yy : y=z
    · by_cases keep : floorWord p q (z+1)=floorWord a b (z+1)
      · left
        rw [ex,yy]
        have := f.keep
        have := hit.middle
        have := hit.exactT
        rw [ex] at lx
        exact ⟨et,by omega,c,by omega⟩
      have := f.allow.right (by omega)
      right;rw [ex,yy];omega
    have z1 : y=z-1 := by omega
    have ez : eps (floorWord p q z)= -1 := by
      have j : floorWord p q z=floorWord a b (z+1)-1 := by omega
      unfold eps at same ⊢;grind
    right;rw [ex,z1];omega
  · right
    have : y=z ∨ y=z-1 := by omega
    rcases this with eq|eq <;> rw [ex,eq] <;> omega
  · right
    have eq : y=z := by omega
    have := dec_at p q m r z
    rw [ex,eq];omega

end Kite
