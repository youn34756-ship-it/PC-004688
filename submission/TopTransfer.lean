import TopNew

namespace Kite

variable {a b p q s m r z t x y : Int}


theorem Face.new_gain (f : Face a b p q s m r z t x y)
    (hit : Hit p q m x y t) (neg : eps (floorWord p q m)= -1) :
    Hit a b m r z t ∨ Gain a b p q m r z x y := by
  have := f.le
  have g := hit.gap
  have w := hit.middle
  have c := hit.step
  have u := hit.exactT
  have eq := f.keep
  have low := f.allow.base
  have b0 := f.base
  have wy : eps (floorWord p q (y-(m-x)))= -1 := by
    rw [eps_equal _ (floorWord p q m) (by omega),neg]
  have ey : eps (floorWord p q y)= -1 := by
    have := f.fy.1
    have := floor_rise p q f.adj.hp f.adj.hpq y
    have := f.par
    unfold levelAt at *
    rw [eps_equal _ (floorWord p q m) (by omega),neg]
  have next : x=r → y=z+1 → 1≤slack b q s m r z → Gain a b p q m r z x y := by
    intro ex ey' bg
    rw [ex,ey'] at wy ⊢
    rw [ey'] at ey
    have := step_z p q m r z
    unfold Gain;omega
  rcases f.new_range hit neg with ⟨ex,et,yy⟩|⟨ex,yy,bg⟩|⟨ex,yy⟩
  · rcases yy with yy|⟨yy,bg⟩
    · rw [ex,yy] at g w wy
      rw [ex] at u
      have a1 := f.safe (m+1) (by omega) (by omega) f.allow.m1
      have a2 := f.safe (z-(m-r)) (by omega) (by omega) f.allow.mid
      have es : eps (floorWord p q (m+1))= -1 := by
        rw [eps_equal _ (floorWord p q m) (by omega),neg]
      have h := edit_sign _ _ _ _ _ _ (f.rows (z+1) (by omega) (by omega))
      have eg : levelAt p q m r=levelAt a b m r := by unfold levelAt;omega
      have l := f.fz.1
      have v := floor_rise a b f.adj.ha f.adj.hab z
      by_cases eqz : floorWord p q (z+1)=floorWord a b (z+1)
      · exact .inl ⟨et,by omega,by omega,by omega⟩
      have := f.allow.right (by omega)
      right;rw [ex,yy];unfold Gain;omega
    · exact .inr (next ex yy bg)
  · exact .inr (next ex yy bg)
  · right
    have er : eps (floorWord p q x)= -1 := by rw [u,eps_equal _ _ f.par,←eq,neg]
    rw [ex,yy] at wy ⊢
    rw [ex] at er
    have j := dec_at p q m (r+1) z
    rw [Int.add_sub_cancel] at j
    unfold Gain;omega

end Kite
