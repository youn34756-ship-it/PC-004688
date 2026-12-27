import Edit

namespace Kite

theorem eps_range (t : Int) : -1 ≤ eps t ∧ eps t ≤ 1 := by
  unfold eps; split <;> omega

theorem step_z (p q m r z : Int) :
    potential (S p q) m (m-r) (z+1) - potential (S p q) m (m-r) z =
      eps (floorWord p q (z+1))-eps (floorWord p q (z+1-(m-r))) := by
  have u := prefix_law (floorWord p q) (z+1)
  have v := prefix_law (floorWord p q) (z+1-(m-r))
  rw [show z+1-1=z by omega] at u
  rw [show z+1-(m-r)-1=z-(m-r) by omega] at v
  unfold potential S; omega

theorem z_loss {a b p q s : Int} (adj : Adjacent a b p q s)
    (m r t z : Int) (last : Last (floorWord a b) t z)
    (cur : TableRow a b p q s z) (succ : TableRow a b p q s (z+1)) :
    potential (S p q) m (m-r) z ≤
      potential (S p q) m (m-r) (backIndex p q t)+2*costZ b q s z := by
  have g : 0 ≤ costZ b q s z := by unfold costZ; split <;> omega
  rcases edited_index adj t z last cur succ with e|⟨e,h,k⟩|⟨e,h,k⟩
  · rw [e]; omega
  · have u := step_z p q m r (z-1)
    rw [show z-1+1=z by omega] at u
    have v := eps_range (floorWord p q (z-(m-r)))
    have w := edit_sign _ _ _ _ _ _ cur
    have l : eps (floorWord p q z)= -1 := by
      dsimp only at w; unfold eps at w ⊢; grind
    rw [e]; omega
  · have u := step_z p q m r z
    have v := eps_range (floorWord p q (z+1-(m-r)))
    have w := edit_sign _ _ _ _ _ _ succ
    have l : eps (floorWord p q (z+1))=1 ∨ costZ b q s z=1 := by
      dsimp only at w; unfold eps at w ⊢; unfold costZ; grind
    have := eps_range (floorWord p q (z+1))
    rw [e]; omega

theorem move_right (p q g : Int) (hp : 0<p) (hq : p<q) :
    let y := backIndex p q g
    let v := backIndex p q (g+1)
    v=y ∨ (v=y+1 ∧ floorWord p q (y+1)=g+1) := by
  have u := back_motion p q g 1 hp hq
  have w := adjoint p q (backIndex p q g+1) (g+1) hp hq
  have l := (back_last p q g hp hq).2
  dsimp only
  omega

end Kite
