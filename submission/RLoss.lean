import MoveR

namespace Kite

theorem held_loss {a b p q s : Int} (adj : Adjacent a b p q s) (m r : Int)
    (cur : TableRow a b p q s r) :
    potential (S p q) m (m-r) (backIndex p q (levelAt a b m r)) ≤
      phiAt p q m r+2*costR b q s m r := by
  let g := levelAt a b m r
  have c : 0 ≤ costR b q s m r := by unfold costR; split <;> omega
  change potential (S p q) m (m-r) (backIndex p q g) ≤ _
  unfold phiAt
  rcases edit_sign _ _ _ _ _ _ cur with e|⟨e,d⟩|⟨e,d,_⟩
  · rw [show levelAt p q m r=g by unfold g levelAt;omega];omega
  · have u := move_right p q (g-1) adj.hp adj.hpq
    dsimp only at u
    rw [show g-1+1=g by omega] at u
    rw [show levelAt p q m r=g-1 by unfold g levelAt;omega]
    rcases u with h|⟨h,k⟩
    · rw [h]; omega
    have f := step_z p q m r (backIndex p q (g-1))
    rw [k] at f
    have v := eps_range (floorWord p q (backIndex p q (g-1)+1-(m-r)))
    have t : eps g=eps (floorWord a b r) := eps_equal _ _ (by unfold g levelAt;omega)
    have l := eps_range g
    rw [h]
    unfold costR
    split <;> omega
  · have l : costR b q s m r=1 := by unfold costR;split <;> omega
    rw [l,show levelAt p q m r=g+1 by unfold g levelAt;omega]
    rcases move_right p q g adj.hp adj.hpq with h|⟨h,_⟩
    · rw [h];omega
    have f := step_z p q m r (backIndex p q g)
    have v := eps_range (floorWord p q (backIndex p q g+1-(m-r)))
    have w := eps_range (floorWord p q (backIndex p q g+1))
    rw [h];omega

theorem r_loss {a b p q s : Int} (adj : Adjacent a b p q s) (hb : 20≤b)
    (m r t : Int) (par : (t-floorWord a b m)%2=0) (last : Last (floorWord a b) t r)
    (prev : TableRow a b p q s (r-1)) (cur : TableRow a b p q s r)
    (succ : TableRow a b p q s (r+1)) :
    potential (S p q) m (m-r) (backIndex p q (levelAt a b m r)) ≤
      phiAt p q m (backIndex p q t)+2*costR b q s m r := by
  rcases edited_index adj t r last cur succ with e|⟨e,h,l⟩|⟨e,h,l⟩
  · rw [e];exact held_loss adj m r cur
  · have g := edit_sign _ _ _ _ _ _ cur
    have f := (edited_predecessor adj hb r prev cur).2 (by omega)
    have u : costR b q s m r=1 := by unfold costR; split <;> omega
    rw [e,u,Int.mul_one]
    apply retreat_loss _ _ _ _ _ adj.hp adj.hpq
    unfold levelAt;omega
  · have g := edit_sign _ _ _ _ _ _ succ
    have f := (edited_predecessor adj hb (r+1)
      (by rw [show r+1-1=r by omega];exact cur) succ).1 (by omega)
    rw [show r+1-1=r by omega] at f
    have nm : m≠r+1 := by intro y;rw [y] at par;omega
    have w := advance_loss p q m r (levelAt a b m r) adj.hp adj.hpq
      (by unfold levelAt;omega) (by unfold levelAt;omega)
    have u : eps (floorWord p q (r+1))=1 → costR b q s m r=1 := by
      dsimp only at g;unfold eps at g ⊢;unfold costR;grind
    rw [e]
    have : 0 ≤ costR b q s m r := by unfold costR;split <;> omega
    split at w <;> omega

end Kite
