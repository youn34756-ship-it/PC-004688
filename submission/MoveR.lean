import MoveZ

namespace Kite

def levelAt (p q m r : Int) := floorWord p q r+2*(m-r)
def phiAt (p q m r : Int) := potential (S p q) m (m-r) (backIndex p q (levelAt p q m r))

theorem dec_at (p q m r z : Int) :
    potential (S p q) m (m-(r-1)) z - potential (S p q) m (m-r) z =
      eps (floorWord p q r)+eps (floorWord p q (z-(m-r))) := by
  have u := prefix_law (floorWord p q) r
  have v := prefix_law (floorWord p q) (z-(m-r))
  unfold potential S
  rw [show m-(m-(r-1))=r-1 by omega,show m-(m-r)=r by omega,
      show z-(m-(r-1))=z-(m-r)-1 by omega]
  omega

theorem dec_both (p q m r z : Int) :
    potential (S p q) m (m-(r-1)) (z+1) - potential (S p q) m (m-r) z =
      eps (floorWord p q r)+eps (floorWord p q (z+1)) := by
  have u := prefix_law (floorWord p q) r
  have v := prefix_law (floorWord p q) (z+1)
  rw [show z+1-1=z by omega] at v
  unfold potential S
  rw [show m-(m-(r-1))=r-1 by omega,show m-(m-r)=r by omega,
      show z+1-(m-(r-1))=z-(m-r) by omega]
  omega

theorem advance_loss (p q m r g : Int) (hp : 0<p) (hq : p<q)
    (eq : levelAt p q m (r+1)=g-1) (par : (floorWord p q (r+1)-g)%2=1) :
    potential (S p q) m (m-r) (backIndex p q g) ≤ phiAt p q m (r+1)+
      (if eps (floorWord p q (r+1))=1 then 2 else 0) := by
  unfold phiAt
  rw [eq]
  have a := move_right p q (g-1) hp hq
  dsimp only at a
  rw [show g-1+1=g by omega] at a
  rcases a with e|⟨e,t⟩
  · have u := dec_at p q m (r+1) (backIndex p q (g-1))
    rw [show r+1-1=r by omega] at u
    have v := eps_range (floorWord p q (backIndex p q (g-1)-(m-(r+1))))
    rw [e]
    unfold eps at u ⊢
    grind
  · have u := dec_both p q m (r+1) (backIndex p q (g-1))
    rw [show r+1-1=r by omega,t] at u
    have v := eps_opposite _ _ par
    rw [e];split <;> omega

theorem retreat_loss (p q m r g : Int) (hp : 0<p) (hq : p<q)
    (eq : levelAt p q m (r-1)=g+1) :
    potential (S p q) m (m-r) (backIndex p q g) ≤ phiAt p q m (r-1)+2 := by
  unfold phiAt
  rw [eq]
  have u := eps_range (floorWord p q r)
  rcases move_right p q g hp hq with e|⟨e,_⟩
  · have v := dec_at p q m r (backIndex p q g)
    have := eps_range (floorWord p q (backIndex p q g-(m-r)))
    rw [e];omega
  · have v := dec_both p q m r (backIndex p q g)
    have := eps_range (floorWord p q (backIndex p q g+1))
    rw [e];omega

end Kite
