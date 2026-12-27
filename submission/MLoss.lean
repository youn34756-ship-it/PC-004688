import Contact

namespace Kite

theorem phi_block (p q m x : Int) (hp : 0<p) (hq : p<q) :
    phiAt p q m x ≤ phiAt p q m (x+1)+2 := by
  have e := block_change p q m (m-(x+1)) hp hq
  rw [show m-(x+1)+1=m-x by omega] at e
  have g (v : Int) : phiAt p q m v=potential (S p q) m (m-v) (endIndex p q m (m-v)) := by
    unfold phiAt endIndex levelAt
    rw [show m-(m-v)=v by omega]
  rw [g,g]
  have v := eps_range (floorWord p q (m-(m-(x+1))))
  unfold changeAt at e
  split at e
  · split at e <;> omega
  · omega

theorem m_loss {a b p q s : Int} (adj : Adjacent a b p q s) (m n : Int)
    (row : TableRow a b p q s m) (bound : -2*b<s*m ∧ s*m<q) :
    phiAt p q m (backIndex p q (threshold a b m n 2)) ≤
      sectorPhi p q m n+2*costM b s m := by
  have eq : sectorPhi p q m n=phiAt p q m (backIndex p q (threshold p q m n 2)) := by
    unfold sectorPhi phiAt squareH endIndex levelAt squareR threshold
    dsimp only;rw [Int.sub_sub_self]
  rw [eq]
  have hq := adj.hq
  rcases edit_sign _ _ _ _ _ _ row with h|⟨h,k⟩|⟨_,e,_⟩
  · rw [show threshold p q m n 2=threshold a b m n 2 by unfold threshold;omega]
    unfold costM;split <;> omega
  · have w : costM b s m=1 := by unfold costM;split <;> omega
    rw [w,show threshold p q m n 2=threshold a b m n 2+1 by unfold threshold;omega]
    rcases move_right p q (threshold a b m n 2) adj.hp adj.hpq with e|⟨e,_⟩
    · rw [e];omega
    · rw [e,Int.mul_one];exact phi_block _ _ _ _ adj.hp adj.hpq
  · omega

theorem general_loss {a b p q s : Int} (adj : Adjacent a b p q s) (hb : 20≤b)
    (m r t z : Int) (par : (t-floorWord a b m)%2=0)
    (fr : Last (floorWord a b) t r) (fz : Last (floorWord a b) (levelAt a b m r) z)
    (le : r≤z) (rows : ∀ i, r-1 ≤ i → i ≤ z+2 → TableRow a b p q s i) :
    potential (S p q) m (m-r) z ≤ phiAt p q m (backIndex p q t)+
      2*(costZ b q s z+costR b q s m r) := by
  have u := z_loss adj m r _ z fz (rows z (by omega) (by omega))
    (rows (z+1) (by omega) (by omega))
  have v := r_loss adj hb m r t par fr (rows (r-1) (by omega) (by omega))
    (rows r (by omega) (by omega)) (rows (r+1) (by omega) (by omega))
  omega

end Kite
