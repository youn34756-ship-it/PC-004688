import RLoss

namespace Kite

theorem contact {a b p q : Int} (adj : Adjacent a b p q (-1)) (hb : 20≤b)
    (m r t z : Int) (hr : r= -q) (hz : z+1=b)
    (fr : Last (floorWord a b) t r)
    (fz : Last (floorWord a b) (levelAt a b m r) z)
    (rows : ∀ i, r-1 ≤ i → i ≤ z+2 → TableRow a b p q (-1) i) :
    potential (S p q) m (m-r) z ≤ phiAt p q m (backIndex p q t) := by
  have hq := adj.hq
  have cr := rows r (by omega) (by omega)
  have sr := rows (r+1) (by omega) (by omega)
  have cz := rows (z+1) (by omega) (by omega)
  have sz := rows (z+1+1) (by omega) (by omega)
  have a1 := cr.1
  have a2 := cz.1
  have a3 := sz.1
  have f : floorWord p q r=floorWord a b r+1 := by unfold floorDelta at a1;grind
  have g : floorWord p q (z+1)=floorWord a b (z+1)-1 := by unfold floorDelta at a2;grind
  have u : floorWord p q (z+1+1)=floorWord a b (z+1+1) := by unfold floorDelta at a3;grind
  have par : eps (floorWord a b r)=1 := by
    have := edit_sign _ _ _ _ _ _ cr;omega
  have e : eps (floorWord a b (z+1))= -1 := by
    have := edit_sign _ _ _ _ _ _ cz;omega
  have v : floorWord p q (z+1)=levelAt a b m r := by
    have := floor_rise a b adj.ha adj.hab z
    unfold Last at fz
    unfold eps at par e
    unfold levelAt at fz ⊢
    grind
  have y (x : Int) (h : levelAt p q m x=levelAt a b m r+1) :
      backIndex p q (levelAt p q m x)=z+1 := by
    apply last_unique _ (floor_rise p q adj.hp adj.hpq) (back_last _ _ _ adj.hp adj.hpq)
    have := floor_rise a b adj.ha adj.hab (z+1)
    unfold Last;omega
  have w : eps (floorWord p q (z+1))=1 ∧ eps (floorWord p q r)= -1 := by
    unfold eps at e par ⊢;grind
  unfold phiAt
  rcases edited_index adj t r fr cr sr with l|⟨l,_,_⟩|⟨l,k,_⟩
  · rw [l,y r (by unfold levelAt;omega)]
    have := step_z p q m r z
    have := eps_range (floorWord p q (z+1-(m-r)))
    omega
  · have := (edited_predecessor adj hb r (rows (r-1) (by omega) (by omega)) cr).2 f
    rw [l,y (r-1) (by unfold levelAt;omega)]
    have := dec_both p q m r z
    omega
  · have := last_bit _ (floor_rise a b adj.ha adj.hab) t r fr
    have := floor_rise p q adj.hp adj.hpq r
    omega

end Kite
