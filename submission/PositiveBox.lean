import BoxModel

namespace Kite

def lit (v : Heights) := 0 < v.1 ∨ 0 < v.2.1 ∨ 0 < v.2.2.1 ∨ 0 < v.2.2.2

theorem above_of_lit (a b m n : Int) (pos : lit (sectors a b m n)) :
    -1 ≤ baseline a b m n := by
  unfold sectors at pos
  split at pos
  · simp [lit] at pos
  · omega

theorem base_even (a b m n : Int) (ha : 0<a) (hb : a<b) (hz : baseline a b m n= -1)
    (pos : lit (sectors a b m n)) : floorWord a b m%2=0 := by
  have e : lit (testHeights a b m n) := by
    rw [all_sectors a b m n (by omega) (by omega)]
    exact pos
  simp only [testHeights,hz,ungrouped,lit] at e
  have h : rawSum a b m (2*(-1)+2 : Int).toNat=0 := rfl
  rw [ite_eq_right (by omega)] at e
  dsimp only at e
  simp only [h,show (2*(-1)+0 : Int)<0 by decide,show (2*(-1)+1 : Int)<0 by decide,
    show ¬ (2*(-1)+2 : Int)<0 by decide,ite_true,ite_false] at e
  unfold rawTest at e
  dsimp only at e
  split at e
  · unfold eps at e
    split at e <;> omega
  · omega

theorem box_base {a b p q s : Int} (adj : Adjacent a b p q s) (m n : Int)
    (box : Admissible a b (mirrorIndex b q s) m n) (pos : lit (sectors a b m n)) :
    -1 ≤ baseline p q m n ∧
      (squareH a b m n > 0 ∨
        (floorWord a b (squareR a b m n)%2=0 ∧
         threshold a b m n 2-floorWord a b (squareR a b m n)=0 ∧
         floorWord a b (squareR a b m n)+2*squareH a b m n -
           floorWord a b (eventZ a b m n 2)=0)) := by
  have ha := adj.ha
  have hb := adj.hab
  have hq := adj.hq
  obtain ⟨l,u,_⟩ := mirror_witness adj
  obtain ⟨ml,mu,_,_,hz,m0⟩ := box_limits _ _ _ _ _ ha hb l u box
  have high := box.above
  have hh := box.height
  have eq : baseline p q m n-baseline a b m n=floorWord p q m-floorWord a b m := by
    rw [split_floor p q m (by omega),split_floor a b m (by omega)]
    unfold baseline; omega
  by_cases h : squareH a b m n=0
  · obtain ⟨v,w,k⟩ := m0 h
    have bit := base_even a b m n ha hb (hz.mp h) pos
    have neg := (parent_end a b ha hb).1.neg
    have ho := adj.oddU
    have lo : -b < m := by
      by_cases g : m= -b
      · rw [g,neg] at bit; omega
      omega
    have g := interior_agree adj m lo w
    have t : threshold a b m n 2=floorWord a b m := by
      have := hz.mp h
      unfold baseline at this
      unfold threshold
      rw [split_floor _ _ _ (by omega)]
      omega
    have r : squareR a b m n=m := by unfold squareH at h; omega
    have z : eventZ a b m n 2=m := by unfold squareK at k; omega
    rw [r,t,z]
    omega
  · have bound : -3*b < s*m ∧ s*m < 3*b := by
      rcases adj.sign with e|e <;> rw [e] <;> omega
    have := one_unit _ _ _ _ _ _ (by omega) hq
      (rem_range a b m (by omega)) (rem_range p q m (by omega))
      (determinant_balance adj m) bound.1 bound.2
    omega

end Kite
