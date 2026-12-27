import WallFacts

namespace Kite

def leftU (a b m n : Int) := squareR a b m n-squareR a b (m-1) n
def leftV (a b m n : Int) := Zidx a b m n-Zidx a b (m-1) n

theorem left_ranges (a b m n : Int) (ha : 0<a) (hb : a<b) :
    (0 ≤ leftU a b m n ∧ leftU a b m n ≤ 1) ∧
    (0 ≤ leftV a b m n ∧ leftV a b m n ≤ 2) := by
  obtain ⟨g,_,_,v,_⟩ := neighbor_offsets a b m n (-1) 0 2 ha hb
  rw [Int.add_zero,show m+ -1=m-1 by omega] at g v
  rw [show eventR a b (m-1) n 2=squareR a b (m-1) n by rfl] at g
  unfold leftU leftV Zidx
  omega

theorem left_data (a b m n : Int) (ha : 0<a) (hb : a<b) :
    let N := floorWord a b
    let z := Zidx a b m n
    let u := leftU a b m n
    let v := leftV a b m n
    (u=1 → Fbit a b m n=0 ∧ N m-N (m-1)=1) ∧
    (v=0 → u=1) ∧ (v=2 → Ebit a b m n=0 ∧ N z-N (z-1)=1) := by
  let r := squareR a b m n
  let z := Zidx a b m n
  let r' := squareR a b (m-1) n
  let z' := Zidx a b (m-1) n
  have ⟨g,j⟩ := left_ranges a b m n ha hb
  change 0 ≤ r-r' ∧ r-r' ≤ 1 at g
  change 0 ≤ z-z' ∧ z-z' ≤ 2 at j
  obtain ⟨f,e,_,_,eq,t⟩ := wall_bits a b m n ha hb
  change floorWord a b z+Ebit a b m n=floorWord a b r+2*(m-r) at eq
  change floorWord a b r+Fbit a b m n=2*m-2*n-floorWord a b m-2 at t
  have d := rise_distance _ (floor_rise a b ha hb) r' r (by omega)
  have w := z_test a b (m-1) n z ha hb
  have w' := z_test a b (m-1) n (z-1) ha hb
  have p := r_test a b (m-1) n r ha hb
  have v := backward_rise a b m ha hb
  have u := backward_rise a b z ha hb
  change z ≤ z' ↔ floorWord a b z ≤ floorWord a b r'+2*(m-1-r') at w
  change z-1 ≤ z' ↔ floorWord a b (z-1) ≤ floorWord a b r'+2*(m-1-r') at w'
  change r ≤ r' ↔ _ at p
  change (r-r'=1 → Fbit a b m n=0 ∧ floorWord a b m-floorWord a b (m-1)=1) ∧
    (z-z'=0 → r-r'=1) ∧
    (z-z'=2 → Ebit a b m n=0 ∧ floorWord a b z-floorWord a b (z-1)=1)
  omega

theorem left_delta (a b m n : Int) :
    let u := leftU a b m n
    let v := leftV a b m n
    squareT a b (m-1) n=squareT a b m n-u-v ∧
    squareK a b (m-1) n=squareK a b m n+1-v ∧
    squareH a b (m-1) n=squareH a b m n-1+u := by
  dsimp only [leftU,leftV,squareT,squareK,squareH,Zidx]
  omega

end Kite
