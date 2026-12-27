import ChildEvents

namespace Kite

def shiftS (a b i k : Int) := S a b (i+k)-S a b i

theorem mirror_residue (a b C c i : Int) (hb : 0<b)
    (he : C*(a+b)=2*c*b-1) :
    remWord a b i + remWord a b (C-i) = b-1 ∧
    (floorWord a b i+floorWord a b (C-i))%2=1 := by
  unfold remWord
  rw [floor_reflect a b C c i hb he]
  constructor
  · grind
  · omega

theorem translate_residue (a b i : Int) (hb : 0<b) :
    remWord a b (i+b)=remWord a b i := by
  unfold remWord
  rw [floor_shift _ _ _ hb]
  grind

theorem end_mirror {a b p q s : Int} (adj : Adjacent a b p q s) (C : Int)
    (hc : C=mirrorIndex b q s ∨ C=mirrorIndex b q s-2*b) :
    ∃ c, C*(a+b)=2*c*b-1 := by
  obtain ⟨_,_,_,⟨c,e⟩,_⟩ := mirror_witness adj
  rcases hc with eq | eq
  · exact ⟨c,by rw [eq,e]⟩
  · refine ⟨c-(a+b),?_⟩
    rw [eq]
    grind

theorem wall_mirror {a b p q s : Int} (adj : Adjacent a b p q s) (m n C d : Int)
    (hc : C=mirrorIndex b q s ∨ C=mirrorIndex b q s-2*b)
    (ht : squareT a b m n=C+d) :
    let r := squareR a b m n
    let z := eventZ a b m n 2
    let w := z-squareH a b m n
    let x := remWord a b
    let N := floorWord a b
    sectorPhi a b m n= -shiftS a b z (-d)-shiftS a b m (-d) ∧
    x r + x (z-(d-1)) = b-1 ∧ (N r+N (z-(d-1)))%2=1 ∧
    x w + x (m-(d-1)) = b-1 ∧ (N w+N (m-(d-1)))%2=1 := by
  have hb : 0<b := by have := adj.ha; have := adj.hab; omega
  obtain ⟨c,e⟩ := end_mirror adj C hc
  let r := squareR a b m n
  let z := eventZ a b m n 2
  let w := z-squareH a b m n
  have g : r+z+1=C+d := ht
  have l : m+w=r+z := by unfold w squareH r; omega
  have h := mirrorSum _ C (reflection _ _ _ _ hb e) r m w z d g l
  have v := mirror_residue a b C c r hb e
  have u := mirror_residue a b C c w hb e
  rw [show C-r=z-(d-1) by omega] at v
  rw [show C-w=m-(d-1) by omega] at u
  refine ⟨?_,v.1,v.2,u⟩
  change S a b m+S a b z-S a b (m-squareH a b m n)-S a b w= -shiftS a b z (-d)-shiftS a b m (-d)
  rw [show m-squareH a b m n=r by unfold squareH r; omega,h]
  simp only [shiftS,Int.sub_eq_add_neg]

theorem wall_translate (a b m n d : Int) (hb : 0<b) (ho : (a+b)%2=1) :
    let r := squareR a b m n
    let z := eventZ a b m n 2
    let w := z-squareH a b m n
    (squareK a b m n=b-d → sectorPhi a b m n= -shiftS a b m (-d)+shiftS a b r (-d)) ∧
    (squareH a b m n=2*b-d → sectorPhi a b m n=shiftS a b r (-d)+shiftS a b w (-d)) := by
  let r := squareR a b m n
  let z := eventZ a b m n 2
  let w := z-squareH a b m n
  have l : w-r=z-m := by unfold w squareH r; omega
  have g : sectorPhi a b m n=S a b m+S a b z-S a b r-S a b w := by
    change S a b m+S a b z-S a b (m-squareH a b m n)-S a b w=_
    rw [show m-squareH a b m n=r by unfold r squareH; omega]
  constructor
  · intro e
    rw [g,widthSum _ _ _ (complementary a b hb ho) r m w z d e l]
    simp only [shiftS,Int.sub_eq_add_neg,r]
  · intro e
    have q : m-r=2*b-d := e
    rw [g,heightSum _ _ (periodic a b hb ho) r m w z d q (by omega)]
    simp only [shiftS,Int.sub_eq_add_neg,r,w,z]

end Kite
