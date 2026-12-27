import DoorAnchors

namespace Kite

theorem low_value (u v a b n l : Int) (hu : 0 < u) (hv : u < v)
    (endpt : LowEnd (floorWord u v) a b) (hl : l=1 ∨ l=2)
    (level : 2*a-2*n-floorWord u v a-2= -(a+b)+l-2)
    (mid : S u v a-S u v (-a-1)=1)
    (alt : l=2 → S u v a-S u v (-a)=0)
    (far : S u v (b-1)-S u v (-b)=1) (ho : (a+b)%2=1) :
    sectorPhi u v a n = 1+eps (floorWord u v b) := by
  have law : prefixLaw (S u v) (floorWord u v) := prefix_law _
  have lo := law (-b)
  have hi := law b
  rw [endpt.neg,show eps (-(a+b))= -1 by unfold eps; split <;> omega] at lo
  rw [low_anchors u v a b n l hu hv endpt hl level]
  split
  · omega
  · have := alt (by omega)
    omega

theorem door_phi {a b p q s : Int} (adj : Adjacent a b p q s) :
    sectorPhi a b a (doorY a b) = 0 ∧ sectorPhi p q a (doorY a b) = 2 := by
  have ha := adj.ha
  have hb := adj.hab
  have hp := adj.hp
  have hq := adj.hpq
  have ho := adj.oddU
  obtain ⟨_,bit,odd,level⟩ := door_level adj
  have lev := level
  rw [← interior_agree adj a (by omega) hb] at lev
  have near := central_pair adj a (by omega) hb
  have alt := near_door adj
  have far := central_pair adj (b-1) (by omega) (by omega)
  rw [show -(b-1)-1= -b by omega] at far
  constructor
  · obtain ⟨endpt,right⟩ := parent_end a b ha hb
    rw [low_value _ _ _ _ _ _ ha hb endpt bit level near.1
        (fun e => by have := odd e; omega) far.1 ho,right]
    unfold eps
    split <;> omega
  · rcases adj.sign with hs|hs
    · rw [high_anchors _ _ _ _ _ _ hp hq (higher_end adj hs) bit lev]
      exact door _ _ _ near.2 far.2
    · obtain ⟨endpt,right⟩ := lower_end adj hs
      rw [low_value _ _ _ _ _ _ hp hq endpt bit lev near.2
          (fun e => by have := odd e; omega) far.2 ho,right]
      unfold eps
      split <;> omega

theorem door_separation (a b p q : Int) (ha : 0<a) (hab : a<b) (hp : 0<p)
    (hpq : p<q) (hbq : b<q) (hu : a*b%2=0) (hv : p*q%2=0)
    (hd : a*q-p*b=1 ∨ a*q-p*b= -1) :
    let j := (2*a*b+b*b-a*a)/(2*b)
    (testHeights a b a j).1=0 ∧ (testHeights p q a j).1=2 := by
  rw [Int.mul_comm p b] at hd
  have adj := from_even a b p q (b*p-a*q) ha hab hp hpq hbq hu hv rfl (by omega)
  obtain ⟨left,right⟩ := door_phi adj
  obtain ⟨h,g⟩ := door_baselines adj
  change (testHeights a b a (doorY a b)).1=0 ∧ (testHeights p q a (doorY a b)).1=2
  rw [all_sectors _ _ _ _ ha hab,all_sectors _ _ _ _ hp hpq]
  unfold sectors
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  exact ⟨left,right⟩

end Kite
