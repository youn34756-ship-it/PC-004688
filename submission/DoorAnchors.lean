import DoorLevel

namespace Kite

structure LowEnd (N : Int → Int) (a b : Int) : Prop where
  prev : N (-b-1)= -(a+b)-2
  neg : N (-b)= -(a+b)
  last : Last N (a+b) b

structure HighEnd (N : Int → Int) (a b : Int) : Prop where
  neg : N (-b)= -(a+b)-1
  next : N (-b+1)= -(a+b)+1
  last : Last N (a+b-1) (b-1)

theorem parent_end (a b : Int) (ha : 0<a) (hb : a<b) :
    LowEnd (floorWord a b) a b ∧ floorWord a b b=a+b := by
  have e := residue_certificate a b (-b-1) (-(a+b)-2) (b-a) (by omega) (by omega) (by grind)
  have f := residue_certificate a b (-b) (-(a+b)) 0 (by omega) (by omega) (by grind)
  have g := residue_certificate a b b (a+b) 0 (by omega) (by omega) (by grind)
  have := floor_rise a b ha hb b
  exact ⟨⟨e.1,f.1,by omega,by omega⟩,g.1⟩

theorem lower_end {a b p q s : Int} (adj : Adjacent a b p q s) (hs : s= -1) :
    LowEnd (floorWord p q) a b ∧ floorWord p q b=a+b-1 := by
  have hp := minus_p adj hs
  have hq := adj.hpq
  have hd := adj.det
  rw [hs] at hd
  have e := residue_certificate p q (-b-1) (-(a+b)-2) (q+1-p) (by omega) (by omega) (by grind)
  have f := residue_certificate p q (-b) (-(a+b)) 1 (by omega) (by omega) (by grind)
  have g := residue_certificate p q b (a+b-1) (q-1) (by omega) (by omega) (by grind)
  have u := residue_certificate p q (b+1) (a+b+1) (p-1) (by omega) (by omega) (by grind)
  exact ⟨⟨e.1,f.1,by omega,by omega⟩,g.1⟩

theorem higher_end {a b p q s : Int} (adj : Adjacent a b p q s) (hs : s=1) :
    HighEnd (floorWord p q) a b := by
  have hp := adj.hp
  have hq := adj.hpq
  have hd := adj.det
  rw [hs] at hd
  have f := residue_certificate p q (-b) (-(a+b)-1) (q-1) (by omega) (by omega) (by grind)
  have g := residue_certificate p q b (a+b) 1 (by omega) (by omega) (by grind)
  have u := floor_rise p q hp hq (b-1)
  rw [show b-1+1=b by omega] at u
  have w := residue_certificate p q (-b+1) (-(a+b)+1) (p-1) (by omega) (by omega) (by grind)
  refine ⟨f.1,w.1,?_,?_⟩
  · omega
  · rw [show b-1+1=b by omega]; omega

theorem at_end (u v a n r z : Int) (hu : 0 < u) (hv : u < v)
    (l : Last (floorWord u v) (2*a-2*n-floorWord u v a-2) r)
    (t : Last (floorWord u v) (floorWord u v r+2*(a-r)) z) :
    sectorPhi u v a n = S u v a+S u v z-S u v r-S u v (z-(a-r)) := by
  have hr : squareR u v a n=r :=
    last_unique _ (floor_rise u v hu hv) (back_last _ _ _ hu hv) l
  have hz : endIndex u v a (a-r) = z := by
    unfold endIndex
    rw [show a-(a-r)=r by omega]
    exact last_unique _ (floor_rise u v hu hv) (back_last _ _ _ hu hv) t
  unfold sectorPhi squareH
  dsimp only
  rw [hr,hz,potential,show a-(a-r)=r by omega]

theorem low_anchors (u v a b n l : Int) (hu : 0 < u) (hv : u < v)
    (e : LowEnd (floorWord u v) a b) (hl : l=1 ∨ l=2)
    (level : 2*a-2*n-floorWord u v a-2= -(a+b)+l-2) :
    sectorPhi u v a n =
      if l=1 then S u v a+S u v b-S u v (-b-1)-S u v (-a-1)
      else S u v a+S u v b-S u v (-b)-S u v (-a) := by
  obtain ⟨prev,neg,last⟩ := e
  split
  · rw [at_end u v a n (-b-1) b hu hv]
    · rw [show b-(a-(-b-1))= -a-1 by omega]
    · unfold Last
      rw [show -b-1+1= -b by omega]; omega
    · rw [prev,show -(a+b)-2+2*(a-(-b-1))=a+b by omega]
      exact last
  · rw [at_end u v a n (-b) b hu hv]
    · rw [show b-(a- -b)= -a by omega]
    · have := floor_rise u v hu hv (-b)
      unfold Last
      omega
    · rw [neg,show -(a+b)+2*(a- -b)=a+b by omega]
      exact last

theorem high_anchors (u v a b n l : Int) (hu : 0 < u) (hv : u < v)
    (e : HighEnd (floorWord u v) a b) (hl : l=1 ∨ l=2)
    (level : 2*a-2*n-floorWord u v a-2= -(a+b)+l-2) :
    sectorPhi u v a n = S u v a+S u v (b-1)-S u v (-b)-S u v (-a-1) := by
  obtain ⟨neg,nxt,last⟩ := e
  rw [at_end u v a n (-b) (b-1) hu hv]
  · rw [show b-1-(a- -b)= -a-1 by omega]
  · unfold Last
    omega
  · rw [neg,show -(a+b)-1+2*(a- -b)=a+b-1 by omega]
    exact last

end Kite
