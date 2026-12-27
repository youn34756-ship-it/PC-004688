import TopHit

namespace Kite

variable {a b p q s m r z t x y : Int}


theorem Face.old_mid (f : Face a b p q s m r z t x y)
    (hit : Hit a b m r z t) (pos : eps (floorWord a b m)=1) :
    floorWord p q (m+1)=floorWord p q m+2 ∧
    floorWord p q (z-(m-r))=floorWord a b (z-(m-r)) ∧
    eps (floorWord p q (z-(m-r)))=1 := by
  have := f.le
  have u := f.safe (m+1) (by omega) (by omega) f.allow.m1
  have v := f.safe (z-(m-r)) (by omega) (by omega) f.allow.mid
  have := f.keep
  have := hit.step
  have := hit.middle
  unfold eps at pos u v ⊢
  grind

theorem Face.old_range (f : Face a b p q s m r z t x y)
    (hit : Hit a b m r z t) (pos : eps (floorWord a b m)=1) :
    (x=r ∧ levelAt p q m x=levelAt a b m r ∧ floorWord p q r=t) ∨
    (x=r ∧ levelAt p q m x=levelAt a b m r-1 ∧ 1≤slack b q s m r z) ∨
    (x=r-1 ∧ levelAt p q m x=levelAt a b m r+1 ∧ 1≤slack b q s m r z ∧
      eps (floorWord p q r)= -1 ∧ floorWord a b (z+1)≤floorWord p q (z+1)) := by
  have := f.le
  have h := f.rows r (by omega) (by omega)
  have j := f.rows (r+1) (by omega) (by omega)
  have er := edit_sign _ _ _ _ _ _ h
  have ez := edit_sign _ _ _ _ _ _ (f.rows (z+1) (by omega) (by omega))
  have tt := hit.exactT
  have g := hit.gap
  have em : eps (floorWord a b r)=1 := by rw [tt,eps_equal _ _ f.par,pos]
  have ev : eps (floorWord a b (z+1))=1 := by
    rw [g,eps_equal _ (floorWord a b r) (by unfold levelAt;omega),em]
  have hq := f.adj.hq
  rcases f.shift with e|⟨e,h1,_⟩|⟨_,h1,h2⟩
  · rw [e];unfold levelAt
    have := f.fx
    rw [e] at this
    have := this.1
    have := f.allow.left
    omega
  · have eq : s*r=q := by omega
    have k := (edited_predecessor f.adj f.hb r (f.rows (r-1) (by omega) (by omega)) h).2
      (by omega)
    have odd : s*(z+1)≠ -b := by
      intro u
      have w := (f.rows (z+1) (by omega) (by omega)).2.1
      rw [u] at w
      unfold jumpDelta at w
      have := eps_range (floorWord p q (z+1))
      grind
    have l := f.allow.far eq odd
    have := f.allow.apart eq
    refine .inr (.inr ⟨e,?_,l,?_,?_⟩)
    · rw [e];unfold levelAt;omega
    · unfold eps at em ⊢;grind
    · omega
  · have u := (edited_predecessor f.adj f.hb (r+1)
      (by rw [Int.add_sub_cancel];exact h) j).1 (by omega)
    rw [Int.add_sub_cancel] at u
    omega

end Kite
