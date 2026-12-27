import TopGain

namespace Kite

variable {a b p q s m r z t x y : Int}


set_option maxHeartbeats 1600000

theorem Face.new_range (f : Face a b p q s m r z t x y)
    (hit : Hit p q m x y t) (neg : eps (floorWord p q m)= -1) :
    (x=r ∧ floorWord a b r=t ∧ (y=z ∨
      (y=z+1 ∧ 1≤slack b q s m r z))) ∨
    (x=r ∧ y=z+1 ∧ 1≤slack b q s m r z) ∨ (x=r+1 ∧ y=z) := by
  have := f.le
  have h := f.rows r (by omega) (by omega)
  have j := f.rows (r+1) (by omega) (by omega)
  have er := edit_sign _ _ _ _ _ _ h
  have ez := edit_sign _ _ _ _ _ _ (f.rows (z+1) (by omega) (by omega))
  have ec := edit_sign _ _ _ _ _ _ (f.rows z (by omega) (by omega))
  have es := edit_sign _ _ _ _ _ _ (f.rows (z+2) (by omega) (by omega))
  have emin : floorWord a b (z+2)-1 ≤ floorWord p q (z+2) := by omega
  clear es
  have emax : floorWord p q z ≤ floorWord a b z+1 := by omega
  have stip : s*z≠q → floorWord p q z ≤ floorWord a b z := by omega
  clear ec
  have tt := hit.exactT
  have g := hit.gap
  have em : eps t= -1 := by rw [eps_equal _ _ f.par,← f.keep,neg]
  have z1 := f.fz.1
  have z2 := f.fz.2
  have z3 := floor_rise a b f.adj.ha f.adj.hab z
  have z4 := floor_rise a b f.adj.ha f.adj.hab (z+1)
  rw [show z+1+1=z+2 by omega] at z4
  have zp : floorWord p q y=levelAt p q m x := by
    have := f.fy.1
    have := floor_rise p q f.adj.hp f.adj.hpq y
    omega
  have cmp (i : Int) : i≤y ↔ floorWord p q i ≤ levelAt p q m x := by
    have e := (adjoint p q i (levelAt p q m x) f.adj.hp f.adj.hpq).symm
    rw [last_unique _ (floor_rise p q f.adj.hp f.adj.hpq)
      (back_last _ _ _ f.adj.hp f.adj.hpq) f.fy] at e
    exact e
  have a1 := cmp (z+1)
  have a2 := cmp (z+2)
  have lower (i : Int) : floorWord p q i≤levelAt p q m x+1 → i≤y := by
    intro l
    by_cases u : y+1≤i
    · have := rise_distance _ (floor_rise p q f.adj.hp f.adj.hpq) (y+1) i u
      omega
    omega
  have low0 := lower z
  have low1 := lower (z+1)
  have ev : eps (floorWord p q y)= -1 := by
    rw [zp,eps_equal _ t (by unfold levelAt;omega),em]
  have hq := f.adj.hq
  rcases f.shift with e|⟨_,tr,l⟩|⟨e,h1,h2⟩
  · rw [e] at tt
    have eq : levelAt p q m x=levelAt a b m r+(t-floorWord a b r) := by
      rw [e];unfold levelAt;omega
    have l := f.fr.1
    have h0 : t=floorWord a b r ∨ (t=floorWord a b r+1 ∧ s*r=q) := by omega
    have no : y<z+2 := by
      by_cases n : y<z+2
      · exact n
      have j1 := rise_distance _ (floor_rise p q f.adj.hp f.adj.hpq) (z+2) y (by omega)
      have j2 : floorWord p q (z+2)=floorWord a b (z+2)-1 := by omega
      have j3 : floorWord a b (z+2)=floorWord a b (z+1)+1 := by omega
      have := (edited_predecessor f.adj f.hb (z+2)
        (f.rows _ (by omega) (by omega)) (f.rows _ (by omega) (by omega))).1 j2
      rw [show z+2-1=z+1 by omega] at this
      omega
    clear er z4
    rcases h0 with v|⟨v,u⟩
    · refine .inl ⟨e,v.symm,?_⟩
      by_cases yy : y=z
      · exact .inl yy
      have yz : y=z+1 := by omega
      rw [yz] at zp ev
      have eh : eps (floorWord a b (z+1))=1 := by
        have k1 : floorWord a b (z+1)=floorWord p q (z+1)+1 := by omega
        unfold eps at ev ⊢;grind
      exact .inr ⟨yz,f.allow.right (by omega)⟩
    · have ne : s*(z+1)≠q := by
        rcases f.adj.sign with hs|hs <;> rw [hs] at u ⊢ <;> omega
      have yz : y=z+1 := by omega
      rw [yz] at ev zp
      have lo : s*(z+1)≠ -b := by
        intro bad
        have w := (f.rows (z+1) (by omega) (by omega)).2.1
        rw [bad] at w
        unfold jumpDelta at w
        have := eps_range (floorWord a b (z+1))
        grind
      exact .inr (.inl ⟨e,yz,f.allow.far u lo⟩)
  · rw [← l] at em
    omega
  · clear er a2 low1 z4
    have u := (edited_predecessor f.adj f.hb (r+1)
      (by rw [Int.add_sub_cancel];exact h) j).1 (by omega)
    rw [Int.add_sub_cancel] at u
    have v := edit_sign _ _ _ _ _ _ j
    have et : eps (floorWord a b (r+1))=1 := by
      unfold eps at em ⊢;grind
    have := f.allow.separate (by omega)
    have eq : levelAt p q m x=levelAt a b m r-1 := by
      rw [e];unfold levelAt;omega
    exact .inr (.inr ⟨e,by omega⟩)

end Kite
