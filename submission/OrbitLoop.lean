import Propagation

namespace Kite

def baseOut : Triangle := ⟨0,0,.bottom⟩

theorem base_outside (a b : Int) (h : EvenSlope a b) : ¬positivePath a b baseOut := by
  intro p
  have r := view_eq a b h root
  change (physicalHeights a b 0 0).1=2*col a b 0 0 at r
  rw [origin_ray _ _ h] at r
  have g := origin_arrows a b h
  have ne : ¬arrow a b (0+1) (0+1) (-1) (-1) := by
    intro w
    have := arrow_injective _ _ h _ _ _ _ _ _ _ _ w g.2 (by omega) (by omega)
    omega
  have l : flux a b 0 0 1 1=1 := by rw [flux,unit_yes g.1,unit_no ne];rfl
  have u := path_pos p
  rw [view_eq _ _ h] at u
  change 0<2*(col a b 0 0-flux a b 0 0 1 1) at u
  omega

theorem path_start (a b : Int) (h : EvenSlope a b) :
    mark (positivePath a b) root-mark (positivePath a b) baseOut=1 := by
  unfold mark
  rw [unit_yes (root_lit _ _ h),unit_no (base_outside _ _ h)];rfl

theorem orbit_corners {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    (i : Nat) : ∃ t, positivePath a b t ∧ cornerOf (v i) t := by
  have e := propagate h g (pos_part _ _ h) (path_start _ _ h) i
  unfold traceEdge at e
  have ne := Int.ne_of_gt (show 0 < gradient (mark (positivePath a b)) (v i).1 (v i).2
      ((v (i+1)).1-(v i).1) ((v (i+1)).2-(v i).2) by omega)
  obtain ⟨x,y,_,hx,_,t⟩ := incident _ _ _ _ (grad_short _ _ _ _ _ ne)
  rw [t] at e
  have := mark_cases (positivePath a b) x
  have := mark_cases (positivePath a b) y
  exact ⟨x,by grind only,hx⟩

theorem neighbor_exists {a b : Int} (h : EvenSlope a b) :
    ∃ p q s, Adjacent a b p q s := by
  obtain ⟨ha,hb,odd,p,q,s,det,sg⟩ := h
  let k := max 0 (b-q+1)
  obtain ⟨i,l,g⟩ : ∃ i : Int, k≤i ∧ (p+q+i)%2=1 := by
    by_cases e : (p+q+k)%2=1
    · exact ⟨k,by omega,e⟩
    exact ⟨k+1,by omega,by omega⟩
  have ik : 0≤i := by unfold k at l;omega
  have bi := Int.mul_le_mul_of_nonneg_right (show 1≤b by omega) ik
  have bq : b<q+b*i := by unfold k at l;omega
  have eq : b*(p+a*i)-a*(q+b*i)=s := by grind
  have pos := Int.mul_le_mul_of_nonneg_right (show 1≤a by omega) (show 0≤q+b*i by omega)
  have upper := Int.mul_le_mul_of_nonneg_right (show a+1≤b by omega) (show 0≤q+b*i by omega)
  rw [Int.add_mul] at upper
  have u : 0<p+a*i := by
    by_cases e : 0<p+a*i
    · exact e
    have := Int.mul_nonpos_of_nonneg_of_nonpos (show 0≤b by omega) (show p+a*i≤0 by omega)
    omega
  have v : p+a*i<q+b*i := by
    by_cases e : p+a*i<q+b*i
    · exact e
    have := Int.mul_le_mul_of_nonneg_left (show q+b*i≤p+a*i by omega) (show 0≤b by omega)
    omega
  have par := Int.mul_emod (a+b) i 2
  rw [odd,Int.one_mul,Int.add_mul] at par
  exact ⟨_,_,_,ha,hb,u,v,bq,odd,by omega,eq,sg⟩

def SimpleLoop (v : Nat → Vertex) (j : Nat) :=
  3≤j ∧ v j=(0,0) ∧ ∀ i k, i<k → k<j → v i≠v k

theorem closes {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v) :
    ∃ j, SimpleLoop v j := by
  obtain ⟨_,_,_,adj⟩ := neighbor_exists h
  exact orbit_simple_of_corners adj g (orbit_corners h g)

end Kite
