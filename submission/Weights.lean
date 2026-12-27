import Flux

namespace Kite

noncomputable def weight (a b m j d : Int) :=
  if j<0 then 0 else eps (floorWord a b m+j)*unitOf (testedEdge a b m j 1 d)

theorem pair_weight (a b : Int) (h : EvenSlope a b) (m n d : Int) :
    let j := 2*baseline a b m n
    weight a b m j d+weight a b m (j+1) d=flux a b m n 1 d := by
  dsimp only
  unfold weight
  by_cases hz : baseline a b m n<0
  · rw [flux_zero _ _ _ _ h hz,ite_eq_left (by omega),ite_eq_left (by omega)];rfl
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  rcases pair_tests a b m n 1 d with ⟨x,y,p,q⟩|⟨x,y,p,q⟩ <;>
    rw [x,y,unit_congr p,unit_congr q,flux] <;> omega

theorem weights_score (a b : Int) (h : EvenSlope a b) (m j : Int) (hj : 0≤j) :
    weight a b m j (-1)+weight a b m j 0+weight a b m j 1 =
      rightScore a b m (slot a b m j) j := by
  obtain ⟨l,d,_,hd,g,f,_,_⟩ := lift_test a b h m j hj
  have e (k : Int) := (tested_edge_iff a b m j 1 k h.ha h.hab hj).trans (g 1 k)
  have r : rightScore a b m (slot a b m j) j =
      if l=1 then eps (floorWord a b m+j) else 0 := by
    unfold rightScore
    dsimp only
    unfold slotX slotY at f
    simp only [← f]
  rw [r]
  have v : d= -1 ∨ d=0 ∨ d=1 := by omega
  rcases v with rfl|rfl|rfl <;> by_cases w : l=1 <;> simp [weight,unitOf,e,show ¬j<0 by omega,w,eq_comm]

theorem low_odd (a b : Int) (h : EvenSlope a b) (m n : Int) :
    weight a b m (2*baseline a b m n+1) (-1)=0 := by
  unfold weight
  split
  · rfl
  · next hj =>
      obtain ⟨l,d,_,_,g,_,p,_⟩ := lift_test a b h m (2*baseline a b m n+1) (by omega)
      rw [unit_no,Int.mul_zero]
      intro e
      have t := (g _ _).mp ((tested_edge_iff _ _ _ _ _ _ h.ha h.hab (by omega)).mp e)
      have := p (by omega)
      omega

theorem diag_weight (a b : Int) (h : EvenSlope a b) (m n k : Int)
    (hk : 0≤k ∧ k≤2) :
    ungrouped a b m n k=weight a b m (2*baseline a b m n+k) (if k=2 then -1 else 1) := by
  let j := 2*baseline a b m n+k
  by_cases hj : j<0
  · simp only [ungrouped,weight,show 2*baseline a b m n+k<0 from hj,ite_true]
  obtain ⟨l,d,_,_,g,_,_,u⟩ := lift_test a b h m j (by omega)
  have r := u k hk (by unfold j;omega)
  have t := (tested_edge_iff a b m j 1 (if k=2 then -1 else 1) h.ha h.hab (by omega)).trans (g _ _)
  unfold ungrouped weight
  dsimp only
  rw [ite_eq_right hj,ite_eq_right hj,unit_congr t]
  unfold rawTest
  dsimp only
  unfold rawSelect slotX slotY at r
  dsimp only at r
  unfold j at r
  simp only [r]
  unfold unitOf
  grind

end Kite
