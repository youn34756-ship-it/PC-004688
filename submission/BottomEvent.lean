import BigTop

namespace Kite

structure Rising (a b m r z t : Int) : Prop where
  step : floorWord a b (r+1)=floorWord a b r+2
  gap : floorWord a b (z+1)=levelAt a b m r+1
  option :
    let N := floorWord a b
    N (z-(m-r)+1)+N m=2*N r+2*(m-r)+2-(t-N r) ∧
    (t=N r+1 ∨ N (m+1)=N m+1)

def branchUp (a b m r z t k : Int) :=
  let N := floorWord a b
  let d := N (z-(m-r)+1)+N m-2*N r-2*(m-r)
  N r=t-k ∧ N (r+1)=N r+2 ∧ N (z+1)=levelAt a b m r+1 ∧
    ((k=0 ∧ d≥2 ∧ N (m+1)=N m+1) ∨ (k=1 ∧ d=1))

open Classical in
theorem up_test (a b m n k : Int) (ha : 0<a) (hb : a<b) (hk : k=0 ∨ k=1) :
    let r := squareR a b m n
    let z := Zidx a b m n
    diagonal a b m n k=if branchUp a b m r z (threshold a b m n 2) k then
      eps (floorWord a b r) else 0 := by
  classical
  let N := floorWord a b
  let r := squareR a b m n
  let z := Zidx a b m n
  let i := eventR a b m n k
  let j := eventZ a b m n k
  let t := threshold a b m n 2
  let v := threshold a b m n k
  have step : rise N := floor_rise a b ha hb
  have e : Last N t r := first_last _ _ _ _ ha hb
  have h : Last N v i := back_last _ _ _ ha hb
  have f : v=t+2-k := by unfold v t threshold;omega
  have eq : N i=v ∧ N i-N (i-1)=2 ↔ N r=t-k ∧ N (r+1)=N r+2 := by
    constructor
    · rintro ⟨l,b1⟩
      have u : Last N t (i-1) := by unfold Last;rw [Int.sub_add_cancel];omega
      have o := last_unique _ step u e
      rw [o,show i=r+1 by omega] at b1
      rw [show i=r+1 by omega] at l
      omega
    · rintro ⟨l,b1⟩
      have := step (r+1)
      have u : Last N v (r+1) := by unfold Last;omega
      rw [last_unique _ step h u,Int.add_sub_cancel];omega
  rw [event_diag _ _ _ _ _ (by omega)]
  dsimp only [diagTest]
  rw [Int.sub_sub_self]
  change (if N i=v then (if _ then eps (N i) else 0) else 0)=
    if branchUp a b m r z t k then eps (N r) else 0
  by_cases g : N i=v ∧ N i-N (i-1)=2
  · obtain ⟨u,w⟩ := eq.mp g
    have := step (r+1)
    have ir : i=r+1 := last_unique _ step h (by unfold Last;omega)
    have zj : j=z := by
      unfold j
      rw [event_back]
      change backIndex a b (N i+2*(m-i))=z
      rw [show N i+2*(m-i)=N r+2*(m-r) by rw [ir];omega]
      exact last_unique _ step (back_last _ _ _ ha hb) (second_last a b m n ha hb)
    have gap : N (z+1)>N r+2*(m-r) := (second_last _ _ _ _ ha hb).2
    have gg := step z
    have low : N z≤N r+2*(m-r) := (second_last _ _ _ _ ha hb).1
    have := step m
    have par : eps (N i)=eps (N r) := eps_equal _ _ (by rw [ir];omega)
    rw [ite_eq_left g.1,par]
    unfold i at ir
    unfold j at zj
    clear e h eq g f
    unfold N at *
    rw [ir,zj,Int.add_sub_cancel,show z-(m-(r+1))=z-(m-r)+1 by omega]
    unfold branchUp levelAt
    dsimp only
    split <;> split <;> omega
  · have l := mt eq.mpr g
    have ne : ¬branchUp a b m r z t k := fun a => l ⟨a.1,a.2.1⟩
    rw [ite_eq_right ne]
    split
    · next ti =>
        have ni : floorWord a b (eventR a b m n k)-floorWord a b (eventR a b m n k-1)≠2 :=
          fun e => g ⟨ti,e⟩
        split
        · next u =>
            rcases u with v|v|v
            · exact (ni v.2.2.1).elim
            · exact (ni v.2.2.1).elim
            · omega
        · rfl
    · rfl

end Kite
