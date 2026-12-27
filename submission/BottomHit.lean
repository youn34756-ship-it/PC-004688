import BottomEvent

namespace Kite

theorem rising_iff (a b m n : Int) (ha : 0<a) (hb : a<b) :
    let r := squareR a b m n
    let z := Zidx a b m n
    let t := threshold a b m n 2
    Rising a b m r z t ↔ branchUp a b m r z t 0 ∨ branchUp a b m r z t 1 := by
  let r := squareR a b m n
  let z := Zidx a b m n
  let t := threshold a b m n 2
  have v : Last (floorWord a b) t r := first_last _ _ _ _ ha hb
  have range := last_bit _ (floor_rise a b ha hb) _ _ v
  have b0 := residue_balance a b m (m-r) (z+1-m) (by omega)
  dsimp only at b0
  rw [show m-(m-r)=r by omega,show r+(z+1-m)=z-(m-r)+1 by omega,
    show m+(z+1-m)=z+1 by omega] at b0
  change Rising a b m r z t ↔ _
  change _ ↔ branchUp a b m r z t 0 ∨ branchUp a b m r z t 1
  unfold branchUp levelAt
  dsimp only
  constructor
  · rintro ⟨u,h,c⟩;unfold levelAt at h;dsimp only at c;omega
  · intro e;constructor <;> (try dsimp only [levelAt]) <;> omega

def upDiag (a b m n : Int) := diagonal a b m n 0+diagonal a b m n 1

theorem up_value (a b m n : Int) (ha : 0<a) (hb : a<b) :
    let d := upDiag a b m n
    let r := squareR a b m n
    (d=0 ∨ d=eps (floorWord a b r)) ∧
      (d≠0 ↔ Rising a b m r (Zidx a b m n) (threshold a b m n 2)) := by
  dsimp only [upDiag]
  have eq := rising_iff a b m n ha hb
  dsimp only at eq
  rw [up_test a b m n 0 ha hb (.inl rfl),up_test a b m n 1 ha hb (.inr rfl),
    eq]
  have ne : eps (floorWord a b (squareR a b m n)) ≠ 0 := by unfold eps;split <;> omega
  split <;> split <;> first | omega | (unfold branchUp at *;dsimp only at *;omega)

theorem no_crossing (a b m n : Int) (ha : 0<a) (hb : a<b) :
    upDiag a b m n=0 ∨ diagonal a b m n 2=0 := by
  by_cases u : upDiag a b m n=0
  · exact .inl u
  have g := ((up_value a b m n ha hb).2.mp u).gap
  by_cases v : diagonal a b m n 2=0
  · exact .inr v
  have h := ((diag_hit a b m n (by omega)).2.mp v).gap
  omega

end Kite
