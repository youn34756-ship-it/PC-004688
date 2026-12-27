import Budget

namespace Kite

theorem edit_sign (a b p q s i : Int)
    (row : TableRow a b p q s i) :
    let N := floorWord a b
    let T := floorWord p q
    T i=N i ∨
    (T i=N i-1 ∧ ((s*i= -b ∧ eps (N i)= -1) ∨
      ((s*i= -2*b ∨ s*i= -(b+q)) ∧ eps (N i)=1))) ∨
    (T i=N i+1 ∧ s*i=q ∧ eps (N i)=1) := by
  obtain ⟨h,e,_⟩ := row
  dsimp only
  unfold floorDelta at h
  unfold jumpDelta at e
  unfold eps at e ⊢
  split at h <;> split at e <;> grind

theorem edited_predecessor {a b p q s : Int} (adj : Adjacent a b p q s)
    (hb : 20≤b) (i : Int) (prev : TableRow a b p q s (i-1))
    (cur : TableRow a b p q s i) :
    let N := floorWord a b
    let T := floorWord p q
    (T i=N i-1 → N i=N (i-1)+2) ∧
    (T i=N i+1 → N i=N (i-1)+1 ∧ T (i-1)=N (i-1)) := by
  have h := edit_sign _ _ _ _ _ _ prev
  have g := edit_sign _ _ _ _ _ _ cur
  have e := backward_rise a b i adj.ha adj.hab
  have f := backward_rise p q i adj.hp adj.hpq
  have hq := adj.hq
  dsimp only at h g ⊢
  rw [Int.mul_sub,Int.mul_one] at h
  have hs := adj.sign
  unfold eps at h g
  grind

theorem edited_index {a b p q s : Int} (adj : Adjacent a b p q s)
    (t i : Int)
    (last : Last (floorWord a b) t i)
    (cur : TableRow a b p q s i) (succ : TableRow a b p q s (i+1)) :
    let T := floorWord p q
    let N := floorWord a b
    let x := backIndex p q t
    x=i ∨ (x=i-1 ∧ T i=t+1 ∧ N i=t) ∨ (x=i+1 ∧ T (i+1)=t ∧ N (i+1)=t+1) := by
  have h := edit_sign _ _ _ _ _ _ cur
  have g := edit_sign _ _ _ _ _ _ succ
  have h1 := adjoint p q i t adj.hp adj.hpq
  have h2 := adjoint p q (i+1) t adj.hp adj.hpq
  have h3 := adjoint p q (i-1) t adj.hp adj.hpq
  have h4 := adjoint p q (i+1+1) t adj.hp adj.hpq
  have v := backward_rise p q i adj.hp adj.hpq
  have w := floor_rise p q adj.hp adj.hpq (i+1)
  unfold Last at last
  dsimp only at h g ⊢
  omega

end Kite
