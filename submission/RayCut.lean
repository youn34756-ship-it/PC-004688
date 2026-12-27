import PhysicalGraph

namespace Kite

/- Coordinates X and Y are in eighths of the unit square. -/
noncomputable def rayUnit (a b m n X Y j : Int) : Int := by
  classical
  exact if ∃ d : Int, testedEdge a b m j 1 d ∧
      8*testRow a b m j + d*X < 8*n+Y then eps (floorWord a b m+j) else 0

def pulse (j t v : Int) := if j=t then v else 0

theorem ray_mask (X Y Z j d e : Int) (hx : 0 < X ∧ X < 8) (hy : 0 < Y ∧ Y < 8)
    (hd : -1 ≤ d ∧ d ≤ 1) (hp : d= -1 → j%2=0) :
    (if 8*(j/2-Z)+d*X < Y then e else 0) =
      (if j < 2*Z+2 then e else 0)
      - pulse j (2*Z) (if Y ≤ X ∧ d=1 then e else 0)
      - pulse j (2*Z+1) (if Y ≤ X ∧ d=1 then e else 0)
      + pulse j (2*Z+2) (if 8 < X+Y ∧ d= -1 then e else 0) := by
  unfold pulse
  have g : d= -1 ∨ d=0 ∨ d=1 := by omega
  rcases g with v|v|v <;> rw [v] <;> grind only

def diagWeight (a b m n X Y k : Int) : Int :=
  if k=2 then (if 8 < X+Y then ungrouped a b m n k else 0)
  else (if Y ≤ X then ungrouped a b m n k else 0)

theorem pulse_eq (a b m n X Y j k l d : Int) (hj : 0 ≤ j) (_hk : 0 ≤ k ∧ k ≤ 2)
    (sel : j%2=k%2 → (rawSelect a b (slotX a b m j) (slotY a b m j) (remWord a b m) k ↔
      l=1 ∧ d=if k=2 then -1 else 1)) :
    pulse j (2*baseline a b m n+k) (diagWeight a b m n X Y k) =
    pulse j (2*baseline a b m n+k)
      (if (if k=2 then 8 < X+Y else Y ≤ X) ∧ l=1 ∧ d=(if k=2 then -1 else 1)
       then eps (floorWord a b m+j) else 0) := by
  unfold pulse
  split
  · next e =>
      have r := sel (by omega)
      have g : ungrouped a b m n k = if l=1 ∧ d=(if k=2 then -1 else 1)
          then eps (floorWord a b m+j) else 0 := by
        unfold ungrouped
        dsimp only
        rw [← e,ite_eq_right (by omega)]
        unfold rawTest
        dsimp only
        unfold rawSelect slotX slotY at r
        dsimp only at r
        simp only [r]
      unfold diagWeight
      rw [g]
      grind only
  · rfl

theorem ray_split (a b : Int) (slope : EvenSlope a b) (m n X Y j : Int)
    (hx : 0 < X ∧ X < 8) (hy : 0 < Y ∧ Y < 8) (hj : 0 ≤ j) :
    let z := baseline a b m n
    let D := diagWeight a b m n X Y
    rayUnit a b m n X Y j =
      (if j < 2*z+2 then rightScore a b m (slot a b m j) j else 0)
      - pulse j (2*z+0) (D 0) - pulse j (2*z+1) (D 1) + pulse j (2*z+2) (D 2) := by
  classical
  obtain ⟨l,d,_,hd,g,f,p,u⟩ := lift_test a b slope m j hj
  have t (k : Int) (hk : 0 ≤ k ∧ k ≤ 2) :=
    pulse_eq a b m n X Y j k l d hj hk (u k hk)
  have r : rightScore a b m (slot a b m j) j =
      if l=1 then eps (floorWord a b m+j) else 0 := by
    unfold rightScore
    dsimp only
    unfold slotX slotY at f
    simp only [← f]
  have v : (∃ i : Int, testedEdge a b m j 1 i ∧ 8*testRow a b m j+i*X < 8*n+Y) ↔
      l=1 ∧ 8*(j/2-baseline a b m n)+d*X < Y := by
    simp only [tested_edge_iff _ _ _ _ _ _ slope.ha slope.hab hj,g,testRow,baseline]
    constructor
    · rintro ⟨i,⟨eq,rfl⟩,h⟩
      omega
    · intro h
      exact ⟨d,⟨by omega,rfl⟩,by omega⟩
  dsimp only
  unfold rayUnit
  simp only [v]
  rw [r,t 0 (by omega),t 1 (by omega),t 2 (by omega)]
  by_cases h : l=1
  · have mask := ray_mask X Y (baseline a b m n) j d (eps (floorWord a b m+j))
      hx hy hd (fun e => p ⟨h,e⟩)
    simpa [h] using mask
  · simp [h,pulse]

end Kite
