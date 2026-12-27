import Reversal

namespace Kite

def testRow (a b m j : Int) := j/2 - m*a/b

def testedEdge (a b m j l d : Int) : Prop :=
  let n := testRow a b m j
  if (floorWord a b m+j)%2=0 then arrow a b m n l d
  else arrow a b (m+l) (n+d) (-l) (-d)

theorem rem_eq (a b m : Int) (hb : 0<b) :
    remWord a b m=m*a-m*a/b*b := by
  unfold remWord
  rw [split_floor a b m hb,Int.mul_add,Int.add_mul]
  omega

theorem row_line (a b m n : Int) (hb : 0<b) :
    onLine (projection a b m n) ↔ 0 ≤ baseline a b m n := by
  have h : 0 ≤ (m*a+n*b)/b ↔ 0 ≤ m*a+n*b := by
    rw [Int.le_ediv_iff_mul_le hb,Int.zero_mul]
  rw [Int.add_mul_ediv_right _ _ (by omega)] at h
  simp only [projection,onLine,baseline]
  omega

theorem test_point (a b m j : Int) (hb : 0<b) :
    let P := projection a b m (testRow a b m j)
    testPoint a b m j = if (floorWord a b m+j)%2=0 then P else flip P := by
  have g := rem_range a b m hb
  unfold testPoint
  rw [decode_j _ _ _ hb g.1 g.2,rem_eq _ _ _ hb,split_floor _ _ _ hb]
  dsimp only [testRow,projection,flip]
  split <;> simp only [Prod.mk.injEq,Int.sub_mul] <;> omega

theorem tested_edge_iff (a b m j l d : Int) (ha : 0<a) (hb : a<b) (hj : 0≤j) :
    testedEdge a b m j l d ↔ PhysicalMove a b (testPoint a b m j) l d := by
  have line : onLine (projection a b m (testRow a b m j)) := by
    rw [row_line _ _ _ _ (by omega)]
    unfold baseline testRow
    omega
  unfold testedEdge
  rw [test_point _ _ _ _ (by omega)]
  dsimp only
  split
  · exact ⟨fun h => h.2,fun h => ⟨line,h⟩⟩
  · exact (incoming a b ha hb m _ l d line).symm

theorem pair_tests (a b m n l d : Int) :
    let j := 2*baseline a b m n
    let e := arrow a b m n l d
    let g := arrow a b (m+l) (n+d) (-l) (-d)
    (eps (floorWord a b m+j)=1 ∧ eps (floorWord a b m+(j+1))= -1 ∧
      (testedEdge a b m j l d ↔ e) ∧ (testedEdge a b m (j+1) l d ↔ g)) ∨
    (eps (floorWord a b m+j)= -1 ∧ eps (floorWord a b m+(j+1))=1 ∧
      (testedEdge a b m j l d ↔ g) ∧ (testedEdge a b m (j+1) l d ↔ e)) := by
  let j := 2*baseline a b m n
  have r : testRow a b m j=n := by unfold testRow j baseline; omega
  have s : testRow a b m (j+1)=n := by unfold testRow j baseline; omega
  dsimp only [testedEdge,eps]
  unfold j at r s
  rw [r,s]
  by_cases e : (floorWord a b m+2*baseline a b m n)%2=0
  · have h : ¬ (floorWord a b m+(2*baseline a b m n+1))%2=0 := by omega
    simp only [e,h,ite_false,ite_true]; grind only
  · have h : (floorWord a b m+(2*baseline a b m n+1))%2=0 := by omega
    simp only [e,h,ite_false,ite_true]; grind only

theorem arrow_short (a b : Int) (h : EvenSlope a b) (m n : Int)
    (line : onLine (projection a b m n)) :
    ∃ l d, (-1 ≤ l ∧ l ≤ 1) ∧ (-1 ≤ d ∧ d ≤ 1) ∧
      ∀ i k, arrow a b m n i k ↔ i=l ∧ k=d := by
  have ha := h.ha
  have hb := h.hab
  let j := 2*baseline a b m n
  have hz := (row_line _ _ _ _ (by omega)).mp line
  obtain ⟨k,hk,par⟩ : ∃ k : Int, (k=j ∨ k=j+1) ∧ (floorWord a b m+k)%2=0 := by
    by_cases u : (floorWord a b m+j)%2=0
    · exact ⟨j,.inl rfl,u⟩
    · exact ⟨j+1,.inr rfl,by omega⟩
  have kp : 0≤k := by unfold j at hk; omega
  have row : testRow a b m k=n := by unfold j baseline at hk; unfold testRow; omega
  obtain ⟨l,d,u,v,w,_⟩ := lift_test a b h m k kp
  refine ⟨l,d,u,v,?_⟩
  intro i r
  have g := (tested_edge_iff a b m k i r ha hb kp).trans (w i r)
  simpa only [testedEdge,par,ite_true,row] using g

end Kite
