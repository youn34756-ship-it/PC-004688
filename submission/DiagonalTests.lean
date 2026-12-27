import TestSum

namespace Kite

theorem c_jump (a b m : Int) (ha : 0 < a) (hab : a < b) :
    b ≤ remWord a b m+a ↔ floorWord a b (m+1)-floorWord a b m = 2 := by
  have j := floor_rise a b ha hab m
  have u : floorWord a b m+2 ≤ floorWord a b (m+1) ↔ b ≤ remWord a b m+a := by
    rw [show floorWord a b (m+1) = (m+1)*(a+b)/b from rfl,
        Int.le_ediv_iff_mul_le (by omega : 0 < b),Int.add_mul,Int.add_mul m,Int.one_mul]
    unfold remWord
    omega
  omega

def rawTest (a b m h j k : Int) : Int :=
  let y := testY a b m h j
  let x := (y + 2*h*a - b) % (a+b)
  let c := remWord a b m
  let u := x+y-c-a
  if y < b ∧ ((k=0 ∧ x < b ∧ y < a ∧ 0 ≤ u ∧ c+a < b) ∨
       (k=1 ∧ x < b ∧ y < a ∧ -b ≤ u ∧ u < 0) ∨
       (k=2 ∧ b ≤ x ∧ 0 ≤ u ∧ u < b ∧ b ≤ c+a)) then eps (floorWord a b m+j)
  else 0

def diagTest (N : Int → Int) (m h z k : Int) : Int :=
  let r := m-h
  let A := N r - N (r-1)
  let B := N (z+1) - (N r+2*h)
  let C := N (m+1) - N m
  let f := N (z-h) - 2*N r - 2*h + N m
  if (k=0 ∧ B ≠ 2 ∧ A=2 ∧ 0 ≤ f ∧ C ≠ 2) ∨
      (k=1 ∧ B ≠ 2 ∧ A=2 ∧ f= -1) ∨
      (k=2 ∧ B=2 ∧ f=0 ∧ C=2) then eps (N r)
  else 0

theorem unit_tests (u b : Int) (hb : 0 < b) :
    (0 ≤ u ↔ 0 ≤ u/b) ∧ (-b ≤ u ∧ u < 0 ↔ u/b= -1) ∧
      (0 ≤ u ∧ u < b ↔ u/b=0) := by
  have e : 0 ≤ u/b ↔ 0*b ≤ u := Int.le_ediv_iff_mul_le hb
  have f : -1 ≤ u/b ↔ -1*b ≤ u := Int.le_ediv_iff_mul_le hb
  have g : u/b < 1 ↔ u < 1*b := Int.ediv_lt_iff_lt_mul hb
  simp only [Int.zero_mul,Int.neg_mul,Int.one_mul] at e f g
  omega

theorem raw_first (a b m h k : Int) (ha : 0 < a) (hab : a < b) :
    rawTest a b m h (firstTest a b m h) k =
      diagTest (floorWord a b) m h (endIndex a b m h) k := by
  have hb : 0 < b := by omega
  have hx := x_range a b m h ha hab
  have hy := (initial_iff a b m h _ hb).mpr rfl
  have yy : testY a b m h (firstTest a b m h) < a ↔
      floorWord a b (m-h)-floorWord a b (m-h-1) = 2 := by
    rw [initial_y,y_jump _ _ _ ha hab]
  have u := unit_tests (testX a b m h + testY a b m h (firstTest a b m h) -
    remWord a b m - a) b hb
  rw [f_formula _ _ _ _ hb] at u
  have ep : eps (floorWord a b m+firstTest a b m h) = eps (floorWord a b (m-h)) := by
    unfold eps firstTest
    split <;> split <;> omega
  unfold rawTest diagTest
  dsimp only
  rw [x_congruent,Int.add_mul_emod_self_right,Int.emod_eq_of_lt hx.1 hx.2,ep]
  have xc := x_jump a b m h ha hab
  have cc := c_jump a b m ha hab
  simp only [hy.2,true_and,yy,← xc,← cc,← u.1,← u.2.1,← u.2.2,ne_eq,Int.not_le,and_assoc]

def diag (a b m j k : Int) : Int :=
  let h := cut a b m j
  if j = firstTest a b m h then diagTest (floorWord a b) m h (endIndex a b m h) k
  else 0

theorem exact_test (a b m j k : Int) (ha : 0 < a) (hab : a < b) :
    rawTest a b m (slot a b m j) j k = diag a b m j k := by
  unfold diag
  dsimp only
  split
  · next e =>
      have h := congrArg (slot a b m) e
      rw [slot_first _ _ _ _ ha hab] at h
      rw [h,← raw_first _ _ _ _ _ ha hab]
      exact congrArg (fun i => rawTest a b m (cut a b m j) i k) e
  · next e =>
      have h := missed _ _ _ _ ha hab e
      simp only [rawTest,h,false_and,ite_false]

end Kite
