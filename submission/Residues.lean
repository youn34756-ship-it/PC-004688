import ReturnSum

namespace Kite

def remWord (a b i : Int) := i*(a+b) - floorWord a b i*b

def testY (a b m h j : Int) := remWord a b m + j*b - h*(a+b)

def testX (a b m h : Int) :=
  (endIndex a b m h + 1)*(a+b) - (floorWord a b (m-h)+2*h+1)*b

theorem rem_range (a b i : Int) (hb : 0 < b) :
    0 ≤ remWord a b i ∧ remWord a b i < b := by
  have h := quotient_pair (i*(a+b)) b hb
  rw [Int.add_mul,Int.one_mul] at h
  unfold remWord floorWord
  omega

theorem initial_y (a b m h : Int) :
    testY a b m h (firstTest a b m h) = remWord a b (m-h) := by
  unfold testY firstTest remWord
  simp only [Int.sub_mul]
  omega

theorem initial_iff (a b m h j : Int) (hb : 0 < b) :
    (0 ≤ testY a b m h j ∧ testY a b m h j < b) ↔ j = firstTest a b m h := by
  have e := initial_y a b m h
  have g := rem_range a b (m-h) hb
  constructor
  · intro u
    unfold testY at *
    have p := Int.mul_le_mul_of_nonneg_right (a := j) (b := firstTest a b m h - 1) (c := b)
    by_cases hl : j < firstTest a b m h
    · have r := p (by omega) (Int.le_of_lt hb)
      rw [Int.sub_mul,Int.one_mul] at r
      omega
    by_cases hh : firstTest a b m h < j
    · have r := Int.mul_le_mul_of_nonneg_right
        (show firstTest a b m h+1 ≤ j by omega) (Int.le_of_lt hb)
      rw [Int.add_mul,Int.one_mul] at r
      omega
    omega
  · intro eq
    rwa [eq,e]

theorem x_range (a b m h : Int) (ha : 0 < a) (hab : a < b) :
    0 ≤ testX a b m h ∧ testX a b m h < a+b := by
  have hb : 0 < b := by omega
  let t := floorWord a b (m-h)+2*h
  have q := quotient_pair ((t+1)*b-1) (a+b) (by omega)
  change endIndex a b m h * (a+b) ≤ (t+1)*b-1 ∧
    (t+1)*b-1 < (endIndex a b m h+1)*(a+b) at q
  rw [Int.add_mul (endIndex a b m h), Int.one_mul] at q
  unfold t at q
  rw [testX,Int.add_mul (endIndex a b m h),Int.one_mul]
  omega

theorem x_congruent (a b m h : Int) :
    testY a b m h (firstTest a b m h) + 2*h*a-b =
      testX a b m h + (m+h-endIndex a b m h-1)*(a+b) := by
  rw [initial_y]
  unfold remWord testX
  simp only [Int.sub_mul,Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_assoc]
  omega

theorem f_formula (a b m h : Int) (hb : 0 < b) :
    (testX a b m h + testY a b m h (firstTest a b m h) - remWord a b m - a) / b =
      floorWord a b (endIndex a b m h-h) - 2*floorWord a b (m-h) - 2*h + floorWord a b m := by
  rw [initial_y]
  have e : testX a b m h + remWord a b (m-h) - remWord a b m - a =
      (endIndex a b m h-h)*(a+b) + (-2*floorWord a b (m-h)-2*h+floorWord a b m)*b := by
    unfold remWord testX
    simp only [Int.sub_mul,Int.add_mul,Int.mul_add,Int.one_mul,Int.mul_assoc]
    omega
  rw [e,Int.add_mul_ediv_right _ _ (by omega)]
  unfold floorWord
  omega

theorem y_jump (a b i : Int) (ha : 0 < a) (hab : a < b) :
    remWord a b i < a ↔ floorWord a b i - floorWord a b (i-1) = 2 := by
  have u := floor_rise a b ha hab (i-1)
  rw [show i-1+1=i by omega] at u
  have p : floorWord a b (i-1) < floorWord a b i - 1 ↔ remWord a b i < a := by
    unfold remWord
    rw [show floorWord a b (i-1) = (i-1)*(a+b)/b from rfl,
      Int.ediv_lt_iff_lt_mul (by omega : 0 < b),Int.sub_mul,Int.sub_mul,Int.one_mul,Int.one_mul]
    omega
  omega

theorem x_jump (a b m h : Int) (ha : 0 < a) (hab : a < b) :
    b ≤ testX a b m h ↔ floorWord a b (endIndex a b m h+1) -
      (floorWord a b (m-h)+2*h) = 2 := by
  let z := endIndex a b m h
  let t := floorWord a b (m-h)+2*h
  have hh : Last (floorWord a b) t z := back_last _ _ _ ha hab
  have j := floor_rise a b ha hab z
  have p : t+2 ≤ floorWord a b (z+1) ↔ b ≤ testX a b m h := by
    rw [show floorWord a b (z+1) = (z+1)*(a+b)/b from rfl,Int.le_ediv_iff_mul_le (by omega : 0 < b)]
    change (t+2)*b ≤ _ ↔ b ≤ (z+1)*(a+b)-(t+1)*b
    rw [Int.add_mul t,Int.add_mul t,Int.one_mul]
    omega
  unfold Last at hh
  change _ ↔ floorWord a b (z+1)-t=2
  omega

end Kite
