import Residues

namespace Kite

def rightScore (a b m h j : Int) : Int :=
  let y := testY a b m h j
  let x := (y + 2*h*a - b) % (a+b)
  if 0 ≤ y ∧ y < b ∧ (y < a ∨ b ≤ x) ∧
    j%2 = ((x+y-remWord a b m-a)/b)%2 then eps (floorWord a b m+j) else 0

theorem right_nonfirst (a b m h j : Int) (hb : 0 < b) (hj : j ≠ firstTest a b m h) :
    rightScore a b m h j = 0 := by
  unfold rightScore
  dsimp only
  split
  · next hh => exact (hj ((initial_iff _ _ _ _ _ hb).mp ⟨hh.1,hh.2.1⟩)).elim
  · rfl

theorem right_first (a b m h : Int) (ha : 0 < a) (hab : a < b) :
    rightScore a b m h (firstTest a b m h) =
      changeAt (floorWord a b) m h (endIndex a b m h) := by
  have hb : 0 < b := by omega
  have hx := x_range a b m h ha hab
  have hy := (initial_iff a b m h _ hb).mpr rfl
  have hpar := parityTest (floorWord a b m) (floorWord a b (m-h))
    (floorWord a b (endIndex a b m h - h)) h (firstTest a b m h) rfl
  unfold rightScore
  dsimp only
  rw [x_congruent,Int.add_mul_emod_self_right,Int.emod_eq_of_lt hx.1 hx.2,
    f_formula a b m h hb,hpar.2]
  have yy : testY a b m h (firstTest a b m h) < a ↔
      floorWord a b (m-h)-floorWord a b (m-h-1) = 2 := by
    rw [initial_y,y_jump _ _ _ ha hab]
  simp only [changeAt,hy.1,hy.2,true_and,yy,x_jump a b m h ha hab,hpar.1]
  split <;> split <;> simp_all <;> omega

def running (a b m : Int) : Nat → Int
  | 0 => 0
  | k+1 => running a b m k + rightScore a b m k (firstTest a b m k)

theorem running_eq (a b m : Int) (ha : 0 < a) (hab : a < b) (k : Nat) :
    running a b m k = accumulated a b m k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [running,ih,right_first _ _ _ _ ha hab,accumulated]

theorem left_formula (a b m n : Int) (ha : 0 < a) (hab : a < b)
    (hz : -1 ≤ baseline a b m n) :
    let h := squareH a b m n
    2*running a b m h.toNat = potential (S a b) m h (endIndex a b m h) := by
  dsimp only
  rw [running_eq _ _ _ ha hab]
  exact square_total a b m n ha hab hz

end Kite
