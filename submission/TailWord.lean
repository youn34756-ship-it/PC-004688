import WallIdentities

namespace Kite

theorem tail_floor {a b p q s : Int} (adj : Adjacent a b p q s)
    (i : Int) (lo : -q < i) (hi : i < q) :
    floorWord p q i = floorWord a b i -
      (if remWord a b i=0 ∧ s*i<0 then 1 else 0) := by
  have ha := adj.ha
  have hb := adj.hab
  have hq := adj.hq
  have qp : 0<q := by omega
  have bp : 0<b := by omega
  have si : -q < s*i ∧ s*i < q := by
    rcases adj.sign with e|e <;> rw [e] <;> omega
  have e := determinant_balance adj i
  have g := rem_range a b i bp
  have u := rem_range p q i qp
  have l := Int.mul_nonneg (Int.le_of_lt bp) u.1
  have h := Int.mul_lt_mul_of_pos_left u.2 bp
  have j := Int.mul_le_mul_of_nonneg_left
    (show remWord a b i ≤ b-1 by omega) (Int.le_of_lt qp)
  rw [Int.mul_sub,Int.mul_one,Int.mul_comm q b] at j
  have nn := Int.mul_nonneg (Int.le_of_lt qp) g.1
  have bq := Int.mul_pos bp qp
  have large := Int.mul_le_mul_of_nonneg_right (show 1 ≤ b by omega) (Int.le_of_lt qp)
  let v := floorWord p q i-floorWord a b i
  have upper : v ≤ 0 := by
    by_cases h' : 1 ≤ v
    · have := Int.mul_le_mul_of_nonneg_left h' (Int.le_of_lt bq)
      unfold v at *
      omega
    omega
  have lower : -1 ≤ v := by
    by_cases h' : v ≤ -2
    · have := Int.mul_le_mul_of_nonneg_left h' (Int.le_of_lt bq)
      unfold v at *
      omega
    omega
  by_cases z : remWord a b i=0
  · rw [z,Int.mul_zero] at e
    unfold v at *
    split
    · by_cases t : floorWord p q i-floorWord a b i=0
      · rw [t,Int.mul_zero] at e; omega
      omega
    · by_cases t : floorWord p q i-floorWord a b i= -1
      · rw [t] at e; omega
      omega
  have h' := Int.mul_le_mul_of_nonneg_left
    (show 1 ≤ remWord a b i by omega) (Int.le_of_lt qp)
  rw [ite_eq_right (by omega)]
  unfold v at *
  by_cases t : floorWord p q i-floorWord a b i= -1
  · rw [t] at e; omega
  omega

theorem tail_range {a b p q s : Int} (adj : Adjacent a b p q s) (m n D : Int)
    (lo : 0<D) (hi : D<2*b) (box : Admissible a b D m n) (hq : 6*b ≤ q)
    (i : Int) (l : squareR a b m n-6 ≤ i) (u : i ≤ eventZ a b m n 2+6) :
    floorWord p q i = floorWord a b i -
      (if remWord a b i=0 ∧ s*i<0 then 1 else 0) := by
  have ha := adj.ha
  have hb := adj.hab
  obtain ⟨_,hh,hk,lt,ht⟩ := box
  unfold squareT at lt ht
  unfold squareK at hk
  unfold squareH at hh
  apply tail_floor adj i <;> omega

theorem tail_close {a b p q s : Int} (adj : Adjacent a b p q s) (m n D : Int)
    (lo : 0<D) (hi : D<2*b) (box : Admissible a b D m n) (hq : 6*b ≤ q) :
    CloseWords a b p q m n := by
  intro i l u
  rw [tail_range adj m n D lo hi box hq i l u]
  split <;> omega

theorem tail_agree {a b p q s P Q : Int} (adj : Adjacent a b p q s)
    (alt : Adjacent a b P Q s) (m n D : Int)
    (lo : 0<D) (hi : D<2*b) (box : Admissible a b D m n)
    (hq : 6*b ≤ q) (hQ : 6*b ≤ Q) (i : Int)
    (l : squareR a b m n-6 ≤ i) (u : i ≤ eventZ a b m n 2+6) :
    floorWord p q i=floorWord P Q i := by
  rw [tail_range adj m n D lo hi box hq i l u,tail_range alt m n D lo hi box hQ i l u]

end Kite
