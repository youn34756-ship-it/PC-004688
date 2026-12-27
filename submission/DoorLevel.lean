import Interior

namespace Kite

def doorY (a b : Int) := (2*a*b+b*b-a*a)/(2*b)
def doorBit (a b : Int) := 2*a+b-a*a/b-2*doorY a b

theorem door_level {a b p q s : Int} (adj : Adjacent a b p q s) :
    0 ≤ doorY a b ∧ (doorBit a b=1 ∨ doorBit a b=2) ∧
    (doorBit a b=2 → eps (floorWord a b a)= -1) ∧
    2*a-2*doorY a b-floorWord a b a-2= -(a+b)+doorBit a b-2 := by
  have ha := adj.ha
  have hb := adj.hab
  have ho := adj.oddU
  have pos : 0 < b := by omega
  have h := split_floor a b a pos
  have r := quotient_pair (a*a) b pos
  rw [Int.add_mul,Int.one_mul] at r
  have ne : a*a ≠ a*a/b*b := by
    intro eq
    apply noninteger adj a (a*a/b+a) ha hb
    grind
  have d : doorY a b*(2*b) ≤ 2*a*b+b*b-a*a ∧
      2*a*b+b*b-a*a < (doorY a b+1)*(2*b) :=
    quotient_pair _ _ (by omega)
  rw [Int.add_mul (doorY a b),Int.one_mul] at d
  have lo : 0 ≤ doorY a b := by
    unfold doorY
    rw [Int.le_ediv_iff_mul_le (by omega : 0 < 2*b),Int.zero_mul]
    have w := Int.mul_lt_mul_of_pos_right hb ha
    have v := Int.mul_lt_mul_of_pos_left hb pos
    have u := Int.mul_pos ha pos
    rw [Int.mul_comm b a] at w v
    rw [Int.mul_assoc]
    omega
  have e : doorBit a b*b = (2*a*b+b*b-a*a-doorY a b*(2*b))+(a*a-a*a/b*b) := by
    unfold doorBit
    grind
  have bound : 0 < doorBit a b*b ∧ doorBit a b*b < 3*b := by omega
  have l : 1 ≤ doorBit a b := by
    by_cases g : doorBit a b ≤ 0
    · have := Int.mul_le_mul_of_nonneg_right g (Int.le_of_lt pos)
      omega
    omega
  have u : doorBit a b < 3 := by
    by_cases g : 3 ≤ doorBit a b
    · have := Int.mul_le_mul_of_nonneg_right g (Int.le_of_lt pos)
      omega
    omega
  refine ⟨lo,by omega,?_,?_⟩
  · unfold eps doorBit
    intro hg
    split <;> omega
  · unfold doorBit
    omega

theorem door_baselines {a b p q s : Int} (adj : Adjacent a b p q s) :
    0 ≤ baseline a b a (doorY a b) ∧ 0 ≤ baseline p q a (doorY a b) := by
  have ha := adj.ha
  have hb := adj.hab
  have hp := adj.hp
  have hq := adj.hq
  have v := (door_level adj).1
  have u := Int.mul_pos ha ha
  have w := Int.mul_pos ha hp
  have e : 0 ≤ a*a/b := by
    rw [Int.le_ediv_iff_mul_le (by omega : 0 < b),Int.zero_mul]; omega
  have f : 0 ≤ a*p/q := by
    rw [Int.le_ediv_iff_mul_le (by omega : 0 < q),Int.zero_mul]; omega
  unfold baseline
  omega

theorem minus_p {a b p q s : Int} (adj : Adjacent a b p q s) (hs : s= -1) : 1<p := by
  obtain ⟨ha,hab,hp,hpq,hq,hu,hv,det,_⟩ := adj
  by_cases e : 1<p
  · exact e
  rw [show p=1 by omega,Int.mul_one] at det
  have a1 : a=1 := by
    by_cases h : 2 ≤ a
    · have := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ q by omega)
      omega
    omega
  rw [a1,Int.one_mul] at det
  omega

end Kite
