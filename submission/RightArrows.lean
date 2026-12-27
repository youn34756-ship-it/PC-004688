import Nearest

namespace Kite

theorem right_criterion (a b x y s r l : Int) (_ha : 0<a) (hb : a<b)
    (hy : 0 ≤ y) (rule : MoveRule a b x y s r l) :
    l=1 ↔ 0 ≤ y ∧ y < b ∧ (y < a ∨ b ≤ x) ∧ s=1 := by
  unfold MoveRule at rule
  grind only

theorem rising_arrow (a b c j x y s r l : Int) (ha : 0<a) (hb : a<b)
    (hc : 0 ≤ c) (ht : c < b) (rule : MoveRule a b x y s r l) :
    l=1 ∧ vertical a b c j s r l=1 ↔
      s=1 ∧ x < b ∧ y < a ∧ (j%2=1 ∨ c+a < b) := by
  have f := (carry_range a b c 1 ha hb hc ht (by omega)).1 rfl
  unfold MoveRule at rule
  unfold vertical nextJ
  grind only

theorem falling_arrow (a b c j x y s r l : Int) (ha : 0<a) (hb : a<b)
    (hc : 0 ≤ c) (ht : c < b) (rule : MoveRule a b x y s r l) :
    l=1 ∧ vertical a b c j s r l= -1 ↔
      s=1 ∧ b ≤ x ∧ y < b ∧ j%2=0 ∧ b ≤ c+a := by
  have f := (carry_range a b c 1 ha hb hc ht (by omega)).1 rfl
  unfold MoveRule at rule
  unfold vertical nextJ
  grind only

theorem parity_ranges (u b : Int) (hb : 0<b) :
    (-b ≤ u → u < b → ((u/b)%2=0 ↔ 0 ≤ u)) ∧
    (-2*b ≤ u → u < b → ((u/b)%2=1 ↔ -b ≤ u ∧ u < 0)) ∧
    (-b ≤ u → u < 2*b → ((u/b)%2=0 ↔ 0 ≤ u ∧ u < b)) := by
  have g := unit_tests u b hb
  have h : -2 ≤ u/b ↔ -2*b ≤ u := Int.le_ediv_iff_mul_le hb
  have j : -1 ≤ u/b ↔ -1*b ≤ u := Int.le_ediv_iff_mul_le hb
  have k : u/b < 1 ↔ u < 1*b := Int.ediv_lt_iff_lt_mul hb
  have l : u/b < 2 ↔ u < 2*b := Int.ediv_lt_iff_lt_mul hb
  omega

def rawSelect (a b x y c k : Int) : Prop :=
  let u := x+y-c-a
  y < b ∧ ((k=0 ∧ x < b ∧ y < a ∧ 0 ≤ u ∧ c+a < b) ∨
       (k=1 ∧ x < b ∧ y < a ∧ -b ≤ u ∧ u < 0) ∨
       (k=2 ∧ b ≤ x ∧ 0 ≤ u ∧ u < b ∧ b ≤ c+a))

theorem diagonal_criterion (a b c j k x y s r l : Int) (ha : 0<a) (hb : a<b)
    (hc : 0 ≤ c) (ht : c < b) (hx : 0 ≤ x ∧ x < a+b) (hy : 0 ≤ y ∧ y < a+b)
    (rule : MoveRule a b x y s r l) (par : s=1 ↔ j%2=((x+y-c-a)/b)%2)
    (hk : 0 ≤ k ∧ k ≤ 2) (hj : j%2=k%2) :
    rawSelect a b x y c k ↔
      (l=1 ∧ vertical a b c j s r l = if k=2 then -1 else 1) := by
  have e := rising_arrow _ _ _ j _ _ _ _ _ ha hb hc ht rule
  have f := falling_arrow _ _ _ j _ _ _ _ _ ha hb hc ht rule
  have g := parity_ranges (x+y-c-a) b (by omega)
  unfold rawSelect
  dsimp only
  split
  · rw [f]
    omega
  · rw [e]
    omega

end Kite
