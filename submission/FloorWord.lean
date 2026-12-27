import Nesting

namespace Kite

def floorWord (a b i : Int) := i*(a+b)/b
def backIndex (a b t : Int) := ((t+1)*b-1)/(a+b)

theorem quotient_pair (x y : Int) (hy : 0 < y) :
    x/y*y ≤ x ∧ x < (x/y+1)*y :=
  ⟨Int.ediv_mul_le _ (by omega),(Int.ediv_lt_iff_lt_mul hy).mp (by omega)⟩

theorem floor_rise (a b : Int) (ha : 0 < a) (hab : a < b) :
    rise (floorWord a b) := by
  intro i
  have hb : 0 < b := by omega
  unfold floorWord
  have h := quotient_pair (i*(a+b)) b hb
  rw [Int.add_mul,Int.one_mul] at h
  have lo : i*(a+b)/b + 1 ≤ (i+1)*(a+b)/b := by
    rw [Int.le_ediv_iff_mul_le hb,Int.add_mul,Int.add_mul,Int.one_mul,Int.one_mul]
    omega
  have hi : (i+1)*(a+b)/b < i*(a+b)/b + 3 := by
    rw [Int.ediv_lt_iff_lt_mul hb,Int.add_mul,Int.add_mul,Int.one_mul]
    omega
  omega

theorem adjoint (a b i t : Int) (ha : 0 < a) (hab : a < b) :
    floorWord a b i ≤ t ↔ i ≤ backIndex a b t := by
  unfold floorWord backIndex
  rw [show i*(a+b)/b ≤ t ↔ i*(a+b)/b < t+1 by omega,
      Int.ediv_lt_iff_lt_mul (by omega : 0 < b),
      Int.le_ediv_iff_mul_le (by omega : 0 < a+b)]
  omega

theorem back_last (a b t : Int) (ha : 0 < a) (hab : a < b) :
    Last (floorWord a b) t (backIndex a b t) := by
  refine ⟨(adjoint _ _ _ _ ha hab).mpr (by omega),?_⟩
  apply Int.not_le.mp
  rw [adjoint _ _ _ _ ha hab]
  omega

theorem last_unique (N : Int → Int) (h : rise N) {t i j : Int}
    (hi : Last N t i) (hj : Last N t j) : i = j := by
  have mono (x y : Int) (hxy : x ≤ y) : N x ≤ N y := by
    obtain ⟨k,hk⟩ : ∃ k : Nat, y = x+k := ⟨(y-x).toNat,by omega⟩
    subst y
    clear hxy
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Int.natCast_succ,← Int.add_assoc]
      have := h (x+k)
      omega
  unfold Last at *
  by_cases hij : i = j
  · exact hij
  by_cases hl : i < j
  · have := mono (i+1) j (by omega)
    omega
  have := mono (j+1) i (by omega)
  omega

theorem floor_shift (a b i : Int) (hb : 0 < b) :
    floorWord a b (i+b) = floorWord a b i + (a+b) := by
  unfold floorWord
  rw [Int.add_mul,Int.mul_comm b,Int.add_mul_ediv_right _ _ (by omega)]

theorem eps_shift (a b i : Int) (hb : 0 < b) (ho : (a+b)%2 = 1) :
    eps (floorWord a b (i+b)) = - eps (floorWord a b i) := by
  rw [floor_shift a b i hb]
  unfold eps
  split <;> split <;> omega

end Kite
