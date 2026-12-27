import ShortStep

namespace Kite

def projection (a b m n : Int) : Point := (m*a+n*b,(m+n)%2-1)
def sq (l d : Int) := l*l+d*d
def nearest (a b : Int) (x y : Point) (l d : Int) :=
  moved x a b l d=y ∧ ∀ i k : Int, moved x a b i k=y →
    (i=l ∧ k=d) ∨ sq l d < sq i k

theorem physical_projection (a b m n : Int) :
    physical b (projection a b m n)=(2*a*m+2*b*n+1,b*eps (m+n+1)) := by
  simp only [physical,projection,eps,Prod.mk.injEq]
  constructor
  · grind
  · apply congrArg (fun w => b*w)
    split <;> omega

theorem move_projection (a b m n l d : Int) :
    moved (projection a b m n) a b l d = projection a b (m+l) (n+d) := by
  simp only [projection,moved,Prod.mk.injEq]
  constructor
  · grind
  · omega

theorem lattice_fiber (a b p q s : Int) (hd : b*p-a*q=s) (hs : s=1 ∨ s= -1)
    (ho : (a+b)%2=1) (x : Point) (l d i k : Int)
    (e : moved x a b i k=moved x a b l d) :
    ∃ w : Int, i-l=w*b ∧ k-d= -w*a ∧ w%2=0 := by
  simp only [moved,Prod.mk.injEq] at e
  have f : (i-l)*a+(k-d)*b=0 := by
    rw [Int.sub_mul,Int.sub_mul]
    omega
  let w := s*((i-l)*p+(k-d)*q)
  have g : i-l=w*b := by unfold w; grind
  have h : k-d= -w*a := by unfold w; grind
  refine ⟨w,g,h,?_⟩
  have m := Int.mul_emod w (a+b) 2
  rw [ho,Int.mul_one,Int.mul_add,← g] at m
  rw [Int.neg_mul] at h
  omega

theorem nearest_small (a b p q s : Int) (ha : 0<a) (hb : a<b)
    (hd : b*p-a*q=s) (hs : s=1 ∨ s= -1) (ho : (a+b)%2=1)
    (x : Point) (l d : Int) (hl : -1 ≤ l ∧ l ≤ 1) (hd' : -1 ≤ d ∧ d ≤ 1) :
    nearest a b x (moved x a b l d) l d := by
  refine ⟨rfl,?_⟩
  intro i k e
  obtain ⟨w,g,h,u⟩ := lattice_fiber a b p q s hd hs ho x l d i k e
  by_cases hw : w=0
  · rw [hw] at g h
    omega
  have large : i ≤ -3 ∨ 3 ≤ i := by
    by_cases wn : w < 0
    · have := Int.mul_le_mul_of_nonneg_right (show w ≤ -2 by omega) (show 0 ≤ b by omega)
      omega
    · have := Int.mul_le_mul_of_nonneg_right (show 2 ≤ w by omega) (show 0 ≤ b by omega)
      omega
  have small (j : Int) (hj : -1 ≤ j ∧ j ≤ 1) : j*j ≤ 1 := by
    have : j= -1 ∨ j=0 ∨ j=1 := by omega
    rcases this with v|v|v <;> rw [v] <;> omega
  have nn (j : Int) : 0 ≤ j*j := by
    by_cases v : 0 ≤ j
    · exact Int.mul_nonneg v v
    · have := Int.mul_nonneg (show 0 ≤ -j by omega) (show 0 ≤ -j by omega)
      rw [Int.neg_mul_neg] at this
      exact this
  have big (j : Int) (hj : 3 ≤ j) : 3 ≤ j*j := by
    have := Int.mul_le_mul_of_nonneg_right (show 1 ≤ j by omega) (show 0 ≤ j by omega)
    omega
  have t : 3 ≤ i*i := by
    rcases large with r|r
    · have := big (-i) (by omega)
      rw [Int.neg_mul_neg] at this
      exact this
    · exact big i r
  right
  unfold sq
  have := nn k
  have := small l hl
  have := small d hd'
  omega

end Kite
