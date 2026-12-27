import Middle

namespace Kite

def stripIndex (b : Int) (x : Point) := x.1/b+(x.1/b+x.2+1)%2-1
def encodeLine (b : Int) (x : Point) := x.1 + b*(stripIndex b x+1)
def decodeLine (b w : Int) : Point :=
  let j := w/b
  let z := j/2
  (w-b*(j-z),(j-z)%2-1)

structure Entry (b : Int) (x : Point) (w K : Int) : Prop where
  line : onLine x
  bound : b*K ≤ x.1
  next : x.1 < b*(K+2)
  parity : x.2%2 = K%2
  low : x.2 ≤ K
  value : w = x.1+b*(K+1)

theorem encode_entry (b : Int) (hb : 0<b) (x : Point) (hx : onLine x) :
    Entry b x (encodeLine b x) (stripIndex b x) := by
  have l : 0 ≤ x.1/b := by rw [Int.le_ediv_iff_mul_le hb,Int.zero_mul]; exact hx.1
  have u : b*(x.1/b) ≤ x.1 ∧ x.1 < b*(x.1/b+1) := by
    rw [Int.mul_comm b,Int.mul_comm b]
    exact quotient_pair _ _ hb
  refine ⟨hx,?_,?_,?_,?_,rfl⟩
  · have h := Int.mul_le_mul_of_nonneg_left
      (show stripIndex b x ≤ x.1/b by unfold stripIndex; omega) (Int.le_of_lt hb)
    omega
  · have h := Int.mul_le_mul_of_nonneg_left
      (show x.1/b+1 ≤ stripIndex b x+2 by unfold stripIndex; omega) (Int.le_of_lt hb)
    omega
  · unfold stripIndex; omega
  · unfold onLine at hx
    unfold stripIndex
    omega

theorem decode_entry (b w : Int) (hb : 0<b) (hw : 0 ≤ w) :
    Entry b (decodeLine b w) w (w/b-w/b/2-1) := by
  let j := w/b
  let z := j/2
  let K := j-z-1
  have hj : 0 ≤ j := by unfold j; rw [Int.le_ediv_iff_mul_le hb,Int.zero_mul]; omega
  have r : b*j ≤ w ∧ w < b*(j+1) := by
    rw [Int.mul_comm b,Int.mul_comm b]
    exact quotient_pair _ _ hb
  have g := Int.mul_le_mul_of_nonneg_left (show j-z ≤ j by unfold z; omega) (Int.le_of_lt hb)
  have l := Int.mul_le_mul_of_nonneg_left (show K+(j-z) ≤ j by unfold K z; omega) (Int.le_of_lt hb)
  have u := Int.mul_le_mul_of_nonneg_left (show j+1 ≤ K+2+(j-z) by unfold K z; omega) (Int.le_of_lt hb)
  rw [Int.mul_add] at l
  rw [Int.mul_add b (K+2)] at u
  change Entry b (w-b*(j-z),(j-z)%2-1) w K
  constructor
  · simp only [onLine]; omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; unfold K; omega
  · dsimp only; unfold K z; omega
  · dsimp only; rw [show K+1=j-z by unfold K; omega]; omega

theorem entry_nonneg {b w K : Int} {x : Point} (hb : 0<b) (e : Entry b x w K) : 0 ≤ w := by
  have hx := e.line
  have lo := e.low
  have hw := e.value
  unfold onLine at hx
  have := Int.mul_nonneg (Int.le_of_lt hb) (show 0 ≤ K+1 by omega)
  omega

theorem entry_arm {a b w K : Int} {x : Point} (ha : 0<a) (hb : a<b)
    (e : Entry b x w K) :
    let h := w/(a+b)
    Arm a b x (w-(a+b)*h+a*h-b,h) := by
  let h := w/(a+b)
  have hw := entry_nonneg (by omega) e
  obtain ⟨hx,bnd,nxt,par,low,value⟩ := e
  have hk := hx.2
  have pos : -1 ≤ x.2 := by omega
  have l : K ≤ h := by
    unfold h
    rw [Int.le_ediv_iff_mul_le (by omega : 0 < a+b)]
    by_cases g : 0 ≤ K
    · have := Int.mul_le_mul_of_nonneg_right (show a ≤ b by omega) g
      rw [Int.mul_add,Int.mul_comm K a,Int.mul_comm K b]
      rw [Int.mul_add,Int.mul_one] at value
      omega
    have := Int.mul_le_mul_of_nonneg_right (show K ≤ 0 by omega) (show 0 ≤ a+b by omega)
    omega
  have u : h*(a+b) ≤ w := (quotient_pair w (a+b) (by omega)).1
  have arm := straight_arm a b x.1 x.2 K ha hb pos low par bnd
  rw [Int.mul_add,Int.mul_one] at value
  have go := bent_arm a b x.1 K h ha hb (by omega) l nxt (by omega)
  change Arm a b x (w-(a+b)*h+a*h-b,h)
  rw [Int.add_mul,show w-(a*h+b*h)+a*h-b=x.1+b*K-b*h by omega]
  exact arm_chain arm go

end Kite
