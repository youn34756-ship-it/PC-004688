import Std

namespace Kite

def eps (i : Int) := if i % 2 = 0 then (1 : Int) else -1

def Up (x y c a : Int) (b : Int) :=
  (x < b ∧ y < a ∧ -b < x+y-c-a ∧ x+y-c-a < 0) ∨
  (x > b ∧ y < b ∧ x+y-c-a > b) ∨ (x > b ∧ x+y-c-a < 0)

def Down (x y c a b : Int) :=
  (x > b ∧ y < b ∧ 0 < x+y-c-a ∧ x+y-c-a < b) ∨
  (x < b ∧ y < a ∧ x+y-c-a > 0) ∨ x+y-c-a < -b

theorem classify (x y c a b : Int)
    (ha : 0 < a) (hab : a < b) (hc : 0 < c) (hcb : c < b)
    (hx : 0 < x) (_hxb : x < b+a) (hy : 0 < y) (_hyb : y < b+a)
    (h1 : x ≠ b) (h2 : y ≠ b) (h3 : y ≠ a)
    (h4 : x+y-c-a ≠ 0) (h5 : x+y-c-a ≠ -b) (h6 : x+y-c-a ≠ b) :
    let u := x+y-c-a
    (Up x y c a b ↔ y < b ∧ (x > b ∨ y < a) ∧ ((-b < u ∧ u < 0) ∨ b < u)) ∧
    (Down x y c a b ↔ y < b ∧ (x > b ∨ y < a) ∧ (u < -b ∨ (0 < u ∧ u < b))) := by
  simp only [Up, Down]
  constructor <;> constructor <;> omega

theorem parityTest (nm nr nw h j : Int) (hj : j = nm-nr) :
    (j % 2 = (nw - 2*nr - 2*h + nm) % 2 ↔ nw % 2 = nr % 2) ∧
    eps (nm+j) = eps nr := by
  unfold eps
  split <;> split <;> omega

def Last (N : Int → Int) (t i : Int) := N i ≤ t ∧ t < N (i+1)

def rise (N : Int → Int) := ∀ i, 1 ≤ N (i+1) - N i ∧ N (i+1) - N i ≤ 2

theorem nextBlock (N : Int → Int) (step : rise N) (r h z : Int)
    (hz : Last N (N r+2*h) z) :
    if N r - N (r-1) = 2 ∨ N (z+1) - (N r+2*h) = 2 then
      Last N (N (r-1)+2*(h+1)) z
    else
      Last N (N (r-1)+2*(h+1)) (z+1) ∧ eps (N (z+1)) = -eps (N r) := by
  have hr := step (r-1)
  rw [show r-1+1 = r by omega] at hr
  have hz₁ := step z
  have hz₂ := step (z+1)
  unfold Last at *
  split
  · omega
  · unfold eps
    split <;> split <;> omega

def prefixLaw (S N : Int → Int) := ∀ t, S t - S (t-1) = eps (N t)

def potential (S : Int → Int) (m h z : Int) := S m + S z - S (m-h) - S (z-h)

theorem advance (S N : Int → Int) (law : prefixLaw S N) (m h z : Int) :
    potential S m (h+1) z - potential S m h z =
    (if N (m-h) % 2 = N (z-h) % 2 then 2*eps (N (m-h)) else 0) := by
  have h₁ := law (m-h)
  have h₂ := law (z-h)
  unfold potential
  rw [show m-(h+1)=m-h-1 by omega, show z-(h+1)=z-h-1 by omega]
  unfold eps at *
  split at h₁ <;> split at h₂ <;> split <;> first | omega | (split <;> omega)

theorem skipped (S N : Int → Int) (law : prefixLaw S N) (m h z : Int)
    (he : eps (N (z+1)) = -eps (N (m-h))) :
    potential S m (h+1) (z+1) = potential S m h z := by
  have h₁ := law (m-h)
  have h₂ := law (z+1)
  rw [show z+1-1=z by omega] at h₂
  unfold potential
  rw [show m-(h+1)=m-h-1 by omega, show z+1-(h+1)=z-h by omega]
  omega

theorem telescope (S : Int → Int) (m : Int) (z H : Nat → Int)
    (z0 : z 0 = m) (base : H 0 = 0)
    (diff : ∀ h : Nat, 2*(H (h+1)-H h) =
      potential S m (↑h+1) (z (h+1)) - potential S m h (z h)) (h : Nat) :
    2*H h = potential S m h (z h) := by
  induction h with
  | zero => simp [base, z0, potential]
  | succ h ih =>
    have hs := diff h
    rw [Int.natCast_succ]
    omega
end Kite
