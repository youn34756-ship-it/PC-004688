import Current

namespace Kite

theorem localStep (u v dx : Int) (t : Int)
    (hu : min 0 u ≤ t) (hu' : t ≤ max 0 u)
    (hv : min 0 (2*dx - t) ≤ v) (hv' : v ≤ max 0 (2*dx - t)) :
    min 0 (2*dx) - max 0 u ≤ v ∧ v ≤ max 0 (2*dx) - min 0 u ∧
    min 0 u + min 0 (2*dx) - dx ≤ v+u-dx ∧
    v+u-dx ≤ max 0 u + max 0 (2*dx) - dx := by omega

theorem exitRanges (dx dy u v t : Int)
    (dir : (dx=1 ∧ dy=0) ∨ (dx= -1 ∧ dy=0) ∨
           (dx=0 ∧ dy=1) ∨ (dx=0 ∧ dy= -1))
    (hr : min 0 (dx-2*dy) ≤ u) (hr' : u ≤ max 0 (dx-2*dy))
    (ht : min 0 u ≤ t) (ht' : t ≤ max 0 u)
    (hv : min 0 (2*dx-t) ≤ v) (hv' : v ≤ max 0 (2*dx-t)) :
    -3 ≤ u+v ∧ u+v ≤ 3 ∧ v-dx ≤ 2 ∧ dx-u ≤ 2 := by omega

theorem mirrorSum (S : Int → Int) (D : Int)
    (sym : ∀ x, S (D-1-x) = S x)
    (r m w z d : Int) (h₁ : r+z+1 = D+d) (h₂ : m+w = r+z) :
    S m+S z-S r-S w = -(S (z-d)-S z) - (S (m-d)-S m) := by
  have h := sym r
  have g := sym w
  rw [show D-1-r=z-d by omega] at h
  rw [show D-1-w=m-d by omega] at g
  omega

theorem widthSum (S : Int → Int) (b c : Int)
    (sym : ∀ x, S (x+b) = c-S x)
    (r m w z d : Int) (h₁ : z-m = b-d) (h₂ : w-r = z-m) :
    S m+S z-S r-S w = -(S (m-d)-S m) + (S (r-d)-S r) := by
  have h := sym (m-d)
  have g := sym (r-d)
  rw [show m-d+b=z by omega] at h
  rw [show r-d+b=w by omega] at g
  omega

theorem heightSum (S : Int → Int) (b : Int)
    (sym : ∀ x, S (x+2*b) = S x)
    (r m w z d : Int) (h₁ : m-r = 2*b-d) (h₂ : z-w = m-r) :
    S m+S z-S r-S w = (S (r-d)-S r) + (S (w-d)-S w) := by
  have h := sym (r-d)
  have g := sym (w-d)
  rw [show r-d+2*b=m by omega] at h
  rw [show w-d+2*b=z by omega] at g
  omega

theorem support (b D q m h K : Int) (b0 : b ≥ 20) (q0 : q>b)
    (d₁ : 0<D) (d₂ : D<2*b) (h₁ : 0≤h) (h₂ : h<2*b)
    (k₁ : 0≤K) (k₂ : K<b)
    (lo : D-2*b ≤ 2*m-h+K+1) (hi : 2*m-h+K+1<D) :
    -3*b < m-h-6 ∧ m+K+6 < 3*b ∧
    ((q≥3*b ∨ q=b+D) → m+K+6 < 2*q ∧ m+K+6 < q+b) ∧
    ((q≥3*b ∨ q=3*b-D) → -2*q < m-h-6 ∧ -(q+b) < m-h-6) := by
  omega

theorem changes (b q i j : Int) (hb : 0<b) (hq : b<q)
    (hi : i≥1) (hj : j≥0) (h : i*b+j*q<3*b) :
    (i=1 ∧ j=0) ∨ (i=2 ∧ j=0) ∨ (i=1 ∧ j=1) := by
  have hjb := Int.mul_le_mul_of_nonneg_left (show b≤q by omega) hj
  have hu : i+j < 3 := by
    by_cases h0 : i+j < 3
    · exact h0
    have hm := Int.mul_le_mul_of_nonneg_right (show 3 ≤ i+j by omega) (show 0 ≤ b by omega)
    rw [Int.add_mul] at hm
    omega
  omega

theorem door (S : Int → Int) (a b : Int)
    (mid : S a - S (-a-1) = 1)
    (far : S (b-1) - S (-b) = 1) :
    S a + S (b-1) - S (-b) - S (-a-1) = 2 := by omega

theorem doorAlt (S : Int → Int) (a b : Int)
    (mid : S a - S (-a) = 0)
    (far : S (b-1) - S (-b) = 1)
    (flip : S b - S (b-1) = 1) :
    S a + S b - S (-b) - S (-a) = 2 := by omega

inductive Path {α : Type} (adj : α → α → Prop) (p : α → Prop) (root : α) : α → Prop
  | start : p root → Path adj p root root
  | step {x y} : Path adj p root x → adj x y → p y → Path adj p root y

theorem transfer {α : Type} (adj : α → α → Prop) (H J : α → Int) (box : α → Prop)
    (root : α) (start : box root)
    (wall : ∀ x y, box x → H x > 0 → adj x y → H y > 0 → box y)
    (compare : ∀ x, box x → H x > 0 → J x ≥ H x)
    (y : α) (p : Path adj (fun x => H x > 0) root y) :
    box y ∧ H y > 0 ∧ Path adj (fun x => J x > 0) root y := by
  induction p with
  | start h =>
    have := compare root start h
    exact ⟨start, h, .start (by omega)⟩
  | @step x y _ e hy ih =>
    have b := wall x y ih.1 ih.2.1 e hy
    have := compare y b hy
    exact ⟨b, hy, .step ih.2.2 e (by omega)⟩

end Kite
