import Gradient

namespace Kite

def below (a b : Int) (F : Field) := ∀ m n, baseline a b m n<0 → ∀ i j, F m n i j=0
def grounded (a b : Int) (H : Plane) := ∀ m n, baseline a b m n<0 → H m n=0

def partialCol (F : Field) (a b m : Int) : Nat → Int
  | 0 => 0
  | k+1 => let n := (k:Int)-m*a/b
           partialCol F a b m k + (F m n 1 (-1)+F m n 1 0+F m n 1 1)

def integrate (F : Field) (a b : Int) : Plane := fun m n =>
  partialCol F a b m (baseline a b m n+1).toNat

theorem grounded_integrate (F : Field) (a b : Int) : grounded a b (integrate F a b) := by
  intro m n h
  unfold integrate
  rw [show (baseline a b m n+1).toNat=0 by omega]
  rfl

theorem integral_integrate (F : Field) (a b : Int) (h : below a b F) :
    integral F (integrate F a b) := by
  intro m n
  have t : baseline a b m (n-1)+1=baseline a b m n := by unfold baseline;omega
  by_cases z : baseline a b m n<0
  · simp [grounded_integrate F a b m n z,grounded_integrate F a b m (n-1) (by omega),h m n z]
  unfold integrate
  rw [t,show (baseline a b m n+1).toNat=(baseline a b m n).toNat+1 by omega,partialCol,
    show ((baseline a b m n).toNat:Int)-m*a/b=n by unfold baseline at *;omega]
  omega

theorem west_of_east (F G : Field) (f : skew F) (g : skew G)
    (eq : ∀ m n j, -1≤j → j≤1 → F m n 1 j=G m n 1 j)
    (m n j : Int) (l : -1≤j) (u : j≤1) :
    F m n (-1) j=G m n (-1) j := by
  have a := f m n (-1) j
  have b := g m n (-1) j
  rw [Int.neg_neg] at a b
  rw [eq _ _ _ (by omega) (by omega)] at a
  omega

theorem north_step (F G : Field) (f : skew F) (g : skew G) (hf : balanced F) (hg : balanced G)
    (eq : ∀ m n j, -1≤j → j≤1 → F m n 1 j=G m n 1 j)
    (m n : Int) (prev : F m (n-1) 0 1=G m (n-1) 0 1) :
    F m n 0 1=G m n 0 1 := by
  have a := f m (n-1) 0 1
  have b := g m (n-1) 0 1
  simp only [Int.add_zero,Int.sub_add_cancel,Int.neg_zero,prev] at a b
  have l := hf m n
  have r := hg m n
  have w := west_of_east F G f g eq m n
  rw [w 0 (by omega) (by omega),w 1 (by omega) (by omega),w (-1) (by omega) (by omega),
      eq _ _ 0 (by omega) (by omega),eq _ _ 1 (by omega) (by omega),
      eq _ _ (-1) (by omega) (by omega)] at l
  omega

theorem north_eq (F : Field) (H : Plane) (a b : Int) (ha : 0<a) (hb : a<b)
    (f : skew F) (hf : balanced F) (low : below a b F) (bot : grounded a b H)
    (sum : integral F H) (m n : Int) :
    F m n 0 1=gradient (fieldView F H) m n 0 1 := by
  have eq (i j k : Int) (l : -1≤k) (u : k≤1) : F i j 1 k=gradient (fieldView F H) i j 1 k := by
    have := grad_east F H sum i j
    rcases show k= -1 ∨ k=0 ∨ k=1 by omega with rfl|rfl|rfl <;> omega
  have init (r : Int) (h : baseline a b m r< -1) :
      F m r 0 1=gradient (fieldView F H) m r 0 1 := by
    have l : baseline a b (m-1) r< -1 := by
      have d := backward_rise a b m ha hb
      rw [split_floor _ _ _ (by omega),split_floor _ _ _ (by omega)] at d
      unfold baseline at *;omega
    have u : baseline a b (m-1) (r+1)<0 := by unfold baseline at *;omega
    simp [gradient,fieldView,low _ _ (show baseline a b m r<0 by omega),
      low _ _ (show baseline a b (m-1) r<0 by omega),low _ _ u,
      bot _ _ (show baseline a b m r<0 by omega),bot _ _ (show baseline a b (m-1) r<0 by omega)]
  obtain ⟨k,hk⟩ : ∃ k : Nat, baseline a b m n<k-1 := ⟨(baseline a b m n+2).toNat,by omega⟩
  induction k generalizing n with
  | zero => exact init n (by omega)
  | succ k ih =>
    exact north_step _ _ f (grad_skew _ (view_coherent F H)) hf (grad_balance _) eq m n
      (ih (n-1) (by unfold baseline at *;omega))

end Kite
