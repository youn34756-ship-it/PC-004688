import Ascent

namespace Kite

theorem east_step (a b t h : Int) (hh : 0 ≤ h)
    (l : -(a*h) ≤ t) (r : t < a*(h+1)) :
    bounce a b (t,h) = (a-1-t,-1-h) := by
  simp only [bounce,wallL,wallR,hh,ite_true,Int.not_lt.mpr l,Int.not_le.mpr r,ite_false]

theorem west_step (a b t h : Int) (hh : 0 ≤ h)
    (l : -(b*(h+1)) ≤ t) (r : t < b*h) :
    bounce a b (t,-1-h) = (-b-1-t,h) := by
  have hk : ¬ 0 ≤ -1-h := by omega
  simp only [bounce,wallL,wallR,hk,ite_false]
  rw [show -1-h+1= -h by omega,show -1-h= -(h+1) by omega,Int.mul_neg,Int.mul_neg]
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  simp only [Prod.mk.injEq]; grind only

theorem middle_path (a b h v : Int) (ha : 0<a) (hb : a<b)
    (hh : 0 ≤ h) (vr : v < a*(h+1)) (n : Nat) (t : Int)
    (tr : t < a*(h+1)) (e : t+v=a-1+n*(a+b)) :
    Trip a b (t,h) (flip (v,h)) := by
  have g := Int.mul_le_mul_of_nonneg_right (show a ≤ b by omega) hh
  rw [Int.mul_add a,Int.mul_one] at vr
  induction n generalizing t with
  | zero =>
    rw [Int.natCast_zero,Int.zero_mul] at e
    apply Trip.single
    rw [east_step a b t h hh (by omega) tr]
    simp only [flip,Prod.mk.injEq]; grind only
  | succ n ih =>
    rw [Int.natCast_succ,Int.add_mul,Int.one_mul] at e
    have pos := Int.mul_nonneg (Int.natCast_nonneg n) (show 0 ≤ a+b by omega)
    have hr := tr
    rw [Int.mul_add a,Int.mul_one] at hr
    have hpos : 0 < h := by
      by_cases z : h=0
      · rw [z,Int.mul_zero] at vr hr
        omega
      omega
    have u := east_step a b t h hh (by omega) tr
    have w := west_step a b (a-1-t) h hh (by rw [Int.mul_add,Int.mul_one]; omega) (by omega)
    rw [show -b-1-(a-1-t)=t-(a+b) by omega] at w
    exact .more _ _ _ _ u w (by simp only [onLine]; omega) (by simp only [onLine]; omega)
      (ih (t-(a+b)) (by omega) (by omega))

theorem match_arms (a b t v h d : Int) (ha : 0<a) (hb : a<b)
    (hh : 0 ≤ h) (lt : a*h-b ≤ t) (rt : t < a*(h+1))
    (lv : a*h-b ≤ v) (rv : v < a*(h+1)) (e : t+v=a-1+d*(a+b))
    {x y : Point} (hy : onLine y) (p : Arm a b x (t,h)) (q : Arm a b y (v,h)) :
    Trip a b x (flip y) := by
  by_cases hn : 0 ≤ d
  · apply join_arms ha hb p q
    apply middle_path a b h v ha hb hh rv d.toNat t rt
    rw [Int.toNat_of_nonneg hn,e]
  have g := Int.mul_nonneg (Int.le_of_lt ha) hh
  have f := Int.mul_nonneg (show 0 ≤ b by omega) hh
  have z : d= -1 := by
    by_cases h' : d ≤ -2
    · have := Int.mul_le_mul_of_nonneg_right h' (show 0 ≤ a+b by omega)
      omega
    omega
  rw [z] at e
  apply overlap ha hb p q hy (by simp only [onLine]; omega)
  unfold flip
  dsimp only
  rw [west_step a b v h hh (by rw [Int.mul_add,Int.mul_one]; omega) (by omega)]
  simp only [Prod.mk.injEq]; grind only

end Kite
