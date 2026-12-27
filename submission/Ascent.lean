import Excursion

namespace Kite

theorem south_step (a b t k : Int) (ha : 0<a) (hb : a<b) (hk : -1 ≤ k)
    (ht : a*(k+1) ≤ t) : bounce a b (t,k) = (-1-t,-2-k) := by
  have g := wall_bounds a b k ha hb
  have f : wallR a b k = a*(k+1) := by
    unfold wallR
    split
    · rfl
    · rw [show k+1=0 by omega]; simp
  simp only [bounce]
  rw [ite_eq_right (by omega),ite_eq_left (by omega)]

theorem paired_north (a b t k : Int) (hk : -1 ≤ k)
    (ht : b*(k+2) ≤ t) : bounce a b (-1-t,-2-k) = (t,k+2) := by
  have h : -1-t < wallL a b (-2-k) := by
    unfold wallL
    rw [ite_eq_right (by omega),show -2-k= -(k+2) by omega,Int.mul_neg]
    omega
  simp only [bounce,h,ite_true,Prod.mk.injEq]; omega

theorem paired_west (a b t k : Int) (hb : 0<b) (hk : -1 ≤ k) (ht : 0 ≤ t)
    (lt : t < b*(k+2)) : bounce a b (-1-t,-2-k) = (t-b,k+1) := by
  have g := Int.mul_nonneg (Int.le_of_lt hb) (show 0 ≤ k+1 by omega)
  have h : ¬ -1-t < wallL a b (-2-k) := by
    unfold wallL
    rw [ite_eq_right (by omega),show -2-k= -(k+2) by omega,Int.mul_neg]
    omega
  have j : ¬ wallR a b (-2-k) ≤ -1-t := by
    unfold wallR
    rw [ite_eq_right (by omega),show -2-k+1= -(k+1) by omega,Int.mul_neg]
    omega
  simp only [bounce,h,j,ite_false,show ¬ 0 ≤ -2-k by omega,Prod.mk.injEq]; omega

theorem straight_arm (a b t k K : Int) (ha : 0<a) (hb : a<b)
    (hk : -1 ≤ k) (ge : k ≤ K) (par : k%2=K%2) (ht : b*K ≤ t) :
    Arm a b (t,k) (t,K) := by
  obtain ⟨n,rfl⟩ : ∃ n : Nat, K=k+2*n := ⟨((K-k)/2).toNat,by omega⟩
  clear ge par
  induction n with
  | zero => simp only [Int.natCast_zero,Int.mul_zero,Int.add_zero]; exact .start
  | succ n ih =>
    let i := k+2*(n:Int)
    rw [show k+2*↑(n+1)=i+2 by unfold i; omega] at ht ⊢
    have hi : -1 ≤ i := by unfold i; omega
    have hh := Int.mul_le_mul_of_nonneg_right (show a ≤ b by omega)
      (show 0 ≤ i+1 by omega)
    have f : b*i ≤ t ∧ a*(i+1) ≤ t := by
      rw [Int.mul_add] at ht
      rw [Int.mul_add b,Int.mul_one] at hh
      omega
    have pos := Int.mul_nonneg (Int.le_of_lt ha) (show 0 ≤ i+1 by omega)
    exact .extend _ _ _ (ih f.1) (south_step _ _ _ _ ha hb hi f.2)
      (paired_north _ _ _ _ hi ht) (by simp only [onLine]; omega) (by simp only [onLine]; omega)

theorem bent_arm (a b t K h : Int) (ha : 0<a) (hb : a<b)
    (hk : -1 ≤ K) (ge : K ≤ h) (ht : t < b*(K+2))
    (hl : h*(a+b)-b ≤ t+b*K) :
    Arm a b (t,K) (t+b*K-b*h,h) := by
  obtain ⟨n,rfl⟩ : ∃ n : Nat, h=K+n := ⟨(h-K).toNat,by omega⟩
  clear ge
  induction n with
  | zero =>
    rw [Int.natCast_zero,Int.add_zero,Int.add_sub_cancel]
    exact .start
  | succ n ih =>
    let i := K+(n:Int)
    let u := t+b*K-b*i
    have hi : K ≤ i := by unfold i; omega
    rw [show K+↑(n+1)=i+1 by unfold i; omega] at hl ⊢
    have f : i*(a+b)-b ≤ t+b*K ∧ a*(i+1) ≤ u := by
      unfold u
      rw [Int.add_mul] at hl
      simp only [Int.mul_add,Int.mul_one,Int.one_mul,Int.mul_comm i a,Int.mul_comm i b] at hl ⊢
      omega
    have g := Int.mul_le_mul_of_nonneg_left hi (show 0 ≤ b by omega)
    have r : u < b*(i+2) := by
      unfold u
      rw [Int.mul_add b K] at ht
      rw [Int.mul_add b i]
      omega
    have p := Int.mul_nonneg (Int.le_of_lt ha) (show 0 ≤ i+1 by omega)
    rw [show t+b*K-b*(i+1)=u-b by unfold u; rw [Int.mul_add b i,Int.mul_one]; omega]
    refine .extend _ _ _ (ih f.1) (south_step a b u i ha hb (by omega) f.2)
      (paired_west a b u i (by omega) (by omega) (by omega) r)
      (by simp only [onLine]; omega) ?_
    simp only [onLine]
    by_cases h : i= -1
    · rw [h,show (-1:Int)+2=1 by decide,Int.mul_one] at r; omega
    omega

theorem arm_chain {a b : Int} {x y z : Point} (u : Arm a b x y) (v : Arm a b y z) :
    Arm a b x z := by
  induction v with
  | start => exact u
  | extend i j k _ e f g h ih => exact .extend _ _ _ ih e f g h

end Kite
