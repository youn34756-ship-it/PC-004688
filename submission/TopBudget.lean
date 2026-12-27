import BigLeft

namespace Kite

def slack (b q s m r z : Int) := potential (correction b q s) m (m-r) z

structure Allowance (b q s m r z : Int) : Prop where
  m0 : -2*b<s*m ∧ s*m<q
  m1 : -2*b<s*(m+1) ∧ s*(m+1)<q
  mid : -2*b<s*(z-(m-r)) ∧ s*(z-(m-r))<q
  base : 0 ≤ slack b q s m r z
  left : s*r= -2*b ∨ s*r= -(b+q) → 1 ≤ slack b q s m r z
  far : s*r=q → s*(z+1)≠ -b → 1 ≤ slack b q s m r z
  right : s*(z+1)= -2*b ∨ s*(z+1)= -(b+q) ∨ s*(z+1)=q → 1 ≤ slack b q s m r z
  apart : s*r=q → s*(z+1)≠ -2*b ∧ s*(z+1)≠ -(b+q)
  separate : s*(r+1)= -2*b ∨ s*(r+1)= -(b+q) → s*z≠q

set_option maxHeartbeats 4000000

theorem allowance (b q s D m r z : Int) (_hb : 20≤b) (hq : b<q)
    (bq : (s=1 ∧ (q≥3*b ∨ q=b+D)) ∨ (s= -1 ∧ (q≥3*b ∨ q=3*b-D)))
    (lo : 0<D) (hi : D<2*b)
    (hk : 0≤z-m ∧ z-m<b) (hh : z-m≤m-r ∧ m-r<2*b)
    (low : D-2*b≤r+z+1) (high : r+z+1<D) :
    Allowance b q s m r z := by
  rcases bq with ⟨rfl,u⟩|⟨rfl,u⟩ <;> constructor <;>
    simp only [slack,potential,correction,Int.neg_mul,Int.one_mul,Int.sub_sub_self,passed] <;>
    repeat' first | omega | split | intro

end Kite
