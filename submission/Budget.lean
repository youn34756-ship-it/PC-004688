import SmallPaths

namespace Kite

def costM (b s m : Int) : Int := if s*m= -b then 1 else 0
def costZ (b q s z : Int) : Int :=
  if s*(z+1)= -2*b ∨ s*(z+1)= -(b+q) then 1 else 0
def costR (b q s m r : Int) : Int :=
  if s*r= -2*b ∨ s*r= -(b+q) ∨ s*r=q ∨ (s*(r+1)= -b ∧ m≠r+1) then 1 else 0

set_option maxHeartbeats 4000000

theorem plus_budget (b q D m r z : Int) (hb : 20≤b) (hq : b<q)
    (bq : q≥3*b ∨ q=b+D) (lo : 0<D) (hi : D<2*b)
    (hk : 0≤z-m ∧ z-m<b) (hh : z-m≤m-r ∧ m-r<2*b)
    (low : D-2*b≤r+z+1) (high : r+z+1<D) (hm : m= -b → r<m) :
    (-2*b<m ∧ m<q) ∧
    costM b 1 m+costZ b q 1 z+costR b q 1 m r ≤
      potential (correction b q 1) m (m-r) z := by
  refine ⟨by omega,?_⟩
  simp only [costM,costR,costZ,potential,correction,Int.one_mul,Int.sub_sub_self]
  unfold passed
  repeat' first | omega | split

theorem minus_budget (b q D m r z : Int) (hb : 20≤b) (hq : b<q)
    (bq : q≥3*b ∨ q=3*b-D) (lo : 0<D) (hi : D<2*b)
    (hk : 0≤z-m ∧ z-m<b) (hh : z-m≤m-r ∧ m-r<2*b)
    (low : D-2*b≤r+z+1) (high : r+z+1<D) (hm : m=b → r<m) :
    (-q<m ∧ m<2*b) ∧
    costM b (-1) m + costZ b q (-1) z +
      (if r= -q ∧ z+1=b then 0 else costR b q (-1) m r) ≤
      potential (correction b q (-1)) m (m-r) z := by
  refine ⟨by omega,?_⟩
  simp only [costM,costR,costZ,potential,correction,Int.neg_mul,Int.one_mul,Int.sub_sub_self]
  unfold passed
  repeat' first | omega | split

end Kite
