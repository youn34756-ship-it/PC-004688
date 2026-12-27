import BottomHit

namespace Kite

structure LowerBudget (b q s m r z : Int) : Prop where
  mid : -2*b<s*(z-(m-r)+1) ∧ s*(z-(m-r)+1)<q
  more : s*(z-(m-r)+1)= -b → 1≤slack b q s m r z
  paid : s*(r+1)= -b → 1≤slack b q s m r z
  both : s*(z-(m-r)+1)= -b → s*(r+1)= -b ∨ s*(z+1)= -2*b ∨ s*(z+1)= -(b+q) →
    2≤slack b q s m r z
  sep : s*r= -b ∨ s*(r+1)= -b →
    s*(z+1)≠ -2*b ∧ s*(z+1)≠ -(b+q) ∧ s*(z+1)≠ -b ∧ s*z≠q

set_option maxHeartbeats 4000000

theorem lower_budget (b q s D m r z : Int) (_hb : 20≤b) (hq : b<q)
    (bq : (s=1 ∧ (q≥3*b ∨ q=b+D)) ∨ (s= -1 ∧ (q≥3*b ∨ q=3*b-D)))
    (lo : 0<D) (hi : D<2*b)
    (hk : 0≤z-m ∧ z-m<b) (hh : z-m≤m-r ∧ m-r<2*b)
    (low : D-2*b≤r+z+1) (high : r+z+1<D) :
    LowerBudget b q s m r z := by
  rcases bq with ⟨rfl,u⟩|⟨rfl,u⟩ <;> constructor <;>
    simp only [slack,potential,correction,Int.neg_mul,Int.one_mul,Int.sub_sub_self,passed] <;>
    repeat' first | omega | split | intro


structure Pair (a b p q s m r z t x y u : Int) : Prop where
  adj : Adjacent a b p q s
  hb : 20≤b
  allow : Allowance b q s m r z
  budget : LowerBudget b q s m r z
  le : r≤m ∧ m≤z ∧ z-m≤m-r
  rows : ∀ i, r-1 ≤ i → i ≤ z+2 → TableRow a b p q s i
  fr : Last (floorWord a b) t r
  fz : Last (floorWord a b) (levelAt a b m r) z
  fx : Last (floorWord p q) u x
  fy : Last (floorWord p q) (levelAt p q m x) y
  sum : t+floorWord a b m=u+floorWord p q m
  par : (t-floorWord a b m)%2=0
  base : potential (S p q) m (m-r) z =
    potential (S a b) m (m-r) z + 2*slack b q s m r z

variable {a b p q s m r z t x y u : Int}

theorem Pair.central (f : Pair a b p q s m r z t x y u) (i : Int)
    (l : r≤i) (h : i≤z+1) (v : -2*b<s*i ∧ s*i<q) :
    floorWord p q i=floorWord a b i ∨
    (s*i= -b ∧ floorWord p q i=floorWord a b i-1 ∧ eps (floorWord a b i)= -1) := by
  have := f.adj.hq
  have := edit_sign _ _ _ _ _ _ (f.rows i (by omega) (by omega));omega

theorem Pair.edge (f : Pair a b p q s m r z t x y u) :
    t≤u ∧ u≤t+1 ∧ (u>t → floorWord p q (m+1)=floorWord p q m+2) ∧
    (floorWord p q (m+1)=floorWord a b (m+1) ∨
      (floorWord p q (m+1)=floorWord a b (m+1)-1 ∧ eps (floorWord a b (m+1))= -1)) := by
  have := f.le
  have v := f.central m (by omega) (by omega) f.allow.m0
  have w := f.central (m+1) (by omega) (by omega) f.allow.m1
  have := f.sum
  have := floor_rise a b f.adj.ha f.adj.hab m
  have := floor_rise p q f.adj.hp f.adj.hpq m
  rw [Int.mul_add,Int.mul_one] at w
  have := f.adj.sign
  omega

end Kite
