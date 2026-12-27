import AxisStep

namespace Kite

theorem anti_floor (a b i : Int) (h : EvenSlope a b) (hi : 0<i) (u : i<b) :
    floorWord a b (-i)= -floorWord a b i-1 := by
  obtain ⟨_,_,_,adj⟩ := neighbor_exists h
  have r := rem_range a b i (by omega)
  have ne : remWord a b i ≠ 0 := by
    have := noninteger adj i (floorWord a b i) hi u
    unfold remWord;omega
  exact (residue_certificate a b (-i) (-floorWord a b i-1) (b-remWord a b i)
    (by omega) (by omega) (by unfold remWord;grind)).1

theorem axis_reflect (a b r : Int) (h : EvenSlope a b) (l : -2*b<r) (u : r<0) :
    floorWord a b (-r)= -floorWord a b r-1+(if r= -b then 1 else 0) := by
  split
  · next e =>
      obtain ⟨g,k⟩ := parent_end a b h.ha h.hab
      rw [e,Int.neg_neg,g.neg,k];omega
  · by_cases e : -b<r
    · have := anti_floor a b (-r) h (by omega) (by omega)
      rw [Int.neg_neg] at this;omega
    have d := anti_floor a b (-r-b) h (by omega) (by omega)
    rw [show -(-r-b)=r+b by omega,floor_shift _ _ _ (by omega)] at d
    have := floor_shift a b (-r-b) (by omega)
    rw [Int.sub_add_cancel] at this
    omega

theorem axis_sum (a b r : Int) (h : EvenSlope a b) (l : -2*b≤r) (u : r<0) :
    S a b (-r-1)-S a b r=if -b≤r then 1 else -1 := by
  obtain ⟨_,_,_,adj⟩ := neighbor_exists h
  split
  · have k := (central_pair adj (-r-1) (by omega) (by omega)).1
    rw [show -(-r-1)-1=r by omega] at k;exact k
  · have k := (central_pair adj (-r-b-1) (by omega) (by omega)).1
    rw [show -(-r-b-1)-1=r+b by omega,complementary _ _ (by omega) h.odd] at k
    have e := complementary a b (by omega) h.odd (-r-b-1)
    rw [show -r-b-1+b= -r-1 by omega] at e
    omega

def tone (a m : Int) : Int := if m<a then 2 else 0

theorem axis_total (a b m r : Int) (h : EvenSlope a b) (lo : 0≤m) (hi : m<b)
    (l : -2*b≤r) (u : r<0) :
    potential (S a b) m (m-r) (-r-1)=tone a (extent a b r) := by
  obtain ⟨_,_,_,adj⟩ := neighbor_exists h
  have t := (central_pair adj m lo hi).1
  have f := axis_sum a b r h l u
  have g := (extent_band a b r h).2.1
  unfold potential tone
  rw [Int.sub_sub_self,show -r-1-(m-r)= -m-1 by omega]
  split <;> split at f <;> omega

theorem axis_limits (a b m n : Int) (h : EvenSlope a b) (lo : 0≤m) (hn : 0≤n)
    (high : squareH a b m n<2*b) (d : offset a b m n≤1) :
    let r := squareR a b m n
    (-2*b<r) ∧ r<0 ∧ m<b ∧ (offset a b m n<0 → m+1<b) := by
  have g := extent_band a b (squareR a b m n) h
  have j := axis_base a b m n h lo hn
  have v := square_nonneg a b m n h.ha h.hab (by omega)
  have e := (first_last a b m n h.ha h.hab).1
  have k : squareR a b m n ≠ 0 ∨ m≠0 := by
    by_cases l : m=0
    · rw [l] at e ⊢
      unfold threshold at e
      left;intro u
      rw [u,show floorWord a b 0=0 by simp [floorWord]] at e
      omega
    omega
  dsimp only
  unfold squareH at high v
  unfold offset at *
  have u : squareR a b m n<0 := by
    by_cases x : m=0
    · omega
    omega
  omega

end Kite
