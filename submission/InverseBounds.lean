import PhysicalHeights

namespace Kite

theorem rise_distance (N : Int → Int) (h : rise N) (i j : Int) (le : i ≤ j) :
    j-i ≤ N j-N i ∧ N j-N i ≤ 2*(j-i) := by
  obtain ⟨k,rfl⟩ : ∃ k : Nat, j=i+k := ⟨(j-i).toNat,by omega⟩
  clear le
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Int.natCast_succ,← Int.add_assoc]
    have := h (i+k)
    omega

theorem local_rise (N : Int → Int) (h : rise N) (i k : Int) :
    min k (2*k) ≤ N (i+k)-N i ∧ N (i+k)-N i ≤ max k (2*k) := by
  by_cases e : 0 ≤ k
  · have := rise_distance N h i (i+k) (by omega)
    omega
  · have := rise_distance N h (i+k) i (by omega)
    omega

theorem back_motion (a b t d : Int) (ha : 0<a) (hb : a<b) :
    min 0 d ≤ backIndex a b (t+d)-backIndex a b t ∧
    backIndex a b (t+d)-backIndex a b t ≤ max 0 d := by
  let N := floorWord a b
  let i := backIndex a b t
  let j := backIndex a b (t+d)
  have g : rise N := floor_rise a b ha hb
  have u : Last N t i := back_last _ _ _ ha hb
  have v : Last N (t+d) j := back_last _ _ _ ha hb
  unfold Last at u v
  change min 0 d ≤ j-i ∧ j-i ≤ max 0 d
  by_cases f : i<j
  · have := rise_distance _ g (i+1) j (by omega)
    omega
  by_cases l : j<i
  · have := rise_distance _ g (j+1) i (by omega)
    omega
  omega

theorem last_bit (N : Int → Int) (step : rise N) (t i : Int) (h : Last N t i) :
    0 ≤ t-N i ∧ t-N i ≤ 1 := by
  have := step i
  unfold Last at h
  omega

theorem anchor_width (a b m h : Int) (ha : 0<a) (hb : a<b) (hh : 0 ≤ h) :
    0 ≤ endIndex a b m h - m ∧ endIndex a b m h - m ≤ h := by
  have g := floor_rise a b ha hb
  have e := rise_distance _ g (m-h) m (by omega)
  have f := rise_distance _ g m (m+h+1) (by omega)
  have l := adjoint a b m (floorWord a b (m-h)+2*h) ha hb
  have r := adjoint a b (m+h+1) (floorWord a b (m-h)+2*h) ha hb
  unfold endIndex
  omega

theorem offset_floor (a b i k : Int) (ha : 0<a) (hb : a<b) :
    let j := (remWord a b i+k*a)/b
    floorWord a b (i+k)=floorWord a b i+k+j ∧
    min 0 k ≤ j ∧ j ≤ max 0 k ∧ j*b ≤ remWord a b i+k*a ∧
    remWord a b i+k*a < (j+1)*b := by
  let j := (remWord a b i+k*a)/b
  have g := local_rise _ (floor_rise a b ha hb) i k
  have e : floorWord a b (i+k)=floorWord a b i+k+j := by
    change (i+k)*(a+b)/b=_
    rw [show (i+k)*(a+b)=(remWord a b i+k*a)+(floorWord a b i+k)*b by
        unfold remWord; grind, Int.add_mul_ediv_right _ _ (by omega)]
    unfold j; omega
  exact ⟨e,by change min 0 k ≤ j; omega,by change j ≤ max 0 k; omega,
         quotient_pair _ _ (by omega)⟩

theorem back_stable (a b p q t d lo hi : Int) (ha : 0<a) (hb : a<b)
    (hp : 0<p) (hq : p<q) (l : lo ≤ 0) (u : 0 ≤ hi)
    (dl : lo ≤ d-1) (du : d+1 ≤ hi)
    (left : floorWord p q (backIndex a b t+lo) ≤ floorWord a b (backIndex a b t+lo)+1)
    (right : floorWord a b (backIndex a b t+hi+1)-1 ≤
      floorWord p q (backIndex a b t+hi+1)) :
    lo ≤ backIndex p q (t+d)-backIndex a b t ∧
    backIndex p q (t+d)-backIndex a b t ≤ hi := by
  let i := backIndex a b t
  have e := back_last a b t ha hb
  unfold Last at e
  have g := floor_rise a b ha hb
  have f := rise_distance _ g (i+lo) i (by omega)
  have w := rise_distance _ g (i+1) (i+hi+1) (by omega)
  have x := adjoint p q (i+lo) (t+d) hp hq
  have y := adjoint p q (i+hi+1) (t+d) hp hq
  unfold i at *
  omega

end Kite
