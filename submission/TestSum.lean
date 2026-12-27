import BlockCurrent

namespace Kite

def slot (a b m j : Int) := (remWord a b m+j*b)/(a+b)
def cut (a b m j : Int) := m - backIndex a b (floorWord a b m-j)

theorem slot_first (a b m h : Int) (ha : 0 < a) (hab : a < b) :
    slot a b m (firstTest a b m h) = h := by
  have hy := (initial_iff a b m h _ (by omega)).mpr rfl
  unfold testY at hy
  unfold slot
  apply Int.le_antisymm
  · apply Int.lt_add_one_iff.mp
    rw [Int.ediv_lt_iff_lt_mul (by omega : 0 < a+b), Int.add_mul h, Int.one_mul]
    omega
  · rw [Int.le_ediv_iff_mul_le (by omega : 0 < a+b)]
    omega

theorem cut_adj (a b m j h : Int) (ha : 0 < a) (hab : a < b) :
    cut a b m j ≤ h ↔ j ≤ firstTest a b m h := by
  have := adjoint a b (m-h) (floorWord a b m-j) ha hab
  unfold cut firstTest
  omega

theorem cut_self (a b m h : Int) (ha : 0 < a) (hab : a < b) :
    cut a b m (firstTest a b m h) = h := by
  have hr := floor_rise a b ha hab
  have := hr (m-h)
  have e := last_unique _ hr (back_last a b (floorWord a b (m-h)) ha hab)
    (j := m-h) ⟨Int.le_refl _,by omega⟩
  unfold cut firstTest
  rw [Int.sub_sub_self,e]
  omega

theorem cut_start (a b m : Int) (ha : 0 < a) (hab : a < b) :
    cut a b m 0 = 0 := by
  simpa [firstTest] using cut_self a b m 0 ha hab

theorem cut_step (a b m j : Int) (ha : 0 < a) (hab : a < b) :
    let h := cut a b m j
    cut a b m (j+1) = if j = firstTest a b m h then h+1 else h := by
  let h := cut a b m j
  have le : j ≤ firstTest a b m h := (cut_adj _ _ _ _ _ ha hab).mp (Int.le_refl _)
  have lh := (cut_adj a b m (j+1) h ha hab)
  have lo : h ≤ cut a b m (j+1) := by
    apply (cut_adj _ _ _ _ _ ha hab).mpr
    have := (cut_adj a b m (j+1) (cut a b m (j+1)) ha hab).mp (Int.le_refl _)
    omega
  change _ = if j = firstTest a b m h then h+1 else h
  split
  · have u : cut a b m (j+1) ≤ h+1 := by
      apply (cut_adj _ _ _ _ _ ha hab).mpr
      have := floor_rise a b ha hab (m-(h+1))
      rw [show m-(h+1)+1=m-h by omega] at this
      unfold firstTest at le ⊢
      omega
    omega
  · omega

theorem missed (a b m j : Int) (ha : 0 < a) (hab : a < b)
    (he : j ≠ firstTest a b m (cut a b m j)) :
    ¬ testY a b m (slot a b m j) j < b := by
  intro hy
  have lo : 0 ≤ testY a b m (slot a b m j) j := by
    unfold testY slot
    have := quotient_pair (remWord a b m+j*b) (a+b) (by omega)
    omega
  have e := (initial_iff _ _ _ _ _ (by omega)).mp ⟨lo,hy⟩
  have c := congrArg (cut a b m) e
  rw [cut_self _ _ _ _ ha hab] at c
  exact he (by rw [c]; exact e)

def rawSum (a b m : Int) : Nat → Int
  | 0 => 0
  | k+1 => rawSum a b m k + rightScore a b m (slot a b m k) k

theorem regroup (a b m : Int) (ha : 0 < a) (hab : a < b) (k : Nat) :
    rawSum a b m k = running a b m (cut a b m k).toNat := by
  induction k with
  | zero => rw [Int.natCast_zero,cut_start _ _ _ ha hab]; rfl
  | succ k ih =>
    have hn : 0 ≤ cut a b m k := by
      have := (cut_adj a b m k (-1) ha hab)
      rw [firstTest,show m- -1=m+1 by omega] at this
      have := floor_rise a b ha hab m
      omega
    rw [rawSum,ih,Int.natCast_succ,cut_step _ _ _ _ ha hab]
    split
    · next he =>
        rw [show (cut a b m k+1).toNat = (cut a b m k).toNat + 1 by omega,
            running,Int.toNat_of_nonneg hn]
        congr 1
        have e := congrArg (slot a b m) he
        rw [slot_first _ _ _ _ ha hab] at e
        rw [e]
        exact congrArg (rightScore a b m (cut a b m k)) he
    · next he =>
        have miss := missed _ _ _ _ ha hab he
        rw [right_nonfirst _ _ _ _ _ (by omega) (fun hj =>
          miss (((initial_iff _ _ _ _ _ (by omega)).mpr hj).2)),Int.add_zero]

theorem cut_square (a b m n : Int) (hb : 0 < b) :
    cut a b m (2*baseline a b m n+2) = squareH a b m n := by
  have := split_floor a b m hb
  unfold cut squareH squareR
  unfold baseline
  rw [show floorWord a b m-(2*(m*a/b+n)+2) = 2*m-2*n-floorWord a b m-2 by omega]

theorem raw_left (a b m n : Int) (ha : 0 < a) (hab : a < b)
    (hz : -1 ≤ baseline a b m n) :
    let h := squareH a b m n
    2*rawSum a b m (2*baseline a b m n+2).toNat =
      potential (S a b) m h (endIndex a b m h) := by
  rw [regroup _ _ _ ha hab,Int.toNat_of_nonneg (by omega),cut_square _ _ _ _ (by omega)]
  exact left_formula _ _ _ _ ha hab hz

end Kite
