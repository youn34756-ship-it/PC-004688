import RayCut

namespace Kite

noncomputable def raySum (a b m n X Y : Int) : Nat → Int
  | 0 => 0
  | j+1 => raySum a b m n X Y j + rayUnit a b m n X Y j

def counted (t v : Int) (j : Nat) : Int := if 0 ≤ t ∧ t < j then v else 0

theorem count_next (t v : Int) (j : Nat) :
    counted t v (j+1)=counted t v j + pulse j t v := by
  unfold counted pulse
  split <;> split <;> split <;> omega

theorem raw_cut_step (a b m t : Int) (j : Nat) :
    rawSum a b m (min (j+1) t.toNat) =
    rawSum a b m (min j t.toNat) +
      (if (j:Int)<t then rightScore a b m (slot a b m j) j else 0) := by
  split
  · rw [show min (j+1) t.toNat=j+1 by omega,show min j t.toNat=j by omega,rawSum]
  · rw [show min (j+1) t.toNat=min j t.toNat by omega,Int.add_zero]

theorem ray_partial (a b : Int) (slope : EvenSlope a b) (m n X Y : Int)
    (hx : 0 < X ∧ X < 8) (hy : 0 < Y ∧ Y < 8) (j : Nat) :
    let z := baseline a b m n
    let D := diagWeight a b m n X Y
    raySum a b m n X Y j = rawSum a b m (min j (2*z+2).toNat)
      - counted (2*z+0) (D 0) j - counted (2*z+1) (D 1) j + counted (2*z+2) (D 2) j := by
  dsimp only
  induction j with
  | zero => simp [raySum,rawSum,counted]; grind only
  | succ j ih =>
    rw [raySum,ih,ray_split _ _ slope _ _ _ _ _ hx hy (by omega),
      raw_cut_step,count_next,count_next,count_next]
    omega

theorem ray_final (a b : Int) (slope : EvenSlope a b) (m n X Y : Int)
    (hx : 0 < X ∧ X < 8) (hy : 0 < Y ∧ Y < 8) (j : Nat)
    (hj : 2*baseline a b m n+2 < j) :
    let z := baseline a b m n
    let D := diagWeight a b m n X Y
    raySum a b m n X Y j = rawSum a b m (2*z+2).toNat - D 0 - D 1 + D 2 := by
  have g (k : Int) (hk : k ≤ 2) :
      counted (2*baseline a b m n+k) (diagWeight a b m n X Y k) j =
      diagWeight a b m n X Y k := by
    unfold counted
    split
    · rfl
    · have l : 2*baseline a b m n+k < 0 := by omega
      simp [diagWeight,ungrouped,l]
  dsimp only
  rw [ray_partial _ _ slope _ _ _ _ hx hy,
    show min j (2*baseline a b m n+2).toNat=(2*baseline a b m n+2).toNat by omega,
    g 0 (by omega),g 1 (by omega),g 2 (by omega)]

noncomputable def physicalHeights (a b m n : Int) : Heights :=
  let j := (2*baseline a b m n+4).toNat
  let ray := raySum a b m n
  (2*ray 1 4 j,2*ray 4 1 j,2*ray 4 7 j,2*ray 7 4 j)

theorem ray_heights (a b : Int) (slope : EvenSlope a b) (m n : Int) :
    physicalHeights a b m n = testHeights a b m n := by
  unfold physicalHeights testHeights
  dsimp only
  split
  · rw [show (2*baseline a b m n+4).toNat=0 by omega]
    rfl
  · have e (x y : Int) (hx : 0 < x ∧ x < 8) (hy : 0 < y ∧ y < 8) :=
      ray_final a b slope m n x y hx hy (2*baseline a b m n+4).toNat (by omega)
    rw [e 1 4 (by omega) (by omega),e 4 1 (by omega) (by omega),
        e 4 7 (by omega) (by omega),e 7 4 (by omega) (by omega)]
    simp [diagWeight]
    omega

theorem physical_sectors (a b : Int) (slope : EvenSlope a b) (m n : Int) :
    physicalHeights a b m n = sectors a b m n := by
  rw [ray_heights a b slope,all_sectors _ _ _ _ slope.ha slope.hab]

theorem physical_door (a b p q : Int) (ha : 0<a) (hab : a<b) (hp : 0<p)
    (hpq : p<q) (hbq : b<q) (hu : a*b%2=0) (hv : p*q%2=0)
    (hd : a*q-p*b=1 ∨ a*q-p*b= -1) :
    let j := (2*a*b+b*b-a*a)/(2*b)
    (physicalHeights a b a j).1=0 ∧ (physicalHeights p q a j).1=2 := by
  have g := door_separation a b p q ha hab hp hpq hbq hu hv hd
  rw [Int.mul_comm p b] at hd
  have adj := from_even a b p q (b*p-a*q) ha hab hp hpq hbq hu hv rfl (by omega)
  dsimp only
  rw [ray_heights _ _ (slopes adj).1,ray_heights _ _ (slopes adj).2]
  exact g

end Kite
