import TailWord

namespace Kite

structure Window (m l u r z : Int) : Prop where
  m1 : l ≤ m
  m2 : m+1 ≤ u
  r1 : l ≤ r-1
  r2 : r+1 ≤ u
  z1 : l ≤ z
  z2 : z+1 ≤ u
  w1 : l ≤ z-(m-r)
  w2 : z-(m-r) ≤ u

theorem child_window (a b p q m n k : Int) (ha : 0<a) (hb : a<b) (hp : 0<p)
    (hq : p<q) (hz : -1 ≤ baseline a b m n) (hk : 0 ≤ k ∧ k ≤ 2)
    (close : CloseWords a b p q m n) :
    Window m (squareR a b m n-6) (eventZ a b m n 2+6)
      (eventR p q m n k) (eventZ p q m n k) := by
  have h := child_offsets a b p q m n k ha hb hp hq hz hk close
  have g := square_nonneg a b m n ha hb hz
  have l : 0 ≤ eventZ a b m n 2-m := (anchor_width a b m _ ha hb g).1
  unfold squareH at g
  dsimp only at h
  constructor <;> omega

theorem event_diag (a b m n k : Int) (hb : 0<b) :
    let r := eventR a b m n k
    let z := eventZ a b m n k
    diagonal a b m n k =
      if floorWord a b r=threshold a b m n k then
        diagTest (floorWord a b) m (m-r) z k else 0 := by
  have e := cutoff_event a b m n k hb
  dsimp only at e
  dsimp only [diagonal,diag,eventZ,eventR,threshold]
  simp only [e.2]
  simp only [e.1,Int.sub_sub_self]
  split <;> simp_all only [ite_true,ite_false]

theorem stable_event (a b p q m n k l u : Int) (ha : 0<a) (hb : a<b) (hp : 0<p)
    (hq : p<q) (win : Window m l u (eventR a b m n k) (eventZ a b m n k))
    (eq : ∀ i, l ≤ i → i ≤ u → floorWord a b i=floorWord p q i) :
    eventR a b m n k=eventR p q m n k ∧ eventZ a b m n k=eventZ p q m n k ∧
    diagonal a b m n k=diagonal p q m n k := by
  let r := eventR a b m n k
  let z := eventZ a b m n k
  change Window m l u r z at win
  obtain ⟨m1,m2,r1,r2,z1,z2,w1,w2⟩ := win
  have t : threshold a b m n k=threshold p q m n k := by
    unfold threshold
    rw [eq m m1 (by omega)]
  have g : r=eventR p q m n k := by
    have e : Last (floorWord a b) (threshold a b m n k) r := back_last _ _ _ ha hb
    unfold Last at e
    rw [t,eq r (by omega) (by omega),eq (r+1) (by omega) r2] at e
    exact last_unique _ (floor_rise _ _ hp hq) e (back_last _ _ _ hp hq)
  have v : z=eventZ p q m n k := by
    have e : Last (floorWord a b) (secondLevel a b m n k) z := by
      unfold z
      rw [event_back]
      exact back_last _ _ _ ha hb
    have h : secondLevel a b m n k=secondLevel p q m n k := by
      dsimp only [secondLevel]
      rw [← g]
      change floorWord a b r+_ = _
      rw [eq r (by omega) (by omega)]
    unfold Last at e
    rw [h,eq z z1 (by omega),eq (z+1) (by omega) z2] at e
    rw [event_back]
    exact last_unique _ (floor_rise _ _ hp hq) e (back_last _ _ _ hp hq)
  refine ⟨g,v,?_⟩
  rw [event_diag a b _ _ _ (by omega),event_diag p q _ _ _ (by omega),← g,← v]
  change (if floorWord a b r=_ then diagTest _ _ (m-r) z _ else _) = _
  dsimp only [diagTest]
  rw [Int.sub_sub_self,t,eq r (by omega) (by omega),eq (r-1) r1 (by omega),
    eq (z+1) (by omega) z2,eq m m1 (by omega),eq (m+1) (by omega) m2,eq _ w1 w2]

end Kite
