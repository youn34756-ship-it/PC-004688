import LowerShift

namespace Kite

variable {a b p q s m r z t x y u : Int}


def UpValue (a b m r z t v : Int) :=
  (v=0 ∨ v=eps (floorWord a b r)) ∧ (v≠0 ↔ Rising a b m r z t)

def DownValue (a b m r z t v : Int) :=
  (v=0 ∨ v=eps (floorWord a b r)) ∧ (v≠0 ↔ Hit a b m r z t)

theorem down_value (a b m n : Int) (hb : 0<b) :
    DownValue a b m (squareR a b m n) (Zidx a b m n) (threshold a b m n 2)
      (diagonal a b m n 2) := by
  obtain ⟨u,v⟩ := diag_hit a b m n hb
  refine ⟨?_,v⟩
  by_cases e : diagonal a b m n 2=0
  · exact .inl e
  have k := (v.mp e).exactT
  unfold threshold at k
  rw [eps_equal _ (floorWord a b m) (by omega)]
  exact u

theorem Pair.improve (f : Pair a b p q s m r z t x y u) (ym : m≤y)
    (i j v w : Int) (i0 : UpValue a b m r z t i) (j0 : UpValue p q m x y u j)
    (v0 : DownValue a b m r z t v) (w0 : DownValue p q m x y u w)
    (inc : i<j) :
    j=i+1 ∧ v≤w ∧ Gain a b p q m r z x y := by
  obtain ⟨i1,i2⟩ := i0
  obtain ⟨j1,j2⟩ := j0
  obtain ⟨v1,v2⟩ := v0
  obtain ⟨w1,w2⟩ := w0
  have g := eps_range (floorWord a b r)
  have l := eps_range (floorWord p q x)
  have bad : Trouble a b p q m r z t x y u := by
    by_cases k : i<0
    · exact .inl ⟨i2.mp (by omega),by omega⟩
    exact .inr ⟨j2.mp (by omega),by omega⟩
  by_cases e : floorWord p q x=floorWord a b r
  · have ex : x=r := by
      rcases f.x_range bad with k|k|k <;> omega
    have sign : eps (floorWord p q x)=eps (floorWord a b r) := by rw [e]
    obtain ⟨old,new⟩ := f.same_r ex e
    obtain ⟨u1,u2⟩ := f.corner e
    refine ⟨by omega,?_,?_⟩
    · by_cases k : i<0
      · have : w=0 := by
          by_cases h : w=0
          · exact h
          exact (u1 (i2.mp (by omega)) (w2.mp h)).elim
        omega
      have : v=0 := by
        by_cases h : v=0
        · exact h
        exact (u2 (j2.mp (by omega)) (by omega) (v2.mp h)).elim
      omega
    · by_cases k : i<0
      · rcases old (i2.mp (by omega)) (by omega) with h|h
        · have := j2.mpr h;omega
        exact h
      rcases new (j2.mp (by omega)) (by omega) with h|h
      · have := i2.mpr h;omega
      exact h
  obtain ⟨a1,a2,a3,a4⟩ := f.changed ym bad e
  have a5 : i=0 ∨ j=0 := by
    by_cases i3 : i=0
    · exact .inl i3
    by_cases j3 : j=0
    · exact .inr j3
    exact (a4 ⟨i2.mp i3,j2.mp j3⟩).elim
  exact ⟨by omega,by omega,a3⟩

end Kite
