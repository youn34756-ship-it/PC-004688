import TriangleRegion

namespace Kite

def extent (a b r : Int) := r-floorWord a b r-1
def offset (a b m n : Int) := m-extent a b (squareR a b m n)
def OnAxis (a b m n : Int) := 0≤offset a b m n ∧ offset a b (m-1) n<0

theorem extent_mono (a b r s : Int) (h : EvenSlope a b) (le : r≤s) :
    extent a b s≤extent a b r := by
  have := rise_distance _ (floor_rise a b h.ha h.hab) r s le
  unfold extent;omega

theorem extent_band (a b r : Int) (h : EvenSlope a b) :
    (0≤extent a b r ↔ r<0) ∧ (extent a b r<a ↔ -b≤r) ∧
    (r≤0 → extent a b r≤ -r-1) := by
  have ha := h.ha
  have hb := h.hab
  have v := (parent_end a b ha hb).1
  have z : floorWord a b 0=0 := by simp [floorWord]
  have w : floorWord a b (-1)= -2 := (residue_certificate _ _ _ _ (b-a)
    (by omega) (by omega) (by grind)).1
  have p : extent a b (-1)=0 := by unfold extent;omega
  have q : extent a b 0= -1 := by unfold extent;omega
  have l : extent a b (-b)=a-1 := by unfold extent;rw [v.neg];omega
  have u : extent a b (-b-1)=a := by unfold extent;rw [v.prev];omega
  have := extent_mono a b r (-1) h
  have := extent_mono a b 0 r h
  have := extent_mono a b r (-b-1) h
  have := extent_mono a b (-b) r h
  refine ⟨by omega,by omega,?_⟩
  intro le
  have := rise_distance _ (floor_rise a b ha hb) r 0 le
  unfold extent;omega

theorem axis_base (a b m n : Int) (h : EvenSlope a b) (hm : 0≤m) (hn : 0≤n) :
    0≤baseline a b m n := by
  have ha := h.ha
  have hb := h.hab
  have := Int.ediv_nonneg (Int.mul_nonneg hm (Int.le_of_lt ha)) (by omega : 0≤b)
  unfold baseline;omega

theorem offset_east (a b m n : Int) (h : EvenSlope a b) :
    let l := offset a b (m-1) n
    let u := offset a b m n
    l+1≤u ∧ u≤l+2 ∧
    (u=l+2 ↔ Fbit a b m n=0 ∧ floorWord a b m-floorWord a b (m-1)=1 ∧
      floorWord a b (squareR a b m n)-floorWord a b (squareR a b m n-1)=2) := by
  let r := squareR a b m n
  let t := squareR a b (m-1) n
  have v : 0≤r-t ∧ r-t≤1 := (left_ranges _ _ _ _ h.ha h.hab).1
  have eq : r-t=1 ↔ Fbit a b m n=0 ∧ floorWord a b m-floorWord a b (m-1)=1 := by
    constructor
    · exact (left_data _ _ _ _ h.ha h.hab).1
    · rintro ⟨f,g⟩
      have y := r_test a b (m-1) n r h.ha h.hab
      unfold Fbit threshold at f
      unfold r t at *
      omega
  have z := backward_rise a b r h.ha h.hab
  change offset a b (m-1) n+1≤_ ∧ _
  dsimp only [offset,extent]
  unfold r t at *
  rcases show squareR a b (m-1) n=squareR a b m n ∨ squareR a b (m-1) n=squareR a b m n-1
    by omega with e|e <;> rw [e] <;> omega

theorem axis_unique (a b m k n : Int) (h : EvenSlope a b) (x : OnAxis a b m n)
    (y : OnAxis a b k n) : m=k := by
  have mono (i j : Int) (l : i≤j) : offset a b i n≤offset a b j n := by
    have d := rise_distance _ (floor_rise a b h.ha h.hab) i j l
    have u := (first_last _ _ i n h.ha h.hab).1
    have t := (r_test _ _ j n (squareR a b i n) h.ha h.hab).mpr (by unfold threshold at u;omega)
    have := extent_mono _ _ _ _ h t
    unfold offset;omega
  have := mono m (k-1)
  have := mono k (m-1)
  unfold OnAxis at *
  omega

end Kite
