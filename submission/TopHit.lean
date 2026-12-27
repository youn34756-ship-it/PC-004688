import TopBudget

namespace Kite

structure Hit (a b m r z t : Int) : Prop where
  exactT : floorWord a b r=t
  gap : floorWord a b (z+1)=levelAt a b m r+2
  step : floorWord a b (m+1)=floorWord a b m+2
  middle : floorWord a b (z-(m-r))=2*floorWord a b r+2*(m-r)-floorWord a b m

theorem diag_hit (a b m n : Int) (hb : 0<b) :
    let r := squareR a b m n
    let z := Zidx a b m n
    let d := diagonal a b m n 2
    let t := threshold a b m n 2
    (d=0 ∨ d=eps (floorWord a b m)) ∧ (d≠0 ↔ Hit a b m r z t) := by
  dsimp only
  rw [event_diag a b m n 2 hb]
  dsimp only [diagTest]
  rw [Int.sub_sub_self]
  change ( _ ∨ _ ) ∧ _
  unfold Zidx squareR eventR threshold
  constructor
  · split
    · next h =>
        split
        · exact .inr (eps_equal _ _ (by omega))
        · exact .inl rfl
    · exact .inl rfl
  constructor
  · intro h
    split at h
    · split at h
      · constructor <;> first | omega | (unfold levelAt;omega)
      · omega
    · omega
  · rintro ⟨e,g,c,w⟩
    unfold levelAt at g
    split
    · split
      · unfold eps;split <;> omega
      · omega
    · omega

structure Face (a b p q s m r z t x y : Int) : Prop where
  adj : Adjacent a b p q s
  hb : 20≤b
  allow : Allowance b q s m r z
  le : r≤m ∧ m≤z
  rows : ∀ i, r-1 ≤ i → i ≤ z+2 → TableRow a b p q s i
  fr : Last (floorWord a b) t r
  fz : Last (floorWord a b) (levelAt a b m r) z
  fx : Last (floorWord p q) t x
  fy : Last (floorWord p q) (levelAt p q m x) y
  keep : floorWord p q m=floorWord a b m
  par : (t-floorWord a b m)%2=0
  base : potential (S p q) m (m-r) z =
    potential (S a b) m (m-r) z + 2*slack b q s m r z

variable {a b p q s m r z t x y : Int}

theorem Face.shift (f : Face a b p q s m r z t x y) :
    x=r ∨ (x=r-1 ∧ floorWord p q r=t+1 ∧ floorWord a b r=t) ∨
    (x=r+1 ∧ floorWord p q (r+1)=t ∧ floorWord a b (r+1)=t+1) := by
  have := f.le
  have e := edited_index f.adj t r f.fr (f.rows r (by omega) (by omega))
    (f.rows (r+1) (by omega) (by omega))
  rw [last_unique _ (floor_rise p q f.adj.hp f.adj.hpq)
    (back_last p q t f.adj.hp f.adj.hpq) f.fx] at e
  exact e

theorem Face.safe (f : Face a b p q s m r z t x y) (i : Int)
    (l : r≤i) (h : i≤z+1) (u : -2*b<s*i ∧ s*i<q) :
    floorWord p q i=floorWord a b i ∨
    (s*i= -b ∧ eps (floorWord a b i)= -1 ∧ eps (floorWord p q i)=1) := by
  have := f.adj.hq
  have g := edit_sign _ _ _ _ _ _ (f.rows i (by omega) (by omega))
  dsimp only at g;unfold eps at g ⊢;grind

end Kite
