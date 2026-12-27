import OuterAccess

namespace Kite

theorem floor_east (a b : Int) (h : EvenSlope a b) (m n : Int)
    (hm : 0≤m) (l : baseline a b m n< -1) : exteriorSquare a b m n := by
  obtain ⟨k,rfl⟩ : ∃ k : Nat, m=(k:Int) := ⟨m.toNat,by omega⟩
  induction k with
  | zero =>
    apply floor_row a b h n
    simp [baseline] at l;omega
  | succ k ih =>
    rw [Int.natCast_succ] at *
    have v := floor_rise a b h.ha h.hab k
    have ha := h.ha
    have hb := h.hab
    rw [split_floor _ _ _ (by omega),split_floor a b k (by omega)] at v
    have w := ih (by omega) (by unfold baseline at *;omega) .right
    have z := baseline_dark a b _ _ h l
    apply all_dark _ _ _ _ z .left
    apply Path.step _ (Touch.east _ _) (z _)
    rw [Int.add_sub_cancel];exact w

theorem far_east (a b : Int) (h : EvenSlope a b) (n : Int) (hn : 0≤n) :
    exteriorSquare a b (2*b) n := by
  obtain ⟨_,_,_,adj⟩ := neighbor_exists h
  let k := -2-(2*b)*a/b
  have ini := floor_east a b h (2*b) k (by have := h.ha; have := h.hab;omega)
    (by unfold k baseline;omega)
  have bound : k≤n := by
    have ha := h.ha
    have hb := h.hab
    have := Int.ediv_nonneg (Int.mul_nonneg (by omega : 0≤2*b) (Int.le_of_lt ha)) (by omega : 0≤b)
    unfold k;omega
  have go (i : Nat) : exteriorSquare a b (2*b) (k+i) := by
    induction i with
    | zero => simpa using ini
    | succ i ih =>
      rw [Int.natCast_succ,←Int.add_assoc]
      have z (s : Side) : ¬positivePath a b ⟨2*b,k+i+1,s⟩ := by
        intro e
        have := (confined_bounds adj _ e).2.1
        exact (Int.lt_irrefl _) this
      exact all_dark _ _ _ _ z .bottom (.step (ih .top) (Touch.north _ _) (z _))
  rw [show n=k+↑(n-k).toNat by omega]
  exact go _

theorem high_exterior (a b : Int) (h : EvenSlope a b) (m n : Int) (hm : 0≤m)
    (hn : 0≤n) (cap : 2*b≤squareH a b m n) : exteriorSquare a b m n := by
  obtain ⟨_,_,_,adj⟩ := neighbor_exists h
  have empty (x : Int) (k : 2*b≤squareH a b x n ∨ 2*b≤x) (s : Side) :
      ¬positivePath a b ⟨x,n,s⟩ := by
    intro p
    have e : squareH a b x n<2*b := (confinement adj _ p).1.height.2
    have f : x<2*b := (confined_bounds adj _ p).2.1
    omega
  by_cases l : 2*b≤m
  · obtain ⟨k,rfl⟩ : ∃ k : Nat, m=2*b+k := ⟨(m-2*b).toNat,by omega⟩
    clear cap l hm
    induction k with
    | zero => simpa using far_east _ _ h n hn
    | succ k ih =>
      rw [Int.natCast_succ,←Int.add_assoc]
      have t := empty (2*b+k+1) (.inr (by omega))
      apply all_dark _ _ _ _ t .left
      apply Path.step _ (Touch.east _ _) (t _)
      rw [Int.add_sub_cancel];exact ih .right
  obtain ⟨k,rfl⟩ : ∃ k : Nat, m=2*b-k := ⟨(2*b-m).toNat,by omega⟩
  clear l hm
  induction k with
  | zero => simpa using far_east _ _ h n hn
  | succ k ih =>
    rw [show 2*b-↑(k+1)=2*b-k-1 by omega] at cap ⊢
    have u := (left_ranges a b (2*b-k) n h.ha h.hab).1
    have v := (left_delta a b (2*b-k) n).2.2
    have w := ih (by omega)
    have t := empty _ (.inl cap)
    exact all_dark _ _ _ _ t .right (.step (w .left) (Touch.west _ _) (t _))

end Kite
