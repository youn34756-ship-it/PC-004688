import MLoss

namespace Kite

theorem left_bound {a b p q s : Int} (adj : Adjacent a b p q s) (hb : 20≤b)
    (m r z n D : Int) (hd : D=mirrorIndex b q s)
    (hk : 0≤z-m ∧ z-m<b) (hh : z-m≤m-r ∧ m-r<2*b)
    (low : D-2*b≤r+z+1) (high : r+z+1<D) (hm : m=r → floorWord a b r%2=0)
    (fr : Last (floorWord a b) (threshold a b m n 2) r)
    (fz : Last (floorWord a b) (levelAt a b m r) z) :
    potential (S a b) m (m-r) z ≤ sectorPhi p q m n := by
  subst D
  have rows (i : Int) (il : r-1≤i) (iu : i≤z+2) : TableRow a b p q s i :=
    box_table adj m (m-r) (z-m) hb (by omega) hk (by omega) (by omega) i (by omega) (by omega)
  have hq := adj.hq
  have mr := rows m (by omega) (by omega)
  have ne : s*m= -b → r<m := by
    intro e
    have f := mr.1
    rw [e] at f
    unfold floorDelta at f
    have g := edit_sign _ _ _ _ _ _ mr
    dsimp only at g;unfold eps at g;grind
  have base := fixed_anchors adj m (m-r) (z-m) hb (by omega) hk (by omega) (by omega)
  rw [show m+(z-m)=z by omega] at base
  have comp := general_loss adj hb m r _ z (by unfold threshold;omega) fr fz (by omega) rows
  obtain ⟨lo,hi,_,_,plus,minus⟩ := mirror_witness adj
  rcases adj.sign with e|e
  · obtain ⟨u,v⟩ := plus_budget b q _ m r z hb hq (plus e) lo hi hk hh low high
      (by rw [e,Int.one_mul] at ne;exact ne)
    have g := m_loss adj m n mr (by rw [e,Int.one_mul];exact u)
    rw [e] at base comp g
    omega
  · obtain ⟨u,v⟩ := minus_budget b q _ m r z hb hq (minus e) lo hi hk hh low high
      (by rw [e] at ne;omega)
    have g := m_loss adj m n mr (by rw [e];omega)
    subst s
    split at v
    · next k =>
        have := contact adj hb m r _ z k.1 k.2 fr fz rows
        have : 0 ≤ costZ b q (-1) z := by unfold costZ;split <;> omega
        omega
    · omega

theorem large_left {a b p q s : Int} (adj : Adjacent a b p q s) (hb : 20≤b)
    (m n : Int) (box : Admissible a b (mirrorIndex b q s) m n)
    (pos : lit (physicalHeights a b m n)) :
    (physicalHeights a b m n).1 ≤ (physicalHeights p q m n).1 := by
  rw [physical_sectors _ _ (slopes adj).1] at pos ⊢
  rw [physical_sectors _ _ (slopes adj).2]
  obtain ⟨hz,h⟩ := box_base adj m n box pos
  have z := box.above
  unfold sectors
  rw [ite_eq_right (by omega),ite_eq_right (by omega)]
  have l := box.height
  have v : squareK a b m n≤squareH a b m n :=
    (anchor_width _ _ _ _ adj.ha adj.hab l.1).2
  exact left_bound adj hb m (squareR a b m n) (Zidx a b m n) n _ rfl box.width
    ⟨v,l.2⟩ box.low box.high (by unfold squareH at h;omega)
    (first_last _ _ _ _ adj.ha adj.hab) (second_last _ _ _ _ adj.ha adj.hab)

theorem left_comparison {a b p q s : Int} (adj : Adjacent a b p q s)
    (m n : Int) (box : Admissible a b (mirrorIndex b q s) m n)
    (pos : 0 < (physicalHeights a b m n).1) :
    (physicalHeights a b m n).1 ≤ (physicalHeights p q m n).1 := by
  by_cases hb : b<20
  · exact dominance_at .left _ _ (small_comparison adj hb m n box) pos
  exact large_left adj (by omega) m n box (.inl pos)

end Kite
