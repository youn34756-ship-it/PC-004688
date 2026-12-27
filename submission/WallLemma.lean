import VerticalHeight

namespace Kite

theorem box_shape (a b D m n : Int) (ha : 0<a) (hb : a<b)
    (hz : -1 ≤ baseline a b m n) :
    Admissible a b D m n ↔ squareH a b m n<2*b ∧ squareK a b m n<b ∧
      ¬ squareT a b m n<D-2*b ∧ squareT a b m n<D := by
  have u := square_nonneg _ _ _ _ ha hb hz
  have v : 0 ≤ squareK a b m n := (anchor_width a b m _ ha hb u).1
  exact ⟨fun h => ⟨h.height.2,h.width.2,Int.not_lt.mpr h.low,h.high⟩,
    fun ⟨i,j,k,l⟩ => ⟨hz,⟨u,i⟩,⟨v,j⟩,by omega,l⟩⟩

theorem horizontal_wall {a b p q s : Int} (adj : Adjacent a b p q s) (m n : Int)
    (left : 0 < (physicalHeights a b (m-1) n).2.2.2)
    (right : 0 < (physicalHeights a b m n).1) :
    Admissible a b (mirrorIndex b q s) (m-1) n ↔ Admissible a b (mirrorIndex b q s) m n := by
  have h := (slopes adj).1
  rw [physical_sectors a b h] at left right
  have l := above_of_lit a b (m-1) n (.inr (.inr (.inr left)))
  have r := above_of_lit a b m n (.inl right)
  have ha := h.ha
  have hb := h.hab
  have nz : sectorPhi a b m n ≠ 0 := by
    unfold sectors at right
    rw [ite_eq_right (by omega)] at right
    change 0 < sectorPhi a b m n at right
    omega
  have cross (C : Int) (hc : C=mirrorIndex b q s ∨ C=mirrorIndex b q s-2*b) :
      squareT a b (m-1) n<C ↔ squareT a b m n<C := by
    have := left_ranges a b m n ha hb
    have := (left_delta a b m n).1
    constructor
    · intro e
      by_cases g : C ≤ squareT a b m n
      · exact (nz (horizontal_mirror adj m n C hc e g)).elim
      omega
    · omega
  obtain ⟨x,y⟩ := horizontal_limits _ _ _ _ ha hb h.odd nz
  rw [box_shape _ _ _ _ _ ha hb l,box_shape _ _ _ _ _ ha hb r,x,y,
      cross _ (.inr rfl),cross _ (.inl rfl)]

theorem vertical_wall {a b p q s : Int} (adj : Adjacent a b p q s) (m n : Int)
    (low : 0 < (physicalHeights a b m n).2.2.1)
    (high : 0 < (physicalHeights a b m (n+1)).2.1) :
    Admissible a b (mirrorIndex b q s) m n ↔ Admissible a b (mirrorIndex b q s) m (n+1) := by
  have h := (slopes adj).1
  rw [physical_sectors a b h] at low high
  have l := above_of_lit a b m n (.inr (.inr (.inl low)))
  have r := above_of_lit a b m (n+1) (.inr (.inl high))
  have ha := h.ha
  have hb := h.hab
  unfold sectors at low high
  rw [ite_eq_right (by omega)] at low high
  change 0 < sectorPhi a b m n+2*diagonal a b m n 2 at low
  change 0 < sectorPhi a b m (n+1)-2*(diagonal a b m (n+1) 0+diagonal a b m (n+1) 1) at high
  have := up_ranges a b m n ha hb
  have := up_delta a b m n
  dsimp only at this
  have cross (C : Int) (hc : C=mirrorIndex b q s ∨ C=mirrorIndex b q s-2*b) :
      squareT a b m n<C ↔ squareT a b m (n+1)<C := by
    constructor
    · omega
    · intro e
      by_cases g : C ≤ squareT a b m n
      · have := vertical_mirror adj m n C hc e g
        omega
      omega
  have x : squareH a b m n < 2*b ↔ squareH a b m (n+1) < 2*b := by
    constructor
    · intro e
      by_cases g : 2*b ≤ squareH a b m (n+1)
      · have := vertical_height a b m n ha hb h.odd e g
        omega
      omega
    · omega
  have y : squareK a b m n < b ↔ squareK a b m (n+1) < b := by
    constructor
    · intro e
      by_cases g : b ≤ squareK a b m (n+1)
      · have := vertical_width a b m n ha hb h.odd e g
        omega
      omega
    · omega
  rw [box_shape _ _ _ _ _ ha hb l,box_shape _ _ _ _ _ ha hb r,x,y,
      cross _ (.inr rfl),cross _ (.inl rfl)]

end Kite
