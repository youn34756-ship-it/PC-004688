import TopFace

namespace Kite

theorem large_top {a b p q s : Int} (adj : Adjacent a b p q s)
    (hb : 20≤b) (m n : Int) (box : Admissible a b (mirrorIndex b q s) m n)
    (pos : lit (physicalHeights a b m n)) :
    (physicalHeights a b m n).2.2.1 ≤ (physicalHeights p q m n).2.2.1 := by
  have le := large_left adj hb m n box pos
  rw [physical_sectors _ _ (slopes adj).1] at le pos ⊢
  rw [physical_sectors _ _ (slopes adj).2] at le ⊢
  have hz := (box_base adj m n box pos).1
  have z := box.above
  unfold sectors at le ⊢
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at le ⊢
  change sectorPhi a b m n≤sectorPhi p q m n at le
  change sectorPhi a b m n+2*diagonal a b m n 2 ≤ sectorPhi p q m n+2*diagonal p q m n 2
  obtain ⟨_,u,f⟩ := box_allow adj hb m n box
  rcases u with e|⟨e,h⟩
  · exact (f e).top_bound le
  have := (diag_hit a b m n (by omega)).1
  have := (diag_hit p q m n (by have := adj.hq;omega)).1
  omega

theorem top_comparison {a b p q s : Int} (adj : Adjacent a b p q s)
    (m n : Int) (box : Admissible a b (mirrorIndex b q s) m n)
    (pos : 0 < (physicalHeights a b m n).2.2.1) :
    (physicalHeights a b m n).2.2.1 ≤ (physicalHeights p q m n).2.2.1 := by
  by_cases hb : b<20
  · exact dominance_at .top _ _ (small_comparison adj hb m n box) pos
  exact large_top adj (by omega) m n box (.inr (.inr (.inl pos)))

end Kite
