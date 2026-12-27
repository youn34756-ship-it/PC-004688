import LowerResult

namespace Kite

theorem box_pair {a b p q s : Int} (adj : Adjacent a b p q s)
    (hb : 20≤b) (m n : Int) (box : Admissible a b (mirrorIndex b q s) m n) :
    Pair a b p q s m (squareR a b m n) (Zidx a b m n) (threshold a b m n 2)
      (squareR p q m n) (Zidx p q m n) (threshold p q m n 2) := by
  let r := squareR a b m n
  let z := Zidx a b m n
  have h : 0≤m-r ∧ m-r<2*b := box.height
  have k : 0≤z-m ∧ z-m<b := box.width
  have l : mirrorIndex b q s-2*b≤r+z+1 := box.low
  have u : r+z+1<mirrorIndex b q s := box.high
  have w : z-m≤m-r := (anchor_width _ _ _ _ adj.ha adj.hab h.1).2
  obtain ⟨lo,hi,_,_,pl,mi⟩ := mirror_witness adj
  have allow := allowance b q s _ m r z hb adj.hq (by
    rcases adj.sign with e|e
    · exact .inl ⟨e,pl e⟩
    · exact .inr ⟨e,mi e⟩) lo hi k ⟨w,h.2⟩ l u
  have rows (i : Int) (il : r-1≤i) (iu : i≤z+2) : TableRow a b p q s i :=
    box_table adj m (m-r) (z-m) hb h k (by omega) (by omega) i (by omega) (by omega)

  have bud := lower_budget b q s _ m r z hb adj.hq (by
    rcases adj.sign with e|e
    · exact .inl ⟨e,pl e⟩
    · exact .inr ⟨e,mi e⟩) lo hi k ⟨w,h.2⟩ l u
  have g := fixed_anchors adj m (m-r) (z-m) hb h k (by omega) (by omega)
  rw [show m+(z-m)=z by omega] at g
  refine ⟨adj,hb,allow,bud,⟨?_,?_,w⟩,rows,
    first_last _ _ _ _ adj.ha adj.hab,second_last _ _ _ _ adj.ha adj.hab,
    first_last _ _ _ _ adj.hp adj.hpq,second_last _ _ _ _ adj.hp adj.hpq,
    by unfold threshold;omega,by unfold threshold;omega,?_⟩
  · change r≤m;omega
  · change m≤z;omega
  · change potential (S p q) m (m-r) z=potential (S a b) m (m-r) z+
      2*potential (correction b q s) m (m-r) z
    omega

theorem large_comparison {a b p q s : Int} (adj : Adjacent a b p q s)
    (hb : 20≤b) (m n : Int) (box : Admissible a b (mirrorIndex b q s) m n)
    (pos : lit (physicalHeights a b m n)) :
    dominates (physicalHeights a b m n) (physicalHeights p q m n)=true := by
  have le := large_left adj hb m n box pos
  have top := large_top adj hb m n box pos
  rw [physical_sectors _ _ (slopes adj).1] at le top pos ⊢
  rw [physical_sectors _ _ (slopes adj).2] at le top ⊢
  have hz := (box_base adj m n box pos).1
  have z := box.above
  unfold sectors at le top ⊢
  rw [ite_eq_right (by omega),ite_eq_right (by omega)] at le top ⊢
  change sectorPhi a b m n≤sectorPhi p q m n at le
  change sectorPhi a b m n+2*diagonal a b m n 2 ≤ sectorPhi p q m n+2*diagonal p q m n 2 at top
  have v := square_nonneg p q m n adj.hp adj.hpq hz
  have ym : m ≤ Zidx p q m n := by
    have : 0≤Zidx p q m n-m := (anchor_width _ _ _ _ adj.hp adj.hpq v).1
    omega
  have big : upDiag a b m n<upDiag p q m n → upDiag p q m n=upDiag a b m n+1 ∧
      diagonal a b m n 2≤diagonal p q m n 2 ∧ sectorPhi a b m n+2 ≤ sectorPhi p q m n :=
    (box_pair adj hb m n box).improve ym _ _ _ _
      (up_value _ _ _ _ adj.ha adj.hab) (up_value _ _ _ _ adj.hp adj.hpq)
      (down_value _ _ _ _ (by omega)) (down_value _ _ _ _ (by have := adj.hq;omega))
  unfold upDiag at big
  simp only [dominates,safe,Bool.and_eq_true,decide_eq_true_eq]
  omega

theorem full_comparison {a b p q s : Int} (adj : Adjacent a b p q s)
    (m n : Int) (box : Admissible a b (mirrorIndex b q s) m n) :
    dominates (physicalHeights a b m n) (physicalHeights p q m n)=true := by
  by_cases hb : b<20
  · exact small_comparison adj hb m n box
  by_cases pos : lit (physicalHeights a b m n)
  · exact large_comparison adj (by omega) m n box pos
  unfold lit at pos
  simp only [dominates,safe,Bool.and_eq_true,decide_eq_true_eq]
  omega

end Kite
