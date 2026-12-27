import TopTransfer

namespace Kite

theorem box_allow {a b p q s : Int} (adj : Adjacent a b p q s)
    (hb : 20≤b) (m n : Int) (box : Admissible a b (mirrorIndex b q s) m n) :
    let r := squareR a b m n
    let z := Zidx a b m n
    Allowance b q s m r z ∧
    (floorWord p q m=floorWord a b m ∨
      (eps (floorWord p q m)=1 ∧ eps (floorWord a b m)= -1)) ∧
    (floorWord p q m=floorWord a b m →
      Face a b p q s m r z (threshold a b m n 2) (squareR p q m n) (Zidx p q m n)) := by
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
  refine ⟨allow,?_,?_⟩
  · have := allow.m0
    have := adj.hq
    have e := edit_sign _ _ _ _ _ _ (rows m (by omega) (by omega))
    dsimp only at e;unfold eps at e ⊢;grind
  intro keep
  have g := fixed_anchors adj m (m-r) (z-m) hb h k (by omega) (by omega)
  rw [show m+(z-m)=z by omega] at g
  refine ⟨adj,hb,allow,⟨by change r≤m;omega,by change m≤z;omega⟩,rows,
    first_last _ _ _ _ adj.ha adj.hab,second_last _ _ _ _ adj.ha adj.hab,?_,
    second_last _ _ _ _ adj.hp adj.hpq,keep,by unfold threshold;omega,?_⟩
  · rw [show threshold a b m n 2=threshold p q m n 2 by unfold threshold;omega]
    exact first_last _ _ _ _ adj.hp adj.hpq
  · change potential (S p q) m (m-r) z=potential (S a b) m (m-r) z+
      2*potential (correction b q s) m (m-r) z
    omega

theorem Face.top_bound {a b p q s m n : Int}
    (f : Face a b p q s m (squareR a b m n) (Zidx a b m n)
      (threshold a b m n 2) (squareR p q m n) (Zidx p q m n))
    (le : sectorPhi a b m n≤sectorPhi p q m n) :
    sectorPhi a b m n+2*diagonal a b m n 2 ≤ sectorPhi p q m n+2*diagonal p q m n 2 := by
  obtain ⟨u,v⟩ := diag_hit a b m n (by have := f.hb;omega)
  obtain ⟨w,l⟩ := diag_hit p q m n (by have := f.adj.hp;have := f.adj.hpq;omega)
  have e := f.keep
  rw [e] at w
  rw [show threshold p q m n 2=threshold a b m n 2 by unfold threshold;omega] at l
  have h : eps (floorWord a b m)=1 ∨ eps (floorWord a b m)= -1 := by unfold eps;split <;> omega
  by_cases good : diagonal a b m n 2≤diagonal p q m n 2
  · omega
  have gain : sectorPhi a b m n+2 ≤ sectorPhi p q m n := by
    rcases h with pos|neg
    · rcases f.old_gain (v.mp (by omega)) pos with g|g
      · have := l.mpr g;omega
      · exact g
    · rcases f.new_gain (l.mp (by omega)) (by rw [e,neg]) with g|g
      · have := v.mpr g;omega
      · exact g
  omega

end Kite
