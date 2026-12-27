import LowerBudget

namespace Kite

variable {a b p q s m r z t x y u : Int}


def Trouble (a b p q m r z t x y u : Int) :=
  (Rising a b m r z t ∧ eps (floorWord a b r)= -1) ∨
  (Rising p q m x y u ∧ eps (floorWord p q x)=1)

theorem Pair.restrict (f : Pair a b p q s m r z t x y u) (i : Int)
    (l : r≤i) (h : i≤z+1) :
    let N := floorWord a b
    let T := floorWord p q
    (T i=N i-1 → N i=N (i-1)+2) ∧ (T i=N i+1 → N i=N (i-1)+1) ∧
    (T i=N i-1 → T (i+1)=T i+2) ∧ (T i=N i+1 → T (i+1)=T i+1) := by
  have g := f.rows i (by omega) (by omega)
  have k := edited_predecessor f.adj f.hb i (f.rows (i-1) (by omega) (by omega)) g
  have v := edit_sign _ _ _ _ _ _ g
  have w := edit_sign _ _ _ _ _ _ (f.rows (i+1) (by omega) (by omega))
  have := floor_rise a b f.adj.ha f.adj.hab i
  have := floor_rise p q f.adj.hp f.adj.hpq i
  have := f.adj.sign
  have := f.adj.hq
  have := f.hb
  rw [Int.mul_add,Int.mul_one] at w
  dsimp only at v w ⊢;unfold eps at v w;grind

theorem Pair.x_range (f : Pair a b p q s m r z t x y u)
    (bad : Trouble a b p q m r z t x y u) :
    (x=r ∧ floorWord p q x=floorWord a b r) ∨
    (x=r ∧ s*r= -b ∧ floorWord p q x=floorWord a b r-1 ∧
      eps (floorWord a b r)= -1 ∧ eps (floorWord p q x)=1) ∨
    (x=r+1 ∧ s*(r+1)= -b ∧ floorWord p q x=floorWord a b r+1 ∧
      eps (floorWord a b r)= -1 ∧ eps (floorWord p q x)=1) := by
  have := f.le
  have tr := f.restrict r (by omega) (by omega)
  have ts := f.restrict (r+1) (by omega) (by omega)
  dsimp only at tr ts
  rw [Int.add_sub_cancel] at ts
  have er := edit_sign _ _ _ _ _ _ (f.rows r (by omega) (by omega))
  have es := edit_sign _ _ _ _ _ _ (f.rows (r+1) (by omega) (by omega))
  have gr := floor_rise a b f.adj.ha f.adj.hab r
  have gx := floor_rise p q f.adj.hp f.adj.hpq r
  have fr := f.fr
  unfold Last at fr
  have fx := f.fx
  unfold Last at fx
  have edge := f.edge
  have p1 := f.sum
  have p2 := f.par
  have cmp (i : Int) : i≤x ↔ floorWord p q i≤u := by
    have e := (adjoint p q i u f.adj.hp f.adj.hpq).symm
    rw [last_unique _ (floor_rise p q f.adj.hp f.adj.hpq)
      (back_last _ _ _ f.adj.hp f.adj.hpq) f.fx] at e
    exact e
  have x0 := cmp r
  have x1 := cmp (r+1)
  have x2 := cmp (r+1+1)
  have x3 := cmp (r-1)
  have v := backward_rise p q r f.adj.hp f.adj.hpq
  have := floor_rise p q f.adj.hp f.adj.hpq (r+1)
  have bound : r-1≤x ∧ x≤r+1 := by omega
  have lit : (floorWord a b (r+1)=floorWord a b r+2 ∧ eps (floorWord a b r)= -1) ∨
      (floorWord p q (x+1)=floorWord p q x+2 ∧ eps (floorWord p q x)=1 ∧
        (u=floorWord p q x+1 ∨ floorWord p q (m+1)=floorWord p q m+1)) := by
    rcases bad with ⟨g,h⟩|⟨g,h⟩
    · exact .inl ⟨g.step,h⟩
    · exact .inr ⟨g.step,h,g.option.2⟩
  have j : x=r-1 ∨ x=r ∨ x=r+1 := by omega
  clear x2 x3 v bad
  rcases j with e|e|e <;> rw [e] at lit ⊢
  · rw [Int.sub_add_cancel] at lit
    dsimp only at er;unfold eps at er lit;grind
  · have g : eps (floorWord p q r)=1 ∨ eps (floorWord a b r)= -1 := by omega
    dsimp only at er;unfold eps at er lit g ⊢;grind
  · have := f.le
    have mc := f.central m (by omega) (by omega) f.allow.m0
    clear tr er gx
    dsimp only at es;unfold eps at es lit mc ⊢;grind

end Kite
