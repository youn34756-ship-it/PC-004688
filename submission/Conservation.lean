import Origin

namespace Kite

theorem dual_point (a b m n : Int) (hb : 0<b) (line : onLine (projection a b m n)) :
    ∃ j, 0 ≤ j ∧ testPoint a b m j=flip (projection a b m n) := by
  let j := 2*baseline a b m n
  have h := (row_line _ _ _ _ hb).mp line
  obtain ⟨k,hk,par⟩ : ∃ k : Int, (k=j ∨ k=j+1) ∧ (floorWord a b m+k)%2≠0 := by
    by_cases e : (floorWord a b m+j)%2=0
    · exact ⟨j+1,.inr rfl,by omega⟩
    · exact ⟨j,.inl rfl,e⟩
  have row : testRow a b m k=n := by unfold j baseline at hk; unfold testRow; omega
  refine ⟨k,by unfold j at hk; omega,?_⟩
  rw [test_point a b m k hb]
  rw [row,ite_eq_right par]

theorem arrow_target (a b m n l d : Int) (ha : 0<a) (hb : a<b)
    (g : arrow a b m n l d) : onLine (projection a b (m+l) (n+d)) := by
  have e := ((physical_move_iff a b ha hb _ g.1 _ _).mp g.2).1
  rw [← move_projection,e]
  exact (first_count _ _ ha hb _ g.1).1

theorem predecessor (a b : Int) (h : EvenSlope a b) (m n : Int)
    (line : onLine (projection a b m n)) :
    ∃ l d, (-1 ≤ l ∧ l ≤ 1) ∧ (-1 ≤ d ∧ d ≤ 1) ∧
      ∀ i k, arrow a b (m+i) (n+k) (-i) (-k) ↔ i=l ∧ k=d := by
  have ha := h.ha
  have hb := h.hab
  obtain ⟨j,hj,r⟩ := dual_point _ _ _ _ (by omega) line
  obtain ⟨l,d,u,v,w,_⟩ := lift_test _ _ h m j hj
  rw [r] at w
  refine ⟨l,d,u,v,?_⟩
  intro i k
  rw [← incoming a b ha hb _ _ _ _ line,w]

theorem flow_balance (a b : Int) (h : EvenSlope a b) (m n : Int) :
    (¬ onLine (projection a b m n) ∧
      ∀ i k, ¬ arrow a b m n i k ∧ ¬ arrow a b (m+i) (n+k) (-i) (-k)) ∨
    (onLine (projection a b m n) ∧
      ∃ l d r e, (-1 ≤ l ∧ l ≤ 1) ∧ (-1 ≤ d ∧ d ≤ 1) ∧
        (-1 ≤ r ∧ r ≤ 1) ∧ (-1 ≤ e ∧ e ≤ 1) ∧
        ∀ i k, (arrow a b m n i k ↔ i=l ∧ k=d) ∧
          (arrow a b (m+i) (n+k) (-i) (-k) ↔ i=r ∧ k=e)) := by
  by_cases line : onLine (projection a b m n)
  · obtain ⟨l,d,u,v,w⟩ := arrow_short a b h m n line
    obtain ⟨r,e,f,g,k⟩ := predecessor a b h m n line
    exact .inr ⟨line,l,d,r,e,u,v,f,g,fun i j => ⟨w i j,k i j⟩⟩
  · refine .inl ⟨line,?_⟩
    intro i k
    refine ⟨fun p => line p.1,?_⟩
    intro p
    have t := arrow_target _ _ _ _ _ _ h.ha h.hab p
    rw [Int.add_neg_cancel_right,Int.add_neg_cancel_right] at t
    exact line t

theorem arrow_injective (a b : Int) (h : EvenSlope a b) (m n i j l d r e : Int)
    (p : arrow a b m n l d) (q : arrow a b i j r e)
    (x : m+l=i+r) (y : n+d=j+e) : m=i ∧ n=j := by
  have line := arrow_target _ _ _ _ _ _ h.ha h.hab p
  obtain ⟨_,_,_,_,w⟩ := predecessor a b h _ _ line
  have u := w (-l) (-d)
  have v := w (-r) (-e)
  rw [Int.add_neg_cancel_right,Int.add_neg_cancel_right,Int.neg_neg,Int.neg_neg] at u
  rw [x,y,Int.add_neg_cancel_right,Int.add_neg_cancel_right,Int.neg_neg,Int.neg_neg] at v
  have := u.mp p
  have := v.mp q
  omega

end Kite
