import OrbitClosure

namespace Kite

noncomputable def unitOf (P : Prop) : Int := by
  classical
  exact if P then 1 else 0

theorem unit_yes {P : Prop} (h : P) : unitOf P=1 := by simp [unitOf,h]
theorem unit_no {P : Prop} (h : ¬P) : unitOf P=0 := by simp [unitOf,h]

theorem unit_cases (P : Prop) : (P ∧ unitOf P=1) ∨ (¬P ∧ unitOf P=0) := by
  by_cases h : P
  · exact .inl ⟨h,unit_yes h⟩
  · exact .inr ⟨h,unit_no h⟩

theorem unit_congr {P Q : Prop} (e : P ↔ Q) : unitOf P=unitOf Q := by rw [propext e]

abbrev Field := Int → Int → Int → Int → Int

noncomputable def flux (a b : Int) : Field := fun m n i j =>
  unitOf (arrow a b m n i j)-unitOf (arrow a b (m+i) (n+j) (-i) (-j))

def skew (F : Field) := ∀ m n i j, F (m+i) (n+j) (-i) (-j)= -F m n i j

def balanced (F : Field) := ∀ m n, F m n 1 0 + F m n 1 1 + F m n 0 1 + F m n (-1) 1 +
  F m n (-1) 0 + F m n (-1) (-1) + F m n 0 (-1) + F m n 1 (-1) = 0

theorem flux_skew (a b : Int) : skew (flux a b) := by
  intro m n i j
  simp only [flux,Int.add_neg_cancel_right,Int.neg_neg];omega

theorem nine_sum (P : Int → Int → Prop) (u v : Int)
    (hu : -1≤u ∧ u≤1) (hv : -1≤v ∧ v≤1) (e : ∀ i j, P i j ↔ i=u ∧ j=v) :
    unitOf (P 1 0) + unitOf (P 1 1) + unitOf (P 0 1) + unitOf (P (-1) 1) +
    unitOf (P (-1) 0) + unitOf (P (-1) (-1)) + unitOf (P 0 (-1)) + unitOf (P 1 (-1)) +
    unitOf (P 0 0) = 1 := by
  have a : u= -1 ∨ u=0 ∨ u=1 := by omega
  have b : v= -1 ∨ v=0 ∨ v=1 := by omega
  rcases a with rfl|rfl|rfl <;> rcases b with rfl|rfl|rfl <;> simp [unitOf,e]

theorem flux_balance (a b : Int) (h : EvenSlope a b) : balanced (flux a b) := by
  intro m n
  rcases flow_balance a b h m n with ⟨_,g⟩|⟨_,i,j,r,d,hi,hj,hr,hd,e⟩
  · have zero (i j : Int) : flux a b m n i j=0 := by
      rw [flux,unit_no (g i j).1,unit_no (g i j).2];rfl
    simp [zero]
  · have x := nine_sum (arrow a b m n) i j hi hj (fun l k => (e l k).1)
    have y := nine_sum (fun l k => arrow a b (m+l) (n+k) (-l) (-k)) r d hr hd
      (fun l k => (e l k).2)
    simp only [flux,Int.add_zero,Int.neg_zero] at y ⊢
    omega

theorem flux_zero (a b m n : Int) (h : EvenSlope a b) (hz : baseline a b m n<0)
    (i j : Int) : flux a b m n i j=0 := by
  have hh := h.ha
  have hl := h.hab
  rcases flow_balance a b h m n with ⟨_,g⟩|⟨l,_⟩
  · rw [flux,unit_no (g i j).1,unit_no (g i j).2];rfl
  · have := (row_line _ _ _ _ (by omega)).mp l;omega

end Kite
