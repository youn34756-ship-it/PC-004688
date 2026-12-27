import AxisBridge

namespace Kite

theorem outside_step {a b : Int} {x y : Triangle} (g : outside a b x)
    (t : Touch x y) (z : rayHeight a b y=0) : outside a b y :=
  .step g t (fun p => by have := path_pos p;omega)

theorem all_dark (a b m n : Int) (none : ∀ s, ¬positivePath a b ⟨m,n,s⟩)
    (s : Side) (u : outside a b ⟨m,n,s⟩) (t : Side) : outside a b ⟨m,n,t⟩ := by
  by_cases e : s=t
  · subst t;exact u
  by_cases l : s.opposite=t
  · subst t
    obtain ⟨r,h,k⟩ : ∃ r, Touch ⟨m,n,s⟩ ⟨m,n,r⟩ ∧ Touch ⟨m,n,r⟩ ⟨m,n,s.opposite⟩ := by
      cases s with
      | left | right => exact ⟨.top,.inner _ _ _ _ (by decide) (by decide),
          .inner _ _ _ _ (by decide) (by decide)⟩
      | top | bottom => exact ⟨.left,.inner _ _ _ _ (by decide) (by decide),
          .inner _ _ _ _ (by decide) (by decide)⟩
    exact .step (.step u h (none r)) k (none _)
  exact .step u (.inner m n s t e l) (none _)

def exteriorSquare (a b m n : Int) := ∀ s, outside a b ⟨m,n,s⟩

theorem baseline_dark (a b m n : Int) (h : EvenSlope a b) (z : baseline a b m n< -1)
    (s : Side) : ¬positivePath a b ⟨m,n,s⟩ := by
  intro p
  have := path_pos p
  simp only [rayHeight,physical_sectors _ _ h,sectors,ite_eq_left z] at this
  cases s <;> contradiction

theorem floor_out (a b : Int) (h : EvenSlope a b) : exteriorSquare a b 0 (-2) := by
  have t : outside a b baseOut := .start (base_outside _ _ h)
  have bot : outside a b ⟨0,-1,.top⟩ :=
    .step t (by simpa [baseOut] using Touch.south 0 (-1)) (by
      intro p
      have u := path_pos p
      rw [view_eq _ _ h] at u
      change 0<2*(col a b 0 (-1)+flux a b 0 0 1 (-1)) at u
      have e := (origin_arrows _ _ h).1
      obtain ⟨_,_,_,_,g⟩ := arrow_short _ _ h _ _ e.1
      have k := (g _ _).mp e
      have q : ¬arrow a b 0 0 1 (-1) := by intro l;have := (g _ _).mp l;omega
      rw [col_zero _ _ _ _ (by simp [baseline]),flux,unit_no q] at u
      have := unit_cases (arrow a b (0+1) (0+ -1) (-1) (- -1))
      omega)
  have zz : baseline a b 0 (-1)<0 := by simp [baseline]
  have left : outside a b ⟨0,-1,.left⟩ :=
    outside_step bot (.inner _ _ _ _ (by decide) (by decide))
      (by rw [view_eq _ _ h];change 2*col a b 0 (-1)=0;rw [col_zero _ _ _ _ zz];rfl)
  have low : outside a b ⟨0,-1,.bottom⟩ :=
    outside_step left (.inner _ _ _ _ (by decide) (by decide))
      (by rw [view_eq _ _ h]; change 2*(col a b 0 (-1)-flux a b 0 (-1) 1 1)=0
          rw [col_zero _ _ _ _ zz,flux_zero _ _ _ _ h zz];rfl)
  have z := baseline_dark a b 0 (-2) h (by simp [baseline])
  exact all_dark _ _ _ _ z .top (.step low (by simpa using Touch.south 0 (-2)) (z .top))

theorem floor_row (a b : Int) (h : EvenSlope a b) (n : Int) (l : n≤ -2) :
    exteriorSquare a b 0 n := by
  obtain ⟨k,rfl⟩ : ∃ k : Nat, n= -2-k := ⟨(-2-n).toNat,by omega⟩
  induction k with
  | zero => exact floor_out _ _ h
  | succ k ih =>
    have z := baseline_dark a b 0 (-2-↑(k+1)) h (by simp [baseline];omega)
    have u := ih (by omega) .bottom
    apply all_dark _ _ _ _ z .top
    apply Path.step _ (Touch.south _ _) (z _)
    rw [show (-2:Int)-↑(k+1)+1= -2-k by omega];exact u

end Kite
