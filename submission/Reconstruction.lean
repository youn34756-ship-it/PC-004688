import Integration

namespace Kite

theorem reconstruct (F : Field) (H : Plane) (a b : Int) (ha : 0<a) (hb : a<b)
    (f : skew F) (hf : balanced F) (low : below a b F) (bound : short F)
    (bot : grounded a b H) (sum : integral F H) : gradient (fieldView F H)=F := by
  let G := gradient (fieldView F H)
  have gs : skew G := grad_skew _ (view_coherent F H)
  have east (m n j : Int) (l : -1≤j) (u : j≤1) : G m n 1 j=F m n 1 j := by
    have g : G m n 1 1=F m n 1 1 ∧ G m n 1 0=F m n 1 0 ∧ G m n 1 (-1)=F m n 1 (-1) :=
      grad_east F H sum m n
    rcases show j= -1 ∨ j=0 ∨ j=1 by omega with rfl|rfl|rfl <;> omega
  have north (m n : Int) : F m n 0 1=G m n 0 1 :=
    north_eq F H a b ha hb f hf low bot sum m n
  funext m n i j
  change G m n i j=_
  by_cases ok : (-1≤i ∧ i≤1) ∧ (-1≤j ∧ j≤1) ∧ (i≠0 ∨ j≠0)
  · rcases show i= -1 ∨ i=0 ∨ i=1 by omega with rfl|rfl|rfl
    · exact west_of_east G F gs f east m n j ok.2.1.1 ok.2.1.2
    · rcases show j= -1 ∨ j=1 by omega with rfl|rfl
      · have l := f m n 0 (-1)
        have u := gs m n 0 (-1)
        simp only [Int.add_zero,Int.neg_neg,Int.neg_zero,north] at l u
        omega
      · exact (north m n).symm
    · exact east _ _ _ ok.2.1.1 ok.2.1.2
  have u : short G := grad_short _
  have := bound m n i j
  have := u m n i j
  omega

theorem flux_short (a b : Int) (h : EvenSlope a b) : short (flux a b) := by
  intro m n i j e
  have t : i≠0 ∨ j≠0 := by
    by_cases u : i=0 ∧ j=0
    · simp [flux,u.1,u.2] at e
    omega
  rcases flow_balance a b h m n with ⟨_,g⟩|⟨_,l,d,r,k,u,v,w,z,f⟩
  · rw [flux,unit_no (g i j).1,unit_no (g i j).2] at e;omega
  · unfold flux at e
    have := f i j
    have := unit_cases (arrow a b m n i j)
    have := unit_cases (arrow a b (m+i) (n+j) (-i) (-j))
    grind only

noncomputable def height (a b : Int) := fieldView (flux a b) (col a b)

theorem physical_gradient (a b : Int) (h : EvenSlope a b) :
    gradient (height a b)=flux a b :=
  reconstruct _ _ a b h.ha h.hab (flux_skew a b) (flux_balance a b h)
    (fun m n z => flux_zero a b m n h z) (flux_short _ _ h)
    (col_zero a b) (col_step a b h)

theorem height_ray (a b : Int) (h : EvenSlope a b) (t : Triangle) :
    rayHeight a b t=2*height a b t := view_eq a b h t

end Kite
