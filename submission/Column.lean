import Weights

namespace Kite

abbrev Plane := Int → Int → Int

def integral (F : Field) (H : Plane) := ∀ m n, H m n-H m (n-1)=
    F m n 1 (-1)+F m n 1 0+F m n 1 1

def fieldView (F : Field) (H : Plane) (t : Triangle) : Int :=
  let m := t.m
  let n := t.n
  let U := F m n 1 1
  let D := F m (n+1) 1 (-1)
  match t.side with
  | .left => H m n
  | .bottom => H m n-U
  | .top => H m n+D
  | .right => H m n-U+D

def col (a b : Int) : Plane := fun m n => rawSum a b m (2*baseline a b m n+2).toNat

theorem col_step (a b : Int) (h : EvenSlope a b) : integral (flux a b) (col a b) := by
  intro m n
  have e : baseline a b m (n-1)=baseline a b m n-1 := by unfold baseline;omega
  unfold col
  rw [e]
  by_cases z : baseline a b m n<0
  · simp only [flux_zero a b m n h z,show (2*baseline a b m n+2).toNat=0 by omega,
      show (2*(baseline a b m n-1)+2).toNat=0 by omega];omega
  let j := (2*baseline a b m n).toNat
  have val : (j:Int)=2*baseline a b m n := by unfold j;omega
  rw [show (2*baseline a b m n+2).toNat=j+1+1 by omega,
      show (2*(baseline a b m n-1)+2).toNat=j by omega,rawSum,rawSum,
      Int.natCast_succ,val]
  have t := weights_score a b h m (2*baseline a b m n) (by omega)
  have u := weights_score a b h m (2*baseline a b m n+1) (by omega)
  have := pair_weight a b h m n (-1)
  have := pair_weight a b h m n 0
  have := pair_weight a b h m n 1
  omega

theorem flux_diags (a b : Int) (h : EvenSlope a b) (m n : Int) :
    ungrouped a b m n 0+ungrouped a b m n 1=flux a b m n 1 1 ∧
    ungrouped a b m n 2=flux a b m (n+1) 1 (-1) := by
  rw [diag_weight _ _ h _ _ 0 (by omega),diag_weight _ _ h _ _ 1 (by omega),
    diag_weight _ _ h _ _ 2 (by omega),Int.add_zero]
  have d := pair_weight a b h m (n+1) (-1)
  dsimp only at d
  rw [low_odd _ _ h,Int.add_zero,show 2*baseline a b m (n+1)=2*baseline a b m n+2
    by unfold baseline;omega] at d
  exact ⟨pair_weight _ _ h _ _ _,d⟩

theorem flux_disjoint (a b : Int) (h : EvenSlope a b) (m n : Int) :
    flux a b m n 1 1=0 ∨ flux a b m (n+1) 1 (-1)=0 := by
  by_cases z : baseline a b m n<0
  · exact .inl (flux_zero _ _ _ _ h z _ _)
  obtain ⟨u,v⟩ := flux_diags a b h m n
  rw [←u,←v,diagonal_eq _ _ _ _ _ h.ha h.hab (by omega) (by omega),
    diagonal_eq _ _ _ _ _ h.ha h.hab (by omega) (by omega),
    diagonal_eq _ _ _ _ _ h.ha h.hab (by omega) (by omega)]
  exact no_crossing a b m n h.ha h.hab

theorem col_zero (a b m n : Int) (z : baseline a b m n<0) : col a b m n=0 := by
  unfold col
  rw [show (2*baseline a b m n+2).toNat=0 by omega];rfl

theorem view_eq (a b : Int) (h : EvenSlope a b) (t : Triangle) :
    rayHeight a b t=2*fieldView (flux a b) (col a b) t := by
  obtain ⟨m,n,s⟩ := t
  have l := flux_diags a b h m n
  simp only [rayHeight,ray_heights a b h,testHeights,fieldView]
  split
  · next z =>
      rw [col_zero _ _ _ _ (by omega),flux_zero a b m n h (by omega),
        flux_zero a b m (n+1) h (by unfold baseline at *;omega)]
      cases s <;> rfl
  · unfold col
    cases s <;> simp only [Side.value] <;> omega

end Kite
