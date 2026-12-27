import Winding

namespace Kite

theorem walk_int (P : Int → Prop) (base : P 0) (step : ∀ i, P i ↔ P (i+1)) (i : Int) : P i := by
  cases i with
  | ofNat n =>
    change P (n:Int)
    induction n with
    | zero => exact base
    | succ n ih => rw [Int.natCast_succ];exact (step _).mp ih
  | negSucc n =>
    change P (-((n:Int)+1))
    induction n with
    | zero => exact (step _).mpr base
    | succ n ih =>
      apply (step _).mpr
      rw [Int.natCast_succ,show -((n:Int)+1+1)+1= -((n:Int)+1) by omega];exact ih

theorem across_all (P : Triangle → Prop) (base : P root)
    (step : ∀ {x y}, Touch x y → (P x ↔ P y)) (t : Triangle) : P t := by
  have localEq (m n : Int) (s : Side) : P ⟨m,n,.left⟩ ↔ P ⟨m,n,s⟩ := by
    cases s with
    | left => rfl
    | bottom => exact step (.inner _ _ _ _ (by decide) (by decide))
    | top => exact step (.inner _ _ _ _ (by decide) (by decide))
    | right =>
      exact (step (Touch.inner m n .left .top (by decide) (by decide))).trans
        (step (.inner _ _ _ _ (by decide) (by decide)))
  have x0 (m : Int) : P ⟨m,0,.left⟩ := by
    apply walk_int (fun k => P ⟨k,0,.left⟩) base _ m
    intro k
    have e := step (Touch.east (k+1) 0)
    rw [Int.add_sub_cancel] at e
    exact (localEq k 0 .right).trans e
  obtain ⟨m,n,s⟩ := t
  apply (localEq m n s).mp
  apply walk_int (fun k => P ⟨m,k,.left⟩) (x0 m) _ n
  intro k
  exact (localEq m k .top).trans ((step (Touch.north m k)).trans (localEq m (k+1) .bottom).symm)

theorem gradient_unique {V W : Values} (eq : gradient V=gradient W)
    (start : V root=W root) : V=W := by
  funext t
  apply across_all (fun x => V x=W x) start _ t
  intro x y e
  let U : Values := fun p => V p-W p
  obtain ⟨m,n,i,j,h⟩ := touch_gradient e
  have d : gradient U m n i j=gradient V m n i j-gradient W m n i j := by
    unfold gradient U
    repeat' first | omega | split
  have g := (h U).mp (by rw [d,eq];omega)
  unfold U at g;omega

theorem winding_fill {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v) :
    winding a b v=mark (filled a b) := by
  apply gradient_unique ((winding_grad h g).trans (fill_gradient h g).symm)
  exact (winding_origin h g).1.trans (unit_yes (pos_filled (root_lit a b h))).symm

theorem winding_iff {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    (x : Triangle) : winding a b v x≠0 ↔ filled a b x := by
  rw [winding_fill h g]
  have := mark_cases (filled a b) x;grind only

theorem triangle_inclusion {a b p q s : Int} (adj : Adjacent a b p q s)
    {v w : Nat → Vertex} (g : Orbit a b v) (f : Orbit p q w) (x : Triangle)
    (inside : winding a b v x≠0) : winding p q w x≠0 :=
  (winding_iff (slopes adj).2 f x).mpr
    (fill_monotone adj x ((winding_iff (slopes adj).1 g x).mp inside))

end Kite
