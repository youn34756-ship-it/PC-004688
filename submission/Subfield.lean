import Incident

namespace Kite

def part (F G : Field) : Prop := ∀ m n i j, F m n i j ≠ 0 → F m n i j=G m n i j

theorem part.trans {F G H : Field} (f : part F G) (g : part G H) : part F H := by
  intro m n i j e
  have k := f m n i j e
  exact k.trans (g m n i j (by omega))

theorem part.zero {F G : Field} (f : part F G) (m n i j : Int)
    (e : G m n i j=0) : F m n i j=0 := by
  have := f m n i j;omega

theorem part.flat {V W : Values} (f : part (gradient V) (gradient W))
    {x y : Triangle} (e : Touch x y) (eq : W x=W y) : V x=V y := by
  obtain ⟨m,n,i,j,g⟩ := touch_gradient e
  exact (g V).mp (f.zero m n i j ((g W).mpr eq))

theorem coherent_of_flux {a b : Int} (h : EvenSlope a b) {V : Values}
    (f : part (gradient V) (flux a b)) : coherent V := by
  intro m n
  rcases flux_disjoint a b h m n with k|k
  · have u := f.zero _ _ _ _ k
    have g := flux_skew a b m n 1 1
    have v := f.zero _ _ _ _ (g.trans (by rw [k];rfl))
    simp [gradient] at u v
    omega
  · have u := f.zero _ _ _ _ k
    have g := flux_skew a b m (n+1) 1 (-1)
    have v := f.zero _ _ _ _ (g.trans (by rw [k];rfl))
    simp [gradient,Int.add_neg_one] at u v
    omega

noncomputable def mark (P : Triangle → Prop) : Values := fun t => unitOf (P t)

theorem mark_cases (P : Triangle → Prop) (x : Triangle) :
    (P x ∧ mark P x=1) ∨ (¬P x ∧ mark P x=0) := unit_cases _

theorem mark_cross {P : Triangle → Prop} {x y : Triangle}
    (e : mark P x≠mark P y) : (P x ∧ ¬P y) ∨ (P y ∧ ¬P x) := by
  rcases mark_cases P x with h|h <;> rcases mark_cases P y with k|k <;> grind only

theorem flux_bound (a b m n i j : Int) :
    -1 ≤ flux a b m n i j ∧ flux a b m n i j ≤ 1 := by
  unfold flux
  have := unit_cases (arrow a b m n i j)
  have := unit_cases (arrow a b (m+i) (n+j) (-i) (-j))
  omega

theorem path_pos {a b : Int} {x : Triangle} (g : positivePath a b x) : 0<rayHeight a b x := by
  cases g with
  | start h => exact h
  | step _ _ h => exact h

theorem edge_lit {a b : Int} (h : EvenSlope a b) {x y : Triangle}
    (e : Touch x y) (p : positivePath a b x) (q : ¬positivePath a b y) :
    0<height a b x ∧ height a b y≤0 := by
  have l := path_pos p
  have k : ¬0<rayHeight a b y := fun v => q (.step p e v)
  rw [height_ray _ _ h] at l k
  omega

theorem pos_part (a b : Int) (h : EvenSlope a b) :
    part (gradient (mark (positivePath a b))) (flux a b) := by
  intro m n i j ne
  obtain ⟨x,y,e,_,_,g⟩ := incident m n i j (grad_short _ _ _ _ _ ne)
  have l := flux_bound a b m n i j
  rw [←physical_gradient _ _ h,g] at l ⊢
  rw [g] at ne
  have u := mark_cases (positivePath a b) x
  have v := mark_cases (positivePath a b) y
  rcases mark_cross (P:=positivePath a b) (x:=x) (y:=y) (by omega) with ⟨p,q⟩|⟨p,q⟩
  · have := edge_lit h e p q;grind only
  · have := edge_lit h (touch_symm e) p q;grind only

end Kite
