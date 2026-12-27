import ClosedNesting

namespace Kite

noncomputable def segmentAt (x y : Vertex) (t : ℝ) : RealPoint :=
  (x.1+t*((y.1:ℝ)-x.1),x.2+t*((y.2:ℝ)-x.2))

def Coordinate (x y : Int) (z : ℝ) :=
  (x=y ∧ z=x) ∨ (y=x+1 ∧ (x:ℝ)<z ∧ z<y) ∨ (x=y+1 ∧ (y:ℝ)<z ∧ z<x)

theorem on_coordinate {x y : Int} {t : ℝ} (l : -1≤y-x ∧ y-x≤1) (u : 0<t) (w : t<1) :
    Coordinate x y (x+t*((y:ℝ)-x)) := by
  rcases show x=y ∨ y=x+1 ∨ x=y+1 by omega with e|e|e
  · exact .inl ⟨e,by rw [e];simp⟩
  · exact .inr (.inl ⟨e,by rw [e];push_cast;linarith,by rw [e];push_cast;linarith⟩)
  exact .inr (.inr ⟨e,by rw [e];push_cast;linarith,by rw [e];push_cast;linarith⟩)

theorem from_integer {x y n : Int} (u : Coordinate x y n) : x=n ∧ y=n := by
  rcases u with ⟨e,h⟩|⟨_,h,k⟩|⟨_,h,k⟩ <;> norm_cast at * <;> omega

theorem same_coordinate {x y a b : Int} {z : ℝ} (u : Coordinate x y z) (w : Coordinate a b z) :
    x=a ∧ y=b ∨ x=b ∧ y=a := by
  have test {m n : Int} (l : (m:ℝ)<z) (r : z<n) : m<n := by exact_mod_cast l.trans r
  rcases u with ⟨e,rfl⟩|⟨e,h,k⟩|⟨e,h,k⟩
  · have := from_integer w;omega
  all_goals
    rcases w with ⟨f,rfl⟩|⟨f,g,p⟩|⟨f,g,p⟩
    · norm_cast at *;omega
    all_goals have := test h p;have := test g k;omega

theorem seg_start {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    (i : Nat) {t : ℝ} (u : 0<t) (w : t<1) (x : Vertex)
    (e : segmentAt (v i) (v (i+1)) t=((x.1:ℝ),(x.2:ℝ))) : False := by
  have ⟨l,r,d⟩ := orbit_step_short h g i
  have c := on_coordinate l u w
  have f := on_coordinate r u w
  simp only [segmentAt,Prod.mk.injEq] at e
  rw [e.1] at c
  rw [e.2] at f
  have := from_integer c
  have := from_integer f
  apply d;ext <;> omega

end Kite
