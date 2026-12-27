import LapColumn
import RealBase

namespace Kite

abbrev RealPoint := ℝ × ℝ

noncomputable def ray (p : RealPoint) : Test := fun x y =>
  if (x.1:ℝ)<p.1 ∧ p.1<(y.1:ℝ) ∧ (x.2:ℝ)+(p.1-x.1)*((y.2:ℝ)-x.2)<p.2 then 1 else 0

def InCut (α β : ℝ) := 0<α ∧ α<1 ∧ 0<β ∧ β<1 ∧ α≠β ∧ α+β≠1

def generic (p : RealPoint) := ∃ m n : Int, InCut (p.1-m) (p.2-n)

def closedRegion (v : Nat → Vertex) (j : Nat) : Set RealPoint :=
  closure {p | generic p ∧ net v (ray p) j ≠ 0}

theorem across {x y m : Int} {r : ℝ} (l : y-x≤1)
    (u : 0<r-m) (w : r-m<1) : ((x:ℝ)<r ∧ r<y) ↔ x=m ∧ y=m+1 := by
  constructor
  · rintro ⟨i,k⟩
    have hi : x<m+1 := by exact_mod_cast (show (x:ℝ)<m+1 by linarith)
    have hk : m<y := by exact_mod_cast (show (m:ℝ)<y by linarith)
    omega
  · rintro ⟨rfl,rfl⟩;push_cast;constructor <;> linarith

theorem ray_level {x y n : Int} {α z : ℝ} (l : -1≤y-x ∧ y-x≤1)
    (s : InCut α (z-n)) :
    (x:ℝ)+α*((y:ℝ)-x)<z ↔
    (x≤n ∧ ¬(x=n ∧ y=n+1 ∧ z-n<α)) ∨ (x=n+1 ∧ y=n ∧ 1<α+(z-n)) := by
  obtain ⟨u,w,i,k,ne,_⟩ := s
  have xlo : (x:ℝ)+α*((y:ℝ)-x) > (x:ℝ)-1 ∧ (x:ℝ)+α*((y:ℝ)-x)<(x:ℝ)+1 := by
    rcases show y=x-1 ∨ y=x ∨ y=x+1 by omega with rfl|rfl|rfl <;>
      push_cast <;> constructor <;> linarith
  by_cases a : x<n
  · have h : (x:ℝ)+1≤n := by exact_mod_cast (show x+1≤n by omega)
    exact iff_of_true (by linarith) (.inl ⟨by omega,by rintro ⟨_,_⟩;omega⟩)
  by_cases b : x>n+1
  · have h : (n:ℝ)+1≤(x:ℝ)-1 := by exact_mod_cast (show n+1≤x-1 by omega)
    exact iff_of_false (by linarith) (by omega)
  rcases show x=n ∨ x=n+1 by omega with hx|hx <;>
    rcases show y=x-1 ∨ y=x ∨ y=x+1 by omega with hy|hy|hy <;>
    subst y <;> subst x <;> simp <;> (try constructor) <;> intros <;> try linarith
  have := lt_of_le_of_ne ‹α ≤ z - ↑n› ne
  linarith

end Kite
