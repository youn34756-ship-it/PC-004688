import Segment

namespace Kite

theorem flip_use {v : Nat → Vertex} {x y : Vertex} (e : Uses v x y) : Uses v y x := Or.symm e

theorem diagonal_pair {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    (m n i j : Int) (e : Uses v (m,n) (i,j)) (f : Uses v (m,j) (i,n)) :
    m=i ∨ n=j := by
  have t := used_short h g e
  dsimp only at t
  by_cases c : m=i ∨ n=j
  · exact c
  rcases show i=m+1 ∨ m=i+1 by omega with r|r <;>
    rcases show j=n+1 ∨ n=j+1 by omega with u|u <;>
    first | subst i | subst m
  all_goals first | subst j | subst n
  · exact (no_diagonals h g m n ⟨e,f⟩).elim
  · exact (no_diagonals h g m j ⟨f,e⟩).elim
  · exact (no_diagonals h g i n ⟨flip_use f,flip_use e⟩).elim
  · exact (no_diagonals h g i j ⟨flip_use e,flip_use f⟩).elim

theorem matching_pair {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    {x y z w : Vertex} (e : Uses v x y) (f : Uses v z w)
    (A : x.1=z.1 ∧ y.1=w.1 ∨ x.1=w.1 ∧ y.1=z.1)
    (B : x.2=z.2 ∧ y.2=w.2 ∨ x.2=w.2 ∧ y.2=z.2) :
    (x=z ∧ y=w) ∨ (x=w ∧ y=z) := by
  have d : Uses v (x.1,y.2) (y.1,x.2) → x.1=y.1 ∨ x.2=y.2 := diagonal_pair h g _ _ _ _ e
  simp only [Prod.ext_iff]
  rcases A with A|A <;> rcases B with B|B
  · omega
  · rw [←Prod.eta z,←Prod.eta w,←A.1,←A.2,←B.1,←B.2] at f
    have := d f;omega
  · rw [←Prod.eta z,←Prod.eta w,←A.1,←A.2,←B.1,←B.2] at f
    have := d (flip_use f);omega
  · omega

end Kite
