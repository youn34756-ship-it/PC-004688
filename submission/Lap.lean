import StrictTriangle

namespace Kite

theorem orbit_step_short {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex}
    (g : Orbit a b v) (i : Nat) :
    (-1≤(v (i+1)).1-(v i).1 ∧ (v (i+1)).1-(v i).1≤1) ∧
    (-1≤(v (i+1)).2-(v i).2 ∧ (v (i+1)).2-(v i).2≤1) ∧ v i≠v (i+1) := by
  obtain ⟨_,_,u,w,k⟩ := arrow_short a b h _ _ (g.2 i).1
  have := (k _ _).mp (g.2 i)
  exact ⟨by omega,by omega,Ne.symm (orbit_no_retrace h g i).1⟩

theorem orbit_period {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    {j : Nat} (l : SimpleLoop v j) (i : Nat) : v (j+i)=v i := by
  induction i with
  | zero => exact l.2.1.trans g.1.symm
  | succ i ih =>
    have e := g.2 (j+i)
    rw [ih] at e
    exact link_unique h e (g.2 i)

theorem orbit_mod {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    {j : Nat} (l : SimpleLoop v j) (i : Nat) : v i=v (i%j) := by
  have e (k u : Nat) : v (u+j*k)=v u := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc,Nat.add_comm _ j,orbit_period h g l,ih]
  exact (congrArg v (Nat.mod_add_div i j).symm).trans (e _ _)

theorem lap_edges {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    {j : Nat} (l : SimpleLoop v j) (x y : Vertex) :
    Travels v x y ↔ ∃ i, i<j ∧ v i=x ∧ v (i+1)=y := by
  constructor
  · rintro ⟨k,rfl,rfl⟩
    have := l.1
    have e := g.2 k
    rw [orbit_mod h g l k] at e
    exact ⟨k%j,Nat.mod_lt _ (by omega),(orbit_mod h g l k).symm,link_unique h (g.2 _) e⟩
  · rintro ⟨i,_,u,w⟩;exact ⟨i,u,w⟩

theorem lap_unique {v : Nat → Vertex} {j : Nat} (l : SimpleLoop v j)
    (i k : Nat) (hi : i<j) (hk : k<j) (e : v i=v k) : i=k := by
  by_cases u : i<k
  · exact (l.2.2 _ _ u hk e).elim
  by_cases u : k<i
  · exact (l.2.2 _ _ u hi e.symm).elim
  omega

def Uses (v : Nat → Vertex) (x y : Vertex) := Travels v x y ∨ Travels v y x

theorem used_flux {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    {x y : Vertex} (t : Uses v x y) : traceEdge (loopFlux v) x y≠0 := by
  rcases t with ⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩
  · rw [travel_edge h g];decide
  · rw [trace_skew (loop_skew v),travel_edge h g];decide

theorem no_diagonals {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    (m n : Int) : ¬(Uses v (m,n) (m+1,n+1) ∧ Uses v (m,n+1) (m+1,n)) := by
  rintro ⟨x,y⟩
  have u := used_flux h g x
  have w := used_flux h g y
  dsimp only [traceEdge] at u w
  rw [show m+1-m=1 by omega,show n+1-n=1 by omega] at u
  rw [show m+1-m=1 by omega,show n-(n+1)= -1 by omega] at w
  rcases flux_disjoint a b h m n with e|e
  · exact u ((loop_part h g).zero _ _ _ _ e)
  exact w ((loop_part h g).zero _ _ _ _ e)

end Kite
