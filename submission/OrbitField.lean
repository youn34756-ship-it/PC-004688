import OrbitLoop

namespace Kite

def Travels (v : Nat → Vertex) (x y : Vertex) := ∃ k, v k=x ∧ v (k+1)=y
def Visits (v : Nat → Vertex) (x : Vertex) := ∃ k, v k=x

noncomputable def loopFlux (v : Nat → Vertex) : Field := fun m n i j =>
  unitOf (Travels v (m,n) (m+i,n+j))-unitOf (Travels v (m+i,n+j) (m,n))

theorem loop_skew (v : Nat → Vertex) : skew (loopFlux v) := by
  intro m n i j
  simp only [loopFlux,Int.add_neg_cancel_right];omega

theorem travels_link {a b : Int} {v : Nat → Vertex} (g : Orbit a b v)
    {x y : Vertex} (e : Travels v x y) : Link a b x y := by
  obtain ⟨k,rfl,rfl⟩ := e
  exact g.2 k

theorem travels_one {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    {x y : Vertex} (e : Travels v x y) : ¬Link a b y x := by
  obtain ⟨k,rfl,rfl⟩ := e
  intro q
  exact (orbit_no_retrace h g k).2 (link_unique h (g.2 (k+1)) q)

theorem incoming_visit {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    {x : Vertex} (e : Visits v x) : ∃ k, v (k+1)=x := by
  obtain ⟨k,rfl⟩ := e
  cases k with
  | succ k => exact ⟨k,rfl⟩
  | zero =>
    obtain ⟨j,l,r,_⟩ := closes h g
    exact ⟨j-1,by rw [show j-1+1=j by omega,r,g.1]⟩

theorem loop_at {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    (m n i j : Int) (e : Visits v (m,n)) :
    loopFlux v m n i j=flux a b m n i j := by
  have u : Travels v (m,n) (m+i,n+j) ↔ Link a b (m,n) (m+i,n+j) := by
    refine ⟨travels_link g,?_⟩
    intro l
    obtain ⟨k,w⟩ := e
    rw [←w] at l
    exact ⟨k,w,link_unique h (g.2 k) l⟩
  have t : Travels v (m+i,n+j) (m,n) ↔ Link a b (m+i,n+j) (m,n) := by
    refine ⟨travels_link g,?_⟩
    intro l
    obtain ⟨k,w⟩ := incoming_visit h g e
    rw [←w] at l
    exact ⟨k,link_back h (g.2 k) l,w⟩
  unfold loopFlux flux
  rw [unit_congr u,unit_congr t]
  dsimp only [Link]
  rw [show m+i-m=i by omega,show n+j-n=j by omega,show m-(m+i)= -i by omega,
      show n-(n+j)= -j by omega]

theorem loop_away (v : Nat → Vertex) (m n i j : Int) (e : ¬Visits v (m,n)) :
    loopFlux v m n i j=0 := by
  have l : ¬Travels v (m,n) (m+i,n+j) := by
    rintro ⟨k,h,_⟩;exact e ⟨k,h⟩
  have r : ¬Travels v (m+i,n+j) (m,n) := by
    rintro ⟨k,_,h⟩;exact e ⟨k+1,h⟩
  rw [loopFlux,unit_no l,unit_no r];rfl

theorem loop_part {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v) :
    part (loopFlux v) (flux a b) := by
  intro m n i j k
  by_cases e : Visits v (m,n)
  · exact loop_at h g _ _ _ _ e
  exact (k (loop_away _ _ _ _ _ e)).elim

theorem loop_balance {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v) :
    balanced (loopFlux v) := by
  intro m n
  by_cases e : Visits v (m,n)
  · simp only [fun i j => loop_at h g m n i j e]
    exact flux_balance a b h m n
  simp [fun i j => loop_away v m n i j e]

theorem travel_edge {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    (k : Nat) : traceEdge (loopFlux v) (v k) (v (k+1))=1 := by
  have e : Travels v (v k) (v (k+1)) := ⟨k,rfl,rfl⟩
  have w : ¬Travels v (v (k+1)) (v k) := fun q => travels_one h g e (travels_link g q)
  unfold traceEdge loopFlux
  rw [show (v k).1+((v (k+1)).1-(v k).1)=(v (k+1)).1 by omega,
      show (v k).2+((v (k+1)).2-(v k).2)=(v (k+1)).2 by omega]
  exact (show unitOf (Travels v (v k) (v (k+1)))-unitOf (Travels v (v (k+1)) (v k))=1 by
    rw [unit_yes e,unit_no w];rfl)

end Kite
