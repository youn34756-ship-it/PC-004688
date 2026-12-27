import Subfield

namespace Kite

theorem flux_pos (a b m n i j : Int) (e : 0<flux a b m n i j) :
    arrow a b m n i j ∧ ¬arrow a b (m+i) (n+j) (-i) (-j) ∧ flux a b m n i j=1 := by
  unfold flux at e ⊢
  have := unit_cases (arrow a b m n i j)
  have := unit_cases (arrow a b (m+i) (n+j) (-i) (-j))
  grind only

theorem balance_positive (F : Field) (f : balanced F) (b : short F)
    (m n i j : Int) (e : F m n i j<0) : ∃ k l, 0<F m n k l := by
  by_cases q : ∃ k l, 0<F m n k l
  · exact q
  have p (k l) : F m n k l≤0 := Int.not_lt.mp (fun c => q ⟨k,l,c⟩)
  have v := f m n
  have := p 1 0
  have := p 1 1
  have := p 0 1
  have := p (-1) 1
  have := p (-1) 0
  have := p (-1) (-1)
  have := p 0 (-1)
  have := p 1 (-1)
  obtain ⟨x,y,z⟩ := b m n i j (by omega)
  rcases show i= -1 ∨ i=0 ∨ i=1 by omega with rfl|rfl|rfl <;>
    rcases show j= -1 ∨ j=0 ∨ j=1 by omega with rfl|rfl|rfl <;> omega

def traceEdge (F : Field) (x y : Vertex) := F x.1 x.2 (y.1-x.1) (y.2-x.2)

theorem trace_skew {F : Field} (f : skew F) (x y : Vertex) :
    traceEdge F y x= -traceEdge F x y := by
  have g := f x.1 x.2 (y.1-x.1) (y.2-x.2)
  rw [show x.1+(y.1-x.1)=y.1 by omega,show x.2+(y.2-x.2)=y.2 by omega,
    show -(y.1-x.1)=x.1-y.1 by omega,show -(y.2-x.2)=x.2-y.2 by omega] at g
  exact g

theorem link_unique {a b : Int} (h : EvenSlope a b) {x y z : Vertex}
    (u : Link a b x y) (v : Link a b x z) : y=z := by
  obtain ⟨_,_,_,_,g⟩ := arrow_short a b h x.1 x.2 u.1
  have := (g _ _).mp u
  have := (g _ _).mp v
  exact Prod.ext (by omega) (by omega)

theorem link_back {a b : Int} (h : EvenSlope a b) {x y z : Vertex}
    (u : Link a b x z) (v : Link a b y z) : x=y := by
  have := arrow_injective a b h _ _ _ _ _ _ _ _ u v (by omega) (by omega)
  exact Prod.ext this.1 this.2

theorem orbit_one {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v) :
    v 1=(1,1) := by
  apply link_unique h (g.2 0)
  rw [g.1]
  exact (origin_arrows a b h).1

theorem propagate {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    {V : Values} (partV : part (gradient V) (flux a b))
    (start : V root - V ⟨0,0,.bottom⟩=1) (k : Nat) :
    traceEdge (gradient V) (v k) (v (k+1))=1 := by
  induction k with
  | zero =>
    rw [show 0+1=1 by rfl,g.1,orbit_one h g]
    exact start
  | succ k ih =>
    have e := trace_skew (grad_skew _ (coherent_of_flux h partV)) (v k) (v (k+1))
    rw [ih] at e
    let x := v (k+1)
    obtain ⟨i,j,u⟩ := balance_positive _ (grad_balance V) (grad_short V) x.1 x.2
      ((v k).1-x.1) ((v k).2-x.2) (show traceEdge (gradient V) x (v k)<0 by unfold x;omega)
    have t := partV _ _ _ _ (show gradient V x.1 x.2 i j≠0 by omega)
    have d := flux_pos a b x.1 x.2 i j (by omega)
    have z : Link a b x (x.1+i,x.2+j) := by
      unfold Link;dsimp
      rw [show x.1+i-x.1=i by omega,show x.2+j-x.2=j by omega];exact d.1
    have ee := link_unique h (g.2 (k+1)) z
    rw [ee]
    change gradient V x.1 x.2 (x.1+i-x.1) (x.2+j-x.2)=1
    rw [show x.1+i-x.1=i by omega,show x.2+j-x.2=j by omega]
    exact t.trans d.2.2

end Kite
