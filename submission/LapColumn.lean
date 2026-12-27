import LapSum

namespace Kite

def prefixTest (m n : Int) : Test := fun x y =>
  if x.1=m ∧ y.1=m+1 ∧ x.2≤n then 1 else 0

def sideTest (m n : Int) : Test := fun x y =>
  if x.1=m ∧ y.1=m+1 ∧ x.2=n then 1 else 0

def lapColumn (v : Nat → Vertex) (j : Nat) : Plane := fun m n => net v (prefixTest m n) j

theorem lap_integral {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    {j : Nat} (l : SimpleLoop v j) : integral (loopFlux v) (lapColumn v j) := by
  intro m n
  unfold lapColumn
  rw [←net_sub (sideTest m n) _ _ (by
    intro x y _;unfold sideTest prefixTest;grind)]
  rw [←lap_flux h g l,←lap_flux h g l,←lap_flux h g l]
  apply net_three
  intro x y e
  have := (used_short h g e).2
  simp only [sideTest,delta,Prod.ext_iff]
  grind

theorem orbit_above {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    (i : Nat) : 0≤baseline a b (v i).1 (v i).2 := by
  have ha := h.ha
  have hb := h.hab
  exact (row_line _ _ _ _ (by omega)).mp (g.2 i).1

theorem lap_grounded {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    (j : Nat) : grounded a b (lapColumn v j) := by
  intro m n z
  have u (i k : Nat) : prefixTest m n (v i) (v k)=0 := by
    have t := orbit_above h g i
    unfold prefixTest
    split
    · next e =>
        rw [e.1] at t;unfold baseline at *;omega
    · rfl
  unfold lapColumn
  induction j with
  | zero => rfl
  | succ j ih => rw [net,ih,u,u];rfl

theorem lap_column_eq {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    {j : Nat} (l : SimpleLoop v j) : lapColumn v j=integrate (loopFlux v) a b := by
  have f := lap_integral h g l
  have low : below a b (loopFlux v) := fun m n z i k =>
    (loop_part h g).zero _ _ _ _ (flux_zero _ _ _ _ h z _ _)
  have w := integral_integrate _ _ _ low
  funext m n
  have eq := @walk_int (fun i => lapColumn v j m (i-m*a/b-1)=integrate (loopFlux v) a b m (i-m*a/b-1))

  have bot : baseline a b m (0-m*a/b-1)<0 := by unfold baseline;omega
  have init := (lap_grounded h g j m _ bot).trans (grounded_integrate (loopFlux v) _ _ _ _ bot).symm
  have t := eq init (by
    intro i
    have f1 := f m (i+1-m*a/b-1)
    have w1 := w m (i+1-m*a/b-1)
    rw [show i+1-m*a/b-1-1=i-m*a/b-1 by omega] at f1 w1
    omega) (baseline a b m n+1)
  rw [show baseline a b m n+1-m*a/b-1=n by unfold baseline;omega] at t
  exact t

end Kite
