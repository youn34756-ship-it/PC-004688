import Perturb

namespace Kite

theorem generic_ray {p : RealPoint} (u : generic p) : ray p=halfRay p := by
  obtain ⟨m,n,r,s,_⟩ := u
  funext x y
  have ne : (x.1:ℝ)≠p.1 := by
    intro e
    rw [←e] at r s
    have a : m<x.1 := by exact_mod_cast (show (m:ℝ)<x.1 by linarith)
    have b : x.1<m+1 := by exact_mod_cast (show (x.1:ℝ)<m+1 by linarith)
    omega
  simp only [ray,halfRay,le_iff_lt_or_eq,ne,or_false]

theorem shift_hit {x y : Vertex} (h : -1≤y.2-x.2 ∧ y.2-x.2≤1) (p : RealPoint) :
    Soon (fun t => ray (shiftPoint p t) x y=halfRay p x y) := by
  let d : ℝ := y.2-(x.2:ℝ)
  have z : -1≤d ∧ d≤1 := by unfold d;exact_mod_cast h
  apply (((perturb_right x.1 p.1).combine (perturb_right y.1 p.1)).combine
    (move_down (x.2+(p.1-x.1)*d) p.2 d z)).change
  rintro t _ ⟨⟨⟨a,_⟩,⟨_,b⟩⟩,c⟩
  have eq : (x.2:ℝ)+(p.1+t-x.1)*d=x.2+(p.1-x.1)*d+t*d := by linarith
  unfold d at eq c
  simp only [ray,halfRay,shiftPoint,a,b,eq,c]

theorem shift_count {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    (p : RealPoint) (j : Nat) :
    Soon (fun t => net v (ray (shiftPoint p t)) j=net v (halfRay p) j) := by
  induction j with
  | zero => exact ⟨1,by norm_num,fun _ _ _ => rfl⟩
  | succ j ih =>
    have e : Travels v (v j) (v (j+1)) := ⟨j,rfl,rfl⟩
    apply ((ih.combine (shift_hit (used_short h g (.inl e)).2 p)).combine
      (shift_hit (used_short h g (.inr e)).2 p)).change
    rintro t _ ⟨⟨u,w⟩,r⟩
    rw [net,u,w,r,net]

theorem same_region {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    (j : Nat) : polygonRegion v j=closedRegion v j := by
  apply Set.Subset.antisymm
  · apply closure_minimal _ isClosed_closure
    intro p hp
    change net v (halfRay p) j ≠ 0 at hp
    obtain ⟨d,r,f⟩ := (generic_shift p).combine (shift_count h g p j)
    apply Metric.mem_closure_iff.mpr
    intro ε u
    obtain ⟨t,w,z⟩ := exists_between (lt_min r (show 0<ε/2 by linarith))
    obtain ⟨l,k⟩ := f t w (lt_of_lt_of_le z (min_le_left _ _))
    have := lt_of_lt_of_le z (min_le_right _ _)
    refine ⟨shiftPoint p t,⟨l,by rw [k];exact hp⟩,?_⟩
    simp only [Prod.dist_eq,Real.dist_eq,max_lt_iff,shiftPoint,abs_lt]
    exact ⟨⟨by linarith,by linarith⟩,by constructor <;> linarith⟩
  · apply closure_mono
    rintro p ⟨s,t⟩
    rw [generic_ray s] at t
    exact t

end Kite
