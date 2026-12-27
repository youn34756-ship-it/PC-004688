import RealRay

namespace Kite

theorem net_adjust {v : Nat → Vertex} (P A B C : Test) (c d : Int)
    (eq : ∀ x y, Uses v x y → P x y=A x y-c*B x y+d*C x y) (j : Nat) :
    net v P j=net v A j-c*net v B j+d*net v C j := by
  induction j with
  | zero => simp [net]
  | succ j ih =>
    have e : Travels v (v j) (v (j+1)) := ⟨j,rfl,rfl⟩
    simp only [net]
    rw [ih,eq _ _ (.inl e),eq _ _ (.inr e)]
    simp only [Int.mul_add,Int.mul_sub];omega

noncomputable def sideOf (α β : ℝ) : Side :=
  if β<α then (if 1<α+β then .right else .bottom) else if 1<α+β then .top else .left

theorem ray_adjust {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    {p : RealPoint} {m n : Int} (s : InCut (p.1-m) (p.2-n)) (x y : Vertex) (e : Uses v x y) :
    ray p x y=prefixTest m n x y -
    (if p.2-n<p.1-m then 1 else 0)*delta (m,n) (m+1,n+1) x y+
    (if 1<p.1-m+(p.2-n) then 1 else 0)*delta (m,n+1) (m+1,n+1+(-1)) x y := by
  have t := used_short h g e
  unfold ray
  simp only [← and_assoc]
  simp only [across t.1.2 s.1 s.2.1]
  by_cases hx : x.1=m
  · simp only [hx, ray_level t.2 s]
    simp only [prefixTest,delta,Prod.ext_iff]
    grind
  simp [hx,prefixTest,delta,Prod.ext_iff]

theorem ray_count {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    {j : Nat} (l : SimpleLoop v j) {p : RealPoint} {m n : Int} (s : InCut (p.1-m) (p.2-n)) :
    net v (ray p) j=winding a b v ⟨m,n,sideOf (p.1-m) (p.2-n)⟩ := by
  rw [net_adjust _ _ _ _ _ _ (ray_adjust h g s),lap_flux h g l,lap_flux h g l]
  change lapColumn v j m n - _ + _ = _
  rw [lap_column_eq h g l]
  unfold winding fieldView sideOf
  split <;> split <;> simp

end Kite
