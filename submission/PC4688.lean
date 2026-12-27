import RayClosure

namespace Kite

theorem unique_orbit {a b : Int} (h : EvenSlope a b) {v w : Nat → Vertex}
    (g : Orbit a b v) (f : Orbit a b w) : v=w := by
  funext i
  induction i with
  | zero => exact g.1.trans f.1.symm
  | succ i ih =>
    have e := g.2 i
    rw [ih] at e
    exact link_unique h e (f.2 i)

theorem fundamental_exists {a b : Int} (h : EvenSlope a b) :
    ∃ v j, Orbit a b v ∧ SimpleLoop v j := by
  obtain ⟨v,g⟩ := orbit_exists a b h
  obtain ⟨j,l⟩ := closes h g
  exact ⟨v,j,g,l⟩

/-- Strict nesting in common, unscaled lattice coordinates. The determinant condition
    already forces both fractions to be reduced. Both polygons are constructed. -/
theorem pc4688 (a b p q : Int) (ha : 0<a) (hab : a<b)
    (hp : 0<p) (hpq : p<q) (hbq : b<q) (hu : a*b%2=0) (hv : p*q%2=0)
    (hd : a*q-p*b=1 ∨ a*q-p*b= -1) :
    (∃ v j, Orbit a b v ∧ SimpleLoop v j) ∧
    (∃ w k, Orbit p q w ∧ SimpleLoop w k) ∧
    ∀ (v w : Nat → Vertex) (j k : Nat),
      Orbit a b v → Orbit p q w → SimpleLoop v j → SimpleLoop w k →
      Embedded v j ∧ Embedded w k ∧ polygonRegion v j ⊂ polygonRegion w k := by
  rw [Int.mul_comm p b] at hd
  have adj := from_even a b p q (b*p-a*q) ha hab hp hpq hbq hu hv rfl (by omega)
  obtain ⟨h,u⟩ := slopes adj
  refine ⟨fundamental_exists h,fundamental_exists u,?_⟩
  intro v w j k g f l r
  refine ⟨embedded_lap h g l,embedded_lap u f r,?_⟩
  rw [same_region h g,same_region u f]
  exact strict_regions adj g f l r

end Kite
