import Lap

namespace Kite

abbrev Test := Vertex → Vertex → Int

def net (v : Nat → Vertex) (P : Test) : Nat → Int
  | 0 => 0
  | j+1 => net v P j + P (v j) (v (j+1)) - P (v (j+1)) (v j)

def delta (x y : Vertex) : Test := fun u w => if u=x ∧ w=y then 1 else 0

theorem delta_count (v : Nat → Vertex) (j : Nat) (x y : Vertex)
    (nodup : ∀ i k, i<k → k<j → v i≠v k) :
    net v (delta x y) j=unitOf (∃ i, i<j ∧ v i=x ∧ v (i+1)=y) -
      unitOf (∃ i, i<j ∧ v i=y ∧ v (i+1)=x) := by
  induction j with
  | zero => simp [net,unitOf]
  | succ j ih =>
    have increment (u w : Vertex) :
        unitOf (∃ i, i<j+1 ∧ v i=u ∧ v (i+1)=w) =
        unitOf (∃ i, i<j ∧ v i=u ∧ v (i+1)=w)+delta u w (v j) (v (j+1)) := by
      unfold delta
      split
      · next e =>
          have yes : ∃ i, i<j+1 ∧ v i=u ∧ v (i+1)=w := ⟨j,by omega,e⟩
          have no : ¬∃ i, i<j ∧ v i=u ∧ v (i+1)=w := by
            rintro ⟨i,l,h,_⟩
            exact nodup i j l (by omega) (h.trans e.1.symm)
          rw [unit_yes yes,unit_no no];rfl
      · next e =>
          rw [Int.add_zero]
          apply unit_congr
          constructor
          · rintro ⟨i,l,c⟩
            have ne : i≠j := fun p => e (p ▸ c)
            exact ⟨i,by omega,c⟩
          · rintro ⟨i,l,c⟩;exact ⟨i,by omega,c⟩
    have sw : delta x y (v (j+1)) (v j)=delta y x (v j) (v (j+1)) := by
      unfold delta;grind only
    rw [net,ih (fun i k e l => nodup i k e (by omega)),increment,increment y x,sw];omega

theorem lap_flux {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    {j : Nat} (l : SimpleLoop v j) (m n d : Int) :
    net v (delta (m,n) (m+1,n+d)) j=loopFlux v m n 1 d := by
  rw [delta_count v j _ _ l.2.2,loopFlux,unit_congr (lap_edges h g l _ _),
    unit_congr (lap_edges h g l (m+1,n+d) (m,n))]

theorem net_three {v : Nat → Vertex} (P A B C : Test)
    (eq : ∀ x y, Uses v x y → P x y=A x y+B x y+C x y) (j : Nat) :
    net v P j=net v A j+net v B j+net v C j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : Travels v (v j) (v (j+1)) := ⟨j,rfl,rfl⟩
    simp only [net]
    rw [ih,eq _ _ (.inl e),eq _ _ (.inr e)]
    omega

theorem net_sub {v : Nat → Vertex} (P A B : Test)
    (eq : ∀ x y, Uses v x y → P x y=A x y-B x y) (j : Nat) :
    net v P j=net v A j-net v B j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have e : Travels v (v j) (v (j+1)) := ⟨j,rfl,rfl⟩
    simp only [net]
    rw [ih,eq _ _ (.inl e),eq _ _ (.inr e)]
    omega

theorem used_short {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    {x y : Vertex} (e : Uses v x y) :
    (-1≤y.1-x.1 ∧ y.1-x.1≤1) ∧ (-1≤y.2-x.2 ∧ y.2-x.2≤1) := by
  rcases e with ⟨i,rfl,rfl⟩|⟨i,rfl,rfl⟩ <;> have := orbit_step_short h g i <;> omega

end Kite
