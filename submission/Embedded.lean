import Crossing

namespace Kite

def Embedded (v : Nat → Vertex) (j : Nat) :=
  ∀ (i k : Nat), i<j → k<j → ∀ t s : ℝ, 0≤t → t<1 → 0≤s → s<1 →
    segmentAt (v i) (v (i+1)) t = segmentAt (v k) (v (k+1)) s → i=k ∧ t=s

theorem at_zero (x y : Vertex) : segmentAt x y 0=((x.1:ℝ),(x.2:ℝ)) := by simp [segmentAt]

theorem seg_equal {x y : Vertex} {t s : ℝ} (ne : x≠y)
    (e : segmentAt x y t=segmentAt x y s) : t=s := by
  simp only [segmentAt,Prod.mk.injEq,add_right_inj] at e
  by_cases p : y.1=x.1
  · have q : y.2≠x.2 := fun z => ne (Prod.ext p.symm z.symm)
    exact mul_right_cancel₀ (sub_ne_zero.mpr (by exact_mod_cast q)) e.2
  exact mul_right_cancel₀ (sub_ne_zero.mpr (by exact_mod_cast p)) e.1

theorem embedded_lap {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    {j : Nat} (l : SimpleLoop v j) : Embedded v j := by
  intro i k hi hk t s t0 t1 s0 s1 e
  rcases t0.eq_or_lt with rfl|u
  · rw [at_zero] at e
    rcases s0.eq_or_lt with rfl|r
    · rw [at_zero] at e
      simp only [Prod.mk.injEq,Int.cast_inj] at e
      exact ⟨lap_unique l i k hi hk (Prod.ext e.1 e.2),rfl⟩
    exact (seg_start h g k r s1 _ e.symm).elim
  rcases s0.eq_or_lt with rfl|r
  · rw [at_zero] at e;exact (seg_start h g i u t1 _ e).elim
  have ⟨c,d,ne⟩ := orbit_step_short h g i
  have ⟨m,n,_⟩ := orbit_step_short h g k
  have a1 := on_coordinate c u t1
  have b1 := on_coordinate d u t1
  have eq := e
  simp only [segmentAt,Prod.mk.injEq] at eq
  rw [eq.1] at a1
  rw [eq.2] at b1
  have f : Travels v (v i) (v (i+1)) := ⟨i,rfl,rfl⟩
  have w : Travels v (v k) (v (k+1)) := ⟨k,rfl,rfl⟩
  rcases matching_pair h g (.inl f) (.inl w) (same_coordinate a1 (on_coordinate m r s1))
      (same_coordinate b1 (on_coordinate n r s1)) with ⟨x,_⟩|⟨x,y⟩
  · have := lap_unique l i k hi hk x
    subst k;exact ⟨rfl,seg_equal ne e⟩
  rw [←x,←y] at w
  exact (travels_one h g f (travels_link g w)).elim

end Kite
