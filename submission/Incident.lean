import Reconstruction

namespace Kite

theorem touch_symm {x y : Triangle} (h : Touch x y) : Touch y x := by
  cases h with
  | inner m n s t a b =>
    apply Touch.inner m n t s (Ne.symm a)
    intro e
    rw [←e] at b
    cases t <;> exact b rfl
  | east => exact .west _ _
  | west => exact .east _ _
  | north => exact .south _ _
  | south => exact .north _ _

theorem incident (m n i j : Int) (ok : (-1≤i ∧ i≤1) ∧ (-1≤j ∧ j≤1) ∧ (i≠0 ∨ j≠0)) :
    ∃ x y, Touch x y ∧ cornerOf (m,n) x ∧ cornerOf (m,n) y ∧
       ∀ V, gradient V m n i j=V x-V y := by
  have hi : i= -1 ∨ i=0 ∨ i=1 := by omega
  have hj : j= -1 ∨ j=0 ∨ j=1 := by omega
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl
  · refine ⟨_,_,Touch.inner (m-1) (n-1) .right .top (by decide) (by decide),?_,?_,fun V => rfl⟩ <;>
      simp [cornerOf]
  · refine ⟨_,_,Touch.north (m-1) (n-1),?_,?_,?_⟩
    all_goals simp [cornerOf,gradient]
  · refine ⟨_,_,Touch.inner (m-1) n .bottom .right (by decide) (by decide),?_,?_,fun V => rfl⟩ <;>
      simp [cornerOf]
  · refine ⟨_,_,Touch.west m (n-1),?_,?_,fun V => rfl⟩ <;> simp [cornerOf]
  · omega
  · refine ⟨_,_,Touch.east m n,?_,?_,fun V => rfl⟩ <;> simp [cornerOf]
  · refine ⟨_,_,Touch.inner m (n-1) .top .left (by decide) (by decide),?_,?_,fun V => rfl⟩ <;>
      simp [cornerOf]
  · refine ⟨_,_,Touch.south m (n-1),?_,?_,?_⟩ <;> simp [cornerOf,gradient]
  · refine ⟨_,_,Touch.inner m n .left .bottom (by decide) (by decide),?_,?_,fun V => rfl⟩ <;>
      simp [cornerOf]

theorem touch_gradient {x y : Triangle} (h : Touch x y) :
    ∃ m n i j, ∀ V, gradient V m n i j=0 ↔ V x=V y := by
  cases h with
  | east m n => exact ⟨m,n,0,1,by intro V;simp [gradient];omega⟩
  | west m n =>
    refine ⟨m,n+1,0,-1,?_⟩
    intro V;simp [gradient];omega
  | north m n =>
    refine ⟨m+1,n+1,-1,0,?_⟩
    intro V;simp [gradient];omega
  | south m n =>
    refine ⟨m,n+1,1,0,?_⟩
    intro V;simp [gradient];omega
  | inner m n s t a b =>
    cases s <;> cases t <;> first | exact (a rfl).elim | exact (b rfl).elim | skip
    all_goals
      first
      | solve | refine ⟨m,n,1,1,?_⟩;intro V;simp [gradient];omega
      | solve | refine ⟨m+1,n,-1,1,?_⟩;intro V;simp [gradient];omega
      | solve | refine ⟨m,n+1,1,-1,?_⟩;intro V;simp [gradient];omega
      | solve | refine ⟨m+1,n+1,-1,-1,?_⟩;intro V;simp [gradient];omega

end Kite
