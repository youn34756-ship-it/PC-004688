import Grid09

namespace Kite

set_option maxHeartbeats 50000000

theorem grid_6_1 : checks 1 6 5 [(2,11),(2,13),(4,23),(4,25),(6,35),(6,37),(8,47)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_6_2 : checks 2 6 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_6_3 : checks 3 6 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_6_4 : checks 4 6 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_6_5 : checks 5 6 1 [(6,7),(14,17),(16,19),(24,29),(26,31),(34,41),(36,43)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem cases_6 (a : Int) (lo : 0<a) (hi : a<6) :
    ∃ D cs, checks a 6 D cs := by
  have e : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,grid_6_1⟩
  · exact ⟨_,_,grid_6_2⟩
  · exact ⟨_,_,grid_6_3⟩
  · exact ⟨_,_,grid_6_4⟩
  · exact ⟨_,_,grid_6_5⟩

end Kite
