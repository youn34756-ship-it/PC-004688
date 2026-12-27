import Grid07

namespace Kite

set_option maxHeartbeats 50000000

theorem grid_4_1 : checks 1 4 3 [(2,7),(2,9),(4,15),(4,17),(6,23),(6,25),(8,31)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_4_2 : checks 2 4 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_4_3 : checks 3 4 1 [(4,5),(8,11),(10,13),(14,19),(16,21),(20,27),(22,29)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem cases_4 (a : Int) (lo : 0<a) (hi : a<4) :
    ∃ D cs, checks a 4 D cs := by
  have e : a=1 ∨ a=2 ∨ a=3 := by omega
  rcases e with rfl|rfl|rfl
  · exact ⟨_,_,grid_4_1⟩
  · exact ⟨_,_,grid_4_2⟩
  · exact ⟨_,_,grid_4_3⟩

end Kite
