import Grid13

namespace Kite

set_option maxHeartbeats 50000000

theorem grid_10_1 : checks 1 10 9 [(2,19),(2,21),(4,39),(4,41),(6,59),(6,61),(8,79)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_10_2 : checks 2 10 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_10_3 : checks 3 10 3 [(4,13),(8,27),(10,33),(14,47),(16,53),(20,67),(22,73)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_10_4 : checks 4 10 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_10_5 : checks 5 10 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_10_6 : checks 6 10 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_10_7 : checks 7 10 7 [(12,17),(16,23),(26,37),(30,43),(40,57),(44,63),(54,77)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_10_8 : checks 8 10 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_10_9 : checks 9 10 1 [(10,11),(26,29),(28,31),(44,49),(46,51),(62,69),(64,71)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem cases_10 (a : Int) (lo : 0<a) (hi : a<10) :
    ∃ D cs, checks a 10 D cs := by
  have e : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,grid_10_1⟩
  · exact ⟨_,_,grid_10_2⟩
  · exact ⟨_,_,grid_10_3⟩
  · exact ⟨_,_,grid_10_4⟩
  · exact ⟨_,_,grid_10_5⟩
  · exact ⟨_,_,grid_10_6⟩
  · exact ⟨_,_,grid_10_7⟩
  · exact ⟨_,_,grid_10_8⟩
  · exact ⟨_,_,grid_10_9⟩

end Kite
