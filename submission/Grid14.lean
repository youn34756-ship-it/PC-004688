import Grid17

namespace Kite

set_option maxHeartbeats 50000000

theorem grid_14_1 : checks 1 14 13 [(2,27),(2,29),(4,55),(4,57),(6,83),(6,85),(8,111)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_14_2 : checks 2 14 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_14_3 : checks 3 14 23 [(4,19),(8,37),(10,47),(14,65),(16,75),(20,93),(22,103)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_14_4 : checks 4 14 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_14_5 : checks 5 14 25 [(6,17),(14,39),(16,45),(24,67),(26,73),(34,95),(36,101)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_14_6 : checks 6 14 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_14_7 : checks 7 14 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_14_8 : checks 8 14 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_14_9 : checks 9 14 17 [(16,25),(20,31),(34,53),(38,59),(52,81),(56,87),(70,109)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_14_10 : checks 10 14 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_14_11 : checks 11 14 19 [(18,23),(26,33),(40,51),(48,61),(62,79),(70,89),(84,107)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_14_12 : checks 12 14 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_14_13 : checks 13 14 1 [(14,15),(38,41),(40,43),(64,69),(66,71),(90,97),(92,99)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem cases_14 (a : Int) (lo : 0<a) (hi : a<14) :
    ∃ D cs, checks a 14 D cs := by
  have e : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,grid_14_1⟩
  · exact ⟨_,_,grid_14_2⟩
  · exact ⟨_,_,grid_14_3⟩
  · exact ⟨_,_,grid_14_4⟩
  · exact ⟨_,_,grid_14_5⟩
  · exact ⟨_,_,grid_14_6⟩
  · exact ⟨_,_,grid_14_7⟩
  · exact ⟨_,_,grid_14_8⟩
  · exact ⟨_,_,grid_14_9⟩
  · exact ⟨_,_,grid_14_10⟩
  · exact ⟨_,_,grid_14_11⟩
  · exact ⟨_,_,grid_14_12⟩
  · exact ⟨_,_,grid_14_13⟩

end Kite
