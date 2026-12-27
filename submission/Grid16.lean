import Grid19

namespace Kite

set_option maxHeartbeats 50000000

theorem grid_16_1 : checks 1 16 15 [(2,31),(2,33),(4,63),(4,65),(6,95),(6,97),(8,127)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_16_2 : checks 2 16 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_16_3 : checks 3 16 5 [(4,21),(8,43),(10,53),(14,75),(16,85),(20,107),(22,117)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_16_4 : checks 4 16 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_16_5 : checks 5 16 3 [(6,19),(14,45),(16,51),(24,77),(26,83),(34,109),(36,115)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_16_6 : checks 6 16 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_16_7 : checks 7 16 25 [(10,23),(18,41),(24,55),(32,73),(38,87),(46,105),(52,119)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_16_8 : checks 8 16 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_16_9 : checks 9 16 23 [(14,25),(22,39),(32,57),(40,71),(50,89),(58,103),(68,121)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_16_10 : checks 10 16 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_16_11 : checks 11 16 13 [(20,29),(24,35),(42,61),(46,67),(64,93),(68,99),(86,125)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_16_12 : checks 12 16 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_16_13 : checks 13 16 11 [(22,27),(30,37),(48,59),(56,69),(74,91),(82,101),(100,123)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_16_14 : checks 14 16 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_16_15 : checks 15 16 1 [(16,17),(44,47),(46,49),(74,79),(76,81),(104,111),(106,113)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem cases_16 (a : Int) (lo : 0<a) (hi : a<16) :
    ∃ D cs, checks a 16 D cs := by
  have e : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,grid_16_1⟩
  · exact ⟨_,_,grid_16_2⟩
  · exact ⟨_,_,grid_16_3⟩
  · exact ⟨_,_,grid_16_4⟩
  · exact ⟨_,_,grid_16_5⟩
  · exact ⟨_,_,grid_16_6⟩
  · exact ⟨_,_,grid_16_7⟩
  · exact ⟨_,_,grid_16_8⟩
  · exact ⟨_,_,grid_16_9⟩
  · exact ⟨_,_,grid_16_10⟩
  · exact ⟨_,_,grid_16_11⟩
  · exact ⟨_,_,grid_16_12⟩
  · exact ⟨_,_,grid_16_13⟩
  · exact ⟨_,_,grid_16_14⟩
  · exact ⟨_,_,grid_16_15⟩

end Kite
