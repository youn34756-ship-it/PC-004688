import Grid15

namespace Kite

set_option maxHeartbeats 50000000

theorem grid_12_1 : checks 1 12 11 [(2,23),(2,25),(4,47),(4,49),(6,71),(6,73),(8,95)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_12_2 : checks 2 12 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_12_3 : checks 3 12 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_12_4 : checks 4 12 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_12_5 : checks 5 12 7 [(8,19),(12,29),(18,43),(22,53),(28,67),(32,77),(38,91)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_12_6 : checks 6 12 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_12_7 : checks 7 12 5 [(10,17),(18,31),(24,41),(32,55),(38,65),(46,79),(52,89)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_12_8 : checks 8 12 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_12_9 : checks 9 12 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_12_10 : checks 10 12 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_12_11 : checks 11 12 1 [(12,13),(32,35),(34,37),(54,59),(56,61),(76,83),(78,85)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem cases_12 (a : Int) (lo : 0<a) (hi : a<12) :
    ∃ D cs, checks a 12 D cs := by
  have e : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,grid_12_1⟩
  · exact ⟨_,_,grid_12_2⟩
  · exact ⟨_,_,grid_12_3⟩
  · exact ⟨_,_,grid_12_4⟩
  · exact ⟨_,_,grid_12_5⟩
  · exact ⟨_,_,grid_12_6⟩
  · exact ⟨_,_,grid_12_7⟩
  · exact ⟨_,_,grid_12_8⟩
  · exact ⟨_,_,grid_12_9⟩
  · exact ⟨_,_,grid_12_10⟩
  · exact ⟨_,_,grid_12_11⟩

end Kite
