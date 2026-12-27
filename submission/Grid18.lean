import BatchGrid

namespace Kite

set_option maxHeartbeats 50000000

theorem grid_18_1 : checks 1 18 17 [(2,35),(2,37),(4,71),(4,73),(6,107),(6,109),(8,143)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_18_2 : checks 2 18 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_18_3 : checks 3 18 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_18_4 : checks 4 18 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_18_5 : checks 5 18 25 [(8,29),(12,43),(18,65),(22,79),(28,101),(32,115),(38,137)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_18_6 : checks 6 18 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_18_7 : checks 7 18 23 [(12,31),(16,41),(26,67),(30,77),(40,103),(44,113),(54,139)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_18_8 : checks 8 18 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_18_9 : checks 9 18 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_18_10 : checks 10 18 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_18_11 : checks 11 18 31 [(14,23),(30,49),(36,59),(52,85),(58,95),(74,121),(80,131)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_18_12 : checks 12 18 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_18_13 : checks 13 18 29 [(18,25),(34,47),(44,61),(60,83),(70,97),(86,119),(96,133)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_18_14 : checks 14 18 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_18_15 : checks 15 18 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_18_16 : checks 16 18 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_18_17 : checks 17 18 1 [(18,19),(50,53),(52,55),(84,89),(86,91),(118,125),(120,127)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem cases_18 (a : Int) (lo : 0<a) (hi : a<18) :
    ∃ D cs, checks a 18 D cs := by
  have e : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,grid_18_1⟩
  · exact ⟨_,_,grid_18_2⟩
  · exact ⟨_,_,grid_18_3⟩
  · exact ⟨_,_,grid_18_4⟩
  · exact ⟨_,_,grid_18_5⟩
  · exact ⟨_,_,grid_18_6⟩
  · exact ⟨_,_,grid_18_7⟩
  · exact ⟨_,_,grid_18_8⟩
  · exact ⟨_,_,grid_18_9⟩
  · exact ⟨_,_,grid_18_10⟩
  · exact ⟨_,_,grid_18_11⟩
  · exact ⟨_,_,grid_18_12⟩
  · exact ⟨_,_,grid_18_13⟩
  · exact ⟨_,_,grid_18_14⟩
  · exact ⟨_,_,grid_18_15⟩
  · exact ⟨_,_,grid_18_16⟩
  · exact ⟨_,_,grid_18_17⟩

end Kite
