import Grid11

namespace Kite

set_option maxHeartbeats 50000000

theorem grid_8_1 : checks 1 8 7 [(2,15),(2,17),(4,31),(4,33),(6,47),(6,49),(8,63)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_8_2 : checks 2 8 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_8_3 : checks 3 8 13 [(4,11),(8,21),(10,27),(14,37),(16,43),(20,53),(22,59)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_8_4 : checks 4 8 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_8_5 : checks 5 8 11 [(8,13),(12,19),(18,29),(22,35),(28,45),(32,51),(38,61)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_8_6 : checks 6 8 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_8_7 : checks 7 8 1 [(8,9),(20,23),(22,25),(34,39),(36,41),(48,55),(50,57)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem cases_8 (a : Int) (lo : 0<a) (hi : a<8) :
    ∃ D cs, checks a 8 D cs := by
  have e : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,grid_8_1⟩
  · exact ⟨_,_,grid_8_2⟩
  · exact ⟨_,_,grid_8_3⟩
  · exact ⟨_,_,grid_8_4⟩
  · exact ⟨_,_,grid_8_5⟩
  · exact ⟨_,_,grid_8_6⟩
  · exact ⟨_,_,grid_8_7⟩

end Kite
