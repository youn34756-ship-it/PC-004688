import Grid12

namespace Kite

set_option maxHeartbeats 50000000

theorem grid_9_1 : checks 1 9 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_9_2 : checks 2 9 13 [(3,14),(5,22),(7,32),(9,40),(11,50),(13,58),(15,68)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_9_3 : checks 3 9 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_9_4 : checks 4 9 11 [(7,16),(9,20),(15,34),(17,38),(23,52),(25,56),(31,70)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_9_5 : checks 5 9 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_9_6 : checks 6 9 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_9_7 : checks 7 9 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_9_8 : checks 8 9 1 [(9,10),(23,26),(25,28),(39,44),(41,46),(55,62),(57,64)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem cases_9 (a : Int) (lo : 0<a) (hi : a<9) :
    ∃ D cs, checks a 9 D cs := by
  have e : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,grid_9_1⟩
  · exact ⟨_,_,grid_9_2⟩
  · exact ⟨_,_,grid_9_3⟩
  · exact ⟨_,_,grid_9_4⟩
  · exact ⟨_,_,grid_9_5⟩
  · exact ⟨_,_,grid_9_6⟩
  · exact ⟨_,_,grid_9_7⟩
  · exact ⟨_,_,grid_9_8⟩

end Kite
