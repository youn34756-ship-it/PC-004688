import Grid18

namespace Kite

set_option maxHeartbeats 50000000

theorem grid_15_1 : checks 1 15 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_15_2 : checks 2 15 7 [(3,22),(5,38),(7,52),(9,68),(11,82),(13,98),(15,112)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_15_3 : checks 3 15 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_15_4 : checks 4 15 11 [(7,26),(9,34),(15,56),(17,64),(23,86),(25,94),(31,116)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_15_5 : checks 5 15 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_15_6 : checks 6 15 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_15_7 : checks 7 15 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_15_8 : checks 8 15 13 [(15,28),(17,32),(31,58),(33,62),(47,88),(49,92),(63,118)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_15_9 : checks 9 15 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_15_10 : checks 10 15 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_15_11 : checks 11 15 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_15_12 : checks 12 15 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_15_13 : checks 13 15 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_15_14 : checks 14 15 1 [(15,16),(41,44),(43,46),(69,74),(71,76),(97,104),(99,106)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem cases_15 (a : Int) (lo : 0<a) (hi : a<15) :
    ∃ D cs, checks a 15 D cs := by
  have e : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,grid_15_1⟩
  · exact ⟨_,_,grid_15_2⟩
  · exact ⟨_,_,grid_15_3⟩
  · exact ⟨_,_,grid_15_4⟩
  · exact ⟨_,_,grid_15_5⟩
  · exact ⟨_,_,grid_15_6⟩
  · exact ⟨_,_,grid_15_7⟩
  · exact ⟨_,_,grid_15_8⟩
  · exact ⟨_,_,grid_15_9⟩
  · exact ⟨_,_,grid_15_10⟩
  · exact ⟨_,_,grid_15_11⟩
  · exact ⟨_,_,grid_15_12⟩
  · exact ⟨_,_,grid_15_13⟩
  · exact ⟨_,_,grid_15_14⟩

end Kite
