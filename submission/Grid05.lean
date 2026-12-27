import Grid08

namespace Kite

set_option maxHeartbeats 50000000

theorem grid_5_1 : checks 1 5 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_5_2 : checks 2 5 7 [(3,8),(5,12),(7,18),(9,22),(11,28),(13,32),(15,38)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_5_3 : checks 3 5 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_5_4 : checks 4 5 1 [(5,6),(11,14),(13,16),(19,24),(21,26),(27,34),(29,36)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem cases_5 (a : Int) (lo : 0<a) (hi : a<5) :
    ∃ D cs, checks a 5 D cs := by
  have e : a=1 ∨ a=2 ∨ a=3 ∨ a=4 := by omega
  rcases e with rfl|rfl|rfl|rfl
  · exact ⟨_,_,grid_5_1⟩
  · exact ⟨_,_,grid_5_2⟩
  · exact ⟨_,_,grid_5_3⟩
  · exact ⟨_,_,grid_5_4⟩

end Kite
