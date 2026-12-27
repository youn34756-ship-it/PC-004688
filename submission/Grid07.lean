import Grid10

namespace Kite

set_option maxHeartbeats 50000000

theorem grid_7_1 : checks 1 7 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_7_2 : checks 2 7 3 [(3,10),(5,18),(7,24),(9,32),(11,38),(13,46),(15,52)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_7_3 : checks 3 7 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_7_4 : checks 4 7 5 [(7,12),(9,16),(15,26),(17,30),(23,40),(25,44),(31,54)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_7_5 : checks 5 7 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_7_6 : checks 6 7 1 [(7,8),(17,20),(19,22),(29,34),(31,36),(41,48),(43,50)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem cases_7 (a : Int) (lo : 0<a) (hi : a<7) :
    ∃ D cs, checks a 7 D cs := by
  have e : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,grid_7_1⟩
  · exact ⟨_,_,grid_7_2⟩
  · exact ⟨_,_,grid_7_3⟩
  · exact ⟨_,_,grid_7_4⟩
  · exact ⟨_,_,grid_7_5⟩
  · exact ⟨_,_,grid_7_6⟩

end Kite
