import Grid14

namespace Kite

set_option maxHeartbeats 50000000

theorem grid_11_1 : checks 1 11 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_11_2 : checks 2 11 5 [(3,16),(5,28),(7,38),(9,50),(11,60),(13,72),(15,82)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_11_3 : checks 3 11 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_11_4 : checks 4 11 19 [(5,14),(11,30),(13,36),(19,52),(21,58),(27,74),(29,80)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_11_5 : checks 5 11 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_11_6 : checks 6 11 9 [(11,20),(13,24),(23,42),(25,46),(35,64),(37,68),(47,86)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_11_7 : checks 7 11 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_11_8 : checks 8 11 15 [(13,18),(19,26),(29,40),(35,48),(45,62),(51,70),(61,84)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_11_9 : checks 9 11 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_11_10 : checks 10 11 1 [(11,12),(29,32),(31,34),(49,54),(51,56),(69,76),(71,78)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem cases_11 (a : Int) (lo : 0<a) (hi : a<11) :
    ∃ D cs, checks a 11 D cs := by
  have e : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,grid_11_1⟩
  · exact ⟨_,_,grid_11_2⟩
  · exact ⟨_,_,grid_11_3⟩
  · exact ⟨_,_,grid_11_4⟩
  · exact ⟨_,_,grid_11_5⟩
  · exact ⟨_,_,grid_11_6⟩
  · exact ⟨_,_,grid_11_7⟩
  · exact ⟨_,_,grid_11_8⟩
  · exact ⟨_,_,grid_11_9⟩
  · exact ⟨_,_,grid_11_10⟩

end Kite
