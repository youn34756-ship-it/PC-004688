import Grid16

namespace Kite

set_option maxHeartbeats 50000000

theorem grid_13_1 : checks 1 13 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_13_2 : checks 2 13 19 [(3,20),(5,32),(7,46),(9,58),(11,72),(13,84),(15,98)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_13_3 : checks 3 13 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_13_4 : checks 4 13 3 [(5,16),(11,36),(13,42),(19,62),(21,68),(27,88),(29,94)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_13_5 : checks 5 13 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_13_6 : checks 6 13 15 [(11,24),(13,28),(23,50),(25,54),(35,76),(37,80),(47,102)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_13_7 : checks 7 13 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_13_8 : checks 8 13 21 [(11,18),(21,34),(27,44),(37,60),(43,70),(53,86),(59,96)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_13_9 : checks 9 13 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_13_10 : checks 10 13 9 [(17,22),(23,30),(37,48),(43,56),(57,74),(63,82),(77,100)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_13_11 : checks 11 13 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_13_12 : checks 12 13 1 [(13,14),(35,38),(37,40),(59,64),(61,66),(83,90),(85,92)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem cases_13 (a : Int) (lo : 0<a) (hi : a<13) :
    ∃ D cs, checks a 13 D cs := by
  have e : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,grid_13_1⟩
  · exact ⟨_,_,grid_13_2⟩
  · exact ⟨_,_,grid_13_3⟩
  · exact ⟨_,_,grid_13_4⟩
  · exact ⟨_,_,grid_13_5⟩
  · exact ⟨_,_,grid_13_6⟩
  · exact ⟨_,_,grid_13_7⟩
  · exact ⟨_,_,grid_13_8⟩
  · exact ⟨_,_,grid_13_9⟩
  · exact ⟨_,_,grid_13_10⟩
  · exact ⟨_,_,grid_13_11⟩
  · exact ⟨_,_,grid_13_12⟩

end Kite
