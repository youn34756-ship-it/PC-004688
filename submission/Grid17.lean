import BatchGrid

namespace Kite

set_option maxHeartbeats 50000000

theorem grid_17_1 : checks 1 17 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_17_2 : checks 2 17 25 [(3,26),(5,42),(7,60),(9,76),(11,94),(13,110),(15,128)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_17_3 : checks 3 17 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_17_4 : checks 4 17 21 [(7,30),(9,38),(15,64),(17,72),(23,98),(25,106),(31,132)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_17_5 : checks 5 17 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_17_6 : checks 6 17 31 [(7,20),(17,48),(19,54),(29,82),(31,88),(41,116),(43,122)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_17_7 : checks 7 17 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_17_8 : checks 8 17 19 [(15,32),(17,36),(31,66),(33,70),(47,100),(49,104),(63,134)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_17_9 : checks 9 17 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_17_10 : checks 10 17 5 [(13,22),(27,46),(33,56),(47,80),(53,90),(67,114),(73,124)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_17_11 : checks 11 17 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_17_12 : checks 12 17 7 [(17,24),(31,44),(41,58),(55,78),(65,92),(79,112),(89,126)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_17_13 : checks 13 17 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_17_14 : checks 14 17 23 [(23,28),(33,40),(51,62),(61,74),(79,96),(89,108),(107,130)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_17_15 : checks 15 17 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_17_16 : checks 16 17 1 [(17,18),(47,50),(49,52),(79,84),(81,86),(111,118),(113,120)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem cases_17 (a : Int) (lo : 0<a) (hi : a<17) :
    ∃ D cs, checks a 17 D cs := by
  have e : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,grid_17_1⟩
  · exact ⟨_,_,grid_17_2⟩
  · exact ⟨_,_,grid_17_3⟩
  · exact ⟨_,_,grid_17_4⟩
  · exact ⟨_,_,grid_17_5⟩
  · exact ⟨_,_,grid_17_6⟩
  · exact ⟨_,_,grid_17_7⟩
  · exact ⟨_,_,grid_17_8⟩
  · exact ⟨_,_,grid_17_9⟩
  · exact ⟨_,_,grid_17_10⟩
  · exact ⟨_,_,grid_17_11⟩
  · exact ⟨_,_,grid_17_12⟩
  · exact ⟨_,_,grid_17_13⟩
  · exact ⟨_,_,grid_17_14⟩
  · exact ⟨_,_,grid_17_15⟩
  · exact ⟨_,_,grid_17_16⟩

end Kite
