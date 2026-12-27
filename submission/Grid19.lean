import BatchGrid

namespace Kite

set_option maxHeartbeats 50000000

theorem grid_19_1 : checks 1 19 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_19_2 : checks 2 19 9 [(3,28),(5,48),(7,66),(9,86),(11,104),(13,124),(15,142)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_19_3 : checks 3 19 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_19_4 : checks 4 19 33 [(5,24),(11,52),(13,62),(19,90),(21,100),(27,128),(29,138)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_19_5 : checks 5 19 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_19_6 : checks 6 19 3 [(7,22),(17,54),(19,60),(29,92),(31,98),(41,130),(43,136)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_19_7 : checks 7 19 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_19_8 : checks 8 19 7 [(11,26),(21,50),(27,64),(37,88),(43,102),(53,126),(59,140)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_19_9 : checks 9 19 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_19_10 : checks 10 19 17 [(19,36),(21,40),(39,74),(41,78),(59,112),(61,116),(79,150)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_19_11 : checks 11 19 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_19_12 : checks 12 19 11 [(19,30),(29,46),(43,68),(53,84),(67,106),(77,122),(91,144)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_19_13 : checks 13 19 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_19_14 : checks 14 19 23 [(25,34),(31,42),(53,72),(59,80),(81,110),(87,118),(109,148)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_19_15 : checks 15 19 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_19_16 : checks 16 19 13 [(27,32),(37,44),(59,70),(69,82),(91,108),(101,120),(123,146)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_19_17 : checks 17 19 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_19_18 : checks 18 19 1 [(19,20),(53,56),(55,58),(89,94),(91,96),(125,132),(127,134)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem cases_19 (a : Int) (lo : 0<a) (hi : a<19) :
    ∃ D cs, checks a 19 D cs := by
  have e : a=1 ∨ a=2 ∨ a=3 ∨ a=4 ∨ a=5 ∨ a=6 ∨ a=7 ∨ a=8 ∨ a=9 ∨ a=10 ∨ a=11 ∨ a=12 ∨ a=13 ∨ a=14 ∨ a=15 ∨ a=16 ∨ a=17 ∨ a=18 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,_,grid_19_1⟩
  · exact ⟨_,_,grid_19_2⟩
  · exact ⟨_,_,grid_19_3⟩
  · exact ⟨_,_,grid_19_4⟩
  · exact ⟨_,_,grid_19_5⟩
  · exact ⟨_,_,grid_19_6⟩
  · exact ⟨_,_,grid_19_7⟩
  · exact ⟨_,_,grid_19_8⟩
  · exact ⟨_,_,grid_19_9⟩
  · exact ⟨_,_,grid_19_10⟩
  · exact ⟨_,_,grid_19_11⟩
  · exact ⟨_,_,grid_19_12⟩
  · exact ⟨_,_,grid_19_13⟩
  · exact ⟨_,_,grid_19_14⟩
  · exact ⟨_,_,grid_19_15⟩
  · exact ⟨_,_,grid_19_16⟩
  · exact ⟨_,_,grid_19_17⟩
  · exact ⟨_,_,grid_19_18⟩

end Kite
