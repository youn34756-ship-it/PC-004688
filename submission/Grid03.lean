import Grid06

namespace Kite

set_option maxHeartbeats 50000000

theorem grid_3_1 : checks 1 3 0 [] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem grid_3_2 : checks 2 3 1 [(3,4),(5,8),(7,10),(9,14),(11,16),(13,20),(15,22)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem cases_3 (a : Int) (lo : 0<a) (hi : a<3) :
    ∃ D cs, checks a 3 D cs := by
  have e : a=1 ∨ a=2 := by omega
  rcases e with rfl|rfl
  · exact ⟨_,_,grid_3_1⟩
  · exact ⟨_,_,grid_3_2⟩

end Kite
