import Grid05

namespace Kite

set_option maxHeartbeats 50000000

theorem grid_2_1 : checks 1 2 1 [(2,3),(2,5),(4,7),(4,9),(6,11),(6,13),(8,15)] := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem cases_2 (a : Int) (lo : 0<a) (hi : a<2) :
    ∃ D cs, checks a 2 D cs := by
  have e : a=1 := by omega
  rcases e with rfl
  · exact ⟨_,_,grid_2_1⟩

end Kite
