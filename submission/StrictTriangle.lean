import DoorPaths

namespace Kite

theorem numerator_lt {a b p q s : Int} (adj : Adjacent a b p q s) : a<p := by
  have ha := adj.ha
  have hb := adj.hab
  have hq := adj.hq
  have det := adj.det
  have hu := adj.oddU
  have hv := adj.oddV
  have k := Int.mul_le_mul_of_nonneg_left (show b+1≤q by omega) (show 0≤a by omega)
  rw [Int.mul_add,Int.mul_comm a b] at k
  have l := Int.mul_le_mul_of_nonneg_left (show 1≤a by omega) (show 0≤q-b by omega)
  rw [Int.sub_mul,Int.sub_mul,Int.mul_comm q a] at l
  by_cases g : a<p
  · exact g
  have v := Int.mul_le_mul_of_nonneg_left (show p≤a by omega) (show 0≤b by omega)
  have := adj.sign
  have := Int.mul_le_mul_of_nonneg_left (show 0≤a-p by omega) (show 0≤b by omega)
  have : p=a := by
    by_cases e : p=a
    · exact e
    have y := Int.mul_le_mul_of_nonneg_left (show p+1≤a by omega) (show 0≤b by omega)
    rw [Int.mul_add] at y;omega
  omega

def witnessCell (a b : Int) : Triangle := ⟨a,doorY a b,.left⟩

theorem witness_paths {a b p q s : Int} (adj : Adjacent a b p q s) :
    outside a b (witnessCell a b) ∧ positivePath p q (witnessCell a b) := by
  have ha := adj.ha
  have hb := adj.hab
  obtain ⟨_,bit,_,level⟩ := door_level adj
  have ⟨h,g⟩ := slopes adj
  have hn : 0<doorY a b := by
    have k := rise_distance _ (floor_rise _ _ ha hb) 0 a (by omega)
    rw [show floorWord a b 0=0 by simp [floorWord]] at k
    omega
  refine ⟨dark_axis a b h a _ (by omega) (by exact Int.le_of_lt hn)
    (axis_low_end _ _ _ _ _ _ h (parent_end _ _ ha hb).1 bit level),?_⟩
  apply bright_axis p q a (doorY a b) g (numerator_lt adj) hn
  rw [←interior_agree adj a (by omega) hb] at level
  rcases adj.sign with e|e
  · exact axis_high_end _ _ _ _ _ _ g (higher_end adj e) bit level
  · exact axis_low_end _ _ _ _ _ _ g (lower_end adj e).1 bit level

theorem strict_winding {a b p q s : Int} (adj : Adjacent a b p q s)
    {v w : Nat → Vertex} (g : Orbit a b v) (f : Orbit p q w) :
    (∀ x, winding a b v x≠0 → winding p q w x≠0) ∧
    winding a b v (witnessCell a b)=0 ∧ winding p q w (witnessCell a b)=1 := by
  obtain ⟨out,lit⟩ := witness_paths adj
  exact ⟨triangle_inclusion adj g f,winding_out (slopes adj).1 g out,winding_pos (slopes adj).2 f lit⟩

end Kite
