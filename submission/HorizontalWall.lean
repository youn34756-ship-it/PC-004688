import HorizontalData

namespace Kite

theorem full_height (a b m n : Int) (hb : 0<b) (ho : (a+b)%2=1)
    (h : squareH a b m n=2*b) : sectorPhi a b m n=0 := by
  have e := (wall_translate a b m n 0 hb ho).2 (by omega)
  simpa [shiftS] using e

theorem full_width (a b m n : Int) (hb : 0<b) (ho : (a+b)%2=1)
    (h : squareK a b m n=b) : sectorPhi a b m n=0 := by
  have e := (wall_translate a b m n 0 hb ho).1 (by omega)
  simpa [shiftS] using e

theorem near_width (a b m n : Int) (ha : 0<a) (hb : a<b) (ho : (a+b)%2=1)
    (h : squareK a b m n=b-1) (f : Fbit a b m n=0) : sectorPhi a b m n=0 := by
  have e := (wall_translate a b m n 1 (by omega) ho).1 h
  have g := (wall_bits a b m n ha hb).2.2.1
  have t := eps_equal (floorWord a b m) (floorWord a b (squareR a b m n)) (by omega)
  rw [shift_one,shift_one,t] at e
  omega

theorem on_mirror {a b p q s : Int} (adj : Adjacent a b p q s) (m n C : Int)
    (hc : C=mirrorIndex b q s ∨ C=mirrorIndex b q s-2*b)
    (ht : squareT a b m n=C) : sectorPhi a b m n=0 := by
  have g := (wall_mirror adj m n C 0 hc (by omega)).1
  simpa [shiftS] using g

theorem near_mirror {a b p q s : Int} (adj : Adjacent a b p q s) (m n C : Int)
    (hc : C=mirrorIndex b q s ∨ C=mirrorIndex b q s-2*b)
    (ht : squareT a b m n=C+1) :
    Ebit a b m n=1 ∧ (Fbit a b m n=0 → sectorPhi a b m n=0) := by
  obtain ⟨h,_,e,_⟩ := wall_mirror adj m n C 1 hc ht
  rw [show (1:Int)-1=0 by omega,Int.sub_zero] at e
  obtain ⟨_,_,u,v,_⟩ := wall_bits a b m n adj.ha adj.hab
  unfold Zidx at v
  refine ⟨by omega,?_⟩
  intro hf
  rw [shift_one,shift_one] at h
  have g := eps_opposite (floorWord a b (eventZ a b m n 2)) (floorWord a b m) (by omega)
  omega

theorem horizontal_mirror {a b p q s : Int} (adj : Adjacent a b p q s) (m n C : Int)
    (hc : C=mirrorIndex b q s ∨ C=mirrorIndex b q s-2*b)
    (l : squareT a b (m-1) n<C) (r : C ≤ squareT a b m n) :
    sectorPhi a b m n=0 := by
  have ⟨u,v⟩ := left_ranges a b m n adj.ha adj.hab
  have ⟨x,_,z⟩ := left_data a b m n adj.ha adj.hab
  have t := (left_delta a b m n).1
  by_cases e : squareT a b m n=C
  · exact on_mirror adj m n C hc e
  by_cases g : squareT a b m n=C+1
  · obtain ⟨h,w⟩ := near_mirror adj m n C hc g
    have : leftV a b m n ≠ 2 := fun v => by have := z v; omega
    exact w (x (by omega)).1
  have mstep := (x (by omega)).2
  have zstep := (z (by omega)).2
  unfold Zidx at zstep
  have eq := (wall_mirror adj m n C 2 hc (by omega)).1
  rw [shift_two_zero _ _ _ zstep,shift_two_zero _ _ _ mstep] at eq
  omega

theorem horizontal_limits (a b m n : Int) (ha : 0<a) (hb : a<b) (ho : (a+b)%2=1)
    (nz : sectorPhi a b m n ≠ 0) :
    (squareH a b (m-1) n<2*b ↔ squareH a b m n<2*b) ∧
    (squareK a b (m-1) n<b ↔ squareK a b m n<b) := by
  have ⟨u,v⟩ := left_ranges a b m n ha hb
  have ⟨x,y,_⟩ := left_data a b m n ha hb
  have ⟨_,k,h⟩ := left_delta a b m n
  have a0 : squareH a b m n ≠ 2*b := fun e => nz (full_height a b m n (by omega) ho e)
  have b0 : squareK a b m n ≠ b := fun e => nz (full_width a b m n (by omega) ho e)
  have c0 : leftV a b m n=0 → squareK a b m n ≠ b-1 := by
    intro ev eq
    exact nz (near_width a b m n ha hb ho eq (x (y ev)).1)
  by_cases v0 : leftV a b m n=0
  · have := c0 v0
    omega
  omega

end Kite
