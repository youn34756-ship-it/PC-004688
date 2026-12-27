import VerticalData

namespace Kite

theorem no_down_diagonal (a b m n : Int) (hb : 0<b)
    (g : gapZ a b m n ≠ 2) : diagonal a b m n 2=0 := by
  have ne : floorWord a b (eventZ a b m n 2+1)-
      (floorWord a b (eventR a b m n 2)+2*(m-eventR a b m n 2)) ≠ 2 := g
  rw [event_diag _ _ _ _ _ hb]
  simp [diagTest,Int.sub_sub_self,ne]

theorem no_down_mirror {a b p q s : Int} (adj : Adjacent a b p q s) (m n C : Int)
    (hc : C=mirrorIndex b q s ∨ C=mirrorIndex b q s-2*b)
    (ht : squareT a b m n=C) : diagonal a b m n 2=0 := by
  have ha := adj.ha
  have hb := adj.hab
  have e := (wall_mirror adj m n C 0 hc (by omega)).2.2.1
  rw [show eventZ a b m n 2-(0-1)=Zidx a b m n+1 by unfold Zidx; omega] at e
  apply no_down_diagonal _ _ _ _ (by omega)
  unfold gapZ
  omega

theorem vertical_mirror {a b p q s : Int} (adj : Adjacent a b p q s) (m n C : Int)
    (hc : C=mirrorIndex b q s ∨ C=mirrorIndex b q s-2*b)
    (l : squareT a b m (n+1)<C) (r : C ≤ squareT a b m n) :
    sectorPhi a b m n+2*diagonal a b m n 2=0 := by
  by_cases e : squareT a b m n=C
  · rw [on_mirror adj m n C hc e,no_down_mirror adj m n C hc e]; omega
  have ha := adj.ha
  have hb := adj.hab
  have bounds := up_ranges a b m n ha hb
  have t := (up_delta a b m n).1
  have f := (up_two a b m n ha hb (by omega)).1
  obtain ⟨j,y⟩ := near_mirror adj m n C hc (by omega)
  have := gap_bounds a b m n ha hb
  rw [y f,no_down_diagonal a b m n (by omega) (by omega)]
  omega

theorem width_parity (a b m n i : Int) (ha : 0<a) (hb : a<b) (ho : (a+b)%2=1)
    (k : squareK a b m n=b-i) :
    (floorWord a b (Zidx a b m n+i) -
      (floorWord a b (squareR a b m n)+2*squareH a b m n))%2 = 1-Fbit a b m n := by
  have e := (wall_bits a b m n ha hb).2.2.1
  change Zidx a b m n-m=b-i at k
  rw [show Zidx a b m n+i=m+b by omega,floor_shift a b m (by omega)]
  have := (wall_bits a b m n ha hb).1
  omega

theorem vertical_width (a b m n : Int) (ha : 0<a) (hb : a<b) (ho : (a+b)%2=1)
    (l : squareK a b m n < b) (r : b ≤ squareK a b m (n+1)) :
    sectorPhi a b m n+2*diagonal a b m n 2=0 := by
  have bounds := up_ranges a b m n ha hb
  have k := (up_delta a b m n).2.1
  have e := gap_bounds a b m n ha hb
  have f := (wall_bits a b m n ha hb).1
  have g : gapZ a b m n ≤ upU a b m n := up_bound a b m n ha hb 1 (by omega)
  by_cases h : squareK a b m n=b-1
  · have p : gapZ a b m n%2=1-Fbit a b m n := width_parity a b m n 1 ha hb ho h
    have z : Fbit a b m n=0 := by
      by_cases u : upU a b m n=2
      · exact (up_two a b m n ha hb u).1
      omega
    rw [near_width a b m n ha hb ho h z,no_down_diagonal a b m n (by omega) (by omega)]
    omega
  have p := width_parity a b m n 2 ha hb ho (by omega)
  have d := up_bound a b m n ha hb 2 (by omega)
  have s := floor_rise a b ha hb (Zidx a b m n+1)
  rw [show Zidx a b m n+1+1=Zidx a b m n+2 by omega] at s
  have := (up_two a b m n ha hb (by omega)).1
  unfold gapZ at e
  omega

end Kite
