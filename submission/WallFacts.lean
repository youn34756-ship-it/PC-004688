import SmallGrid

namespace Kite

/- Orient horizontal crossings from the right square to the left,
   and vertical crossings from the bottom square to the top. -/
def Zidx (a b m n : Int) := eventZ a b m n 2
def Fbit (a b m n : Int) := threshold a b m n 2-floorWord a b (squareR a b m n)
def Ebit (a b m n : Int) := secondLevel a b m n 2-floorWord a b (Zidx a b m n)

theorem wall_bits (a b m n : Int) (ha : 0<a) (hb : a<b) :
    let N := floorWord a b
    let r := squareR a b m n
    let z := Zidx a b m n
    let F := Fbit a b m n
    let E := Ebit a b m n
    (0 ≤ F ∧ F ≤ 1) ∧ (0 ≤ E ∧ E ≤ 1) ∧
    (N m-N r)%2=F ∧ (N z-N r)%2=E ∧
    N z+E=N r+2*(m-r) ∧ N r+F=2*m-2*n-N m-2 := by
  have h := anchor_bits a b m n ha hb
  have l : 0 ≤ Fbit a b m n ∧ Fbit a b m n ≤ 1 := h.1
  have g : 0 ≤ Ebit a b m n ∧ Ebit a b m n ≤ 1 := h.2.1
  refine ⟨l,g,?_⟩
  dsimp only [Fbit,Ebit,threshold,secondLevel] at l g ⊢
  rw [show eventR a b m n 2=squareR a b m n by rfl] at g ⊢
  omega

theorem first_last (a b m n : Int) (ha : 0<a) (hb : a<b) :
    Last (floorWord a b) (threshold a b m n 2) (squareR a b m n) :=
  back_last _ _ _ ha hb

theorem second_last (a b m n : Int) (ha : 0<a) (hb : a<b) :
    Last (floorWord a b) (secondLevel a b m n 2) (Zidx a b m n) := by
  rw [Zidx,event_back]
  exact back_last _ _ _ ha hb

theorem z_test (a b m n i : Int) (ha : 0<a) (hb : a<b) :
    i ≤ Zidx a b m n ↔
      floorWord a b i ≤ floorWord a b (squareR a b m n)+2*(m-squareR a b m n) := by
  rw [Zidx,event_back]
  exact (adjoint _ _ _ _ ha hb).symm

theorem r_test (a b m n i : Int) (ha : 0<a) (hb : a<b) :
    i ≤ squareR a b m n ↔ floorWord a b i ≤ 2*m-2*n-floorWord a b m-2 :=
  (adjoint _ _ _ _ ha hb).symm

theorem backward_rise (a b i : Int) (ha : 0<a) (hb : a<b) :
    1 ≤ floorWord a b i-floorWord a b (i-1) ∧ floorWord a b i-floorWord a b (i-1) ≤ 2 := by
  have h := floor_rise _ _ ha hb (i-1)
  rw [Int.sub_add_cancel] at h
  exact h

theorem eps_equal (u v : Int) (h : (u-v)%2=0) : eps u=eps v := by
  unfold eps; split <;> split <;> omega

theorem eps_opposite (u v : Int) (h : (u-v)%2=1) : eps u+eps v=0 := by
  unfold eps; split <;> split <;> omega

theorem shift_one (a b i : Int) :
    shiftS a b i (-1)= -eps (floorWord a b i) := by
  have h : S a b i-S a b (i-1)=eps (floorWord a b i) := prefix_law _ _
  unfold shiftS
  rw [show i+ -1=i-1 by omega]; omega

theorem shift_two_zero (a b i : Int) (step : floorWord a b i-floorWord a b (i-1)=1) :
    shiftS a b i (-2)=0 := by
  have h : S a b i-S a b (i-1)=eps (floorWord a b i) := prefix_law _ _
  have g : S a b (i-1)-S a b (i-1-1)=eps (floorWord a b (i-1)) := prefix_law _ _
  have := eps_opposite (floorWord a b i) (floorWord a b (i-1)) (by omega)
  unfold shiftS
  rw [show i+ -2=i-1-1 by omega]; omega

end Kite
