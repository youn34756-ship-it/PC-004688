import Representative

namespace Kite

def safe (x y : Int) := decide (x ≤ 0 ∨ x ≤ y)

def dominates (x y : Heights) :=
  safe x.1 y.1 && safe x.2.1 y.2.1 && safe x.2.2.1 y.2.2.1 && safe x.2.2.2 y.2.2.2

def compareSquare (a b p q D m Z : Int) : Bool :=
  let n := Z-m*a/b
  if squareH a b m n < 2*b ∧ squareK a b m n < b ∧
      D-2*b ≤ squareT a b m n ∧ squareT a b m n < D then
    dominates (sectors a b m n) (sectors p q m n)
  else true

def rowCheck (a b p q D m : Int) := (List.range (2*b+1).toNat).all
  (fun i => compareSquare a b p q D m (i-1 : Int))

def comparison (a b p q D : Int) := (List.range (4*b+1).toNat).all
  (fun i => rowCheck a b p q D (i-2*b : Int))

theorem comparison_valid (a b p q D m n : Int) (ha : 0<a) (hb : a<b)
    (lo : 0<D) (hi : D<2*b) (box : Admissible a b D m n)
    (ok : comparison a b p q D=true) :
    dominates (sectors a b m n) (sectors p q m n)=true := by
  obtain ⟨l,r,t,_⟩ := box_limits a b D m n ha hb lo hi box
  have g := box.above
  unfold comparison at ok
  rw [List.all_eq_true] at ok
  have y := ok (m+2*b).toNat (by rw [List.mem_range]; omega)
  rw [Int.toNat_of_nonneg (by omega),Int.add_sub_cancel] at y
  unfold rowCheck at y
  rw [List.all_eq_true] at y
  have z := y (baseline a b m n+1).toNat (by rw [List.mem_range]; omega)
  rw [Int.toNat_of_nonneg (by omega),Int.add_sub_cancel] at z
  dsimp only [compareSquare] at z
  rw [show baseline a b m n-m*a/b=n by unfold baseline; omega,
    ite_eq_left ⟨box.height.2,box.width.2,box.low,box.high⟩] at z
  exact z

theorem representative_check {a b p q s : Int} (adj : Adjacent a b p q s)
    (m n : Int) (box : Admissible a b (mirrorIndex b q s) m n) :
    ∃ P Q : Int, Adjacent a b P Q s ∧ Q < 8*b ∧
      (comparison a b P Q (mirrorIndex b Q s)=true →
        dominates (physicalHeights a b m n) (physicalHeights p q m n)=true) := by
  obtain ⟨P,Q,h,lt,eq,g⟩ := finite_representative adj
  obtain ⟨lo,hi,_⟩ := mirror_witness adj
  refine ⟨P,Q,h,lt,?_⟩
  intro ok
  rw [eq] at ok
  rw [g m n box,physical_sectors _ _ (slopes adj).1,physical_sectors _ _ (slopes h).2]
  exact comparison_valid _ _ _ _ _ _ _ adj.ha adj.hab lo hi box ok

end Kite
