import LocalEvents

namespace Kite

def CloseWords (a b p q m n : Int) : Prop :=
  ∀ i : Int, squareR a b m n-6 ≤ i → i ≤ eventZ a b m n 2+6 →
    -1 ≤ floorWord p q i-floorWord a b i ∧ floorWord p q i-floorWord a b i ≤ 1

theorem box_words {a b p q s : Int} (adj : Adjacent a b p q s) (m n : Int)
    (hb : 20 ≤ b) (box : Admissible a b (mirrorIndex b q s) m n) :
    CloseWords a b p q m n := by
  have e : squareT a b m n=2*m-squareH a b m n+squareK a b m n+1 := by
    unfold squareT squareH squareK; omega
  have f : squareR a b m n=m-squareH a b m n := by unfold squareH; omega
  have g : eventZ a b m n 2=m+squareK a b m n := by unfold squareK; omega
  have u := box.low
  have v := box.high
  intro i l h
  obtain ⟨lo,hi,_⟩ := local_support adj m _ _ hb box.height box.width
    (by omega) (by omega) i (by omega) (by omega)
  exact one_unit _ _ _ _ _ _ (by omega) adj.hq (rem_range a b i (by omega))
    (rem_range p q i (by have := adj.hq; omega)) (determinant_balance adj i) lo hi

theorem child_offsets (a b p q m n k : Int) (ha : 0<a) (hb : a<b) (hp : 0<p)
    (hq : p<q) (hz : -1 ≤ baseline a b m n) (hk : 0 ≤ k ∧ k ≤ 2)
    (close : CloseWords a b p q m n) :
    let u := eventR p q m n k-squareR a b m n
    let v := eventZ p q m n k-eventZ a b m n 2
    (-2 ≤ u ∧ u ≤ 4-k) ∧ (-(4-k)-2 ≤ v ∧ v ≤ 4) ∧ (-4 ≤ v+u ∧ v+u ≤ 4-k+2) := by
  let r := squareR a b m n
  let z := eventZ a b m n 2
  let u := eventR p q m n k-r
  let v := eventZ p q m n k-z
  have h := square_nonneg a b m n ha hb hz
  have rl : r ≤ m := by unfold r; unfold squareH at h; omega
  have zl : m ≤ z := by
    have i : 0 ≤ z-m := (anchor_width a b m _ ha hb h).1
    omega
  change ∀ i : Int, r-6 ≤ i → i ≤ z+6 → _ at close
  have M := close m (by omega) (by omega)
  let d := threshold p q m n k-threshold a b m n 2
  have md : -1 ≤ d ∧ d ≤ 3-k := by unfold d threshold; omega
  have gu : -2 ≤ u ∧ u ≤ 4-k := by
    have L := close (r+ -2) (by omega) (by omega)
    have R := close (r+(4-k)+1) (by omega) (by omega)
    have g := back_stable a b p q (threshold a b m n 2) d (-2) (4-k) ha hb hp hq
      (by omega) (by omega) (by omega) (by omega)
      (by change floorWord p q (r+ -2) ≤ floorWord a b (r+ -2)+1; omega)
      (by change floorWord a b (r+(4-k)+1)-1 ≤ floorWord p q (r+(4-k)+1); omega)
    rw [show threshold a b m n 2+d=threshold p q m n k by unfold d; omega] at g
    exact g
  let t := secondLevel p q m n k-secondLevel a b m n 2
  have gt : -max 0 u-1 ≤ t ∧ t ≤ -min 0 u+1 := by
    have g := close (r+u) (by omega) (by omega)
    have f := local_rise _ (floor_rise a b ha hb) r u
    have e : t=floorWord p q (r+u)-floorWord a b r-2*u := by
      rw [show r+u=eventR p q m n k by unfold u; omega]
      dsimp only [t,secondLevel,u]
      rw [show eventR a b m n 2=r by rfl]
      omega
    omega
  let lo := min 0 (t-1)
  let hi := max 0 (t+1)
  have gv : lo ≤ v ∧ v ≤ hi := by
    have L := close (z+lo) (by unfold lo; omega) (by unfold lo; omega)
    have R := close (z+hi+1) (by unfold hi; omega) (by unfold hi; omega)
    have ez : backIndex a b (secondLevel a b m n 2)=z := (event_back _ _ _ _ _).symm
    have g := back_stable a b p q (secondLevel a b m n 2) t lo hi ha hb hp hq
      (by unfold lo; omega) (by unfold hi; omega) (by unfold lo; omega) (by unfold hi; omega)
      (by rw [ez]; omega) (by rw [ez]; omega)
    rw [ez,show secondLevel a b m n 2+t=secondLevel p q m n k by unfold t; omega,← event_back] at g
    exact g
  change (-2 ≤ u ∧ u ≤ 4-k) ∧ (-(4-k)-2 ≤ v ∧ v ≤ 4) ∧ (-4 ≤ v+u ∧ v+u ≤ 4-k+2)
  unfold lo hi at gv
  omega

end Kite
