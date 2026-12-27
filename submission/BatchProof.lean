import BatchGrid

namespace Kite

theorem covered_child {a b p q s : Int} (adj : Adjacent a b p q s)
    {D : Int} {cs : Children} (ok : includedChild a b D cs q s=true) :
    mirrorIndex b q s=D ∧ (p,q) ∈ cs := by
  have ha := adj.ha
  have hb := adj.hab
  have det := adj.det
  have e : (a*q+s)/b=p := Int.ediv_eq_of_eq_mul_right (by omega) (by omega)
  dsimp only [includedChild] at ok
  rw [e,ite_eq_left ⟨adj.hq,adj.hp,adj.hpq,adj.oddU,adj.oddV,det⟩] at ok
  exact of_decide_eq_true ok

theorem covers_valid {a b p q s : Int} (adj : Adjacent a b p q s)
    {D : Int} {cs : Children} (h : covers a b D cs=true) (lt : q<8*b) :
    mirrorIndex b q s=D ∧ (p,q) ∈ cs := by
  have ha := adj.hp
  have hb := adj.hpq
  unfold covers at h
  rw [List.all_eq_true] at h
  have ok := h q.toNat (by rw [List.mem_range]; omega)
  rw [Int.toNat_of_nonneg (by omega),Bool.and_eq_true] at ok
  apply covered_child adj
  rcases adj.sign with e|e
  · rw [e]; exact ok.1
  · rw [e]; exact ok.2

theorem batch_valid (a b D m n p q : Int) (cs : Children) (mem : (p,q) ∈ cs)
    (box : Admissible a b D m n)
    (ok : batchCell a b D cs m (baseline a b m n)=true) :
    dominates (sectors a b m n) (sectors p q m n)=true := by
  dsimp only [batchCell] at ok
  rw [show baseline a b m n-m*a/b=n by unfold baseline; omega,
    ite_eq_left ⟨box.height.2,box.width.2,box.low,box.high⟩] at ok
  split at ok
  · next hh =>
      obtain ⟨l,r,t,u⟩ := hh
      simp [dominates,safe,l,r,t,u]
  · rw [List.all_eq_true] at ok
    exact ok (p,q) mem

theorem band_valid (a b D m Z p q : Int) (cs : Children) (mem : (p,q) ∈ cs)
    (hl : -2*b ≤ m) (hu : m ≤ 2*b) (zl : -1 ≤ Z) (zu : Z < 2*b)
    (ok : band a b D cs ((m+2*b).toNat/10)=true) :
    batchCell a b D cs m Z=true := by
  have ne : cs.isEmpty=false := by cases cs <;> simp_all
  unfold band at ok
  rw [ne,ite_eq_right (by decide),List.all_eq_true] at ok
  have row := ok ((m+2*b).toNat%10) (by rw [List.mem_range]; omega)
  dsimp only at row
  rw [show (↑(10*((m+2*b).toNat/10)+(m+2*b).toNat%10) : Int)-2*b=m by omega,
    ite_eq_left hu,List.all_eq_true] at row
  have g := row (Z+1).toNat (by rw [List.mem_range]; omega)
  rwa [Int.toNat_of_nonneg (by omega),Int.add_sub_cancel] at g

theorem all_bands (a b D : Int) (cs : Children) (ok : checks a b D cs)
    (j : Nat) (hj : j < 8) : band a b D cs j=true := by
  obtain ⟨_,e0,e1,e2,e3,e4,e5,e6,e7⟩ := ok
  have h : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 ∨ j=7 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem small_coverage {a b p q s : Int} (adj : Adjacent a b p q s)
    (hb : b < 20) {D : Int} {cs : Children} (ok : checks a b D cs)
    (m n : Int) (box : Admissible a b (mirrorIndex b q s) m n) :
    dominates (physicalHeights a b m n) (physicalHeights p q m n)=true := by
  obtain ⟨P,Q,h,lt,eq,g⟩ := finite_representative adj
  obtain ⟨lo,hi,_⟩ := mirror_witness adj
  obtain ⟨u,mem⟩ := covers_valid h ok.1 lt
  rw [eq] at u
  have l := box_limits _ _ _ _ _ adj.ha adj.hab lo hi box
  have hz := box.above
  rw [g m n box,physical_sectors _ _ (slopes adj).1,physical_sectors _ _ (slopes h).2]
  rw [u] at box
  apply batch_valid _ _ _ _ _ _ _ cs mem box
  exact band_valid _ _ _ _ _ _ _ cs mem (by omega) (by omega) hz l.2.2.1
    (all_bands _ _ _ _ ok _ (by omega))

end Kite
