import BatchProof
import Grid02
import Grid03
import Grid04
import Grid05
import Grid06
import Grid07
import Grid08
import Grid09
import Grid10
import Grid11
import Grid12
import Grid13
import Grid14
import Grid15
import Grid16
import Grid17
import Grid18
import Grid19

namespace Kite

theorem all_small_parents (a b : Int) (ha : 0<a) (hab : a<b) (hb : b<20) :
    ∃ D cs, checks a b D cs := by
  have rangeB : b=2 ∨ b=3 ∨ b=4 ∨ b=5 ∨ b=6 ∨ b=7 ∨ b=8 ∨ b=9 ∨ b=10 ∨ b=11 ∨ b=12 ∨ b=13 ∨ b=14 ∨ b=15 ∨ b=16 ∨ b=17 ∨ b=18 ∨ b=19 := by omega
  rcases rangeB with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cases_2 a ha hab
  · exact cases_3 a ha hab
  · exact cases_4 a ha hab
  · exact cases_5 a ha hab
  · exact cases_6 a ha hab
  · exact cases_7 a ha hab
  · exact cases_8 a ha hab
  · exact cases_9 a ha hab
  · exact cases_10 a ha hab
  · exact cases_11 a ha hab
  · exact cases_12 a ha hab
  · exact cases_13 a ha hab
  · exact cases_14 a ha hab
  · exact cases_15 a ha hab
  · exact cases_16 a ha hab
  · exact cases_17 a ha hab
  · exact cases_18 a ha hab
  · exact cases_19 a ha hab

theorem small_comparison {a b p q s : Int} (adj : Adjacent a b p q s)
    (hb : b<20) (m n : Int) (box : Admissible a b (mirrorIndex b q s) m n) :
    dominates (physicalHeights a b m n) (physicalHeights p q m n)=true := by
  obtain ⟨_,_,proof⟩ := all_small_parents a b adj.ha adj.hab hb
  exact small_coverage adj hb proof m n box

theorem small_sector_bound (a b p q m n : Int) (ha : 0<a) (hab : a<b)
    (hp : 0<p) (hpq : p<q) (hbq : b<q) (hu : a*b%2=0) (hv : p*q%2=0)
    (hd : a*q-p*b=1 ∨ a*q-p*b= -1) (hb : b<20)
    (box : Admissible a b (mirrorIndex b q (b*p-a*q)) m n) :
    let x := physicalHeights a b m n
    let y := physicalHeights p q m n
    (0<x.1 → x.1 ≤ y.1) ∧ (0<x.2.1 → x.2.1 ≤ y.2.1) ∧
    (0<x.2.2.1 → x.2.2.1 ≤ y.2.2.1) ∧ (0<x.2.2.2 → x.2.2.2 ≤ y.2.2.2) := by
  rw [Int.mul_comm p b] at hd
  have adj := from_even a b p q (b*p-a*q) ha hab hp hpq hbq hu hv rfl (by omega)
  have e := small_comparison adj hb m n box
  simp only [dominates,safe,Bool.and_eq_true,decide_eq_true_eq] at e
  dsimp only
  omega

end Kite
