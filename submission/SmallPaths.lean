import Collar
import SmallComparison

namespace Kite

theorem small_paths {a b p q s : Int} (adj : Adjacent a b p q s)
    (hb : b<20) (t : Triangle) (reach : positivePath a b t) :
    positivePath p q t ∧ rayHeight a b t ≤ rayHeight p q t := by
  have cmp : ∀ x, insideBox a b (mirrorIndex b q s) x → rayHeight a b x > 0 →
      rayHeight p q x ≥ rayHeight a b x := by
    intro x h pos
    exact dominance_at x.side _ _ (small_comparison adj hb x.m x.n h) pos
  have g := transfer Touch (rayHeight a b) (rayHeight p q) _ root (root_box adj)
    (wall adj) cmp t reach
  exact ⟨g.2.2,cmp t g.1 g.2.1⟩

theorem small_path_inclusion (a b p q : Int) (ha : 0<a) (hab : a<b)
    (hp : 0<p) (hpq : p<q) (hbq : b<q) (hu : a*b%2=0) (hv : p*q%2=0)
    (hd : a*q-p*b=1 ∨ a*q-p*b= -1) (hb : b<20) :
    positivePath a b root ∧ ∀ t, positivePath a b t →
      positivePath p q t ∧ rayHeight a b t ≤ rayHeight p q t := by
  rw [Int.mul_comm p b] at hd
  have adj := from_even a b p q (b*p-a*q) ha hab hp hpq hbq hu hv rfl (by omega)
  exact ⟨root_lit a b (slopes adj).1,small_paths adj hb⟩

end Kite
