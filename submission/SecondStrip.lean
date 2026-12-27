import Coordinates

namespace Kite

theorem strip_eq (a b h y : Int) (ha : 0<a) (hb : a<b) (hy : 0 ≤ y) (ht : y < a+b) :
    (h*(a+b)+y)/(a+b)=h ∧
    reflectStrip a b (h*(a+b)+y) =
      h*(a+b)+(a+b-1-(y+2*h*a-b)%(a+b)) := by
  have e : (h*(a+b)+y)/(a+b)=h := by
    rw [Int.add_comm,Int.add_mul_ediv_right _ _ (by omega),
      Int.ediv_eq_zero_of_lt hy ht,Int.zero_add]
  refine ⟨e,?_⟩
  simp only [reflectStrip,stripX,e,Int.mul_comm (a+b) h,show h*(a+b)+y-h*(a+b)=y by omega]

theorem strip_congruent (a b h y v d : Int) (ha : 0<a) (hb : a<b)
    (hy : 0 ≤ y) (ht : y < a+b) (hv : 0 ≤ v) (hu : v < a+b)
    (eq : y+v+2*h*a-b+1=d*(a+b)) :
    reflectStrip a b (h*(a+b)+y)=h*(a+b)+v := by
  rw [(strip_eq _ _ _ _ ha hb hy ht).2]
  have e : y+2*h*a-b=(a+b-1-v)+(d-1)*(a+b) := by
    rw [Int.sub_mul,Int.one_mul]; omega
  rw [e,Int.add_mul_emod_self_right,Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem two_strip_eq (a b w h x y s r l : Int) (ha : 0<a) (hb : a<b)
    (hy : 0 ≤ y) (ht : y < a+b) (ew : w=h*(a+b)+y)
    (ex : x=(y+2*h*a-b)%(a+b))
    (es : secondInput b (reflectStrip a b w)=reflectStrip a b w+s*b)
    (hr : 0 ≤ a+b-1-x+s*b-r*(a+b) ∧ a+b-1-x+s*b-r*(a+b) < a+b)
    (hl : 0 ≤ y-s*b-r*(a-b)+l*(a+b) ∧ y-s*b-r*(a-b)+l*(a+b) < a+b) :
    secondOutput a b w=w+l*a+(2*r-s+l)*b := by
  let u := a+b-1-x+s*b-r*(a+b)
  let v := y-s*b-r*(a-b)+l*(a+b)
  let k := (y+2*h*a-b)/(a+b)
  have kx : x+(a+b)*k=y+2*h*a-b := by
    rw [ex]; exact Int.emod_add_mul_ediv _ _
  have eq : u+v+2*(h+r)*a-b+1 = (1+k+l)*(a+b) := by
    unfold u v
    grind
  unfold secondOutput
  rw [es,ew,(strip_eq a b h y ha hb hy ht).2,← ex,
    show h*(a+b)+(a+b-1-x)+s*b=(h+r)*(a+b)+u by unfold u; grind,
    strip_congruent a b (h+r) u v (1+k+l) ha hb hr.1 hr.2 hl.1 hl.2 eq]
  unfold v
  grind

theorem input_parity (a b w h x y j c : Int) (ha : 0<a) (hb : a<b)
    (hy : 0 ≤ y) (ht : y < a+b) (ew : w=h*(a+b)+y)
    (ex : x=(y+2*h*a-b)%(a+b)) (ec : w=c+j*b) :
    (reflectStrip a b w/b)%2=0 ↔ j%2=((x+y-c-a)/b)%2 := by
  have hg : reflectStrip a b w = (j+1)*b-1-(x+y-c-a) := by
    rw [ew,(strip_eq a b h y ha hb hy ht).2,← ex,Int.add_mul j,Int.one_mul]
    omega
  let z := x+y-c-a
  have r := quotient_pair z b (by omega)
  rw [Int.add_mul,Int.one_mul] at r
  have h : reflectStrip a b w/b = j-z/b := by
    rw [hg]
    change ((j+1)*b-1-z)/b = _
    apply Int.le_antisymm
    · apply Int.lt_add_one_iff.mp
      rw [Int.ediv_lt_iff_lt_mul (by omega : 0<b),Int.add_mul,Int.add_mul,Int.sub_mul,Int.one_mul]
      omega
    · rw [Int.le_ediv_iff_mul_le (by omega : 0<b),Int.sub_mul,Int.add_mul,Int.one_mul]
      omega
  rw [h]
  unfold z
  omega

end Kite
