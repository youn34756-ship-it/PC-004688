import Tangency

namespace Kite

theorem oriented_factor (X C Q : Point) (d x : Int) (hd : 0 < d)
    (h : (C.1-X.1)*(Q.2-C.2)-(C.2-X.2)*(Q.1-C.1)=d*x) :
    clockwise X C Q ↔ x < 0 := by
  have r : d*x < 0 ↔ x < 0 := by
    constructor
    · intro he
      by_cases hg : 0 ≤ x
      · have := Int.mul_nonneg (Int.le_of_lt hd) hg
        omega
      omega
    · intro he
      have := Int.mul_lt_mul_of_pos_left he hd
      omega
  unfold clockwise
  omega

theorem support_vertex (a b t k : Int) (ha : 0<a) (hab : a<b) (C : Point) :
    tangent a b (physical b (t,k)) C ↔ C=center a b (t,k) := by
  have bp : 0 < b := by omega
  have hp := Int.mul_pos bp (show 0 < a+b by omega)
  have bound := wall_bounds a b k ha hab
  have v01 : clockwise (physical b (t,k)) (west b) (north b) ↔ -(2*t+1)+2*b*k < 0 := by
    apply oriented_factor _ _ _ b _ (by omega)
    simp only [physical,west,north]
    grind
  have v02 : clockwise (physical b (t,k)) (west b) (east a) ↔ 2*k+1 < 0 := by
    apply oriented_factor _ _ _ (b*(a+b)) _ (by omega)
    simp only [physical,west,east]
    grind
  have v03 : clockwise (physical b (t,k)) (west b) (south b) ↔ 2*t+1+2*b*(k+1) < 0 := by
    apply oriented_factor _ _ _ b _ (by omega)
    simp only [physical,west,south]
    grind
  have v10 : clockwise (physical b (t,k)) (north b) (west b) ↔ 2*t+1-2*b*k < 0 := by
    apply oriented_factor _ _ _ b _ (by omega)
    simp only [physical,north,west]
    grind
  have v12 : clockwise (physical b (t,k)) (north b) (east a) ↔ 2*t+1+2*a*k < 0 := by
    apply oriented_factor _ _ _ b _ (by omega)
    simp only [physical,north,east]
    grind
  have v13 : clockwise (physical b (t,k)) (north b) (south b) ↔ 2*t+1 < 0 := by
    apply oriented_factor _ _ _ (2*b) _ (by omega)
    simp only [physical,north,south]
    grind
  have v20 : clockwise (physical b (t,k)) (east a) (west b) ↔ - (2*k+1) < 0 := by
    apply oriented_factor _ _ _ (b*(a+b)) _ (by omega)
    simp only [physical,east,west]
    grind
  have v21 : clockwise (physical b (t,k)) (east a) (north b) ↔ -(2*t+1)-2*a*k < 0 := by
    apply oriented_factor _ _ _ b _ (by omega)
    simp only [physical,east,north]
    grind
  have v23 : clockwise (physical b (t,k)) (east a) (south b) ↔ 2*t+1-2*a*(k+1) < 0 := by
    apply oriented_factor _ _ _ b _ (by omega)
    simp only [physical,east,south]
    grind
  have v30 : clockwise (physical b (t,k)) (south b) (west b) ↔ -(2*t+1)-2*b*(k+1) < 0 := by
    apply oriented_factor _ _ _ b _ (by omega)
    simp only [physical,south,west]
    grind
  have v31 : clockwise (physical b (t,k)) (south b) (north b) ↔ -(2*t+1) < 0 := by
    apply oriented_factor _ _ _ (2*b) _ (by omega)
    simp only [physical,south,north]
    grind
  have v32 : clockwise (physical b (t,k)) (south b) (east a) ↔ -(2*t+1)+2*a*(k+1) < 0 := by
    apply oriented_factor _ _ _ b _ (by omega)
    simp only [physical,south,east]
    grind
  have choices : C=west b ∨ C=north b ∨ C=east a ∨ C=south b ∨
      (C≠west b ∧ C≠north b ∧ C≠east a ∧ C≠south b) := by grind only
  rcases choices with e|e|e|e|e
  all_goals try subst C
  all_goals
    simp_all only [tangent,center]
    simp only [west,north,east,south,ne_eq,Prod.mk.injEq,Int.mul_assoc] at *
    by_cases hk : 0 ≤ k
    · simp only [wallL,wallR,hk,ite_true] at bound ⊢
      grind
    · simp only [wallL,wallR,hk,ite_false] at bound ⊢
      grind

end Kite
