import DoorSeparation

namespace Kite

/- The physical point in coordinates multiplied by b is
   (2t+1, b(2k+1)).  The four vertices below use the same scale. -/
abbrev Point := Int × Int
def physical (b : Int) (P : Point) : Point := (2*P.1+1,b*(2*P.2+1))
def north (b : Int) : Point := (0,b)
def south (b : Int) : Point := (0,-b)
def east (a : Int) : Point := (a,0)
def west (b : Int) : Point := (-b,0)
def through (X C : Point) : Point := (2*C.1-X.1,2*C.2-X.2)
def clockwise (X C Q : Point) : Prop :=
  (C.1-X.1)*(Q.2-C.2) < (C.2-X.2)*(Q.1-C.1)

def tangent (a b : Int) (X C : Point) : Prop :=
  (C = west b ∨ C = north b ∨ C = east a ∨ C = south b) ∧
  (C ≠ west b → clockwise X C (west b)) ∧
  (C ≠ north b → clockwise X C (north b)) ∧
  (C ≠ east a → clockwise X C (east a)) ∧
  (C ≠ south b → clockwise X C (south b))

def wallL (a b k : Int) := if 0 ≤ k then -(a*k) else b*k
def wallR (a b k : Int) := if 0 ≤ k then a*(k+1) else -(b*(k+1))

def center (a b : Int) (P : Point) : Point :=
  if P.1 < wallL a b P.2 then north b else
  if wallR a b P.2 ≤ P.1 then south b else
  if 0 ≤ P.2 then east a else west b

def bounce (a b : Int) (P : Point) : Point :=
  if P.1 < wallL a b P.2 then (-1-P.1,-P.2) else
  if wallR a b P.2 ≤ P.1 then (-1-P.1,-2-P.2) else
  if 0 ≤ P.2 then (a-1-P.1,-1-P.2) else (-b-1-P.1,-1-P.2)

def flip (P : Point) : Point := (P.1,-1-P.2)
def onLine (P : Point) : Prop := 0 ≤ P.1 ∧ (P.2= -1 ∨ P.2=0)

theorem bounce_formula (a b : Int) (P : Point) :
    physical b (bounce a b P) = through (physical b P) (center a b P) := by
  unfold bounce center
  split <;> first | split | skip
  all_goals try split
  all_goals simp only [physical,through,north,south,west,east,Prod.mk.injEq]
  all_goals grind

theorem section_formula (b : Int) (hb : 0 < b) (P : Point) :
    onLine P ↔ 0 < (physical b P).1 ∧ ((physical b P).2= -b ∨ (physical b P).2=b) := by
  have e : b*(2*P.2+1)= -b ↔ 2*P.2+1= -1 := by
    constructor
    · intro h
      exact Int.eq_of_mul_eq_mul_left (by omega : b ≠ 0) (by rw [h]; omega)
    · intro h; rw [h]; omega
  have f : b*(2*P.2+1)=b ↔ 2*P.2+1=1 := by
    constructor
    · intro h
      exact Int.eq_of_mul_eq_mul_left (by omega : b ≠ 0) (by rw [h]; omega)
    · intro h; rw [h]; omega
  simp only [physical,onLine,e,f]
  omega

theorem wall_bounds (a b k : Int) (ha : 0<a) (hb : a<b) :
    wallL a b k = min (-(a*k)) (b*k) ∧
    wallR a b k = max (a*(k+1)) (-(b*(k+1))) ∧
    wallL a b k ≤ 0 ∧ 0 ≤ wallR a b k := by
  have bp : 0 < b := by omega
  unfold wallL wallR
  split
  · next hk =>
      have := Int.mul_nonneg (Int.le_of_lt ha) hk
      have := Int.mul_nonneg (Int.le_of_lt bp) hk
      rw [Int.mul_add,Int.mul_add,Int.mul_one,Int.mul_one]
      omega
  · have := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (Int.le_of_lt ha)
    have := Int.mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) (Int.le_of_lt bp)
    rw [Int.mul_add,Int.mul_add,Int.mul_one,Int.mul_one]
    omega

theorem flip_flip (P : Point) : flip (flip P) = P := by
  cases P
  simp only [flip,Prod.mk.injEq]
  grind

theorem flip_line (P : Point) : onLine (flip P) ↔ onLine P := by
  simp only [flip,onLine]; omega

theorem reverse_step (a b : Int) (ha : 0<a) (hab : a<b) (P : Point) :
    bounce a b (flip (bounce a b P)) = flip P := by
  have g := wall_bounds a b P.2 ha hab
  have h := wall_bounds a b (P.2-1) ha hab
  have j := wall_bounds a b (P.2+1) ha hab
  unfold bounce flip
  split
  · dsimp only
    rw [show -1- -P.2=P.2-1 by omega]
    rw [show P.2-1+1=P.2 by omega] at h
    rw [ite_eq_right (by omega),ite_eq_left (by omega)]
    simp only [Prod.mk.injEq]; omega
  · split
    · dsimp only
      rw [show -1-(-2-P.2)=P.2+1 by omega]
      rw [ite_eq_left (by omega)]
      simp only [Prod.mk.injEq]; omega
    · split <;> dsimp only <;> rw [show -1-(-1-P.2)=P.2 by omega]
      all_goals
        simp only [wallL,wallR,Int.mul_add,Int.mul_one] at *
        grind only

end Kite
