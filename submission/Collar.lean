import WallLemma

namespace Kite

inductive Side where
  | left | bottom | top | right
  deriving DecidableEq, Repr

def Side.value (s : Side) (v : Heights) := match s with
  | .left => v.1
  | .bottom => v.2.1
  | .top => v.2.2.1
  | .right => v.2.2.2

def Side.opposite (s : Side) : Side := match s with
  | .left => .right
  | .bottom => .top
  | .top => .bottom
  | .right => .left

structure Triangle where
  m : Int
  n : Int
  side : Side
  deriving DecidableEq, Repr

def root : Triangle := ⟨0,0,.left⟩

inductive Touch : Triangle → Triangle → Prop
  | inner (m n s t) : s≠t → Side.opposite s≠t → Touch ⟨m,n,s⟩ ⟨m,n,t⟩
  | east (m n : Int) : Touch ⟨m-1,n,.right⟩ ⟨m,n,.left⟩
  | west (m n : Int) : Touch ⟨m,n,.left⟩ ⟨m-1,n,.right⟩
  | north (m n : Int) : Touch ⟨m,n,.top⟩ ⟨m,n+1,.bottom⟩
  | south (m n : Int) : Touch ⟨m,n+1,.bottom⟩ ⟨m,n,.top⟩

noncomputable def rayHeight (a b : Int) (t : Triangle) :=
  t.side.value (physicalHeights a b t.m t.n)

def insideBox (a b D : Int) (t : Triangle) := Admissible a b D t.m t.n

def positivePath (a b : Int) (t : Triangle) :=
  Path Touch (fun c => rayHeight a b c>0) root t

theorem root_lit (a b : Int) (h : EvenSlope a b) : positivePath a b root := by
  apply Path.start
  change (physicalHeights a b 0 0).1>0
  rw [origin_ray _ _ h]
  omega

theorem root_box {a b p q s : Int} (adj : Adjacent a b p q s) :
    insideBox a b (mirrorIndex b q s) root := by
  obtain ⟨lo,hi,_⟩ := mirror_witness adj
  exact (origin_cell _ _ _ adj.ha adj.hab lo hi).1

theorem wall {a b p q s : Int} (adj : Adjacent a b p q s) (x y : Triangle)
    (hx : insideBox a b (mirrorIndex b q s) x) (lx : rayHeight a b x>0)
    (e : Touch x y) (ly : rayHeight a b y>0) :
    insideBox a b (mirrorIndex b q s) y := by
  cases e with
  | inner => exact hx
  | east m n => exact (horizontal_wall adj m n lx ly).mp hx
  | west m n => exact (horizontal_wall adj m n ly lx).mpr hx
  | north m n => exact (vertical_wall adj m n lx ly).mp hx
  | south m n => exact (vertical_wall adj m n ly lx).mpr hx

theorem confinement {a b p q s : Int} (adj : Adjacent a b p q s) (t : Triangle)
    (reach : positivePath a b t) :
    insideBox a b (mirrorIndex b q s) t ∧ rayHeight a b t>0 := by
  have g := transfer Touch (rayHeight a b) (rayHeight a b) _ root (root_box adj)
    (wall adj) (fun _ _ _ => Int.le_refl _) t reach
  exact ⟨g.1,g.2.1⟩

theorem confined_bounds {a b p q s : Int} (adj : Adjacent a b p q s) (t : Triangle)
    (reach : positivePath a b t) :
    -2*b < t.m ∧ t.m < 2*b ∧ -1 ≤ baseline a b t.m t.n ∧ baseline a b t.m t.n < 2*b := by
  have box := (confinement adj t reach).1
  obtain ⟨lo,hi,_⟩ := mirror_witness adj
  obtain ⟨x,y,z,_⟩ := box_limits _ _ _ _ _ adj.ha adj.hab lo hi box
  exact ⟨x,y,box.above,z⟩

theorem dominance_at (s : Side) (x y : Heights) (h : dominates x y=true)
    (pos : 0<s.value x) : s.value x ≤ s.value y := by
  simp only [dominates,safe,Bool.and_eq_true,decide_eq_true_eq] at h
  cases s <;> simp only [Side.value] at pos ⊢ <;> omega

end Kite
