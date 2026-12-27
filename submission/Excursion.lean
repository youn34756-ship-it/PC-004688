import Orientation

namespace Kite

/- Trip takes an odd number of reflections. Arm takes an even number
   and excludes the section also at its last point, unless empty. -/
inductive Trip (a b : Int) : Point → Point → Prop
  | single (x y) : bounce a b x = y → Trip a b x y
  | more (x y z w) : bounce a b x = y → bounce a b y = z →
      ¬ onLine y → ¬ onLine z → Trip a b z w → Trip a b x w

inductive Arm (a b : Int) (x : Point) : Point → Prop
  | start : Arm a b x x
  | extend (y z w) : Arm a b x y → bounce a b y = z → bounce a b z = w →
      ¬ onLine z → ¬ onLine w → Arm a b x w

theorem back_edge {a b : Int} (ha : 0 < a) (hb : a < b) {x y : Point}
    (h : bounce a b x=y) : bounce a b (flip y)=flip x := by
  rw [← h,reverse_step a b ha hb]

theorem trip_append {a b : Int} {x y z w : Point} (p : Trip a b x y)
    (e : bounce a b y=z) (f : bounce a b z=w) (g : ¬ onLine y) (h : ¬ onLine z) :
    Trip a b x w := by
  induction p with
  | single i j u => exact .more _ _ _ _ u e g h (.single _ _ f)
  | more i j k l u v r s _ ih => exact .more i j k w u v r s (ih e g)

theorem trip_reverse {a b : Int} (ha : 0 < a) (hb : a < b) {x y : Point}
    (p : Trip a b x y) : Trip a b (flip y) (flip x) := by
  induction p with
  | single i j u => exact .single _ _ (back_edge ha hb u)
  | more i j k l u v r s _ ih =>
    exact trip_append ih (back_edge ha hb v) (back_edge ha hb u)
      (fun g => s ((flip_line _).mp g)) (fun g => r ((flip_line _).mp g))

theorem arm_trip {a b : Int} {x y z : Point} (p : Arm a b x y)
    (t : Trip a b y z) : Trip a b x z := by
  induction p with
  | start => exact t
  | extend i j k _ u v g h ih => exact ih (.more _ _ _ _ u v g h t)

theorem join_arms {a b : Int} (ha : 0 < a) (hb : a < b) {x y u v : Point}
    (p : Arm a b x u) (q : Arm a b y v) (mid : Trip a b u (flip v)) :
    Trip a b x (flip y) := by
  have r := trip_reverse ha hb mid
  rw [flip_flip] at r
  have s := trip_reverse ha hb (arm_trip q r)
  rw [flip_flip] at s
  exact arm_trip p s

theorem overlap {a b : Int} (ha : 0 < a) (hb : a < b) {x y u v : Point}
    (p : Arm a b x u) (q : Arm a b y v) (hy : onLine y) (hv : ¬ onLine v)
    (mid : bounce a b (flip v)=u) : Trip a b x (flip y) := by
  cases q with
  | start => exact (hv hy).elim
  | extend i j k r e f _ _ =>
    have g := back_edge ha hb f
    rw [mid] at g
    rw [g] at p
    exact join_arms ha hb p r (.single _ _ (back_edge ha hb e))

def iterate (a b : Int) (x : Point) : Nat → Point
  | 0 => x
  | n+1 => iterate a b (bounce a b x) n

theorem trip_count {a b : Int} {x y : Point} (p : Trip a b x y) :
    ∃ n : Nat, iterate a b x (2*n+1)=y ∧
      ∀ j : Nat, 0 < j → j < 2*n+1 → ¬ onLine (iterate a b x j) := by
  induction p with
  | single i j u => exact ⟨0,u,by intros; omega⟩
  | more i j k l u v r s _ ih =>
    obtain ⟨n,e,f⟩ := ih
    refine ⟨n+1,?_,?_⟩
    · rw [show 2*(n+1)+1=2*n+1+1+1 by omega,iterate,u,iterate,v,e]
    · intro t lo hi
      cases t with
      | zero => omega
      | succ t =>
        rw [iterate,u]
        cases t with
        | zero => exact r
        | succ t =>
          rw [iterate,v]
          cases t with
          | zero => exact s
          | succ t => exact f _ (by omega) (by omega)

end Kite
