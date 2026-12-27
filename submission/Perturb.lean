import Embedded

namespace Kite

noncomputable def halfRay (p : RealPoint) : Test := fun x y =>
  if (x.1:ℝ)≤p.1 ∧ p.1<(y.1:ℝ) ∧ (x.2:ℝ)+(p.1-x.1)*((y.2:ℝ)-x.2)<p.2 then 1 else 0

def polygonRegion (v : Nat → Vertex) (j : Nat) : Set RealPoint :=
  closure {p | net v (halfRay p) j ≠ 0}

noncomputable def shiftPoint (p : RealPoint) (t : ℝ) : RealPoint := (p.1+t,p.2-2*t)

def Soon (P : ℝ → Prop) := ∃ δ : ℝ, 0<δ ∧ ∀ t : ℝ, 0<t → t<δ → P t

theorem Soon.combine {P Q : ℝ → Prop} (p : Soon P) (q : Soon Q) : Soon (fun t => P t ∧ Q t) := by
  obtain ⟨a,u,f⟩ := p
  obtain ⟨b,w,g⟩ := q
  exact ⟨min a b,lt_min u w,fun t r z => ⟨f t r (lt_of_lt_of_le z (min_le_left _ _)),
    g t r (lt_of_lt_of_le z (min_le_right _ _))⟩⟩

theorem Soon.change {P Q : ℝ → Prop} (p : Soon P) (g : ∀ t : ℝ, 0<t → P t → Q t) : Soon Q := by
  obtain ⟨a,u,f⟩ := p
  exact ⟨a,u,fun t r z => g t r (f t r z)⟩

theorem perturb_right (x y : ℝ) : Soon (fun t => (x<y+t ↔ x≤y) ∧ (y+t<x ↔ y<x)) := by
  by_cases u : x≤y
  · exact ⟨1,by norm_num,fun t r _ => ⟨iff_of_true (by linarith) u,iff_of_false
      (by linarith) (by linarith)⟩⟩
  exact ⟨x-y,by linarith,fun t _ z => ⟨iff_of_false (by linarith) u,iff_of_true
      (by linarith) (by linarith)⟩⟩

theorem move_down (x y d : ℝ) (hd : -1≤d ∧ d≤1) :
    Soon (fun t => (x+t*d<y-2*t ↔ x<y)) := by
  by_cases u : x<y
  · refine ⟨(y-x)/3,by linarith,fun t r z => iff_of_true ?_ u⟩
    have := mul_le_mul_of_nonneg_left hd.2 r.le
    linarith
  refine ⟨1,by norm_num,fun t r _ => iff_of_false ?_ u⟩
  have := mul_le_mul_of_nonneg_left hd.1 r.le
  linarith

theorem avoid_level (x y : ℝ) : Soon (fun t => x+t≠y-2*t ∧ x+t+(y-2*t)≠1) := by
  apply ((move_down x y 1 (by norm_num)).combine
    (move_down 1 (x+y) (-1) (by norm_num))).change
  rintro t r ⟨u,w⟩
  constructor
  · intro eq;have : x<y := by linarith
    have := u.mpr this;linarith
  · intro eq;have : 1<x+y := by linarith
    have := w.mpr this;linarith

theorem generic_shift (p : RealPoint) : Soon (fun t => generic (shiftPoint p t)) := by
  let m := ⌊p.1⌋
  let n := ⌈p.2⌉-1
  have a : (m:ℝ)≤p.1 := Int.floor_le _
  have b : p.1<(m:ℝ)+1 := Int.lt_floor_add_one _
  have c : (n:ℝ)<p.2 := by
    unfold n;push_cast;have := Int.ceil_lt_add_one p.2;linarith
  have d : p.2≤(n:ℝ)+1 := by
    unfold n;push_cast;have := Int.le_ceil p.2;linarith
  apply (((perturb_right (m+1) p.1).combine (move_down n p.2 0 (by norm_num))).combine
    (avoid_level (p.1-m) (p.2-n))).change
  rintro t r ⟨⟨⟨_,u⟩,w⟩,v,k⟩
  have := u.mpr b
  have := w.mpr c
  refine ⟨m,n,?_⟩
  simp only [InCut,shiftPoint]
  exact ⟨by linarith,by linarith,by linarith,by linarith,
    fun e => v (by linarith),fun e => k (by linarith)⟩

end Kite
