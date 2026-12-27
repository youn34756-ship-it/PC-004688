import RayCount

namespace Kite

def leftPatch (m n : Int) : Set RealPoint := {p |
  0<p.1-m ∧ p.2-n<1 ∧ p.1-m<p.2-n ∧ p.1-m+(p.2-n)<1}

theorem open_patch (m n : Int) : IsOpen (leftPatch m n) := by
  have u : Continuous (fun p : RealPoint => p.1-(m:ℝ)) := continuous_fst.sub continuous_const
  have w : Continuous (fun p : RealPoint => p.2-(n:ℝ)) := continuous_snd.sub continuous_const
  exact (isOpen_lt continuous_const u).inter ((isOpen_lt w continuous_const).inter
    ((isOpen_lt u w).inter (isOpen_lt (u.add w) continuous_const)))

theorem in_patch {m n : Int} {p : RealPoint} (e : p∈leftPatch m n) :
    InCut (p.1-m) (p.2-n) ∧ sideOf (p.1-m) (p.2-n)=.left := by
  obtain ⟨r,t,u,w⟩ := e
  exact ⟨⟨r,u.trans t,r.trans u,t,u.ne,w.ne⟩,by simp [sideOf,not_lt.mpr u.le,not_lt.mpr w.le]⟩

theorem strict_regions {a b p q s : Int} (adj : Adjacent a b p q s)
    {v w : Nat → Vertex} (g : Orbit a b v) (f : Orbit p q w)
    {j k : Nat} (l : SimpleLoop v j) (r : SimpleLoop w k) :
    closedRegion v j ⊂ closedRegion w k := by
  obtain ⟨h,h'⟩ := slopes adj
  obtain ⟨allT,B,C⟩ := strict_winding adj g f
  have sub : closedRegion v j ⊆ closedRegion w k := by
    apply closure_mono
    rintro x ⟨⟨m,n,t⟩,e⟩
    refine ⟨⟨m,n,t⟩,?_⟩
    rw [ray_count h g l t] at e
    rw [ray_count h' f r t]
    exact allT _ e
  let y := doorY a b
  let z : RealPoint := ((a:ℝ)+1/4,(y:ℝ)+1/2)
  have hz : z∈leftPatch a y := by
    simp only [leftPatch,Set.mem_ofPred_eq,z]
    constructor
    · linarith
    exact ⟨by linarith,by linarith,by linarith⟩
  apply (Set.ssubset_iff_of_subset sub).mpr
  refine ⟨z,subset_closure ?_,?_⟩
  · have ⟨t,u⟩ := in_patch hz
    refine ⟨⟨a,y,t⟩,?_⟩
    rw [ray_count h' f r t,u]
    change winding p q w (witnessCell a b)≠0
    rw [C];decide
  intro hz'
  obtain ⟨x,hx,_,e⟩ := mem_closure_iff.mp hz' _ (open_patch a y) hz
  have ⟨t,u⟩ := in_patch hx
  rw [ray_count h g l t,u] at e
  exact e B

end Kite
