import Filling

namespace Kite

noncomputable def winding (a b : Int) (v : Nat → Vertex) :=
  fieldView (loopFlux v) (integrate (loopFlux v) a b)

theorem winding_grad {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v) :
    gradient (winding a b v)=loopFlux v := by
  have partL := loop_part h g
  have low : below a b (loopFlux v) := fun m n z i j =>
    partL.zero m n i j (flux_zero _ _ _ _ h z _ _)
  have sh : short (loopFlux v) := by
    intro m n i j k
    exact flux_short _ _ h m n i j (fun e => k (partL.zero m n i j e))
  exact reconstruct _ _ a b h.ha h.hab (loop_skew v) (loop_balance h g) low sh
    (grounded_integrate _ _ _) (integral_integrate _ _ _ low)

theorem winding_origin {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v) :
    winding a b v root=1 ∧ winding a b v baseOut=0 := by
  have l := loop_at h g 0 0 1 (0) ⟨0,g.1⟩
  have r := loop_at h g 0 0 1 (-1) ⟨0,g.1⟩
  have n := loop_at h g 0 0 1 1 ⟨0,g.1⟩
  have ez : baseline a b 0 (-1)<0 := by simp [baseline]
  have hz := col_step _ _ h 0 0
  have low : below a b (loopFlux v) := fun m n z i j =>
    (loop_part h g).zero _ _ _ _ (flux_zero _ _ _ _ h z _ _)
  have hw := integral_integrate _ _ _ low 0 0
  have u := view_eq a b h root
  change (physicalHeights a b 0 0).1=2*col a b 0 0 at u
  rw [origin_ray _ _ h] at u
  have e := travel_edge h g 0
  rw [g.1,show 0+1=1 by rfl,orbit_one h g] at e
  change loopFlux v 0 0 1 1=1 at e
  rw [show (0:Int)-1= -1 by rfl,col_zero _ _ _ _ ez] at hz
  rw [show (0:Int)-1= -1 by rfl,grounded_integrate _ _ _ _ _ ez] at hw
  simp only [root,baseOut,winding,fieldView];omega

theorem winding_part {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v) :
    part (gradient (winding a b v)) (gradient (mark (filled a b))) := by
  rw [winding_grad h g]
  exact loop_inside h g ((fill_part a b).trans (pos_part a b h)) (fill_start a b h)

theorem winding_pos {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    {x : Triangle} (p : positivePath a b x) : winding a b v x=1 := by
  induction p with
  | start => exact (winding_origin h g).1
  | @step x y reach e pos ih =>
    have eq : mark (filled a b) x=mark (filled a b) y := by
      unfold mark
      rw [unit_yes (pos_filled reach),unit_yes (pos_filled (.step reach e pos))]
    exact ((winding_part h g).flat e eq).symm.trans ih

theorem winding_out {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    {x : Triangle} (p : outside a b x) : winding a b v x=0 := by
  induction p with
  | start => exact (winding_origin h g).2
  | @step x y reach e pos ih =>
    have eq : mark (filled a b) x=mark (filled a b) y := by
      have r : outside a b y := .step reach e pos
      unfold mark
      rw [unit_no (show ¬filled a b x from fun u => u reach),
        unit_no (show ¬filled a b y from fun u => u r)]
    exact ((winding_part h g).flat e eq).symm.trans ih

theorem fill_gradient {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v) :
    gradient (mark (filled a b))=loopFlux v := by
  rw [←winding_grad h g]
  funext m n i j
  by_cases k : gradient (mark (filled a b)) m n i j=0
  · exact k.trans ((winding_part h g).zero _ _ _ _ k).symm
  obtain ⟨x,y,e,_,_,d⟩ := incident _ _ _ _ (grad_short _ _ _ _ _ k)
  rw [d] at k
  rw [d,d]
  rcases mark_cross (P:=filled a b) (x:=x) (y:=y) (by omega) with ⟨u,w⟩|⟨u,w⟩
  · obtain ⟨p,q⟩ := cut_fill e u w
    unfold mark;rw [unit_yes u,unit_no w,winding_pos h g p,winding_out h g q]
  · obtain ⟨p,q⟩ := cut_fill (touch_symm e) u w
    unfold mark;rw [unit_yes u,unit_no w,winding_pos h g p,winding_out h g q]

end Kite
