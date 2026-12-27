import OrbitField

namespace Kite

def outside (a b : Int) (t : Triangle) :=
  Path Touch (fun x => ¬positivePath a b x) baseOut t

def filled (a b : Int) (t : Triangle) := ¬outside a b t

theorem excluded {a b : Int} {x : Triangle} (e : outside a b x) :
    ¬positivePath a b x := by
  cases e with
  | start g => exact g
  | step _ _ g => exact g

theorem pos_filled {a b : Int} {x : Triangle} (e : positivePath a b x) : filled a b x :=
  fun q => excluded q e

theorem cut_fill {a b : Int} {x y : Triangle} (e : Touch x y)
    (u : filled a b x) (v : ¬filled a b y) :
    positivePath a b x ∧ outside a b y := by
  have w := Classical.byContradiction v
  refine ⟨Classical.byContradiction (fun h => u (.step w (touch_symm e) h)),w⟩

theorem fill_part (a b : Int) :
    part (gradient (mark (filled a b))) (gradient (mark (positivePath a b))) := by
  intro m n i j ne
  obtain ⟨x,y,e,_,_,g⟩ := incident m n i j (grad_short _ _ _ _ _ ne)
  rw [g] at ne
  rw [g,g]
  rcases mark_cross (P:=filled a b) (x:=x) (y:=y) (by omega) with ⟨u,v⟩|⟨u,v⟩
  · obtain ⟨p,q⟩ := cut_fill e u v
    unfold mark;rw [unit_yes u,unit_no v,unit_yes p,unit_no (excluded q)]
  · obtain ⟨p,q⟩ := cut_fill (touch_symm e) u v
    unfold mark;rw [unit_yes u,unit_no v,unit_yes p,unit_no (excluded q)]

theorem fill_start (a b : Int) (h : EvenSlope a b) :
    mark (filled a b) root-mark (filled a b) baseOut=1 := by
  have e : outside a b baseOut := .start (base_outside a b h)
  unfold mark
  rw [unit_yes (pos_filled (root_lit _ _ h)),unit_no (show ¬filled a b baseOut from fun q => q e)]
  rfl

theorem fill_monotone {a b p q s : Int} (adj : Adjacent a b p q s) (x : Triangle)
    (h : filled a b x) : filled p q x := by
  have comp : outside p q x → outside a b x := by
    intro v
    clear h
    induction v with
    | start => exact .start (base_outside a b (slopes adj).1)
    | step _ e u ih => exact .step ih e (fun l => u (positive_paths adj _ l).1)
  exact fun v => h (comp v)

theorem loop_inside {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex} (g : Orbit a b v)
    {V : Values} (f : part (gradient V) (flux a b)) (start : V root-V baseOut=1) :
    part (loopFlux v) (gradient V) := by
  intro m n i j ne
  have t := propagate h g f start
  have l := loop_skew v
  have u := grad_skew _ (coherent_of_flux h f)
  by_cases pos : Travels v (m,n) (m+i,n+j)
  · obtain ⟨k,x,y⟩ := pos
    have e := t k
    have w := travel_edge h g k
    rw [x,y] at e w
    dsimp only [traceEdge] at e w
    rw [show m+i-m=i by omega,show n+j-n=j by omega] at e w
    omega
  by_cases back : Travels v (m+i,n+j) (m,n)
  · obtain ⟨k,x,y⟩ := back
    have e := t k
    have w := travel_edge h g k
    rw [x,y] at e w
    dsimp only [traceEdge] at e w
    rw [show m-(m+i)= -i by omega,show n-(n+j)= -j by omega] at e w
    rw [u] at e
    rw [l] at w
    omega
  rw [loopFlux,unit_no pos,unit_no back] at ne
  omega

end Kite
