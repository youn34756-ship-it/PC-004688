import PositiveInclusion

namespace Kite

abbrev Vertex := Int × Int

def Link (a b : Int) (x y : Vertex) :=
  arrow a b x.1 x.2 (y.1-x.1) (y.2-x.2)

def Orbit (a b : Int) (v : Nat → Vertex) :=
  v 0=(0,0) ∧ ∀ j, Link a b (v j) (v (j+1))

theorem orbit_exists (a b : Int) (h : EvenSlope a b) : ∃ v, Orbit a b v := by
  let X := {u : Vertex // onLine (projection a b u.1 u.2)}
  let x : X := ⟨(0,0),(origin_arrows a b h).1.1⟩
  have next (u : X) : ∃ v : X, Link a b u.val v.val := by
    obtain ⟨l,d,_,_,g⟩ := arrow_short a b h _ _ u.property
    have k := (g l d).mpr ⟨rfl,rfl⟩
    refine ⟨⟨(u.val.1+l,u.val.2+d),arrow_target _ _ _ _ _ _ h.ha h.hab k⟩,?_⟩
    unfold Link;dsimp only
    rw [show u.val.1+l-u.val.1=l by omega,show u.val.2+d-u.val.2=d by omega];exact k
  let seq : Nat → X := Nat.rec x (fun _ u => Classical.choose (next u))
  exact ⟨fun i => (seq i).val,rfl,fun i => Classical.choose_spec (next (seq i))⟩

theorem orbit_cancel {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex}
    (g : Orbit a b v) (i j : Nat) (e : v (i+1)=v (j+1)) : v i=v j := by
  have k := arrow_injective a b h _ _ _ _ _ _ _ _ (g.2 i) (g.2 j)
    (by rw [e];omega) (by rw [e];omega)
  exact Prod.ext k.1 k.2

theorem finite_repeat {α : Type} [DecidableEq α] (xs : List α) (v : Nat → α)
    (all : ∀ i, v i ∈ xs) : ∃ i j, i<j ∧ v i=v j := by
  induction xs generalizing v with
  | nil => have := all 0;simp at this
  | cons x xs ih =>
    by_cases c : ∃ i j, i<j ∧ v i=v j
    · exact c
    have inj (i j : Nat) (e : v i=v j) : i=j := by
      by_cases p : i<j
      · exact (c ⟨i,j,p,e⟩).elim
      by_cases q : j<i
      · exact (c ⟨j,i,q,e.symm⟩).elim
      omega
    by_cases k : ∃ i, v i=x
    · obtain ⟨l,hl⟩ := k
      obtain ⟨i,j,lt,h⟩ := ih (fun i => v (i+l+1)) (by
        intro i
        rcases List.mem_cons.mp (all (i+l+1)) with e|e
        · have := inj _ _ (e.trans hl.symm);omega
        exact e)
      exact ⟨_,_,by omega,h⟩
    exact ih v (fun i => (List.mem_cons.mp (all i)).resolve_left (fun e => k ⟨i,e⟩))

def vertexBox (a b : Int) : List Vertex :=
  (List.range (4*b).toNat).flatMap fun (k : Nat) =>
    let m := (k:Int)-2*b
    (List.range (2*b+1).toNat).flatMap fun (j : Nat) =>
      let n := (j:Int)-1-m*a/b
      [(m,n),(m+1,n),(m,n+1),(m+1,n+1)]

def cornerOf (x : Vertex) (t : Triangle) :=
  (x.1=t.m ∨ x.1=t.m+1) ∧ (x.2=t.n ∨ x.2=t.n+1)

theorem near_finite {a b p q s : Int} (adj : Adjacent a b p q s)
    (x : Vertex) (hx : ∃ t, positivePath a b t ∧ cornerOf x t) : x ∈ vertexBox a b := by
  obtain ⟨t,h,k⟩ := hx
  obtain ⟨l,r,g,u⟩ := confined_bounds adj t h
  unfold vertexBox
  refine List.mem_flatMap.mpr ⟨(t.m+2*b).toNat,List.mem_range.mpr (by omega),?_⟩
  dsimp only
  rw [show ((t.m+2*b).toNat:Int)-2*b=t.m by omega]
  refine List.mem_flatMap.mpr ⟨(baseline a b t.m t.n+1).toNat,List.mem_range.mpr (by omega),?_⟩
  rw [show ((baseline a b t.m t.n+1).toNat:Int)-1-t.m*a/b=t.n by unfold baseline at *;omega]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases k with ⟨l|l,r|r⟩
  · exact .inl (Prod.ext l r)
  · exact .inr (.inr (.inl (Prod.ext l r)))
  · exact .inr (.inl (Prod.ext l r))
  · exact .inr (.inr (.inr (Prod.ext l r)))

theorem orbit_closes_of_corners {a b p q s : Int} (adj : Adjacent a b p q s)
    {v : Nat → Vertex} (g : Orbit a b v)
    (nearby : ∀ i, ∃ t, positivePath a b t ∧ cornerOf (v i) t) :
    ∃ j, 0<j ∧ v j=(0,0) := by
  obtain ⟨i,j,l,e⟩ := finite_repeat (vertexBox a b) v (fun k => near_finite adj _ (nearby k))
  induction i generalizing j with
  | zero => exact ⟨j,l,e.symm.trans g.1⟩
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => exact ih (j:=j) (by omega) (orbit_cancel (slopes adj).1 g i j e)


theorem orbit_no_retrace {a b : Int} (h : EvenSlope a b) {v : Nat → Vertex}
    (g : Orbit a b v) (i : Nat) : v (i+1)≠v i ∧ v (i+2)≠v i := by
  induction i with
  | zero =>
    obtain ⟨e,d⟩ := origin_arrows a b h
    have a0 := g.2 0
    have a1 := g.2 1
    unfold Link at a0 a1
    rw [g.1] at a0
    simp at a0 a1
    obtain ⟨_,_,_,_,u⟩ := arrow_short a b h 0 0 e.1
    have := (u _ _).mp a0
    have := (u _ _).mp e
    constructor
    · intro k
      have := congrArg Prod.fst (k.trans g.1)
      simp at this;omega
    · intro k
      have z := k.trans g.1
      rw [z] at a1
      simp at a1
      have := arrow_injective a b h _ _ _ _ _ _ _ _ a1 d (by omega) (by omega)
      omega
  | succ i ih =>
    exact ⟨fun e => ih.1 (orbit_cancel h g _ _ e),fun e => ih.2 (orbit_cancel h g _ _ e)⟩

theorem orbit_simple_of_corners {a b p q s : Int} (adj : Adjacent a b p q s)
    {v : Nat → Vertex} (g : Orbit a b v)
    (nearby : ∀ i, ∃ t, positivePath a b t ∧ cornerOf (v i) t) :
    ∃ j, 3≤j ∧ v j=(0,0) ∧ ∀ i k, i<k → k<j → v i≠v k := by
  have choose (n : Nat) (w : ∃ j, 0<j ∧ j≤n ∧ v j=(0,0)) :
      ∃ j, 0<j ∧ v j=(0,0) ∧ ∀ k, 0<k → k<j → v k≠(0,0) := by
    induction n with
    | zero => obtain ⟨_,_,_,_⟩ := w;omega
    | succ n ih =>
      by_cases c : ∃ j, 0<j ∧ j≤n ∧ v j=(0,0)
      · exact ih c
      obtain ⟨j,h,l,e⟩ := w
      exact ⟨j,h,e,fun k p q f => c ⟨k,p,by omega,f⟩⟩
  obtain ⟨n,u,e⟩ := orbit_closes_of_corners adj g nearby
  obtain ⟨j,h,w,mini⟩ := choose n ⟨n,u,by omega,e⟩
  have l : 3≤j := by
    have f := orbit_no_retrace (slopes adj).1 g 0
    have h1 := w.trans g.1.symm
    by_cases j1 : j=1
    · subst j;exact (f.1 h1).elim
    by_cases j2 : j=2
    · subst j;exact (f.2 h1).elim
    omega
  refine ⟨j,l,w,?_⟩
  intro i k lt hi eq
  induction i generalizing k with
  | zero => exact mini k lt hi (eq.symm.trans g.1)
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k => exact ih k (by omega) (by omega) (orbit_cancel (slopes adj).1 g i k eq)

end Kite
