import AnchorFrame

namespace Kite

def relativeT (B : Words) (P F dx dy k : Int) := 2*P+2*F+2*dx-2*dy-B.M dx+2-k

def RelativeEvent (B : Words) (P F dx dy k u v : Int) :=
  Last B.R (relativeT B P F dx dy k) u ∧ Last B.Z (B.R u+2*(dx-u)) v

def relativeDiag (B : Words) (P F dx dy k u v : Int) :=
  let t := relativeT B P F dx dy k
  let r := B.R u
  let A := r-B.R (u-1)
  let J := B.Z (v+1)-(r+2*(dx-u))
  let C := B.M (dx+1)-B.M dx
  let f := B.W (v+u-dx)-2*r-2*(dx-u)+B.M dx
  if r=t then
    if (k=0 ∧ J ≠ 2 ∧ A=2 ∧ 0 ≤ f ∧ C ≠ 2) ∨
       (k=1 ∧ J ≠ 2 ∧ A=2 ∧ f= -1) ∨
       (k=2 ∧ J=2 ∧ f=0 ∧ C=2) then eps r else 0
  else 0

theorem last_back_iff (a b t i : Int) (ha : 0<a) (hb : a<b) :
    Last (floorWord a b) t i ↔ i=backIndex a b t := by
  have e := back_last a b t ha hb
  exact ⟨fun h => last_unique _ (floor_rise a b ha hb) h e,fun h => h.symm ▸ e⟩

theorem relative_level (A : Frame) (e : Coherent A) (a b dx dy k : Int) :
    relativeT (normal A (floorWord a b)) A.P A.F dx dy k =
      threshold a b (A.m+dx) (A.n+dy) k - A.offR := by
  have := e.2.2
  dsimp only [relativeT,threshold,normal]
  omega

theorem relative_event_iff (A : Frame) (e : Coherent A) (a b dx dy k u v : Int)
    (ha : 0<a) (hb : a<b) :
    RelativeEvent (normal A (floorWord a b)) A.P A.F dx dy k u v ↔
      (A.r+u=eventR a b (A.m+dx) (A.n+dy) k ∧
       A.z+v=eventZ a b (A.m+dx) (A.n+dy) k) := by
  let N := floorWord a b
  let B := normal A N
  let t := threshold a b (A.m+dx) (A.n+dy) k
  have hr : Last B.R (relativeT B A.P A.F dx dy k) u ↔ A.r+u=backIndex a b t := by
    rw [← last_back_iff _ _ _ _ ha hb]
    have lev : relativeT B A.P A.F dx dy k=t-A.offR := relative_level A e a b dx dy k
    rw [lev]
    dsimp only [B,normal,N,Last]
    rw [← Int.add_assoc A.r]
    omega
  have hz : Last B.Z (B.R u+2*(dx-u)) v ↔
      A.z+v=backIndex a b (N (A.r+u)+2*(A.m+dx-(A.r+u))) := by
    rw [← last_back_iff _ _ _ _ ha hb]
    dsimp only [B,normal,N,Last,Frame.offZ,Frame.h]
    rw [← Int.add_assoc A.z]
    omega
  change Last B.R _ u ∧ Last B.Z _ v ↔ _
  rw [hr,hz,event_back]
  change A.r+u=eventR _ _ _ _ _ ∧ _ ↔ _
  apply and_congr_right
  intro eq
  rw [eq]
  rfl

theorem relative_diag_eq (A : Frame) (e : Coherent A) (a b dx dy k u v : Int)
    (ha : 0<a) (hb : a<b)
    (event : RelativeEvent (normal A (floorWord a b)) A.P A.F dx dy k u v) :
    relativeDiag (normal A (floorWord a b)) A.P A.F dx dy k u v =
      diagonal a b (A.m+dx) (A.n+dy) k := by
  obtain ⟨r,z⟩ := (relative_event_iff _ e _ _ _ _ _ _ _ ha hb).mp event
  rw [event_diag _ _ _ _ _ (by omega),← r,← z]
  unfold relativeDiag
  rw [relative_level _ e]
  dsimp only [diagTest,normal,Frame.offZ,Frame.offW,Frame.w,Frame.h]
  rw [Int.sub_sub_self,shifted_sign _ _ _ _ e.1,
      show A.r+(u-1)=A.r+u-1 by omega,
      show A.z+(v+1)=A.z+v+1 by omega,
      show A.m+(dx+1)=A.m+dx+1 by omega,
      show A.z-(A.m-A.r)+(v+u-dx)=A.z+v-(A.m+dx-(A.r+u)) by omega]
  grind only

end Kite
