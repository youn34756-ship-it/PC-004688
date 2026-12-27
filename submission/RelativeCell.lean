import EventCertificate

namespace Kite

structure Offsets where
  U : Int → Int
  V : Int → Int

def Certified (B : Words) (P F dx dy : Int) (o : Offsets) :=
  ∀ k, 0 ≤ k ∧ k ≤ 2 → RelativeEvent B P F dx dy k (o.U k) (o.V k)

def offsetsAt (A : Frame) (a b dx dy : Int) : Offsets :=
  ⟨fun k => eventR a b (A.m+dx) (A.n+dy) k-A.r,
   fun k => eventZ a b (A.m+dx) (A.n+dy) k-A.z⟩

def relativeValues (B : Words) (P F dx dy : Int) (o : Offsets) : Heights :=
  let u := o.U 2
  let v := o.V 2
  let d := fun k => relativeDiag B P F dx dy k (o.U k) (o.V k)
  let bottom := -(d 0+d 1)
  let top := d 2
  let diff := prefixFn B.M dx+prefixFn B.Z v-prefixFn B.R u-prefixFn B.W (v+u-dx)
  (diff,diff+2*bottom,diff+2*top,diff+2*(bottom+top))

def addBase (H : Int) (v : Heights) : Heights := (H+v.1,H+v.2.1,H+v.2.2.1,H+v.2.2.2)

theorem offsets_correct (A : Frame) (e : Coherent A) (a b dx dy : Int)
    (ha : 0<a) (hb : a<b) :
    Certified (normal A (floorWord a b)) A.P A.F dx dy (offsetsAt A a b dx dy) := by
  intro k _
  rw [relative_event_iff _ e _ _ _ _ _ _ _ ha hb]
  dsimp only [offsetsAt]
  omega

theorem cell_formula (A : Frame) (e : Coherent A) (a b dx dy : Int) (h : EvenSlope a b)
    (o : Offsets) (cert : Certified (normal A (floorWord a b)) A.P A.F dx dy o)
    (above : -1 ≤ baseline a b (A.m+dx) (A.n+dy)) :
    physicalHeights a b (A.m+dx) (A.n+dy) =
      addBase (potential (S a b) A.m A.h A.z)
        (relativeValues (normal A (floorWord a b)) A.P A.F dx dy o) := by
  have D (k : Int) (hk : 0 ≤ k ∧ k ≤ 2) :=
    relative_diag_eq A e a b dx dy k _ _ h.ha h.hab (cert k hk)
  obtain ⟨r,z⟩ := (relative_event_iff A e a b dx dy 2 _ _ h.ha h.hab).mp (cert 2 (by omega))
  have eq : A.h+dx-o.U 2=squareH a b (A.m+dx) (A.n+dy) := by
    change A.r+o.U 2=squareR a b (A.m+dx) (A.n+dy) at r
    unfold Frame.h squareH
    omega
  have g := frame_changes A e (floorWord a b) dx (o.U 2) (o.V 2)
  dsimp only at g
  rw [eq,z] at g
  change _ = sectorPhi a b (A.m+dx) (A.n+dy)-potential (S a b) A.m A.h A.z at g
  rw [physical_sectors _ _ h]
  unfold sectors
  rw [ite_eq_right (by omega)]
  dsimp only [relativeValues,addBase]
  rw [D 0 (by omega),D 1 (by omega),D 2 (by omega),g]
  simp only [Prod.mk.injEq]
  omega

theorem coordinates_formula (A : Frame) (e : Coherent A) (a b dx dy : Int)
    (ha : 0<a) (hb : a<b) (o : Offsets)
    (cert : Certified (normal A (floorWord a b)) A.P A.F dx dy o) :
    let m := A.m+dx
    let n := A.n+dy
    squareH a b m n=A.h+dx-o.U 2 ∧ squareK a b m n=A.z-A.m+o.V 2-dx ∧
      squareT a b m n=A.r+A.z+1+o.U 2+o.V 2 := by
  obtain ⟨r,z⟩ := (relative_event_iff A e a b dx dy 2 _ _ ha hb).mp (cert 2 (by omega))
  change A.r+o.U 2=squareR a b (A.m+dx) (A.n+dy) at r
  dsimp only [Frame.h,squareH,squareK,squareT]
  omega

end Kite
