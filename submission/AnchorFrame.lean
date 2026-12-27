import TailReduction

namespace Kite

/- The four labels remain distinct even if their anchor indices coincide. -/
structure Frame where
  m : Int
  n : Int
  r : Int
  z : Int
  P : Int
  F : Int
  offM : Int
  offR : Int

def Frame.h (A : Frame) := A.m-A.r
def Frame.w (A : Frame) := A.z-A.h
def Frame.offZ (A : Frame) := A.offR+2*A.h
def Frame.offW (A : Frame) := 2*A.offR+2*A.h-A.offM

def Coherent (A : Frame) :=
  A.offR%2=0 ∧ A.offM%2=0 ∧
  2*A.m-2*A.n-2=A.offM+A.offR+2*A.P+2*A.F

def frameAt (a b m n : Int) : Frame :=
  let r := squareR a b m n
  let N := floorWord a b
  let P := N r%2
  let F := threshold a b m n 2-N r
  ⟨m,n,r,eventZ a b m n 2,P,F,N m-P-F,N r-P⟩

structure Words where
  M : Int → Int
  R : Int → Int
  Z : Int → Int
  W : Int → Int

def normal (A : Frame) (N : Int → Int) : Words :=
  ⟨fun i => N (A.m+i)-A.offM, fun i => N (A.r+i)-A.offR,
   fun i => N (A.z+i)-A.offZ, fun i => N (A.w+i)-A.offW⟩

theorem frame_coherent (a b m n : Int) : Coherent (frameAt a b m n) := by
  dsimp only [Coherent,frameAt,threshold]
  omega

theorem anchor_normal (a b m n : Int) :
    let A := frameAt a b m n
    let N := floorWord a b
    let B := normal A N
    let E := N A.r+2*A.h-N A.z
    let G := N A.m+N A.w-N A.r-N A.z
    B.R 0=A.P ∧ B.M 0=A.P+A.F ∧ B.Z 0=A.P-E ∧ B.W 0=A.P-E-A.F+G := by
  simp only [normal,Frame.offZ,Frame.offW,frameAt,Int.add_zero]
  omega

theorem normal_floor (a b i k off : Int) (ha : 0<a) (hb : a<b) :
    let T := fun x => floorWord a b (i+x)-off
    let x := remWord a b i
    ∃ j : Int, min 0 k ≤ j ∧ j ≤ max 0 k ∧ j*b ≤ x+k*a ∧ x+k*a < (j+1)*b ∧
      T k=T 0+(k+j) ∧ remWord a b (i+k)=x+k*(a+b)-(T k-T 0)*b := by
  obtain ⟨e,l,h,g,u⟩ := offset_floor a b i k ha hb
  refine ⟨_,l,h,g,u,?_,?_⟩
  · simp only [Int.add_zero]; omega
  · simp only [remWord,Int.add_zero]
    grind

theorem shifted_sign (N : Int → Int) (i k d : Int) (hd : d%2=0) :
    eps (N (i+k)-d)=eps (N (i+k)) := by
  unfold eps
  split <;> split <;> omega

theorem shifted_prefix (N : Int → Int) (i k d : Int) (hd : d%2=0) :
    prefixFn (fun t => N (i+t)-d) k=prefixFn N (i+k)-prefixFn N i := by
  let T := fun t => N (i+t)-d
  have g := constant_step (fun x => prefixFn T x-prefixFn N (i+x)) (by
    intro t
    have e := prefix_law N (i+t)
    have f := prefix_law T t
    unfold T at f
    rw [shifted_sign _ _ _ _ hd] at f
    rw [show i+(t-1)=i+t-1 by omega]
    unfold T
    omega) k
  rw [prefix_zero,Int.add_zero] at g
  unfold T at g
  omega

theorem frame_changes (A : Frame) (e : Coherent A) (N : Int → Int) (dx u v : Int) :
    let B := normal A N
    let sum := prefixFn N
    prefixFn B.M dx + prefixFn B.Z v-prefixFn B.R u-prefixFn B.W (v+u-dx) =
      potential sum (A.m+dx) (A.h+dx-u) (A.z+v) - potential sum A.m A.h A.z := by
  obtain ⟨r,m,_⟩ := e
  have z : A.offZ%2=0 := by unfold Frame.offZ; omega
  have w : A.offW%2=0 := by unfold Frame.offW; omega
  dsimp only [normal,potential]
  rw [shifted_prefix _ _ _ _ m,shifted_prefix _ _ _ _ z,
    shifted_prefix _ _ _ _ r,shifted_prefix _ _ _ _ w]
  unfold Frame.w Frame.h
  rw [show A.m+dx-(A.m-A.r+dx-u)=A.r+u by omega,
    show A.z+v-(A.m-A.r+dx-u)=A.z-(A.m-A.r)+(v+u-dx) by omega,
    show A.m-(A.m-A.r)=A.r by omega]
  omega

end Kite
