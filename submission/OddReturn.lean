import StripCoordinates

namespace Kite

def stripX (a b w : Int) :=
  let h := w/(a+b)
  (w-(a+b)*h+2*h*a-b)%(a+b)

def reflectStrip (a b w : Int) :=
  (a+b)*(w/(a+b)) + (a+b-1-stripX a b w)

def oddReturn (a b : Int) (x : Point) :=
  flip (decodeLine b (reflectStrip a b (encodeLine b x)))

theorem strip_info (a b w : Int) (ha : 0<a) (hb : a<b) (hw : 0 ≤ w) :
    let h := w/(a+b)
    let v := reflectStrip a b w
    0 ≤ h ∧ 0 ≤ v ∧ v/(a+b)=h ∧
    ∃ d : Int, (w-(a+b)*h+a*h-b)+(v-(a+b)*h+a*h-b)=a-1+d*(a+b) := by
  let h := w/(a+b)
  let L := a+b
  have pos : 0<L := by unfold L; omega
  have nn : 0 ≤ h := by
    unfold h
    rw [Int.le_ediv_iff_mul_le pos,Int.zero_mul]
    exact hw
  let y := w-L*h+2*h*a-b
  have p : 0 ≤ y%L := Int.emod_nonneg _ (by omega)
  have q := Int.emod_lt_of_pos y pos
  have e : L-1-y%L < L := by omega
  have f : 0 ≤ L-1-y%L := by omega
  have g := Int.mul_nonneg (Int.le_of_lt pos) nn
  have div : reflectStrip a b w/L = h := by
    change (L*h+(L-1-y%L))/L = h
    rw [Int.add_comm,Int.mul_comm L h,Int.add_mul_ediv_right _ _ (by omega),
        Int.ediv_eq_zero_of_lt f e,Int.zero_add]
  refine ⟨nn,?_,div,⟨y/L,?_⟩⟩
  · change 0 ≤ L*h+(L-1-y%L)
    omega
  · have r : y%L+L*(y/L)=y := Int.emod_add_mul_ediv _ _
    change (w-L*h+a*h-b)+(L*h+(L-1-y%L)-L*h+a*h-b)=a-1+y/L*L
    rw [Int.mul_comm (y/L)]
    have ea : y=w-L*h+2*(a*h)-b := by unfold y; grind
    unfold L at *
    omega

theorem center_bounds (a b w : Int) (ha : 0<a) (hb : a<b) :
    let h := w/(a+b)
    a*h-b ≤ w-(a+b)*h+a*h-b ∧ w-(a+b)*h+a*h-b < a*(h+1) := by
  let h := w/(a+b)
  have e : h*(a+b) ≤ w ∧ w < (h+1)*(a+b) := quotient_pair _ _ (by omega)
  rw [Int.add_mul,Int.one_mul,Int.mul_comm h] at e
  dsimp only
  rw [Int.mul_add a,Int.mul_one]
  unfold h at e
  omega

theorem odd_trip (a b : Int) (ha : 0<a) (hb : a<b) (x : Point) (hx : onLine x) :
    onLine (oddReturn a b x) ∧ Trip a b x (oddReturn a b x) := by
  let w := encodeLine b x
  let v := reflectStrip a b w
  have e := encode_entry b (by omega) x hx
  have hw : 0 ≤ w := entry_nonneg (by omega) e
  obtain ⟨nn,pos,div,d,g⟩ := strip_info a b w ha hb hw
  have f := decode_entry b v (by omega) pos
  have arm := entry_arm ha hb f
  have bound := center_bounds a b v ha hb
  dsimp only at arm bound
  change v/(a+b)=w/(a+b) at div
  rw [div] at arm bound
  have l := center_bounds a b w ha hb
  exact ⟨(flip_line _).mpr f.line,
    match_arms a b _ _ _ d ha hb nn l.1 l.2 bound.1 bound.2 g f.line (entry_arm ha hb e) arm⟩

end Kite
