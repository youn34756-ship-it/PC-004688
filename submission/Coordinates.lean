import FirstReturn

namespace Kite

theorem encode_decode (b w : Int) (hb : 0<b) (hw : 0 ≤ w) :
    encodeLine b (decodeLine b w)=w ∧
    encodeLine b (flip (decodeLine b w)) = w+(if (w/b)%2=0 then b else -b) := by
  let j := w/b
  let z := j/2
  let x := decodeLine b w
  have e := decode_entry b w hb hw
  have g : w=x.1+b*(j-z) := by
    have := e.value
    rw [Int.sub_add_cancel] at this
    exact this
  have f : x.1/b=z := by
    have v : z+(j-z)=j := by omega
    have t : j=x.1/b+(j-z) := by
      have k := congrArg (fun i => i/b) g
      rw [Int.mul_comm b,Int.add_mul_ediv_right _ _ (by omega)] at k
      exact k
    omega
  have r : x.2=(j-z)%2-1 := rfl
  have d : (z+x.2+1)%2=j%2 := by omega
  have u : z+(z+x.2+1)%2-1+1=j-z := by unfold z at *; omega
  change encodeLine b x=w ∧ encodeLine b (flip x)=w+(if j%2=0 then b else -b)
  simp only [encodeLine,stripIndex,flip,f,u]
  constructor
  · exact g.symm
  · split
    · rw [show z+(z+(-1-x.2)+1)%2-1+1=j-z+1 by unfold z at *; omega,Int.mul_add,Int.mul_one]
      omega
    · rw [show z+(z+(-1-x.2)+1)%2-1+1=j-z-1 by unfold z at *; omega,Int.mul_sub b,Int.mul_one]
      omega

theorem decode_encode (b : Int) (hb : 0<b) (x : Point) (hx : onLine x) :
    decodeLine b (encodeLine b x)=x := by
  let z := x.1/b
  let d := (z+x.2+1)%2
  have e : encodeLine b x=x.1+b*(z+d) := by
    unfold encodeLine stripIndex
    rw [Int.sub_add_cancel]
  have h : encodeLine b x/b=z+(z+d) := by
    rw [e,Int.mul_comm b,Int.add_mul_ediv_right _ _ (by omega)]
  have i : (z+(z+d))/2=z := by unfold d; omega
  have f : z+(z+d)-z=z+d := by omega
  unfold decodeLine
  dsimp only
  rw [h,i,f,e]
  apply Prod.ext
  · dsimp only; omega
  · dsimp only
    unfold d
    unfold onLine at hx
    omega

def secondInput (b v : Int) := v + (if (v/b)%2=0 then b else -b)
def secondOutput (a b w : Int) := reflectStrip a b (secondInput b (reflectStrip a b w))

theorem two_strips (a b w : Int) (ha : 0<a) (hb : a<b) (hw : 0 ≤ w) :
    returnMap a b (decodeLine b w)=flip (decodeLine b (secondOutput a b w)) := by
  have v := (strip_info a b w ha hb hw).2.1
  unfold returnMap oddReturn secondOutput secondInput
  rw [(encode_decode b w (by omega) hw).1,(encode_decode b _ (by omega) v).2]

theorem decode_j (b j c : Int) (hb : 0<b) (hc : 0 ≤ c) (hcb : c < b) :
    decodeLine b (c+j*b)=(c+j/2*b,(j-j/2)%2-1) := by
  have h : (c+j*b)/b=j := by
    rw [Int.add_mul_ediv_right _ _ (by omega),Int.ediv_eq_zero_of_lt hc hcb,Int.zero_add]
  unfold decodeLine
  rw [h]
  dsimp only
  rw [Int.mul_sub,Int.mul_comm b j,Int.mul_comm b]
  grind

end Kite
