import StripMoves

namespace Kite

def carry (a b c l : Int) := (c+l*a)/b
def nextJ (a b c j s r l : Int) := j+2*r-s+l+carry a b c l
def vertical (a b c j s r l : Int) := nextJ a b c j s r l / 2 - j/2 - carry a b c l
def moved (x : Point) (a b l d : Int) : Point :=
  (x.1+l*a+d*b,(x.2+1+l+d)%2-1)

theorem carry_range (a b c l : Int) (ha : 0<a) (hb : a<b) (hc : 0 ≤ c) (ht : c < b)
    (_hl : -1 ≤ l ∧ l ≤ 1) :
    (l=1 → carry a b c l = if b ≤ c+a then 1 else 0) ∧
    (l=0 → carry a b c l = 0) ∧
    (l= -1 → carry a b c l = if c < a then -1 else 0) := by
  unfold carry
  have h (i : Int) (h1 : i*b ≤ c+l*a) (h2 : c+l*a < (i+1)*b) :
      (c+l*a)/b=i := by
    apply Int.le_antisymm
    · exact Int.lt_add_one_iff.mp ((Int.ediv_lt_iff_lt_mul (by omega)).mpr h2)
    · exact (Int.le_ediv_iff_mul_le (by omega)).mpr h1
  have f (i : Int) (e : l=i) : c+l*a=c+i*a := by rw [e]
  refine ⟨?_,?_,?_⟩
  · intro e
    have := f _ e
    split <;> apply h <;> omega
  · intro e
    have := f _ e
    apply h <;> omega
  · intro e
    have := f _ e
    split <;> apply h <;> omega

theorem short_move (a b c j x y s r l : Int) (ha : 0<a) (hb : a<b)
    (hc : 0 ≤ c) (ht : c < b) (rule : MoveRule a b x y s r l) :
    (-1 ≤ l ∧ l ≤ 1) ∧ (-1 ≤ vertical a b c j s r l ∧ vertical a b c j s r l ≤ 1) := by
  have le : -1 ≤ l ∧ l ≤ 1 := by unfold MoveRule at rule; grind only
  have h := carry_range a b c l ha hb hc ht le
  refine ⟨le,?_⟩
  unfold vertical nextJ
  unfold MoveRule at rule
  grind only

theorem decode_move (a b c j s r l : Int) (hb : 0<b) (hc : 0 ≤ c) (ht : c < b)
    (hs : s=1 ∨ s= -1) :
    flip (decodeLine b (c+j*b+l*a+(2*r-s+l)*b)) =
      moved (decodeLine b (c+j*b)) a b l (vertical a b c j s r l) := by
  let k := carry a b c l
  let i := nextJ a b c j s r l
  let v := c+l*a-k*b
  have e : 0 ≤ v ∧ v < b := by
    have := quotient_pair (c+l*a) b hb
    rw [Int.add_mul,Int.one_mul] at this
    unfold v k carry
    omega
  rw [show c+j*b+l*a+(2*r-s+l)*b=v+i*b by unfold v i k nextJ; grind,
      decode_j _ _ _ hb e.1 e.2,decode_j _ _ _ hb hc ht]
  simp only [flip,moved,vertical,Prod.mk.injEq]
  constructor
  · unfold v k i
    grind
  · unfold i nextJ
    omega

theorem generated_step (a b m j : Int) (ha : 0<a) (hb : a<b) (hj : 0≤j) :
    let c := remWord a b m
    let x := slotX a b m j
    let y := slotY a b m j
    let P := decodeLine b (c+j*b)
    ∃ s r l d, MoveRule a b x y s r l ∧
      (s=1 ↔ j%2=((x+y-c-a)/b)%2) ∧ d=vertical a b c j s r l ∧
      (-1 ≤ l ∧ l ≤ 1) ∧ (-1 ≤ d ∧ d ≤ 1) ∧ returnMap a b P=moved P a b l d := by
  have hc := rem_range a b m (by omega)
  have hw := Int.mul_nonneg hj (show 0 ≤ b by omega)
  obtain ⟨s,r,l,rule,par,e⟩ := strip_moves a b m j ha hb
  have h := short_move _ _ _ j _ _ _ _ _ ha hb hc.1 hc.2 rule
  refine ⟨s,r,l,_,rule,par,rfl,h.1,h.2,?_⟩
  rw [two_strips _ _ _ ha hb (by omega),e]
  apply decode_move _ _ _ _ _ _ _ (by omega) hc.1 hc.2
  unfold MoveRule at rule
  omega

end Kite
