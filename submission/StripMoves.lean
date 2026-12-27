import SecondStrip

namespace Kite

def MoveRule (a b x y s r l : Int) : Prop :=
  (s=1 ∧ ((x < b ∧ r=1 ∧ l=(if y < a then 1 else 0)) ∨
    (b ≤ x ∧ r=0 ∧ l=(if y < b then 1 else 0)))) ∨
  (s= -1 ∧ ((a ≤ x ∧ r= -1 ∧ l=(if b ≤ y then -1 else 0)) ∨
    (x < a ∧ r=0 ∧ l=(if a ≤ y then -1 else 0))))

theorem rule_ranges (a b x y s r l : Int) (ha : 0 < a) (hb : a < b)
    (hx : 0 ≤ x ∧ x < a+b) (hy : 0 ≤ y ∧ y < a+b) (h : MoveRule a b x y s r l) :
    (0 ≤ a+b-1-x+s*b-r*(a+b) ∧ a+b-1-x+s*b-r*(a+b) < a+b) ∧
    (0 ≤ y-s*b-r*(a-b)+l*(a+b) ∧ y-s*b-r*(a-b)+l*(a+b) < a+b) := by
  rcases h with ⟨e,⟨_,f,g⟩|⟨_,f,g⟩⟩|⟨e,⟨_,f,g⟩|⟨_,f,g⟩⟩ <;>
    rw [e,f,g] <;> split <;> omega

theorem move_exists (a b x y s : Int) (hs : s=1 ∨ s= -1) :
    ∃ r l, MoveRule a b x y s r l := by
  rcases hs with e|e
  · by_cases h : x < b
    · exact ⟨1,_,.inl ⟨e,.inl ⟨h,rfl,rfl⟩⟩⟩
    · exact ⟨0,_,.inl ⟨e,.inr ⟨by omega,rfl,rfl⟩⟩⟩
  · by_cases h : a ≤ x
    · exact ⟨-1,_,.inr ⟨e,.inl ⟨h,rfl,rfl⟩⟩⟩
    · exact ⟨0,_,.inr ⟨e,.inr ⟨by omega,rfl,rfl⟩⟩⟩

def slotY (a b m j : Int) := testY a b m (slot a b m j) j
def slotX (a b m j : Int) := (slotY a b m j+2*slot a b m j*a-b)%(a+b)

theorem slot_bounds (a b m j : Int) (ha : 0<a) (hb : a<b) :
    (0 ≤ slotY a b m j ∧ slotY a b m j < a+b) ∧
    (0 ≤ slotX a b m j ∧ slotX a b m j < a+b) := by
  constructor
  · have e := quotient_pair (remWord a b m+j*b) (a+b) (by omega)
    rw [Int.add_mul,Int.one_mul] at e
    unfold slotY testY slot
    omega
  · exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ (by omega)⟩

theorem strip_moves (a b m j : Int) (ha : 0<a) (hb : a<b) :
    let w := remWord a b m+j*b
    let x := slotX a b m j
    let y := slotY a b m j
    ∃ s r l, MoveRule a b x y s r l ∧
      (s=1 ↔ j%2=((x+y-remWord a b m-a)/b)%2) ∧
      secondOutput a b w=w+l*a+(2*r-s+l)*b := by
  let w := remWord a b m+j*b
  let h := slot a b m j
  let y := slotY a b m j
  let x := slotX a b m j
  obtain ⟨hy,hx⟩ := slot_bounds a b m j ha hb
  have e : w=h*(a+b)+y := by unfold y slotY testY w h; omega
  have f : x=(y+2*h*a-b)%(a+b) := rfl
  let s : Int := if (reflectStrip a b w/b)%2=0 then 1 else -1
  obtain ⟨r,l,rule⟩ := move_exists a b x y s (by unfold s; split <;> omega)
  obtain ⟨pr,pl⟩ := rule_ranges _ _ _ _ _ _ _ ha hb hx hy rule
  refine ⟨s,r,l,rule,?_,two_strip_eq _ _ _ _ _ _ _ _ _ ha hb hy.1 hy.2 e f ?_ pr pl⟩
  · have := input_parity a b w h x y j (remWord a b m) ha hb hy.1 hy.2 e f rfl
    change s=1 ↔ j%2=((x+y-remWord a b m-a)/b)%2
    unfold s
    split <;> omega
  · change secondInput b (reflectStrip a b w)=reflectStrip a b w+s*b
    unfold s secondInput
    split <;> omega

end Kite
