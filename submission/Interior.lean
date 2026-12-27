import FareyPrefix

namespace Kite

theorem no_multiple (b i k : Int) (h : 0<i) (t : i<b) : i ≠ b*k := by
  intro e
  by_cases hk : 1 ≤ k
  · have := Int.mul_le_mul_of_nonneg_left hk (show 0 ≤ b by omega)
    omega
  have := Int.mul_le_mul_of_nonneg_left (show k ≤ 0 by omega) (show 0 ≤ b by omega)
  omega

theorem noninteger {a b p q s : Int} (adj : Adjacent a b p q s)
    (i k : Int) (h : 0<i) (t : i<b) : i*(a+b) ≠ k*b := by
  intro e
  have det := adj.det
  have sign := adj.sign
  apply no_multiple b i (s*(i*(p+q)-k*q)) h t
  grind

theorem interior_eps {a b p q s : Int} (adj : Adjacent a b p q s)
    (i : Int) (h : 0<i) (t : i<b) :
    eps (floorWord a b (-i)) = -eps (floorWord a b i) ∧
    eps (floorWord p q (-i)) = -eps (floorWord p q i) := by
  rw [interior_agree adj (-i) (by omega) (by omega),interior_agree adj i (by omega) t]
  have r := rem_range a b i (by omega)
  have ne : remWord a b i ≠ 0 := by
    have := noninteger adj i (floorWord a b i) h t
    unfold remWord
    omega
  have e := residue_certificate a b (-i) (-floorWord a b i-1) (b-remWord a b i)
    (by omega) (by omega) (by unfold remWord; grind)
  rw [e.1]
  unfold eps
  split <;> split <;> omega

theorem central_identity (u v b : Int)
    (anti : ∀ i, 0 < i → i < b → eps (floorWord u v (-i)) = -eps (floorWord u v i))
    (x : Int) (hx : 0 ≤ x) (hxb : x < b) :
    S u v x - S u v (-x-1) = 1 := by
  have law : prefixLaw (S u v) (floorWord u v) := prefix_law _
  have d := interval_const (fun i => S u v i - S u v (-i-1)) 0 (b-1) (by
    intro i il iu
    have e := law (-i)
    rw [anti i il (by omega)] at e
    rw [show -(i-1)-1= -i by omega]
    have := law i
    omega) x hx (by omega)
  have e := law 0
  rw [show floorWord u v 0 = 0 by simp [floorWord],show eps 0 = 1 by decide] at e
  rw [d,Int.neg_zero]
  omega

theorem central_pair {a b p q s : Int} (adj : Adjacent a b p q s) (x : Int)
    (hx : 0 ≤ x) (hxb : x < b) :
    S a b x - S a b (-x-1) = 1 ∧ S p q x - S p q (-x-1) = 1 :=
  ⟨central_identity a b b (fun i il iu => (interior_eps adj i il iu).1) x hx hxb,
   central_identity p q b (fun i il iu => (interior_eps adj i il iu).2) x hx hxb⟩

theorem near_door {a b p q s : Int} (adj : Adjacent a b p q s) :
    S a b a-S a b (-a)=1+eps (floorWord a b a) ∧
    S p q a-S p q (-a)=1+eps (floorWord a b a) := by
  have ha := adj.ha
  have hb := adj.hab
  have h := central_pair adj (a-1) (by omega) (by omega)
  rw [show -(a-1)-1= -a by omega] at h
  have l : S a b a-S a b (a-1)=eps (floorWord a b a) := prefix_law _ a
  have r : S p q a-S p q (a-1)=eps (floorWord p q a) := prefix_law _ a
  rw [interior_agree adj a (by omega) hb] at r
  omega

end Kite
