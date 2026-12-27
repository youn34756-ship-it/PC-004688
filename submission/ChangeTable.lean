import ChangeSupport

namespace Kite

def floorDelta (b q x : Int) : Int :=
  if x= -b ∨ x= -2*b ∨ x= -(b+q) then -1 else if x=q then 1 else 0

def jumpDelta (b q x : Int) : Int :=
  if x= -b then 1 else if x= -2*b ∨ x= -(b+q) ∨ x=q then -1 else 0

def TableRow (a b p q s i : Int) : Prop :=
  floorWord p q i-floorWord a b i = floorDelta b q (s*i) ∧
  eps (floorWord p q i)-eps (floorWord a b i) = 2*jumpDelta b q (s*i) ∧
  (s*i= -b ∨ s*i= -2*b → remWord a b i=0) ∧
  (s*i= -(b+q) → remWord a b i=1) ∧ (s*i=q → remWord a b i=b-1)

theorem signed_sums {a b p q s : Int} (adj : Adjacent a b p q s) :
    (s*(a+b))%2=1 ∧ (s*(p+q))%2=1 ∧ b*(s*(p+q))-q*(s*(a+b))=1 := by
  have hu := adj.oddU
  have hv := adj.oddV
  have hd := adj.det
  rcases adj.sign with h|h <;> rw [h] <;>
    refine ⟨by omega,by omega,by grind⟩

theorem change_table {a b p q s : Int} (adj : Adjacent a b p q s) (i : Int)
    (lo : -3*b < s*i) (hi : s*i < 3*b) (hi' : s*i < q+b) :
    TableRow a b p q s i := by
  obtain ⟨hu,hv,hd⟩ := signed_sums adj
  have ha := adj.ha
  have hb := adj.hab
  have hq := adj.hq
  have hs := adj.sign
  have mul (t : Int) : i*t=s*i*(s*t) := by grind
  have e := mul (a+b)
  have f := mul (p+q)
  unfold TableRow floorDelta jumpDelta
  by_cases h : s*i= -b
  · have r := residue_certificate a b i (-(s*(a+b))) 0 (by omega) (by omega)
      (by rw [e,h]; grind)
    have t := residue_certificate p q i (-(s*(a+b))-1) (q-1) (by omega) (by omega)
      (by rw [f,h]; grind)
    rw [r.1,r.2,t.1]
    unfold eps
    grind only
  by_cases g : s*i= -2*b
  · have r := residue_certificate a b i (-2*(s*(a+b))) 0 (by omega) (by omega)
      (by rw [e,g]; grind)
    have t := residue_certificate p q i (-2*(s*(a+b))-1) (q-2) (by omega) (by omega)
      (by rw [f,g]; grind)
    rw [r.1,r.2,t.1]
    unfold eps
    grind only
  by_cases k : s*i= -(b+q)
  · have r := residue_certificate a b i (-(s*(a+b))-s*(p+q)) 1 (by omega) (by omega)
      (by rw [e,k]; grind)
    have t := residue_certificate p q i (-(s*(a+b))-s*(p+q)-1) (q-1) (by omega) (by omega)
      (by rw [f,k]; grind)
    rw [r.1,r.2,t.1]
    unfold eps
    grind only
  by_cases l : s*i=q
  · have r := residue_certificate a b i (s*(p+q)-1) (b-1) (by omega) (by omega)
      (by rw [e,l]; grind)
    have t := residue_certificate p q i (s*(p+q)) 0 (by omega) (by omega)
      (by rw [f,l]; grind)
    rw [r.1,r.2,t.1]
    unfold eps
    grind only
  have eq : floorWord p q i=floorWord a b i := by
    have := change_support adj i lo hi hi'
    omega
  simp [eq,h,g,k,l]

theorem box_table {a b p q s : Int} (adj : Adjacent a b p q s) (m h K : Int)
    (hb : 20 ≤ b) (hh : 0 ≤ h ∧ h < 2*b) (hk : 0 ≤ K ∧ K < b)
    (low : mirrorIndex b q s-2*b ≤ 2*m-h+K+1)
    (high : 2*m-h+K+1 < mirrorIndex b q s)
    (i : Int) (il : m-h-6 ≤ i) (iu : i ≤ m+K+6) :
    TableRow a b p q s i := by
  obtain ⟨u,v,w⟩ := local_support adj m h K hb hh hk low high i il iu
  exact change_table adj i u v w

end Kite
