import SectorValues

namespace Kite

structure Adjacent (a b p q s : Int) : Prop where
  ha : 0 < a
  hab : a < b
  hp : 0 < p
  hpq : p < q
  hq : b < q
  oddU : (a+b)%2 = 1
  oddV : (p+q)%2 = 1
  det : b*p-a*q = s
  sign : s=1 ∨ s= -1

theorem parity_of_pair (a b p q s : Int) (hab : a*b%2=0) (hpq : p*q%2=0)
    (h : b*p-a*q=s) (hs : s=1 ∨ s= -1) : (a+b)%2=1 ∧ (p+q)%2=1 := by
  have hbp := Int.mul_emod b p 2
  have haq := Int.mul_emod a q 2
  rw [Int.mul_emod] at hab hpq
  have v (z : Int) : z%2=0 ∨ z%2=1 := by omega
  rcases v a with u|u <;> rcases v b with t|t <;>
    rcases v p with w|w <;> rcases v q with r|r <;>
    simp only [u,t,w,r] at hab hpq hbp haq <;> omega

theorem from_even (a b p q s : Int) (ha : 0<a) (hab : a<b) (hp : 0<p)
    (hpq : p<q) (hbq : b<q) (hu : a*b%2=0) (hv : p*q%2=0)
    (hd : b*p-a*q=s) (hs : s=1 ∨ s= -1) : Adjacent a b p q s := by
  obtain ⟨u,v⟩ := parity_of_pair a b p q s hu hv hd hs
  exact ⟨ha,hab,hp,hpq,hbq,u,v,hd,hs⟩

def mirrorIndex (b q s : Int) := s*(q-b)%(2*b)

theorem mirror_witness {a b p q s : Int} (adj : Adjacent a b p q s) :
    let D := mirrorIndex b q s
    0 < D ∧ D < 2*b ∧ D%2=1 ∧ (∃ c : Int, D*(a+b)=2*c*b-1) ∧
    (s=1 → q≥3*b ∨ q=b+D) ∧ (s= -1 → q≥3*b ∨ q=3*b-D) := by
  obtain ⟨ha,hab,_,_,hq,oddU,oddV,det,sign⟩ := adj
  let D := mirrorIndex b q s
  have b2 : 0 < 2*b := by omega
  have dl : 0 ≤ D := Int.emod_nonneg _ (by omega)
  have du : D < 2*b := Int.emod_lt_of_pos _ b2
  have e : s*(q-b)*(a+b)=s*(p+q-a-b)*b-1 := by grind
  let w := (p+q-a-b)/2
  let v := s*(q-b)/(2*b)
  have h : 2*w=p+q-a-b := by unfold w; omega
  have h' : D + 2*b*v = s*(q-b) := Int.emod_add_mul_ediv _ _
  have eq : D*(a+b)=2*(s*w-v*(a+b))*b-1 := by
    rw [show D=s*(q-b)-2*b*v by omega,Int.sub_mul,e,← h]
    grind
  have odd : D%2=1 := by
    have g := Int.mul_emod D (a+b) 2
    rw [oddU,Int.mul_one] at g
    rw [eq,Int.mul_assoc] at g
    omega
  refine ⟨by change 0 < D; omega,du,odd,⟨_,eq⟩,?_,?_⟩
  · intro hs
    change q≥3*b ∨ q=b+D
    unfold D mirrorIndex
    rw [hs,Int.one_mul]
    by_cases hh : q≥3*b
    · exact .inl hh
    rw [Int.emod_eq_of_lt (by omega) (by omega)]
    omega
  · intro hs
    change q≥3*b ∨ q=3*b-D
    by_cases hh : q≥3*b
    · exact .inl hh
    have f : D=(3*b-q)%(2*b) := by
      unfold D mirrorIndex
      rw [hs,show 3*b-q= -1*(q-b)+1*(2*b) by omega,Int.add_mul_emod_self_right]
    rw [f,Int.emod_eq_of_lt (by omega) (by omega)]
    omega

theorem determinant_balance {a b p q s : Int} (adj : Adjacent a b p q s) (i : Int) :
    b*remWord p q i = q*remWord a b i + s*i - b*q*(floorWord p q i-floorWord a b i) := by
  have hd := adj.det
  unfold remWord
  grind

theorem residue_certificate (a b i k r : Int) (hr : 0 ≤ r) (h : r < b)
    (he : i*(a+b)=k*b+r) : floorWord a b i = k ∧ remWord a b i = r := by
  have e : floorWord a b i=k := by
    unfold floorWord
    rw [he,Int.add_comm,Int.add_mul_ediv_right _ _ (by omega),Int.ediv_eq_zero_of_lt hr h]
    omega
  unfold remWord
  rw [e,he]
  omega

end Kite
