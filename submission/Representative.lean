import Conservation

namespace Kite

/- Reduce the entire small parent branch to a finite denominator range. -/
theorem reduce_denominator {a b p q s : Int} (adj : Adjacent a b p q s)
    (_hq : 6*b ≤ q) :
    let k := (q-6*b)/(2*b)
    let Q := q-2*b*k
    let P := p-2*a*k
    Adjacent a b P Q s ∧ 6*b ≤ Q ∧ Q < 8*b := by
  have ha := adj.ha
  have hb := adj.hab
  have det := adj.det
  have sg := adj.sign
  have odd := adj.oddV
  let k := (q-6*b)/(2*b)
  let Q := q-2*b*k
  let P := p-2*a*k
  have bounds : 6*b ≤ Q ∧ Q < 8*b := by
    have h : k*(2*b) ≤ q-6*b ∧ q-6*b < (k+1)*(2*b) :=
      quotient_pair _ _ (by omega)
    rw [Int.add_mul,Int.one_mul,Int.mul_comm k] at h
    unfold Q
    omega
  have e : b*P-a*Q=s := by unfold P Q; grind
  have v : (P+Q)%2=1 := by
    unfold P Q
    rw [Int.mul_assoc,Int.mul_assoc]
    omega
  have g := Int.mul_le_mul_of_nonneg_right (show 1 ≤ a by omega) (show 0 ≤ Q by omega)
  have f := Int.mul_le_mul_of_nonneg_right (show a+1 ≤ b by omega) (show 0 ≤ Q by omega)
  rw [Int.add_mul,Int.one_mul] at f
  have pos : 0 < P := by
    by_cases r : P ≤ 0
    · have := Int.mul_le_mul_of_nonneg_left r (show 0 ≤ b by omega)
      omega
    omega
  have less : P < Q := by
    by_cases r : Q ≤ P
    · have := Int.mul_le_mul_of_nonneg_left r (show 0 ≤ b by omega)
      omega
    omega
  exact ⟨⟨ha,hb,pos,less,show b<Q by omega,adj.oddU,v,e,sg⟩,bounds⟩

theorem finite_representative {a b p q s : Int} (adj : Adjacent a b p q s) :
    ∃ P Q : Int, Adjacent a b P Q s ∧ Q < 8*b ∧
      mirrorIndex b Q s=mirrorIndex b q s ∧
      ∀ m n, Admissible a b (mirrorIndex b q s) m n →
        physicalHeights p q m n=physicalHeights P Q m n := by
  have ha := adj.ha
  have hb := adj.hab
  by_cases h : q < 6*b
  · exact ⟨p,q,adj,by omega,rfl,fun _ _ _ => rfl⟩
  let k := (q-6*b)/(2*b)
  let Q := q-2*b*k
  let P := p-2*a*k
  obtain ⟨alt,l,u⟩ := reduce_denominator adj (by omega)
  have eq : mirrorIndex b Q s=mirrorIndex b q s := by
    unfold mirrorIndex Q
    rw [show s*(q-2*b*k-b)=s*(q-b)+(-s*k)*(2*b) by grind,Int.add_mul_emod_self_right]
  obtain ⟨lo,hi,_⟩ := mirror_witness adj
  exact ⟨P,Q,alt,u,eq,fun m n box => tail_reduction adj alt m n _ lo hi box (by omega) l⟩

end Kite
