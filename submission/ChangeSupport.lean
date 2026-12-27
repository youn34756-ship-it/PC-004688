import Farey

namespace Kite

theorem one_unit (b q r R d x : Int) (hb : 2 ≤ b) (hq : b < q)
    (hr : 0 ≤ r ∧ r < b) (hR : 0 ≤ R ∧ R < q)
    (he : b*R=q*r+x-b*q*d) (lo : -3*b < x) (hi : x < 3*b) :
    -1 ≤ d ∧ d ≤ 1 := by
  have bp : 0 < b := by omega
  have qp : 0 < q := by omega
  have w := Int.mul_pos bp qp
  have bb := Int.mul_le_mul_of_nonneg_left (show 3 ≤ q by omega) (Int.le_of_lt bp)
  have a := Int.mul_nonneg (Int.le_of_lt bp) hR.1
  have c := Int.mul_nonneg (Int.le_of_lt qp) hr.1
  have f := Int.mul_lt_mul_of_pos_left hR.2 bp
  have g := Int.mul_lt_mul_of_pos_left hr.2 qp
  rw [Int.mul_comm q b] at g
  by_cases hn : d ≤ -2
  · have := Int.mul_le_mul_of_nonneg_left hn (Int.le_of_lt w)
    omega
  by_cases hp : 2 ≤ d
  · have := Int.mul_le_mul_of_nonneg_left hp (Int.le_of_lt w)
    omega
  omega

theorem positive_support (b q i j : Int) (hb : 0 < b) (hq : b < q)
    (hi : 0 ≤ i) (hj : 1 ≤ j) (h : i*b+j*q < q+b) : i=0 ∧ j=1 := by
  have u := Int.mul_le_mul_of_nonneg_right hj (show 0 ≤ q by omega)
  rw [Int.one_mul] at u
  by_cases e : 1 ≤ i
  · have := Int.mul_le_mul_of_nonneg_right e (show 0 ≤ b by omega)
    rw [Int.one_mul] at this
    omega
  rw [show i=0 by omega,Int.zero_mul] at h
  by_cases e' : 2 ≤ j
  · have := Int.mul_le_mul_of_nonneg_right e' (show 0 ≤ q by omega)
    omega
  omega

theorem change_support {a b p q s : Int} (adj : Adjacent a b p q s) (i : Int)
    (lo : -3*b < s*i) (hi : s*i < 3*b) (hi' : s*i < q+b) :
    floorWord p q i = floorWord a b i ∨
      (floorWord p q i = floorWord a b i-1 ∧
        (s*i= -b ∨ s*i= -2*b ∨ s*i= -(b+q))) ∨
      (floorWord p q i = floorWord a b i+1 ∧ s*i=q) := by
  have hb := adj.hab
  have ha := adj.ha
  have hq := adj.hq
  have hr := rem_range a b i (by omega)
  have hR := rem_range p q i (by omega)
  have he := determinant_balance adj i
  have d := one_unit _ _ _ _ _ _ (by omega) hq hr hR he lo hi
  by_cases hn : floorWord p q i-floorWord a b i= -1
  · right; left
    refine ⟨by omega,?_⟩
    have e : (q-remWord p q i)*b+remWord a b i*q= -(s*i) := by
      rw [hn] at he
      grind
    have h := changes b q (q-remWord p q i) (remWord a b i)
      (by omega) hq (by omega) hr.1 (by omega)
    rcases h with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩ <;> rw [u,v] at e <;> omega
  by_cases hp : floorWord p q i-floorWord a b i=1
  · right; right
    have e : remWord p q i*b+(b-remWord a b i)*q=s*i := by
      rw [hp] at he
      grind
    obtain ⟨u,v⟩ := positive_support b q (remWord p q i) (b-remWord a b i)
      (by omega) hq hR.1 (by omega) (by omega)
    rw [u,v] at e
    omega
  omega

theorem interior_agree {a b p q s : Int} (adj : Adjacent a b p q s) (i : Int)
    (lo : -b < i) (hi : i < b) : floorWord p q i = floorWord a b i := by
  have q := adj.hq
  have hs := adj.sign
  have bound : -b < s*i ∧ s*i < b := by rcases hs with h|h <;> rw [h] <;> omega
  have := change_support adj i (by omega) (by omega) (by omega)
  omega

theorem local_support {a b p q s : Int} (adj : Adjacent a b p q s) (m h K : Int)
    (hb : 20 ≤ b) (hh : 0 ≤ h ∧ h < 2*b) (hk : 0 ≤ K ∧ K < b)
    (low : mirrorIndex b q s-2*b ≤ 2*m-h+K+1)
    (high : 2*m-h+K+1 < mirrorIndex b q s)
    (i : Int) (il : m-h-6 ≤ i) (iu : i ≤ m+K+6) :
    -3*b < s*i ∧ s*i < 3*b ∧ s*i < q+b := by
  obtain ⟨pos,lt,_,_,plus,minus⟩ := mirror_witness adj
  have v := support _ _ _ _ _ _ hb adj.hq pos lt hh.1 hh.2 hk.1 hk.2 low high
  rcases adj.sign with e|e
  · have := v.2.2.1 (plus e)
    rw [e]; omega
  · have := v.2.2.2 (minus e)
    rw [e]; omega

end Kite
