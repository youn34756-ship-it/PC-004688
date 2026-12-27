import ChangeTable

namespace Kite

def passed (d i : Int) : Int := if d ≤ i then 1 else 0

def correction (b q s i : Int) :=
  passed (s*(-b)) i - passed (s*(-2*b)) i - passed (s*(-(b+q))) i - passed (s*q) i

theorem passed_diff (d i s : Int) (hs : s=1 ∨ s= -1) :
    passed (s*d) i - passed (s*d) (i-1) = if s*i=d then 1 else 0 := by
  unfold passed
  rcases hs with e|e <;> rw [e] <;> split <;> split <;> split <;> omega

theorem correction_diff (b q s i : Int) (hb : 0 < b) (hq : b < q)
    (hs : s=1 ∨ s= -1) :
    correction b q s i - correction b q s (i-1) = jumpDelta b q (s*i) := by
  have h := passed_diff (-b) i s hs
  have g := passed_diff (-2*b) i s hs
  have l := passed_diff (-(b+q)) i s hs
  have u := passed_diff q i s hs
  unfold correction jumpDelta
  grind only

theorem interval_const (f : Int → Int) (l u : Int)
    (h : ∀ i, l < i → i ≤ u → f i = f (i-1)) (x : Int) (lo : l ≤ x) (hi : x ≤ u) :
    f x = f l := by
  obtain ⟨k,hk⟩ : ∃ k : Nat, x = l+k := ⟨(x-l).toNat,by omega⟩
  subst x
  clear lo
  induction k with
  | zero => simp
  | succ k ih =>
    rw [h _ (by omega) hi,show l+↑(k+1)-1=l+k by omega]
    exact ih (by omega)

theorem prefix_table {a b p q s : Int} (adj : Adjacent a b p q s) (l u : Int)
    (h : ∀ i, l < i → i ≤ u → TableRow a b p q s i)
    (x : Int) (lo : l ≤ x) (hi : x ≤ u) :
    S p q x-S a b x-2*correction b q s x = S p q l-S a b l-2*correction b q s l := by
  apply interval_const (fun i => S p q i-S a b i-2*correction b q s i) l u _ x lo hi
  intro i il iu
  have ha := adj.ha
  have hb := adj.hab
  have e := (h i il iu).2.1
  have v := correction_diff b q s i (by omega) adj.hq adj.sign
  have g := prefix_law (floorWord a b) i
  have u := prefix_law (floorWord p q) i
  unfold S
  omega

theorem fixed_anchors {a b p q s : Int} (adj : Adjacent a b p q s) (m h K : Int)
    (hb : 20 ≤ b) (hh : 0 ≤ h ∧ h < 2*b) (hk : 0 ≤ K ∧ K < b)
    (low : mirrorIndex b q s-2*b ≤ 2*m-h+K+1)
    (high : 2*m-h+K+1 < mirrorIndex b q s) :
    potential (S p q) m h (m+K) - potential (S a b) m h (m+K) =
      2*potential (correction b q s) m h (m+K) := by
  have eq := prefix_table adj (m-h-6) (m+K+6)
    (fun i il iu => box_table adj m h K hb hh hk low high i (by omega) iu)
  have e := eq m (by omega) (by omega)
  have f := eq (m+K) (by omega) (by omega)
  have g := eq (m-h) (by omega) (by omega)
  have j := eq (m+K-h) (by omega) (by omega)
  unfold potential
  omega

end Kite
