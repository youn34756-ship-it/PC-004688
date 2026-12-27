import RelativeCell

namespace Kite

def sameWindow (N T : Int → Int) := ∀ i : Int, -6 ≤ i → i ≤ 6 → N i=T i

structure SameWords (B C : Words) : Prop where
  m : sameWindow B.M C.M
  r : sameWindow B.R C.R
  z : sameWindow B.Z C.Z
  w : sameWindow B.W C.W

def InWindow (o : Offsets) :=
  ∀ k, 0 ≤ k ∧ k ≤ 2 →
    (-2 ≤ o.U k ∧ o.U k ≤ 4-k) ∧ (-(4-k)-2 ≤ o.V k ∧ o.V k ≤ 4) ∧
    (-4 ≤ o.V k+o.U k ∧ o.V k+o.U k ≤ 4-k+2)

theorem child_inside (a b p q m n : Int) (ha : 0<a) (hb : a<b)
    (hp : 0<p) (hq : p<q) (hz : -1 ≤ baseline a b m n)
    (close : CloseWords a b p q m n) :
    InWindow (offsetsAt (frameAt a b m n) p q 0 0) := by
  intro k hk
  simpa only [offsetsAt,frameAt,Int.add_zero] using
    child_offsets a b p q m n k ha hb hp hq hz hk close

theorem prefix_window (N T : Int → Int) (e : sameWindow N T) (k : Int)
    (hl : -6 ≤ k) (hu : k ≤ 6) : prefixFn N k=prefixFn T k := by
  have g := interval_const (fun i => prefixFn N i-prefixFn T i) (-6) 6 (by
    intro i il iu
    have h := prefix_law N i
    have := prefix_law T i
    rw [e i (by omega) iu] at h
    omega)
  have h := g 0 (by omega) (by omega)
  rw [prefix_zero,prefix_zero] at h
  have := g k hl hu
  omega

theorem certificate_window (B C : Words) (e : SameWords B C) (o : Offsets) (h : InWindow o)
    (P F : Int) : Certified B P F 0 0 o ↔ Certified C P F 0 0 o := by
  have g (k : Int) (hk : 0 ≤ k ∧ k ≤ 2) :
      RelativeEvent B P F 0 0 k (o.U k) (o.V k) ↔
      RelativeEvent C P F 0 0 k (o.U k) (o.V k) := by
    have := h k hk
    unfold RelativeEvent Last relativeT
    rw [e.m 0 (by omega) (by omega),e.r (o.U k) (by omega) (by omega),
        e.r (o.U k+1) (by omega) (by omega),e.z (o.V k) (by omega) (by omega),
        e.z (o.V k+1) (by omega) (by omega)]
  exact ⟨fun f k hk => (g k hk).mp (f k hk),fun f k hk => (g k hk).mpr (f k hk)⟩

theorem cell_window (B C : Words) (e : SameWords B C) (o : Offsets) (h : InWindow o)
    (P F : Int) : relativeValues B P F 0 0 o = relativeValues C P F 0 0 o := by
  have g (k : Int) (hk : 0 ≤ k ∧ k ≤ 2) :
      relativeDiag B P F 0 0 k (o.U k) (o.V k)=
      relativeDiag C P F 0 0 k (o.U k) (o.V k) := by
    have := h k hk
    simp only [relativeDiag,relativeT,e.m 0 (by omega) (by omega),e.m (0+1) (by omega) (by omega),
        e.r (o.U k) (by omega) (by omega),e.r (o.U k-1) (by omega) (by omega),
        e.z (o.V k+1) (by omega) (by omega),e.w (o.V k+o.U k-0) (by omega) (by omega)]
    split <;> simp_all only [ite_true,ite_false]
  have := h 2 (by omega)
  dsimp only [relativeValues]
  rw [g 0 (by omega),g 1 (by omega),g 2 (by omega),prefix_zero,prefix_zero,
    prefix_window _ _ e.z (o.V 2) (by omega) (by omega),
    prefix_window _ _ e.r (o.U 2) (by omega) (by omega),
    prefix_window _ _ e.w (o.V 2+o.U 2-0) (by omega) (by omega)]

end Kite
