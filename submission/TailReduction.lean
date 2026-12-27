import EventWindow

namespace Kite

theorem stable_potential (a b p q m r z l u : Int)
    (win : Window m l u r z) (eq : ∀ i, l ≤ i → i ≤ u → floorWord a b i=floorWord p q i) :
    potential (S a b) m (m-r) z=potential (S p q) m (m-r) z := by
  have h := interval_const (fun i => S a b i-S p q i) l u (by
    intro i lo hi
    have f := prefix_law (floorWord a b) i
    have g := prefix_law (floorWord p q) i
    rw [eq i (by omega) hi] at f
    unfold S
    omega)
  obtain ⟨m1,m2,r1,r2,z1,z2,w1,w2⟩ := win
  have := h m m1 (by omega)
  have := h r (by omega) (by omega)
  have := h z z1 (by omega)
  have := h _ w1 w2
  unfold potential
  rw [Int.sub_sub_self]
  omega

theorem stable_sectors (a b p q m n l u : Int) (ha : 0<a) (hb : a<b) (hp : 0<p)
    (hq : p<q)
    (win : ∀ k, 0 ≤ k ∧ k ≤ 2 → Window m l u (eventR a b m n k) (eventZ a b m n k))
    (eq : ∀ i, l ≤ i → i ≤ u → floorWord a b i=floorWord p q i) :
    sectors a b m n=sectors p q m n := by
  have e (k) (hk : 0 ≤ k ∧ k ≤ 2) := stable_event a b p q m n k l u ha hb hp hq (win k hk) eq
  have w := win 2 (by omega)
  have h := eq m w.m1 (by have := w.m2; omega)
  rw [split_floor a b m (by omega),split_floor p q m (by omega)] at h
  have g : baseline a b m n=baseline p q m n := by unfold baseline; omega
  obtain ⟨r,z,d⟩ := e 2 (by omega)
  have f : sectorPhi a b m n=sectorPhi p q m n := by
    change potential (S a b) m (m-eventR a b m n 2) (eventZ a b m n 2)=
      potential (S p q) m (m-eventR p q m n 2) (eventZ p q m n 2)
    rw [← r,← z]
    exact stable_potential _ _ _ _ _ _ _ _ _ w eq
  simp only [sectors,g,f,(e 0 (by omega)).2.2,(e 1 (by omega)).2.2,d]

theorem tail_reduction {a b p q s P Q : Int} (adj : Adjacent a b p q s)
    (alt : Adjacent a b P Q s) (m n D : Int)
    (lo : 0<D) (hi : D<2*b) (box : Admissible a b D m n)
    (hq : 6*b ≤ q) (hQ : 6*b ≤ Q) :
    physicalHeights p q m n=physicalHeights P Q m n := by
  rw [physical_sectors _ _ (slopes adj).2,physical_sectors _ _ (slopes alt).2]
  exact stable_sectors _ _ _ _ _ _ _ _ adj.hp adj.hpq alt.hp alt.hpq
    (fun k hk => child_window _ _ _ _ _ _ k adj.ha adj.hab adj.hp adj.hpq box.above hk
      (tail_close adj _ _ D lo hi box hq))
    (tail_agree adj alt m n D lo hi box hq hQ)

end Kite
