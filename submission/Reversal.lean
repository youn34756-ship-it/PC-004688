import PhysicalMoves

namespace Kite

theorem trip_determined {a b : Int} {x y z : Point} (p : Trip a b x y) (q : Trip a b x z)
    (hy : onLine y) (hz : onLine z) : y=z := by
  obtain ⟨n,u,v⟩ := trip_count p
  obtain ⟨m,g,h⟩ := trip_count q
  by_cases l : n<m
  · exact (h (2*n+1) (by omega) (by omega) (by rw [u]; exact hy)).elim
  by_cases k : m<n
  · exact (v (2*m+1) (by omega) (by omega) (by rw [g]; exact hz)).elim
  rw [show m=n by omega] at g
  exact u.symm.trans g

theorem reverse_return (a b : Int) (ha : 0<a) (hb : a<b) (x : Point) (hx : onLine x) :
    returnMap a b (flip (returnMap a b x))=flip x := by
  obtain ⟨hy,p⟩ := odd_trip a b ha hb x hx
  obtain ⟨hz,q⟩ := odd_trip a b ha hb _ hy
  obtain ⟨ht,t⟩ := odd_trip a b ha hb _ ((flip_line _).mpr hz)
  have eq := trip_determined t (trip_reverse ha hb q) ht ((flip_line _).mpr hy)
  obtain ⟨hw,w⟩ := odd_trip a b ha hb _ ((flip_line _).mpr hy)
  unfold returnMap
  rw [eq]
  exact trip_determined w (trip_reverse ha hb p) hw ((flip_line _).mpr hx)

theorem move_back (a b l d : Int) (x : Point) (hx : onLine x) :
    moved (flip (moved x a b l d)) a b (-l) (-d) = flip x := by
  unfold onLine at hx
  simp only [moved,flip,Prod.mk.injEq]
  constructor
  · rw [Int.neg_mul,Int.neg_mul]; omega
  · omega

theorem move_dual (a b l d i k : Int) (x : Point)
    (e : moved (flip (moved x a b l d)) a b i k=flip x) :
    moved x a b (-i) (-k)=moved x a b l d := by
  simp only [moved,flip,Prod.mk.injEq] at *
  constructor
  · rw [Int.neg_mul,Int.neg_mul]; omega
  · omega

theorem move_reverse (a b : Int) (ha : 0<a) (hb : a<b) (x : Point)
    (hx : onLine x) (l d : Int) (h : PhysicalMove a b x l d) :
    onLine (flip (moved x a b l d)) ∧
    PhysicalMove a b (flip (moved x a b l d)) (-l) (-d) := by
  obtain ⟨e,g⟩ := (physical_move_iff a b ha hb x hx l d).mp h
  have line := (flip_line _).mpr (first_count a b ha hb x hx).1
  rw [← e] at line
  refine ⟨line,(physical_move_iff _ _ ha hb _ line _ _).mpr ?_⟩
  have rev := reverse_return a b ha hb x hx
  rw [← e] at rev
  rw [rev]
  refine ⟨move_back _ _ _ _ x hx,?_⟩
  intro i k eq
  have u := move_dual a b l d i k x eq
  rw [e] at u
  have v := g _ _ u
  unfold sq at v ⊢
  rw [Int.neg_mul_neg,Int.neg_mul_neg] at v ⊢
  omega

def arrow (a b m n l d : Int) :=
  onLine (projection a b m n) ∧ PhysicalMove a b (projection a b m n) l d

theorem incoming (a b : Int) (ha : 0<a) (hb : a<b) (m n l d : Int)
    (line : onLine (projection a b m n)) :
    PhysicalMove a b (flip (projection a b m n)) l d ↔
      arrow a b (m+l) (n+d) (-l) (-d) := by
  have flipMove : flip (moved (flip (projection a b m n)) a b l d) =
      projection a b (m+l) (n+d) := by
    rw [← move_projection]
    simp only [flip,moved,Prod.mk.injEq]
    grind
  constructor
  · intro e
    have u := move_reverse a b ha hb _ ((flip_line _).mpr line) l d e
    rw [flipMove] at u
    exact u
  · rintro ⟨g,e⟩
    have u := (move_reverse a b ha hb _ g _ _ e).2
    rw [move_projection,Int.add_neg_cancel_right,Int.add_neg_cancel_right,
        Int.neg_neg,Int.neg_neg] at u
    exact u

end Kite
