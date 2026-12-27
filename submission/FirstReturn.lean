import OddReturn

namespace Kite

def returnMap (a b : Int) (x : Point) := oddReturn a b (oddReturn a b x)

def sectionAt (b : Int) (P : Point) := 0 < P.1 ∧ (P.2= -b ∨ P.2=b)

def follows (a b : Int) (orbit : Nat → Point) :=
  ∀ j, ∃ C, tangent a b (orbit j) C ∧ orbit (j+1)=through (orbit j) C

def firstEven (b : Int) (orbit : Nat → Point) (n : Nat) :=
  0<n ∧ sectionAt b (orbit (2*n)) ∧
  ∀ i : Nat, 0<i → i<n → ¬ sectionAt b (orbit (2*i))

theorem iter_add (a b : Int) (x : Point) (i j : Nat) :
    iterate a b x (i+j)=iterate a b (iterate a b x i) j := by
  induction i generalizing x with
  | zero => rw [Nat.zero_add]; rfl
  | succ i ih => rw [Nat.succ_add,iterate,iterate,ih]

theorem iter_succ (a b : Int) (x : Point) (i : Nat) :
    iterate a b x (i+1) = bounce a b (iterate a b x i) := by
  rw [iter_add]; rfl

theorem physical_orbit (a b : Int) (ha : 0<a) (hb : a<b) (x : Point) :
    follows a b (fun i => physical b (iterate a b x i)) := by
  intro i
  refine ⟨center a b (iterate a b x i),?_,?_⟩
  · exact (support_vertex a b _ _ ha hb _).mpr rfl
  · dsimp only
    rw [iter_succ,bounce_formula]

theorem follows_unique (a b : Int) (ha : 0<a) (hb : a<b) (x : Point)
    (o : Nat → Point) (h : follows a b o) (e : o 0=physical b x) (i : Nat) :
    o i=physical b (iterate a b x i) := by
  induction i with
  | zero => exact e
  | succ i ih =>
    obtain ⟨C,t,hc⟩ := h i
    rw [ih] at t hc
    have eq : C=center a b (iterate a b x i) := (support_vertex a b _ _ ha hb _).mp t
    rw [hc,eq,iter_succ,bounce_formula]

theorem first_count (a b : Int) (ha : 0<a) (hb : a<b) (x : Point) (hx : onLine x) :
    onLine (returnMap a b x) ∧ ∃ k : Nat, 0 < k ∧ iterate a b x (2*k) = returnMap a b x ∧
      ∀ i : Nat, 0<i → i<k → ¬ onLine (iterate a b x (2*i)) := by
  obtain ⟨hy,p⟩ := odd_trip a b ha hb x hx
  obtain ⟨hz,q⟩ := odd_trip a b ha hb _ hy
  obtain ⟨n,e,f⟩ := trip_count p
  obtain ⟨m,g,h⟩ := trip_count q
  refine ⟨hz,n+m+1,by omega,?_,?_⟩
  · rw [show 2*(n+m+1)=2*n+1+(2*m+1) by omega,iter_add,e,g]; rfl
  · intro i hi lt
    by_cases l : 2*i<2*n+1
    · exact f _ (by omega) l
    rw [show 2*i=2*n+1+(2*i-(2*n+1)) by omega,iter_add,e]
    exact h _ (by omega) (by omega)

theorem physical_first (a b : Int) (ha : 0<a) (hb : a<b) (x : Point) (hx : onLine x)
    (o : Nat → Point) (h : follows a b o) (e : o 0=physical b x) :
    ∃ k : Nat, firstEven b o k ∧ o (2*k)=physical b (returnMap a b x) ∧
      ∀ j : Nat, firstEven b o j → j=k := by
  obtain ⟨hy,k,hk,g,r⟩ := first_count a b ha hb x hx
  have eq := follows_unique a b ha hb x o h e
  have line (i) : sectionAt b (o i) ↔ onLine (iterate a b x i) := by
    rw [eq]
    exact (section_formula b (by omega) _).symm
  have h0 : firstEven b o k := by
    refine ⟨hk,(line _).mpr (by rw [g]; exact hy),?_⟩
    intro i lo hi v
    exact r i lo hi ((line _).mp v)
  refine ⟨k,h0,by rw [eq,g],?_⟩
  intro j hj
  by_cases lo : j<k
  · exact (h0.2.2 j hj.1 lo hj.2.1).elim
  by_cases hi : k<j
  · exact (hj.2.2 k hk hi h0.2.1).elim
  omega

end Kite
