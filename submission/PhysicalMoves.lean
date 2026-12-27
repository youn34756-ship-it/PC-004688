import RightArrows

namespace Kite

def PhysicalMove (a b : Int) (x : Point) (l d : Int) : Prop :=
  ∃ o : Nat → Point, follows a b o ∧ o 0=physical b x ∧
    ∃ n : Nat, firstEven b o n ∧ o (2*n)=physical b (moved x a b l d) ∧
      ∀ i k : Int, physical b (moved x a b i k)=o (2*n) →
        (i=l ∧ k=d) ∨ sq l d < sq i k

theorem physical_injective (b : Int) (hb : 0<b) (x y : Point)
    (h : physical b x=physical b y) : x=y := by
  simp only [physical,Prod.mk.injEq] at h
  have g := Int.eq_of_mul_eq_mul_left (by omega : b ≠ 0) h.2
  apply Prod.ext <;> omega

theorem physical_move_iff (a b : Int) (ha : 0<a) (hb : a<b)
    (x : Point) (hx : onLine x) (l d : Int) :
    PhysicalMove a b x l d ↔ nearest a b x (returnMap a b x) l d := by
  constructor
  · rintro ⟨o,h,e,k,f,g,r⟩
    obtain ⟨n,_,t,u⟩ := physical_first a b ha hb x hx o h e
    rw [u k f] at g r
    refine ⟨physical_injective b (by omega) _ _ (g.symm.trans t),?_⟩
    intro i j eq
    exact r i j (by rw [eq,t])
  · rintro ⟨e,near⟩
    let o := fun i => physical b (iterate a b x i)
    have h : follows a b o := physical_orbit a b ha hb x
    obtain ⟨k,f,g,_⟩ := physical_first a b ha hb x hx o h rfl
    refine ⟨o,h,rfl,k,f,by rw [e,g],?_⟩
    intro i j eq
    exact near i j (physical_injective b (by omega) _ _ (eq.trans g))

theorem nearest_unique (a b : Int) (x y : Point) (l d i k : Int)
    (h : nearest a b x y l d) (g : nearest a b x y i k) : i=l ∧ k=d := by
  have u := h.2 i k g.1
  have v := g.2 l d h.1
  omega

structure EvenSlope (a b : Int) : Prop where
  ha : 0 < a
  hab : a < b
  odd : (a+b)%2 = 1
  witness : ∃ p q s : Int, b*p-a*q=s ∧ (s=1 ∨ s= -1)

theorem slopes {a b p q s : Int} (adj : Adjacent a b p q s) :
    EvenSlope a b ∧ EvenSlope p q := by
  have e := adj.det
  have f := adj.sign
  refine ⟨⟨adj.ha,adj.hab,adj.oddU,p,q,s,e,f⟩,⟨adj.hp,adj.hpq,adj.oddV,a,b,-s,?_,by omega⟩⟩
  rw [Int.mul_comm q,Int.mul_comm p]
  omega

def testPoint (a b m j : Int) := decodeLine b (remWord a b m+j*b)

theorem lift_test (a b : Int) (h : EvenSlope a b) (m j : Int) (hj : 0 ≤ j) :
    let x := testPoint a b m j
    let u := slotX a b m j
    let v := slotY a b m j
    let c := remWord a b m
    ∃ l d : Int, (-1 ≤ l ∧ l ≤ 1) ∧ (-1 ≤ d ∧ d ≤ 1) ∧
      (∀ i k, PhysicalMove a b x i k ↔ i=l ∧ k=d) ∧
      (l=1 ↔ 0 ≤ v ∧ v < b ∧ (v < a ∨ b ≤ u) ∧ j%2=((u+v-c-a)/b)%2) ∧
      (l=1 ∧ d= -1 → j%2=0) ∧
      ∀ k : Int, 0 ≤ k ∧ k ≤ 2 → j%2=k%2 →
        (rawSelect a b u v c k ↔ l=1 ∧ d=if k=2 then -1 else 1) := by
  obtain ⟨ha,hb,ho,p,q,s,det,sg⟩ := h
  have bp : 0<b := by omega
  have c := rem_range a b m bp
  obtain ⟨hy,hx⟩ := slot_bounds a b m j ha hb
  have z := Int.mul_nonneg hj (Int.le_of_lt bp)
  have line := (decode_entry b (remWord a b m+j*b) bp (by omega)).line
  obtain ⟨u,r,l,d,rule,par,vert,hl,hd,e⟩ := generated_step a b m j ha hb hj
  refine ⟨l,d,hl,hd,?_,?_,?_,?_⟩
  · intro i k
    have nn := nearest_small a b p q s ha hb det sg ho (testPoint a b m j) l d hl hd
    unfold testPoint at nn ⊢
    rw [physical_move_iff _ _ ha hb _ line]
    rw [e]
    exact ⟨nearest_unique _ _ _ _ _ _ _ _ nn,fun ⟨u,v⟩ => by rw [u,v]; exact nn⟩
  · rw [right_criterion _ _ _ _ _ _ _ ha hb hy.1 rule,par]
  · rw [vert,falling_arrow _ _ _ _ _ _ _ _ _ ha hb c.1 c.2 rule]
    exact fun h => h.2.2.2.1
  · intro k hk hpar
    rw [vert]
    exact diagonal_criterion _ _ _ _ _ _ _ _ _ _ ha hb c.1 c.2 hx hy rule par hk hpar

end Kite
