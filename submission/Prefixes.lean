import FloorWord

namespace Kite

def upSum (N : Int → Int) : Nat → Int
  | 0 => 0
  | k+1 => upSum N k + eps (N (↑k+1))

def downSum (N : Int → Int) : Nat → Int
  | 0 => 0
  | k+1 => downSum N k - eps (N (-↑k))

def prefixFn (N : Int → Int) : Int → Int
  | .ofNat k => upSum N k
  | .negSucc k => downSum N (k+1)

theorem prefix_zero (N : Int → Int) : prefixFn N 0 = 0 := rfl

theorem prefix_law (N : Int → Int) : prefixLaw (prefixFn N) N := by
  intro t
  cases t with
  | ofNat k =>
    cases k with
    | zero =>
      change 0 - (0 - eps (N 0)) = eps (N 0)
      omega
    | succ k =>
      rw [show Int.ofNat (k+1)-1=Int.ofNat k from Int.add_sub_cancel (k:Int) 1]
      change upSum N (k+1) - upSum N k = eps (N (↑k+1))
      rw [upSum]
      omega
  | negSucc k =>
    change downSum N (k+1) - downSum N (k+2) = eps (N (-(↑k+1)))
    rw [downSum,downSum,downSum,Int.natCast_succ]
    omega

theorem constant_step (f : Int → Int) (h : ∀ t, f t = f (t-1)) (x : Int) :
    f x = f 0 := by
  cases x with
  | ofNat k =>
    induction k with
    | zero => rfl
    | succ k ih => rw [h,show Int.ofNat (k+1)-1=Int.ofNat k from Int.add_sub_cancel (k:Int) 1,ih]
  | negSucc k =>
    induction k with
    | zero => exact (h 0).symm
    | succ k ih => exact (h (.negSucc k)).symm.trans ih

def S (a b : Int) := prefixFn (floorWord a b)

theorem complementary (a b : Int) (hb : 0 < b) (ho : (a+b)%2 = 1) (x : Int) :
    S a b (x+b) = S a b b - S a b x := by
  have h (i) := prefix_law (floorWord a b) i
  have g := constant_step (fun i => S a b (i+b) + S a b i) (by
    intro t
    have l := h (t+b)
    rw [show t+b-1 = t-1+b by omega,eps_shift a b t hb ho] at l
    unfold S
    have := h t
    omega) x
  rw [Int.zero_add,show S a b 0 = 0 from rfl] at g
  omega

theorem periodic (a b : Int) (hb : 0 < b) (ho : (a+b)%2 = 1) (x : Int) :
    S a b (x+2*b) = S a b x := by
  rw [show x+2*b=x+b+b by omega,complementary a b hb ho,complementary a b hb ho]
  omega

theorem floor_reflect (a b D c i : Int) (hb : 0 < b)
    (he : D*(a+b) = 2*c*b-1) :
    floorWord a b (D-i) = 2*c-1-floorWord a b i := by
  unfold floorWord
  have h := quotient_pair (i*(a+b)) b hb
  rw [Int.add_mul,Int.one_mul] at h
  rw [Int.sub_mul,he]
  apply Int.le_antisymm
  · apply Int.lt_add_one_iff.mp
    rw [Int.ediv_lt_iff_lt_mul hb,Int.add_mul,Int.sub_mul,Int.sub_mul,Int.one_mul]
    omega
  · rw [Int.le_ediv_iff_mul_le hb,Int.sub_mul,Int.sub_mul,Int.one_mul]
    omega

theorem reflection (a b D c : Int) (hb : 0 < b)
    (he : D*(a+b) = 2*c*b-1) (x : Int) : S a b (D-1-x) = S a b x := by
  let f := fun i => S a b (D-1-i) - S a b i
  have h (i : Int) : f i = f (i-1) := by
    have ha := prefix_law (floorWord a b) (D-i)
    have ha' := prefix_law (floorWord a b) i
    rw [floor_reflect a b D c i hb he,show D-i-1=D-1-i by omega] at ha
    unfold f S
    rw [show D-1-(i-1) = D-i by omega]
    unfold eps at *
    split at ha <;> split at ha' <;> omega
  have l := constant_step f h x
  have r := constant_step f h (D-1-x)
  unfold f at *
  rw [show D-1-(D-1-x) = x by omega] at r
  omega

end Kite
