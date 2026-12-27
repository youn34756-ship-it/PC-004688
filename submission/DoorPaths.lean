import DarkAxis

namespace Kite

theorem bright_on_axis (a b m n : Int) (h : EvenSlope a b) (hm : m<a) (hn : 0≤n)
    (e : OnAxis a b m n) : positivePath a b ⟨m,n,.left⟩ := by
  obtain ⟨k,_,u,l⟩ := axis_reached a b h n.toNat
  rw [show (n.toNat:Int)=n by omega] at u l
  have heq := axis_unique _ _ _ _ _ h e u
  subst k
  exact l hm

theorem bright_axis (a b m n : Int) (h : EvenSlope a b) (hm : m<a) (hn : 0<n)
    (e : AxisCell a b m n) : positivePath a b ⟨m,n,.left⟩ := by
  by_cases c : OnAxis a b m n
  · exact bright_on_axis _ _ _ _ h hm (by omega) c
  obtain ⟨j,z,l⟩ : offset a b m n=1 ∧ Fbit a b m n=0 ∧
      floorWord a b (squareR a b m n)-floorWord a b (squareR a b m n-1)=2 := by
    rcases e with u|u
    · exact (c (on_zero _ _ _ _ h u)).elim
    exact u
  have t := offset_east a b m n h
  have v := backward_rise a b m h.ha h.hab
  have d : offset a b (m-1) n=0 := by unfold OnAxis at c;omega
  have step : floorWord a b m-floorWord a b (m-1)=2 := by omega
  have eq : squareR a b (m-1) n=squareR a b m n := by
    unfold squareR
    rw [show 2*(m-1)-2*n-floorWord a b (m-1)-2=2*m-2*n-floorWord a b m-2 by omega]
  have f : Fbit a b (m-1) n=0 := by
    unfold Fbit threshold at z ⊢
    rw [eq];omega
  have good := on_zero _ _ _ _ h d
  have y := bright_on_axis _ _ _ _ h (by omega) (by omega) good
  have pos : 0≤m-1 := by
    obtain ⟨k,l1,u,_⟩ := axis_reached a b h n.toNat
    rw [show (n.toNat:Int)=n by omega] at u
    have := axis_unique _ _ _ _ _ h good u
    omega
  have g := axis_read a b (m-1) n h pos (by omega)
    (bright_height _ _ _ _ h (by omega) good.1) (.inl d)
  have k := g.2.2 hn d f
  have b1 : positivePath a b ⟨m-1,n,.top⟩ :=
    .step y (.inner _ _ _ _ (by decide) (by decide)) (by rw [g.2.1,tone,ite_eq_left (by omega)];omega)
  have b2 : positivePath a b ⟨m-1,n,.right⟩ :=
    .step b1 (.inner _ _ _ _ (by decide) (by decide)) (by rw [k.2,tone,ite_eq_left (by omega)];omega)
  have g1 := (axis_read a b m n h (by omega) (by omega)
    (bright_height a b m n h hm (by omega)) (.inr ⟨j,z,l⟩)).1
  exact .step b2 (Touch.east m n) (by rw [g1,tone,ite_eq_left hm];omega)

theorem axis_low_end (u v a b n l : Int) (h : EvenSlope u v)
    (e : LowEnd (floorWord u v) a b) (hl : l=1 ∨ l=2)
    (level : 2*a-2*n-floorWord u v a-2= -(a+b)+l-2) : AxisCell u v a n := by
  have g := floor_rise u v h.ha h.hab
  have k := first_last u v a n h.ha h.hab
  have p := e.prev
  have q := e.neg
  rcases hl with rfl|rfl
  · have l : squareR u v a n= -b-1 := by
      apply last_unique _ g k
      unfold Last threshold;rw [Int.sub_add_cancel];omega
    left;unfold offset extent;rw [l,p];omega
  · have l : squareR u v a n= -b := by
      apply last_unique _ g k
      have := g (-b)
      unfold Last threshold;omega
    right;unfold offset extent Fbit threshold
    rw [l,p,q];omega

theorem axis_high_end (u v a b n l : Int) (h : EvenSlope u v)
    (e : HighEnd (floorWord u v) a b) (hl : l=1 ∨ l=2)
    (level : 2*a-2*n-floorWord u v a-2= -(a+b)+l-2) : AxisCell u v a n := by
  have r : squareR u v a n= -b := by
    apply last_unique _ (floor_rise u v h.ha h.hab) (first_last _ _ _ _ h.ha h.hab)
    unfold Last threshold;rw [e.neg,e.next];omega
  left;unfold offset extent;rw [r,e.neg];omega

end Kite
