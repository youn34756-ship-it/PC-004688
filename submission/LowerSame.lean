import LowerX

namespace Kite

variable {a b p q s m r z t x y u : Int}


theorem Rising.mid_sign (hit : Rising a b m r z t) (par : (t-floorWord a b m)%2=0) :
    eps (floorWord a b (z-(m-r)+1))=eps (floorWord a b r) := by
  have g := hit.option.1
  exact eps_equal _ _ (by omega)

theorem Pair.mid (f : Pair a b p q s m r z t x y u) :
    let i := z-(m-r)+1
    floorWord p q i=floorWord a b i ∨
    (s*i= -b ∧ floorWord p q i=floorWord a b i-1 ∧ eps (floorWord a b i)= -1) := by
  have := f.le
  exact f.central _ (by omega) (by omega) f.budget.mid

theorem Pair.corner (f : Pair a b p q s m r z t x y u)
    (e : floorWord p q x=floorWord a b r) :
    (Rising a b m r z t → ¬Hit p q m x y u) ∧
    (Rising p q m x y u → eps (floorWord p q x)=1 → ¬Hit a b m r z t) := by
  have edge := f.edge
  have sum := f.sum
  have par := f.par
  constructor
  · intro h k
    have := h.option.2
    have := k.step
    have := k.exactT
    have := f.fr.1
    omega
  · intro h v k
    have := h.option.2
    have := k.step
    have := k.exactT
    have := f.fx.1
    unfold eps at edge v;grind

theorem Pair.same_gain (f : Pair a b p q s m r z t x y u)
    (ex : x=r) (ey : y=z) (e : floorWord p q x=floorWord a b r) :
    (Rising a b m r z t → eps (floorWord a b r)= -1 →
      Rising p q m x y u ∨ Gain a b p q m r z x y) ∧
    (Rising p q m x y u → eps (floorWord p q x)=1 →
      Rising a b m r z t ∨ Gain a b p q m r z x y) := by
  subst x;subst y
  have paid (v : 1≤slack b q s m r z) : Gain a b p q m r z r z := by
    have := f.base;unfold Gain;omega
  by_cases ge : 1≤slack b q s m r z
  · exact ⟨fun _ _ => .inr (paid ge),fun _ _ => .inr (paid ge)⟩
  have := f.le
  have md : floorWord p q (z-(m-r)+1)=floorWord a b (z-(m-r)+1) := by
    have := f.budget.more
    have := f.mid;omega
  have er := edit_sign _ _ _ _ _ _ (f.rows (r+1) (by omega) (by omega))
  have ez := edit_sign _ _ _ _ _ _ (f.rows (z+1) (by omega) (by omega))
  have u1 := f.allow.right
  have u2 := f.budget.paid
  have g := f.edge
  have v := f.sum
  have j := f.par
  have tr := f.restrict (r+1) (by omega) (by omega)
  dsimp only at tr
  rw [Int.add_sub_cancel] at tr
  have w : floorWord p q (z+1)=floorWord a b (z+1) ∨
      (eps (floorWord a b (z+1))= -1 ∧ eps (floorWord p q (z+1))=1) := by
    dsimp only at ez;unfold eps at ez ⊢;grind
  clear ez
  have fr := last_bit _ (floor_rise a b f.adj.ha f.adj.hab) t r f.fr
  have fx := last_bit _ (floor_rise p q f.adj.hp f.adj.hpq) u r f.fx
  constructor
  · rintro ⟨i,l,k⟩ h
    left;unfold levelAt at l
    dsimp only at k er
    constructor
    · unfold eps at er h;grind
    · unfold levelAt;unfold eps at h w;grind
    · dsimp only;have := floor_rise p q f.adj.hp f.adj.hpq m;omega
  · rintro ⟨i,l,k⟩ h
    left;unfold levelAt at l
    dsimp only at k er
    constructor
    · unfold eps at er h;grind
    · unfold levelAt;unfold eps at h w;grind
    · dsimp only;have := floor_rise a b f.adj.ha f.adj.hab m
      clear er tr w;unfold eps at g h;grind

end Kite
