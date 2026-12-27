import ExitCases

namespace Kite

theorem origin_ray (a b : Int) (h : EvenSlope a b) : (physicalHeights a b 0 0).1=2 := by
  have ha := h.ha
  have hb := h.hab
  obtain ⟨_,height,width,_⟩ := origin_cell a b 1 ha hb (by omega) (by omega)
  have z : eventZ a b 0 0 2=0 := by unfold squareK at width; omega
  have law : S a b 0-S a b (0-1)=eps (floorWord a b 0) := prefix_law _ 0
  rw [show floorWord a b 0=0 by simp [floorWord],show eps 0=1 by decide] at law
  rw [physical_sectors a b h]
  have g : baseline a b 0 0=0 := by simp [baseline]
  unfold sectors
  rw [ite_eq_right (by omega)]
  change potential (S a b) 0 (squareH a b 0 0) (eventZ a b 0 0 2)=2
  rw [height,z,potential]; omega

theorem strip_zero (a b : Int) (ha : 0<a) (hb : a<b) :
    secondOutput a b 0 = a+2*b ∧ secondOutput a b b = b-a := by
  have bp : 0 < b := by omega
  have x : (-b)%(a+b)=a := by
    rw [show -b=a+(-1)*(a+b) by omega,Int.add_mul_emod_self_right,
      Int.emod_eq_of_lt (Int.le_of_lt ha) (by omega)]
  have f : reflectStrip a b 0=b-1 := by
    have g := (strip_eq a b 0 0 ha hb (by omega) (by omega)).2
    simp only [Int.zero_mul,Int.add_zero,Int.mul_zero,Int.zero_sub,x,Int.zero_add] at g
    omega
  have u : reflectStrip a b b=a+b-1 := by
    have g := (strip_eq a b 0 b ha hb (by omega) (by omega)).2
    simpa using g
  constructor
  · have e := two_strip_eq a b 0 0 a 0 1 1 1 ha hb (by omega) (by omega)
      (by omega) (by simpa using x.symm) (by
        unfold secondInput
        rw [f,Int.ediv_eq_zero_of_lt (by omega) (by omega)]
        simp) (by omega) (by omega)
    omega
  · have e := two_strip_eq a b b 0 0 b (-1) 0 (-1) ha hb (by omega) (by omega)
      (by omega) (by simp) (by
        unfold secondInput
        have g : (a+b-1)/b=1 := by
          rw [show a+b-1=(a-1)+1*b by omega,Int.add_mul_ediv_right _ _ (by omega),
            Int.ediv_eq_zero_of_lt (by omega) (by omega)]; omega
        rw [u,g]
        simp) (by omega) (by omega)
    omega

theorem origin_returns (a b : Int) (ha : 0<a) (hb : a<b) :
    returnMap a b (0,-1)=(a+b,-1) ∧ returnMap a b (0,0)=(b-a,0) := by
  have bp : 0<b := by omega
  have g := strip_zero a b ha hb
  have h := two_strips a b 0 ha hb (by omega)
  have v := two_strips a b b ha hb (by omega)
  have e : decodeLine b 0=(0,-1) := by simp [decodeLine]
  have f : decodeLine b b=(0,0) := by
    have := decode_j b 1 0 bp (by omega) bp
    simpa using this
  have l : decodeLine b (b-a)=(b-a,-1) := by
    have := decode_j b 0 (b-a) bp (by omega) (by omega)
    simpa using this
  rw [g.1,e,decode_j b 2 a bp (Int.le_of_lt ha) hb] at h
  rw [g.2,f,l] at v
  simp only [flip] at h v
  constructor
  · simpa using h
  · simpa using v

theorem origin_arrows (a b : Int) (h : EvenSlope a b) :
    arrow a b 0 0 1 1 ∧ arrow a b (-1) 1 1 (-1) := by
  obtain ⟨ha,hb,ho,p,q,s,det,sg⟩ := h
  have line : onLine (projection a b 0 0) := by simp [projection,onLine]
  have e : projection a b 0 0=(0,-1) := by simp [projection]
  have f : flip (projection a b 0 0)=(0,0) := by rw [e]; rfl
  obtain ⟨u,v⟩ := origin_returns a b ha hb
  constructor
  · refine ⟨line,(physical_move_iff _ _ ha hb _ line _ _).mpr ?_⟩
    rw [e,u,show (a+b,(-1:Int))=moved (0,-1) a b 1 1 by simp [moved]]
    exact nearest_small a b p q s ha hb det sg ho _ _ _ (by omega) (by omega)
  · apply (incoming a b ha hb 0 0 (-1) 1 line).mp
    rw [physical_move_iff _ _ ha hb _ ((flip_line _).mpr line),f,v,
      show (b-a,(0:Int))=moved (0,0) a b (-1) 1 by simp [moved]; omega]
    exact nearest_small a b p q s ha hb det sg ho _ _ _ (by omega) (by omega)

end Kite
