import Column

namespace Kite

abbrev Values := Triangle → Int

def gradient (V : Values) : Field := fun m n i j =>
  if i=1 then
    if j=1 then V ⟨m,n,.left⟩-V ⟨m,n,.bottom⟩
    else if j=0 then V ⟨m,n,.bottom⟩-V ⟨m,n-1,.top⟩
    else if j= -1 then V ⟨m,n-1,.top⟩-V ⟨m,n-1,.left⟩ else 0
  else if i= -1 then
    if j=1 then V ⟨m-1,n,.bottom⟩-V ⟨m-1,n,.right⟩
    else if j=0 then V ⟨m-1,n-1,.top⟩-V ⟨m-1,n,.bottom⟩
    else if j= -1 then V ⟨m-1,n-1,.right⟩-V ⟨m-1,n-1,.top⟩ else 0
  else if i=0 then
    if j=1 then V ⟨m-1,n,.right⟩-V ⟨m,n,.left⟩
    else if j= -1 then V ⟨m,n-1,.left⟩-V ⟨m-1,n-1,.right⟩ else 0
  else 0

def coherent (V : Values) := ∀ m n,
  V ⟨m,n,.left⟩ + V ⟨m,n,.right⟩=V ⟨m,n,.bottom⟩ + V ⟨m,n,.top⟩

def short (F : Field) := ∀ m n i j, F m n i j ≠ 0 →
    (-1≤i ∧ i≤1) ∧ (-1≤j ∧ j≤1) ∧ (i≠0 ∨ j≠0)

theorem grad_short (V : Values) : short (gradient V) := by
  intro m n i j h
  unfold gradient at h
  split at h <;> grind only

theorem grad_balance (V : Values) : balanced (gradient V) := by
  intro m n
  simp [gradient];omega

theorem grad_skew (V : Values) (v : coherent V) : skew (gradient V) := by
  intro m n i j
  by_cases i0 : i=1 ∨ i= -1 ∨ i=0
  · by_cases j0 : j=1 ∨ j= -1 ∨ j=0
    · have := v m n
      have := v (m-1) n
      have := v (m-1) (n-1)
      have := v m (n-1)
      rcases i0 with rfl|rfl|rfl <;> rcases j0 with rfl|rfl|rfl <;>
        simp [gradient,Int.add_neg_one] <;> omega
    · unfold gradient;grind
  · unfold gradient;grind

theorem view_coherent (F : Field) (H : Plane) : coherent (fieldView F H) := by
  intro m n;simp only [fieldView];omega

theorem grad_east (F : Field) (H : Plane) (h : integral F H) (m n : Int) :
    gradient (fieldView F H) m n 1 1=F m n 1 1 ∧
    gradient (fieldView F H) m n 1 0=F m n 1 0 ∧
    gradient (fieldView F H) m n 1 (-1)=F m n 1 (-1) := by
  have := h m n
  simp [gradient,fieldView,Int.sub_add_cancel];omega

end Kite
