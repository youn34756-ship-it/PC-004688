import SmallGrid

namespace Kite

abbrev Children := List (Int × Int)

def includedChild (a b D : Int) (cs : Children) (q s : Int) : Bool :=
  let p := (a*q+s)/b
  if b<q ∧ 0<p ∧ p<q ∧ (a+b)%2=1 ∧ (p+q)%2=1 ∧ b*p-a*q=s then
    decide (mirrorIndex b q s=D ∧ (p,q) ∈ cs)
  else true

def covers (a b D : Int) (cs : Children) : Bool :=
  (List.range (8*b).toNat).all fun q =>
    includedChild a b D cs q 1 && includedChild a b D cs q (-1)

def batchCell (a b D : Int) (cs : Children) (m Z : Int) : Bool :=
  let n := Z-m*a/b
  if squareH a b m n < 2*b ∧ squareK a b m n < b ∧
      D-2*b ≤ squareT a b m n ∧ squareT a b m n < D then
    let old := sectors a b m n
    if old.1 ≤ 0 ∧ old.2.1 ≤ 0 ∧ old.2.2.1 ≤ 0 ∧ old.2.2.2 ≤ 0 then true
    else cs.all fun t => dominates old (sectors t.1 t.2 m n)
  else true

def band (a b D : Int) (cs : Children) (j : Nat) : Bool :=
  if cs.isEmpty then true else
  (List.range 10).all fun i =>
    let m := (10*j+i : Nat) - 2*b
    if m ≤ 2*b then (List.range (2*b+1).toNat).all fun t =>
      batchCell a b D cs m (t-1 : Int)
    else true

def checks (a b D : Int) (cs : Children) :=
  covers a b D cs=true ∧
  band a b D cs 0=true ∧ band a b D cs 1=true ∧
  band a b D cs 2=true ∧ band a b D cs 3=true ∧
  band a b D cs 4=true ∧ band a b D cs 5=true ∧
  band a b D cs 6=true ∧ band a b D cs 7=true

end Kite
