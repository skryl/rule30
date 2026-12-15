import Rule30.TwoSixValveFixedAlarm

/-!
The high register blocks are placed in order to the right of
the controller. The reader does not need their width. The
first mismatched pair of adjacent marker bits ends the scan.
-/
namespace Rule30.Two.Six.Valve.Rotor.Fixed
open Packet (Has)

def address (i : Nat) : Int := 32+17*i
def cells (w : Nat) := 32+17*(w+1)
def word (x y w n : Nat) := if n<w then field x y n else if n=w then term else 0

def layout (x y w : Nat) : Row := fun j =>
  if j<0 then stripe j
  else if j<32 then (code (positive x) (positive y)).testBit j.toNat
  else (word x y w ((j-32).toNat/17)).testBit ((j-32).toNat%17)

def source (x y : Nat) := layout x y (width x y)

structure Ready (u : Row) (x y w : Nat) : Prop where
  bound : max x y<2^w
  head : Has u 0 32 (code (positive x) (positive y))
  store : ∀ i, Has u (address i) 17 (word x y w i)

variable {x y w : Nat} {u : Row}

theorem ready (x y : Nat) : Ready (source x y) x y (width x y) := by
  refine ⟨Nat.lt_log2_self,?_,?_⟩
  · intro i l
    simp [source,layout,show ¬(i:Int)<0 by omega,show (i:Int)<32 by omega]
  intro i j l
  rw [source,layout,if_neg (by unfold address;omega),if_neg (by unfold address;omega),
    show (address i+j-32).toNat/17=i by unfold address;omega,
    show (address i+j-32).toNat%17=j by unfold address;omega]

theorem blank {j : Int} (l : (cells w:Int)≤j) (x y : Nat) : layout x y w j=false := by
  unfold cells at l
  have h : w<(j-32).toNat/17 := by omega
  simp [layout,word,show ¬j<0 by omega,show ¬j<32 by omega,Nat.not_lt.mpr (Nat.le_of_lt h),
    Nat.ne_of_gt h]

private theorem prefix12 (x y : Bool) (i : Fin 56) :
    (control x y).testBit i.val=if i.val<24 then stripe (-24+i.val)
    else (code x y).testBit (i.val-24) := by
  decide +revert +kernel

theorem front (x y : Nat) : Front (source x y) (positive x) (positive y) := by
  constructor
  · intro j l
    by_cases e : j=0
    · subst j
      have k : (code (positive x) (positive y)).testBit 0=true :=
        (show ∀ a b : Bool, (code a b).testBit 0=true by decide) _ _
      exact k
    rw [source,layout,if_pos (by omega)]
  intro i l
  rw [show (control _ _).testBit i=_ from prefix12 (positive x) (positive y) ⟨i,l⟩]
  dsimp only
  by_cases q : i<24
  · rw [if_pos q,source,layout,if_pos (by omega)]
  rw [if_neg q,source,layout,if_neg (by omega),if_pos (by omega),
    show (-24+(i:Int)).toNat=i-24 by omega]

private def left : Period := ⟨[false,true],by decide⟩
private def right : Period := ⟨[false],by decide⟩

def patch (x y : Nat) :=
  List.ofFn fun i : Fin (cells (width x y)) => source x y i.val

def encoder : Encoding where
  left := left
  right := right
  start _ := 0
  data w := patch (w.count false) (w.count true)

theorem size (x y : Nat) :
    (encoder.data (input x y)).length=32+17*((max x y).log2+2) := by
  simp only [encoder,(counts x y).1,(counts x y).2,patch,List.length_ofFn,cells,width]

theorem physical (x y : Nat) : encoder.row (input x y)=source x y := by
  funext j
  simp only [Encoding.row,encoder,(counts x y).1,(counts x y).2]
  split
  · rename_i h
    rw [source,layout,if_pos h]
    by_cases e : j%2=0
    · simp [left,Period.read,stripe,e,show ((-j).toNat-1)%2=1 by omega]
    simp [left,Period.read,stripe,e,show ((-j).toNat-1)%2=0 by omega]
  rename_i l
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn,(counts x y).1,(counts x y).2,
      Int.sub_zero,Int.toNat_of_nonneg (by omega : 0≤j)]
  rename_i e
  simp only [patch,List.length_ofFn] at e
  rw [source,blank (by omega)]
  simp [right,Period.read]

end Rule30.Two.Six.Valve.Rotor.Fixed
