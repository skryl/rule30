import Rule30.TwoSixValveJointAlarm

/-!
The controller uses literal sites 11 and 13. Each 19-site
binary payload block stores a pair of independent input bits.
A blank continuation terminates the scan.
-/
namespace Rule30.Two.Six.Valve.Rotor.Joint
open Packet (Has)

def block (x y : Bool) := 176912+x.toNat+64*y.toNat
def field (x y i : Nat) := block ((x-1).testBit i) ((y-1).testBit i)
def word (x y w n : Nat) := if n<w then field x y n else 0
def address (i : Nat) : Int := 64+19*i
def cells (w : Nat) := 64+19*w
def head (x y : Bool) := 5+16*code x y

def source (x y : Nat) : Row := fun j =>
  if j<0 then stripe j
  else if j<64 then (code (positive x) (positive y)).testBit j.toNat
  else (word x y (width x y) ((j-64).toNat/19)).testBit ((j-64).toNat%19)

structure Ready (u : Row) (x y w : Nat) : Prop where
  bound : max x y<2^w
  top : Has u (-4) 68 (head (positive x) (positive y))
  store : ∀ i, Has u (address i) 19 (word x y w i)

variable {x y : Nat}

private theorem top (x y : Bool) (i : Fin 68) :
    (head x y).testBit i.val=if i.val<4 then stripe (-4+i.val)
    else (code x y).testBit (i.val-4) := by
  decide +revert +kernel

theorem ready (x y : Nat) : Ready (source x y) x y (width x y) := by
  refine ⟨Nat.lt_log2_self,?_,?_⟩
  · intro i l
    rw [show (head _ _).testBit i=_ from top (positive x) (positive y) ⟨i,l⟩]
    dsimp only
    by_cases q : i<4
    · rw [if_pos q,source,if_pos (by omega)]
    rw [if_neg q,source,if_neg (by omega),if_pos (by omega),
      show (-4+(i:Int)).toNat=i-4 by omega]
  intro i j l
  rw [source,if_neg (by unfold address;omega),if_neg (by unfold address;omega),
    show (address i+j-64).toNat/19=i by unfold address;omega,
    show (address i+j-64).toNat%19=j by unfold address;omega]

theorem blank {j : Int} (l : (cells (width x y):Int)≤j) : source x y j=false := by
  unfold cells at l
  have h : width x y≤(j-64).toNat/19 := by omega
  simp [source,word,show ¬j<0 by omega,show ¬j<64 by omega,Nat.not_lt.mpr h]

private theorem packet (x y : Bool) (i : Fin 96) :
    (control x y).testBit i.val=if i.val<32 then stripe (-32+i.val)
    else (code x y).testBit (i.val-32) := by
  decide +revert +kernel

theorem front (x y : Nat) : Front (source x y) (positive x) (positive y) := by
  constructor
  · intro j l
    by_cases e : j=0
    · subst j
      have k : (code (positive x) (positive y)).testBit 0=true :=
        (show ∀ a b : Bool, (code a b).testBit 0=true by decide) _ _
      exact k
    rw [source,if_pos (by omega)]
  intro i l
  rw [show (control _ _).testBit i=_ from packet (positive x) (positive y) ⟨i,l⟩]
  dsimp only
  by_cases q : i<32
  · rw [if_pos q,source,if_pos (by omega)]
  rw [if_neg q,source,if_neg (by omega),if_pos (by omega),
    show (-32+(i:Int)).toNat=i-32 by omega]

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
    (encoder.data (input x y)).length=64+19*((max x y).log2+1) := by
  simp only [encoder,(counts x y).1,(counts x y).2,patch,List.length_ofFn,cells,width]

theorem physical (x y : Nat) : encoder.row (input x y)=source x y := by
  funext j
  simp only [Encoding.row,encoder,(counts x y).1,(counts x y).2]
  split
  · rename_i h
    rw [source,if_pos h]
    by_cases e : j%2=0
    · simp [left,Period.read,stripe,e,show ((-j).toNat-1)%2=1 by omega]
    simp [left,Period.read,stripe,e,show ((-j).toNat-1)%2=0 by omega]
  rename_i l
  split
  · simp only [patch,List.get_eq_getElem,List.getElem_ofFn,(counts x y).1,(counts x y).2,
      Int.sub_zero,Int.toNat_of_nonneg (by omega : 0≤j)]
  rename_i e
  simp only [patch,List.length_ofFn] at e
  rw [blank (by omega)]
  simp [right,Period.read]

end Rule30.Two.Six.Valve.Rotor.Joint
