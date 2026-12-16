import Rule30.ForwardLoomBraidIntakeFinal

/-! A moving gate writes x45. A second, erasing gate resets the moving
register to one. Site 45 itself temporarily forgets the bit before the
same bit returns and is used with a distinct pin on the new packet. -/
namespace Rule30.ForwardLoom.Braid.Echo
open Seam Watched.Control

def phase : Rejoin.Plan := List.replicate 6 (true,false)
def mask := 0xac1e31dd11f5
def side := 0x8080000800
def route : Rejoin.Plan :=
  List.ofFn fun i : Fin 48 => (mask.testBit i.val,side.testBit i.val)

def value (a b : Bool) := (!a) && b
def input (a b s : Bool) :=
  (0x1a1a0156b623 ||| (s.toNat <<< 2)) |||
      (((State.word ⟨a,true,false,b⟩) ||| (9 <<< 9)) <<< 46)
def revise (x i : Nat) (r : Bool) := if r then Recall.toggle x i else x
def first (a b s u : Bool) := revise (Rejoin.sweep phase (input a b s)) 44 u
def last (a b s u v p : Bool) :=
  revise (revise (Rejoin.sweep phase (first a b s u)) 44 v) 26 p
def old (a b u v : Bool) := value a b ^^ u ^^ v
def answer (a b s u v p : Bool) := old a b u v || s || p
def endWord (a b s u v p : Bool) := Rejoin.sweep route (last a b s u v p)

theorem routeSize : route.length=48 := List.length_ofFn
theorem phaseSize : phase.length=6 := rfl

set_option maxHeartbeats 50000000
set_option maxRecDepth 10000

theorem ready : ∀a b s : Bool,Rejoin.fits phase (input a b s)=true := by decide +kernel
theorem reset : ∀a b s u : Bool,Rejoin.fits phase (first a b s u)=true := by decide +kernel

theorem firstBit : ∀a b s u : Bool,
    (first a b s u).testBit 44=(value a b ^^ u) := by decide +kernel

theorem returned : ∀a b s u v p : Bool,
    (last a b s u v p).testBit 44=old a b u v ∧
    (last a b s u v p).testBit 26=(s ^^ p) ∧
    ((last a b s u v p) >>> 26)%512=State.word ⟨true,true,false,(s ^^ p)⟩ := by
  decide +kernel

theorem accepted : ∀a b s u v p : Bool,
    Rejoin.fits route (last a b s u v p)=true := by decide +kernel

theorem finalState : ∀a b s u v p : Bool,
    Holds (endWord a b s u v p) (!(!(answer a b s u v p))) := by
  unfold Holds inside
  decide +kernel

def trace (d : Bool) : Nat := if d then 0b1000010100011 else 0b0101100000110

theorem pinTrace : ∀a b s u : Bool,∀j : Fin 13,
    (high j.val (first a b s u)).testBit 44=
      (trace (value a b ^^ u)).testBit j.val := by decide +kernel

end Rule30.ForwardLoom.Braid.Echo
