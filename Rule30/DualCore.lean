import Rule30.TwinRelayWalk

/-!
Two independent raw command cells select one of four states. A command
in the physical row is the third scan's output over a fixed 40-ray word.
This file defines its two interpretations by the scan automaton.
-/
namespace Rule30.Twin.Dual
open RingScan RingScan.Carry Loop

structure Pair where
  a : Bool
  b : Bool
  deriving DecidableEq, Repr

def Pair.index (s : Pair) := s.a.toNat + 2*s.b.toNat

def Pair.read (f : Nat) (s : Pair) : Pair :=
  ⟨f.testBit (2*s.index), f.testBit (2*s.index+1)⟩

abbrev Code := Fin 256

def applyCode (f : Code) (s : Pair) := s.read f.val

def current : Pair → Triple
  | ⟨false,false⟩ => ⟨cold,cold,hot⟩
  | ⟨true,false⟩ => ⟨cold,hot,cold⟩
  | ⟨false,true⟩ => ⟨hot,hot,warm⟩
  | ⟨true,true⟩ => ⟨hot,cold,hot⟩

def next : Pair → Triple
  | ⟨false,false⟩ => ⟨hot,warm,hot⟩
  | ⟨true,false⟩ => ⟨hot,hot,warm⟩
  | ⟨false,true⟩ => ⟨cold,hot,cold⟩
  | ⟨true,true⟩ => ⟨hot,cold,hot⟩

def reset : Triple := ⟨warm,cold,cold⟩

def label (s : Pair) (i : Nat) : Bool :=
  let n : Nat := match s with
    | ⟨false,false⟩ => 28418207376
    | ⟨true,false⟩ => 28418207822
    | ⟨false,true⟩ => 30743053234
    | ⟨true,true⟩ => 30743049723
  n.testBit i

def emit (i : Nat) := (630571666023 : Nat).testBit i

def ports (x : Tape) (i : Nat) : Pair := ⟨x (i+12),x (i+32)⟩

def set (x : Tape) (i : Nat) (s : Pair) : Tape := fun j =>
  if j=i+12 then s.a else if j=i+32 then s.b else x j

def patch (u s : Pair) := set (label u) 0 s

theorem read_label (u : Pair) : ports (label u) 0=u := by
  rcases u with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem read_set (x : Tape) (i : Nat) (s : Pair) : ports (set x i s) i=s := by
  simp [ports,set]

theorem untouched (x : Tape) (i : Nat) (s : Pair) (j : Nat)
    (a : j≠i+12) (b : j≠i+32) : set x i s j=x j := by
  rw [set,if_neg a,if_neg b]

theorem label_self (u : Pair) : patch u u=label u := by
  funext j
  rw [patch,set]
  split
  · subst j;exact congrArg Pair.a (read_label u).symm
  split
  · subst j;exact congrArg Pair.b (read_label u).symm
  rfl

end Rule30.Twin.Dual
