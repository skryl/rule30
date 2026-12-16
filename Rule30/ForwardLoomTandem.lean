import Rule30.ForwardLoomRejoinExample

/-! Two independently supplied raw choices are stored before
either contact. The first delivery writes a real 0001 or leaves
a vacancy. Its return meets the second choice at sites 1 and 2.
A later writer accepts any remaining suffix. -/
namespace Rule30.ForwardLoom.Tandem
open Seam Watched Watched.Control
open Rejoin (Plan control fits sweep visit)

inductive Trial
  | empty | left | right | both
  | add | remove | cutLeft | cutRight
deriving DecidableEq

def trial (b c : Bool) : Trial := if b then
  (if c then .both else .left) else (if c then .right else .empty)

def revised (b : Bool) : Trial := if b then .remove else .add

def Trial.leftIn : Trial → Bool
  | .left | .both | .remove | .cutLeft | .cutRight => true
  | _ => false

def Trial.rightIn : Trial → Bool
  | .empty | .left => false
  | _ => true

def Trial.early : Trial → Bool
  | .add | .remove => true
  | _ => false

def Trial.older (s : Trial) := s.leftIn ^^ s.early
def Trial.b (s : Trial) := if s=.cutLeft then false else s.older
def Trial.c (s : Trial) := if s=.cutRight then false else s.rightIn
def Trial.hit (s : Trial) := s.b && s.c
def Trial.phase (s : Trial) := s.b || s.c

def load (b c : Bool) : Word :=
  [false,false,false,false,false,b,b,false,false,c,c]

def mask (n x y : Nat) : Plan :=
  List.ofFn fun i : Fin n => (x.testBit i.val,y.testBit i.val)

def front := mask 68 0x3ebd61f6168ee597f 0x808800000000
def gap := (false,false)::mask 23 0x77ff6f 0
def back := mask 35 0x36faee9fb 0x1000
def tail := (false,false)::mask 56 0xaa678f71f1ffff 0x8080000

def sourceWord (b c : Bool) (w : Word) := [false,b,false,c]++w
def source (b c : Bool) (w : Word) := start (sourceWord b c w)

end Rule30.ForwardLoom.Tandem
