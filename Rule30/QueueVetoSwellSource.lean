import Rule30.QueueVetoRidgeSource

/-! Four cyclic programs generate a pair, consume both members,
and retain an unbounded queue on the single surviving branch. -/
namespace Rule30.QueueVeto.Swell
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Ridge (charge addCharge bounded)

def answer (a b : Bool) := a || (!b)

def program (a b : Bool) : CTS.Program where
  size := 11
  positive := by decide
  rules j := match j.val with
    | 0 => [a,b]
    | 1 => [false]
    | 2 => [true]
    | 4 => []
    | _ => [true,true]

def initial (a b : Bool) := CTS.initial (program a b) [true]
def tape (a b : Bool) := line (program a b) [true]
def second (a b p q : Bool) : CTS.Config (program a b) :=
  ⟨⟨2,by change 2<11;decide⟩,q::(if p then [false] else [])⟩

def bias : Nat → Int
  | 0 => -60
  | 1 => -26
  | 2 => -3
  | 3 => -2
  | 4 => -12
  | 5 => 0
  | 6 => -10
  | 7 => -20
  | 8 => -30
  | 9 => -40
  | _ => -50

def score {p : CTS.Program} (s : CTS.Config p) := 11*charge s.tape+bias s.phase.val

theorem upper {u : CTS.Program} (s : CTS.Config u) : score s≤11*(s.tape.length:Int) := by
  have h := bounded s.tape
  unfold score bias
  split <;> omega

variable (a b : Bool)

theorem generation :
    tape a b 1=[a,b] ∧ tape a b 2=(second a b a b).tape ∧
    iterateSource CTS.next (initial a b) 2=second a b a b :=
  by cases a <;> exact ⟨rfl,rfl,rfl⟩

end Rule30.QueueVeto.Swell
