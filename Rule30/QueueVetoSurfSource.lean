import Rule30.QueueVetoSwellResult
import Rule30.QueueVetoRidgeRead

/-! An arbitrary finite payload goes into the surviving growing
queue. The score is independent of its length and bit values. -/
namespace Rule30.QueueVeto.Surf
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open HiddenTile.Ivy.Fifo (Word line)
open Penta
open Penta.Needle (Counts Loaded Stamp View Key)
open Watched.Control.Motion.Vault (Ray.walk)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
open Swell (answer due)
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open Ridge (code balanced charge addCharge balance)
open Swell (score upper bias payment)

def body (w : Word) := balanced (code w)
def app (w : Word) : Word := true::true::body w

def program (a b : Bool) (w : Word) : CTS.Program where
  size := 11
  positive := by decide
  rules j := match j.val with
    | 0 => [a,b]
    | 1 => [false]
    | 2 => [true]
    | 3 => app w
    | 4 => []
    | _ => [true,true]

def initial (a b : Bool) (w : Word) := CTS.initial (program a b w) [true]
def tape (a b : Bool) (w : Word) := line (program a b w) [true]
def second (a b : Bool) (w : Word) (p q : Bool) : CTS.Config (program a b w) :=
  ⟨⟨2,by change 2<11;decide⟩,q::(if p then [false] else [])⟩

variable (a b : Bool) (w : Word) (p q : Bool)

theorem generation :
    tape a b w 1=[a,b] ∧ tape a b w 2=(second a b w a b).tape ∧
    iterateSource CTS.next (initial a b w) 2=second a b w a b :=
  by cases a <;> exact ⟨rfl,rfl,rfl⟩

theorem appCharge : charge (app w)=2 := by
  rw [app,charge,charge,body,(balance _).1]
  rfl

theorem bodyLength : (body w).length=4*w.length+2 := by
  rw [body,(balance _).2,Ridge.codeLength]
  omega

theorem rule (j : Fin 11) :
    charge ((program a b w).rules j)=Swell.reward a b j.val := by
  obtain ⟨_|_|_|_|_|_|_|_|_|_|_|k,h⟩ := j <;> first | rfl | exact appCharge w | omega

end Rule30.QueueVeto.Surf
