import Rule30.CompassBellApertureSevenSoundPortRivetReprise
import Rule30.CompassSirenGrow

/-! A fixed three-entry source and its literal Siren compilation.
The low input perpetually rewrites 010. On the high input an
isolated 0110 reproduces and the intervening ordinary symbols
drain without writing. All subsequent flags descend from it. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
open Watched.Control.Seven.Edge Packet
namespace Reprise
open Compass.Pulse (Word)
open Compass.Siren (after packet target encode plain render flag)
open CTS (initial next)

def source : Plan.Target where
  prog := ⟨3,by decide,fun i => if i.val=1 then [false,true,false] else []⟩
  mark := ⟨0,by decide⟩
  width := 3
  expands := by decide
  fits := by
    intro i
    change (if i.val=1 then [false,true,false] else []).length≤3
    split <;> decide

def prog := (Siren.target source).prog

def idle : Word → Word
  | [] => []
  | b::w => false::false::b::idle w

def input (w : Word) (b : Bool) := idle w++[b,true,false]
def tape (w : Word) (b : Bool) := Siren.encode (input w b)
def delay (w : Word) := 12*w.length
def address (w : Word) := 3*delay w
def start (w : Word) (b : Bool) := CTS.initial prog (tape w b)

theorem drop (w : Word) (b : Bool) :
    after (start w b) (delay w)=start [] b := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [show delay (a::w)=12+delay w by simp only [delay,List.length_cons];omega,Siren.add]
    have e : after (start (a::w) b) 12=start w b := by
      change after (packet source 0 (some false::some false::some a::plain (input w b))) 12=_
      rw [show 12=4+8 from rfl,Siren.add _ 4,Siren.cycle,
        show Siren.write source 0 (some false)=[] from rfl,List.append_nil,
        show 8=4+4 from rfl,Siren.add _ 4,Siren.cycle,
        show Siren.write source 1 (some false)=[] from rfl,List.append_nil,Siren.cycle,
        show Siren.write source 2 (some a)=[] by cases a <;> rfl,List.append_nil]
      rfl
    rwa [e]

theorem plainCycle : after (start [] false) 12=start [] false := rfl

theorem ordinary (w : Word) (k : Nat) :
    after (start w false) (delay w+12*k)=start [] false := by
  rw [Siren.add,drop]
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,Siren.add,ih,plainCycle]

theorem parent (w : Word) :
    after (start w true) (delay w+12)=
      packet source 3 (none::plain [false,true,false]) := by
  rw [Siren.add,drop]
  rfl

theorem offspring :
    after (packet source 3 (none::plain [false,true,false])) 4=
      packet source 4 (plain [false,true,false]++[none,none]) :=
  Siren.cycle ..

theorem drain :
    after (packet source 4 (plain [false,true,false]++[none,none])) 12=
      packet source 7 [none,none] := rfl

def stage (w : Word) (k : Nat) := delay w+28+4*k
def copyAt (w : Word) (k : Nat) := stage w k+1
def train := Compass.Siren.train
def rest (k : Nat) := true::false::render (train (k+1))

theorem copies (w : Word) (k : Nat) :
    after (start w true) (stage w k)=packet source (7+k) (train (k+2)) := by
  induction k with
  | zero =>
    rw [show stage w 0=delay w+12+4+12 by unfold stage;omega,Siren.add _ (delay w+12+4),
      Siren.add _ (delay w+12),parent,offspring,drain]
    rfl
  | succ k ih =>
    rw [show stage w (k+1)=stage w k+4 by unfold stage;omega,Siren.add,ih]
    unfold train
    rw [Siren.more,Siren.cycle,Siren.write,
      show Siren.train (k+1+2)=Siren.train (k+1)++[none,none] by
        rw [Siren.rear,Siren.rear (k+1),List.append_assoc];rfl]
    rfl

theorem retry (w : Word) (k : Nat) :
    (after (start w true) (copyAt w k)).tape=true::rest k := by
  rw [copyAt,Siren.add,copies,train,Siren.more,Siren.pulse]
  rfl

theorem first (w : Word) :
    (after (start w true) (delay w+13)).tape=
      true::true::false::Siren.encode [false,true,false] := by
  rw [show delay w+13=delay w+12+1 by omega,Siren.add,parent,Siren.pulse]
  rfl

end Reprise

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Rivet
