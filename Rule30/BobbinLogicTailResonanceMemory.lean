import Rule30.BobbinLogicTailResonanceLaunch
import Rule30.BobbinLogicTailMirrorLatchDispatch

/-! One raw selector bit dispatches a program while a separate bank of
ordinary 00100 slots returns. Neither the timing nor the program takes
the size of the bank as an input. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Memory
open Drift (Sends)
open Action (rep)
open Subst
open HiddenTile.Ivy.Fifo (Word line)
open Launch (cut pulses)
open Mirror.Latch (writeState state)
set_option Elab.async false
set_option maxRecDepth 22000
set_option maxHeartbeats 1500000

def cursor (b : Bool) : Digit := if b then 1 else 4
def interior (b : Bool) : Tape :=
  if b then [0,0,1,0,3,1,3,2,1,1,1] else [4,0,0,1,0,1,1,1]
def start := Drift.single [0,2,0,3,1,1,0,3,0,1]
def finish := Drift.single [1,1,1,4,4,1,3,4,3,2,2,2,3,0,0,0,0,3,1,0,3,4,2,4,3,3,3,1,0,0,0]
  ++Drift.shifts 4

def data (n : Nat) := rep [2] n
def wire (n : Nat) := start++data n++finish
def route (b : Bool) := (pulses b).tail++[cursor b]

theorem first (b : Bool) :
    Sends (pulses b) (cut b++start) (interior b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem last (b : Bool) : Sends (interior b) finish (route b) [] := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem retain (b : Bool) (n : Nat) :
    Sends (interior b) (data n) (interior b) (data n) := by
  have h : Sends (interior b) [2] (interior b) [2] := by
    apply Reel.sound
    cases b <;> decide +kernel
  exact Fifo.Scale.copies h n

theorem trigger (b : Bool) (n : Nat) :
    Sends (pulses b) (cut b++wire n) (route b) (data n) := by
  have a := ((first b).join (retain b n)).join (last b)
  simpa only [wire,List.append_assoc,List.nil_append,List.append_nil] using a

def input (f : Bool → Tape) (b : Bool) (n : Nat) :=
  Launch.left f++b::false::Energy.literal 4 (wire n)
def result (f : Bool → Tape) (b : Bool) (n : Nat) :=
  State.mk (cursor b) (f b++data n)

theorem installed (f : Bool → Tape) (b : Bool) (n : Nat) :
    scan 0 (input f b n)=⟨4,Ramp.block f++(cut b++wire n)⟩ := by
  have e : scan 0 [false,false,false,b,false]=⟨0,cut b⟩ := by cases b <;> rfl
  have a : input f b n=Energy.literal 0 (Ramp.block f)++
      ([false,false,false,b,false]++Energy.literal 4 (wire n)) := by
    rw [input,Launch.left,List.append_assoc];rfl
  rw [a,scan.append,Energy.install]
  change pre _ (scan 0 (_++_))=_
  rw [scan.append,e]
  change pre _ (pre _ (scan 0 (Energy.literal 4 _)))=_
  rw [Energy.install];rfl

theorem run (f : Bool → Tape) (b : Bool) (n : Nat) :
    turns (scan 0 (input f b n)) (Launch.delay b)=result f b n := by
  rw [installed]
  have e := (Ramp.fire (b:=b) (k:=Ramp.label b) (by cases b <;> rfl) f).join (trigger b n)
  change Sends (pulses b) _ _ _ at e
  have r := Fifo.Scale.closes (p:=4) (q:=cursor b) (i:=pulses b)
    (a:=Ramp.block f++(cut b++wire n)) (by rw [e.1];cases b <;> rfl)
  rw [e.2,show (pulses b).length=Launch.delay b from Ramp.span _] at r
  exact r

theorem binary (f : Bool → Tape) (b : Bool) (n : Nat) :
    let x := input f b n
    read x (stamp x (Launch.delay b))=result f b n := by
  dsimp only
  rw [Fifo.exact,run]

theorem halt (f : Bool → Tape) (b : Bool) (n : Nat) :
    (∃i,line source (input f b n) i=[]) ↔ drains (result f b n) := by
  rw [Fifo.halt,Depth.drop _ (Launch.delay b),run]

theorem output (p : Digit) (n : Nat) :
    send p (data n)=⟨p,rep [p+1] n⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [data,rep,List.singleton_append,send.cons]
    change pre [p+1] (send p (data n))=_
    rw [ih,rep];rfl

def program (s : Bool → State) (b : Bool) := writeState (cursor b) (s b)
def update (s : State) (n : Nat) := State.mk s.write (s.ones++rep [s.write+1] n)

theorem execute (s : Bool → State) (b : Bool) (n : Nat) :
    let x := input (program s) b n
    read x (stamp x (Launch.delay b+1))=update (s b) n := by
  dsimp only
  rw [Fifo.exact,turns,run]
  change send (cursor b) (writeState (cursor b) (s b)++data n)=_
  rw [send.append,state,output]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Resonance.Memory
